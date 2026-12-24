/-
From a finite net to all unit vectors and all matrices of norm at most one.
-/
module

public import Determinant.RandomField.Normalize

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Determinant.Second

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
  {X v : Ω → Vec N} {B θ τ : ℝ} {A : Finset (Vec N)}

section

variable (hX : Measurable X) (hB : ∀ x, ‖X x‖ ≤ B)
include hX hB

/-- The components of a bounded field are square integrable. -/
theorem memLp_inner (a : Vec N) : MemLp (fun x => ⟪a, X x⟫_ℝ) 2 μ :=
  memLp_of_bdd (by fun_prop) (‖a‖ * B) fun x => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))

/-- The triangle inequality in the direction `a`. -/
theorem l2_inner_le_add (a b : Vec N) : l2 μ (fun x => ⟪a, X x⟫_ℝ) ≤
    l2 μ (fun x => ⟪b, X x⟫_ℝ) + l2 μ (fun x => ⟪a - b, X x⟫_ℝ) := by
  have := l2_le_add_sub (memLp_inner (μ := μ) hX hB a) (memLp_inner hX hB b)
  simpa only [← inner_sub_left] using this

/-- If `|a · X| ≤ 1 + 2τ` in `L²` on the net, then `|a · X| ≤ 2 |a|` for all `a`. -/
theorem l2_inner_le_two (hN : 0 < N) (hθ : θ ≤ 1 / 10) (hτ : τ ≤ 1 / 10)
    (hA : ∀ x : Vec N, ‖x‖ = 1 → ∃ y ∈ A, ‖x - y‖ ≤ θ)
    (h : ∀ a ∈ A, l2 μ (fun x => ⟪a, X x⟫_ℝ) ≤ 1 + 2 * τ) (a : Vec N) :
    l2 μ (fun x => ⟪a, X x⟫_ℝ) ≤ 2 * ‖a‖ := by
  set p : Vec N → ℝ := fun a => l2 μ (fun x => ⟪a, X x⟫_ℝ) with hp
  have hsm : ∀ (c : ℝ) (e : Vec N), p (c • e) = |c| * p e := fun c e => by
    simp only [hp, real_inner_smul_left, l2_const_mul]
  have hbdd : ∀ e : Vec N, ‖e‖ = 1 → p e ≤ l2 μ (fun x => ‖X x‖) := fun e he => by
    refine l2_mono (memLp_of_bdd hX.norm B fun x => by rw [norm_norm]; exact hB x) fun x => ?_
    rw [abs_norm]
    simpa [he] using abs_real_inner_le_norm e (X x)
  obtain ⟨e₀, he₀, -⟩ := exists_unit hN (0 : Vec N)
  set S := sSup (p '' {e | ‖e‖ = 1}) with hS
  have hne : (p '' {e | ‖e‖ = 1}).Nonempty := ⟨p e₀, e₀, he₀, rfl⟩
  have hba : BddAbove (p '' {e | ‖e‖ = 1}) := ⟨_, by rintro _ ⟨e, he, rfl⟩; exact hbdd e he⟩
  have hle : ∀ b : Vec N, p b ≤ ‖b‖ * S := fun b => by
    obtain ⟨e, he, hbe⟩ := exists_unit hN b
    have h1 : p b = ‖b‖ * p e := by
      conv_lhs => rw [hbe, hsm, abs_of_nonneg (norm_nonneg b)]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (le_csSup hba ⟨e, he, rfl⟩) (norm_nonneg _)
  have hS0 : 0 ≤ S := l2_nonneg.trans (le_csSup hba ⟨e₀, he₀, rfl⟩)
  have hS1 : S ≤ (1 + 2 * τ) + θ * S := by
    refine csSup_le hne ?_
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨y, hy, hey⟩ := hA e he
    calc p e ≤ p y + p (e - y) := l2_inner_le_add hX hB e y
      _ ≤ (1 + 2 * τ) + ‖e - y‖ * S := add_le_add (h y hy) (hle _)
      _ ≤ _ := by gcongr
  have hS2 : S ≤ 2 := by nlinarith
  calc p a ≤ ‖a‖ * S := hle a
    _ ≤ ‖a‖ * 2 := by gcongr
    _ = _ := mul_comm _ _

variable (h2 : ∀ a : Vec N, l2 μ (fun x => ⟪a, X x⟫_ℝ) ≤ 2 * ‖a‖)
  (hA : ∀ x : Vec N, ‖x‖ = 1 → ∃ y ∈ A, ‖x - y‖ ≤ θ)
include h2 hA

/-- The Gram matrix on the sphere. -/
theorem gram_of_net (h : ∀ a ∈ A, |l2 μ (fun x => ⟪a, X x⟫_ℝ) - 1| ≤ 2 * τ) {a : Vec N}
    (ha : ‖a‖ = 1) : |l2 μ (fun x => ⟪a, X x⟫_ℝ) - 1| ≤ 2 * τ + 2 * θ := by
  obtain ⟨y, hy, hay⟩ := hA a ha
  have h3 := l2_inner_le_add (μ := μ) hX hB a y
  have h4 := l2_inner_le_add (μ := μ) hX hB y a
  have h5 := h2 (a - y)
  have h6 := h2 (y - a)
  rw [norm_sub_rev] at h6
  have h7 := abs_le.1 (h y hy)
  rw [abs_le]
  constructor <;> linarith

/-- Large values on the sphere. -/
theorem large_of_net {m T : ℝ} (hm : 0 ≤ m)
    (h : ∀ a ∈ A, l2 μ (fun x => max (|⟪a, X x⟫_ℝ| - m) 0) ≤ T)
    {a : Vec N} (ha : ‖a‖ = 1) : l2 μ (fun x => max (|⟪a, X x⟫_ℝ| - m) 0) ≤ T + 2 * θ := by
  obtain ⟨y, hy, hay⟩ := hA a ha
  have hmem : ∀ b : Vec N, MemLp (fun x => max (|⟪b, X x⟫_ℝ| - m) 0) 2 μ := fun b => by
    refine (memLp_inner hX hB b).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (abs_nonneg _)
  have h3 := l2_le_add_sub (hmem a) (hmem y)
  have h4 : l2 μ (fun x => max (|⟪a, X x⟫_ℝ| - m) 0 - max (|⟪y, X x⟫_ℝ| - m) 0) ≤
      l2 μ (fun x => ⟪a - y, X x⟫_ℝ) := by
    refine l2_mono (memLp_inner hX hB _) fun x => ?_
    rw [inner_sub_left]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le _ _
  have h5 := h2 (a - y)
  have h6 := h y hy
  linarith

/-- The cross terms on the sphere. -/
theorem cross_of_net (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    (hv2 : ∀ b : Vec N, ∫ x, ⟪b, v x⟫_ℝ ^ 2 ∂μ ≤ 2 * ‖b‖ ^ 2) (hA1 : ∀ y ∈ A, ‖y‖ = 1)
    (h : ∀ a ∈ A, ∀ b ∈ A, |∫ x, ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ τ) {a b : Vec N}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : |∫ x, ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ τ + 8 * θ := by
  obtain ⟨y, hy, hay⟩ := hA a ha
  obtain ⟨z, hz, hbz⟩ := hA b hb
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hay
  have m1 := memLp_inner (μ := μ) hX hB
  have m2 := memLp_inner (μ := μ) hv hv1
  have h3 : ∀ b : Vec N, l2 μ (fun x => ⟪b, v x⟫_ℝ) ≤ 2 * ‖b‖ := fun b =>
    l2_le (by positivity) ((hv2 b).trans (by nlinarith [sq_nonneg ‖b‖]))
  have hle : ∀ a b : Vec N, |∫ x, ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ 4 * (‖a‖ * ‖b‖) := fun a b => by
    refine (abs_integral_mul_le (m1 a) (m2 b)).trans ?_
    calc _ ≤ (2 * ‖a‖) * (2 * ‖b‖) := mul_le_mul (h2 a) (h3 b) l2_nonneg (by positivity)
      _ = _ := by ring
  have i : ∀ a b : Vec N, Integrable (fun x => ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ) μ := fun a b =>
    (m1 a).integrable_mul (m2 b)
  have hsplit : ∫ x, ⟪a, X x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ = ∫ x, ⟪y, X x⟫_ℝ * ⟪z, v x⟫_ℝ ∂μ +
      ∫ x, ⟪y, X x⟫_ℝ * ⟪b - z, v x⟫_ℝ ∂μ + ∫ x, ⟪a - y, X x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ := by
    have h12 : Integrable (fun x => ⟪y, X x⟫_ℝ * ⟪z, v x⟫_ℝ + ⟪y, X x⟫_ℝ * ⟪b - z, v x⟫_ℝ) μ :=
      (i y z).add (i y (b - z))
    rw [← integral_add (i _ _) (i _ _), ← integral_add h12 (i _ _)]
    congr 1; ext x
    simp only [inner_sub_left]; ring
  have h4 := hle y (b - z)
  have h5 := hle (a - y) b
  have h6 := h y hy z hz
  rw [hA1 y hy, one_mul] at h4
  rw [hb, mul_one] at h5
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

end

/-- Averages of quadratic forms in clipped vectors, for two matrices. -/
theorem quad_le_add (hX : Measurable X) (hμ : μ.real Set.univ = N) {H H' : Vec N →L[ℝ] Vec N}
    (hd : ‖H - H'‖ ≤ θ) :
    ∫ x, |⟪clip (X x), H (clip (X x))⟫_ℝ| ∂μ ≤
      ∫ x, |⟪clip (X x), H' (clip (X x))⟫_ℝ| ∂μ + θ * N := by
  have hc := measurable_clip.comp hX
  simp only [Function.comp_def] at hc
  have hop : ∀ (K : Vec N →L[ℝ] Vec N) (y : Vec N), |⟪clip y, K (clip y)⟫_ℝ| ≤ ‖K‖ :=
    fun K y => (abs_real_inner_le_norm _ _).trans (by
      have h1 := K.le_opNorm (clip y)
      have h2 := norm_clip_le_one y
      calc ‖clip y‖ * ‖K (clip y)‖ ≤ 1 * (‖K‖ * 1) := by
            refine mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) zero_le_one
            gcongr
        _ = _ := by ring)
  have hi : ∀ K : Vec N →L[ℝ] Vec N, Integrable (fun x => |⟪clip (X x), K (clip (X x))⟫_ℝ|) μ :=
    fun K => integrable_of_bdd (by fun_prop) ‖K‖ fun x => by rw [abs_abs]; exact hop K _
  calc _ ≤ ∫ x, (|⟪clip (X x), H' (clip (X x))⟫_ℝ| + θ) ∂μ := by
        refine integral_mono (hi H) ((hi H').add (integrable_const _)) fun x => ?_
        have h1 : H (clip (X x)) = H' (clip (X x)) + (H - H') (clip (X x)) := by
          change _ = H' _ + (H _ - H' _)
          abel
        dsimp only
        rw [h1, inner_add_right]
        exact (abs_add_le _ _).trans (add_le_add le_rfl ((hop _ _).trans hd))
    _ = _ := by
        rw [integral_add (hi H') (integrable_const _), integral_const, hμ, smul_eq_mul, mul_comm θ]

/-- Averages of bilinear forms, for two matrices. -/
theorem lin_le_add (hX : Measurable X) (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    (hμ : μ.real Set.univ = N) {H H' : Vec N →L[ℝ] Vec N} (hd : ‖H - H'‖ ≤ θ) :
    ∫ x, |⟪clip (X x), H (v x)⟫_ℝ| ∂μ ≤ ∫ x, |⟪clip (X x), H' (v x)⟫_ℝ| ∂μ + θ * N := by
  have hc := measurable_clip.comp hX
  simp only [Function.comp_def] at hc
  have hop : ∀ (K : Vec N →L[ℝ] Vec N) (x : Ω), |⟪clip (X x), K (v x)⟫_ℝ| ≤ ‖K‖ :=
    fun K x => (abs_real_inner_le_norm _ _).trans (by
      have h1 := (K.le_opNorm (v x)).trans (mul_le_of_le_one_right (norm_nonneg K) (hv1 x))
      calc ‖clip (X x)‖ * ‖K (v x)‖ ≤ 1 * ‖K‖ :=
            mul_le_mul (norm_clip_le_one _) h1 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _)
  have hi : ∀ K : Vec N →L[ℝ] Vec N, Integrable (fun x => |⟪clip (X x), K (v x)⟫_ℝ|) μ :=
    fun K => integrable_of_bdd (by fun_prop) ‖K‖ fun x => by rw [abs_abs]; exact hop K _
  calc _ ≤ ∫ x, (|⟪clip (X x), H' (v x)⟫_ℝ| + θ) ∂μ := by
        refine integral_mono (hi H) ((hi H').add (integrable_const _)) fun x => ?_
        have h1 : H (v x) = H' (v x) + (H - H') (v x) := by
          change _ = H' _ + (H _ - H' _)
          abel
        dsimp only
        rw [h1, inner_add_right]
        exact (abs_add_le _ _).trans (add_le_add le_rfl ((hop _ _).trans hd))
    _ = _ := by
        rw [integral_add (hi H') (integrable_const _), integral_const, hμ, smul_eq_mul, mul_comm θ]

end Determinant.Second
