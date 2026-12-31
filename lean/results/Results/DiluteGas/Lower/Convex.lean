import Results.DiluteGas.Background
import Results.DiluteGas.Oscillator
import Results.DiluteGas.Taylor
import Results.DiluteGas.Sums

/-! Lemma 3 of the proof: a state on a product of small separated convex sets (package C11). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- The quadratic Taylor remainder of all pairs, on a product of small separated sets. -/
theorem abs_sum_pairRem_le {N : ℕ} {K : Fin N → Set E3} {b : ℝ} (hb : b ≤ 1 / 1000)
    (hd : ∀ i, ∀ u ∈ K i, ∀ v ∈ K i, ‖u - v‖ ≤ b)
    (hsep : ∀ i j, i ≠ j → ∀ u ∈ K i, ∀ v ∈ K j, 1 / 25 ≤ ‖u - v‖)
    {X x : Pos N} (hX : ∀ i, X i ∈ K i) (hx : ∀ i, x i ∈ K i) :
    |∑ i : Fin N, ∑ j : Fin N with i < j, pairRem (X i - X j) ((x - X) i - (x - X) j)|
      ≤ N * (512 * b ^ 3 * (3 ^ 5 * 25 ^ 4)) := by
  have hXs : ∀ i j, i ≠ j → (1 / 25 : ℝ) ≤ ‖X i - X j‖ := fun i j hij =>
    hsep i j hij _ (hX i) _ (hX j)
  have key : ∀ i : Fin N,
      |∑ j : Fin N with i < j, pairRem (X i - X j) ((x - X) i - (x - X) j)|
        ≤ 512 * b ^ 3 * (3 ^ 5 * 25 ^ 4) := by
    intro i
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hd i _ (hX i) _ (hX i))
    have hpair : ∀ j, i < j → |pairRem (X i - X j) ((x - X) i - (x - X) j)|
        ≤ 512 * b ^ 3 * (‖X i - X j‖ ^ 4)⁻¹ := by
      intro j hj
      have hv : (1 / 25 : ℝ) ≤ ‖X i - X j‖ := hXs i j hj.ne
      have hz : ‖(x - X) i - (x - X) j‖ ≤ 2 * b := by
        have h1 : ‖(x - X) i‖ ≤ b := hd i _ (hx i) _ (hX i)
        have h2 : ‖(x - X) j‖ ≤ b := hd j _ (hx j) _ (hX j)
        exact (norm_sub_le _ _).trans (by linarith)
      have hv0 : X i - X j ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hv)
      refine (abs_pairRem_le hv0 (by linarith)).trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hz 3
      linarith [show (2 * b) ^ 3 = 8 * b ^ 3 by ring]
    have hsum : ∑ j : Fin N with i < j, (‖X i - X j‖ ^ 4)⁻¹ ≤ 3 ^ 5 * 25 ^ 4 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (t := Finset.univ.filter fun j => j ≠ i) (fun j hj => ?_)
        fun j _ _ => by positivity) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.ne'
      · refine (sum_inv_pow_le (a := 1 / 25) (by norm_num) hXs i (k := 4) le_rfl).trans
          (le_of_eq ?_)
        norm_num
    calc _ ≤ ∑ j : Fin N with i < j, |pairRem (X i - X j) ((x - X) i - (x - X) j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N with i < j, 512 * b ^ 3 * (‖X i - X j‖ ^ 4)⁻¹ :=
          Finset.sum_le_sum fun j hj => hpair j (Finset.mem_filter.1 hj).2
      _ = 512 * b ^ 3 * ∑ j : Fin N with i < j, (‖X i - X j‖ ^ 4)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 512 * b ^ 3 * (3 ^ 5 * 25 ^ 4) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => key i).trans ?_)
  simp

/-- Lemma 3: a state on a product of small separated convex sets. -/
theorem convex_lower : ∃ C : ℝ, ∀ {N : ℕ} {K : Fin N → Set E3} {b h : ℝ} {ψ : Pos N → ℂ},
    (∀ i, IsCompact (K i)) → (∀ i, Convex ℝ (K i)) → b ≤ 1 / 1000 →
    (∀ i, ∀ u ∈ K i, ∀ v ∈ K i, ‖u - v‖ ≤ b) →
    (∀ i j, i ≠ j → ∀ u ∈ K i, ∀ v ∈ K j, 1 / 25 ≤ ‖u - v‖) → 0 ≤ h → Unit1 ψ →
    (∀ x, ψ x ≠ 0 → ∀ i, x i ∈ K i) →
    ∃ X : Pos N, (∀ i, X i ∈ K i) ∧
      ext N X + h * zeroPoint N X - C * N * b ^ 3 ≤ en h (ext N) Finset.univ ψ := by
  refine ⟨1024 * (3 ^ 5 * 25 ^ 4), ?_⟩
  intro N K b h ψ hK hKc hb hd hsep hh hψ hsupp
  set T : Set (Pos N) := Set.univ.pi K with hT
  have hmemT : ∀ x : Pos N, x ∈ T ↔ ∀ i, x i ∈ K i := fun x => by simp [hT]
  have hTc : IsCompact T := isCompact_univ_pi hK
  have hTv : Convex ℝ T := convex_pi fun i _ => hKc i
  have hinj : ∀ x ∈ T, Function.Injective x := by
    intro x hx i j hij
    by_contra hne
    have := hsep i j hne _ ((hmemT x).1 hx i) _ ((hmemT x).1 hx j)
    rw [hij, sub_self, norm_zero] at this
    norm_num at this
  have hψc : Continuous ψ := hψ.test.1.continuous
  have hTne : T.Nonempty := by
    by_contra hne
    have h0 : ∀ x, ψ x = 0 := fun x => by
      by_contra hx
      exact hne ⟨x, (hmemT x).2 (hsupp x hx)⟩
    have := hψ.mass
    simp [h0] at this
  have hextc : ContinuousOn (ext N) T := by
    have hc : ContinuousOn (confined N) T := fun x hx =>
      (confined_contDiffAt (hinj x hx)).continuousAt.continuousWithinAt
    unfold ext
    exact (hc.sub continuousOn_const).add continuousOn_const
  obtain ⟨X, hXT, hmin⟩ := hTc.exists_isMinOn hTne hextc
  have hXK := (hmemT X).1 hXT
  refine ⟨X, hXK, ?_⟩
  obtain ⟨L, hL⟩ := confined_taylor (hinj X hXT)
  set ε : ℝ := N * (512 * b ^ 3 * (3 ^ 5 * 25 ^ 4)) with hε
  set Q : Pos N → ℝ := fun y => ext N X + L (y - X) + quad (hessian N X) (y - X) / 2 with hQ
  have hQP : ∀ y ∈ T, |ext N y - Q y| ≤ ε := by
    intro y hy
    have h1 := hL (y - X)
    rw [add_sub_cancel] at h1
    have h2 : ext N y - Q y
        = ∑ i : Fin N, ∑ j : Fin N with i < j, pairRem (X i - X j) ((y - X) i - (y - X) j) := by
      simp only [hQ, ext]
      rw [h1]
      ring
    rw [h2]
    exact abs_sum_pairRem_le hb hd hsep hXK ((hmemT y).1 hy)
  have hm : ∀ y ∈ T, ext N X - ε ≤ Q y := by
    intro y hy
    have h1 := (abs_le.1 (hQP y hy)).2
    have h2 : ext N X ≤ ext N y := hmin hy
    linarith
  have hosc := oscillator (hessian_isHermitian (hinj X hXT)) L X (ext N X) (ext N X - ε) h hh
    hTc hTv hψ (fun y hy => (hmemT y).2 (hsupp y hy)) hm
  have hQc : Continuous Q := by
    have hLc : Continuous L := L.continuous_of_finiteDimensional
    have hq : Continuous (quad (N := N) (hessian N X)) := by
      unfold quad
      fun_prop
    exact (continuous_const.add (hLc.comp (continuous_id.sub continuous_const))).add
      ((hq.comp (continuous_id.sub continuous_const)).div_const 2)
  have hsqc : Continuous fun x => ‖ψ x‖ ^ 2 := hψc.norm.pow 2
  have hsqs : HasCompactSupport fun x => ‖ψ x‖ ^ 2 :=
    hψ.test.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hsqi : Integrable fun x => ‖ψ x‖ ^ 2 := hsqc.integrable_of_hasCompactSupport hsqs
  have hQi : Integrable fun x => Q x * ‖ψ x‖ ^ 2 :=
    (hQc.mul hsqc).integrable_of_hasCompactSupport hsqs.mul_left
  have hPi : Integrable fun x => ext N x * ‖ψ x‖ ^ 2 := by
    refine (integrableOn_iff_integrable_of_support_subset (s := T) fun x hx => ?_).1
      ((hextc.mul hsqc.continuousOn).integrableOn_compact hTc)
    have : ψ x ≠ 0 := fun h0 => hx (by simp [h0])
    exact (hmemT x).2 (hsupp x this)
  have hle : ∫ x, Q x * ‖ψ x‖ ^ 2 ≤ (∫ x, ext N x * ‖ψ x‖ ^ 2) + ε := by
    have h1 : ∫ x, Q x * ‖ψ x‖ ^ 2 ≤ ∫ x, (ext N x * ‖ψ x‖ ^ 2 + ε * ‖ψ x‖ ^ 2) := by
      refine integral_mono hQi (hPi.add (hsqi.const_mul ε)) fun x => ?_
      rcases eq_or_ne (ψ x) 0 with h0 | h0
      · simp [h0]
      · have h2 := (abs_le.1 (hQP x ((hmemT x).2 (hsupp x h0)))).1
        dsimp only
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rwa [integral_add hPi (hsqi.const_mul ε), integral_const_mul, hψ.mass, mul_one] at h1
  have e : zeroPoint N X = (cfc (fun t : ℝ => √(max t 0 / 2)) (hessian N X)).trace := rfl
  have hC : (1024 * (3 ^ 5 * 25 ^ 4) : ℝ) * N * b ^ 3 = 2 * ε := by rw [hε]; ring
  rw [hC, e]
  unfold en at hosc ⊢
  change _ ≤ _ + ∫ x, Q x * ‖ψ x‖ ^ 2 at hosc
  linarith

end Results.DiluteGas
