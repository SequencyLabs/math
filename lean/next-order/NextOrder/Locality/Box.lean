module

public import NextOrder.Locality.Tile
public import NextOrder.Locality.Step
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Box cutoffs
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Box

theorem sum_Ico_int_telescope (G : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico a (a + n), (G k - G (k - 1)) = G (a + n - 1) - G (a - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Ico a (a + (n + 1 : ℕ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [h1, Finset.sum_insert (by simp), ih]
    push_cast
    have h2 : a + ((n : ℤ) + 1) - 1 = a + n := by ring
    rw [h2]; ring

/-- the one-dimensional profile -/
theorem exists_profile (K L : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧
    (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧ (∀ t, (K : ℝ) ≤ t → t ≤ L → w t = 1) ∧ (∀ t ≤ 0, w t = 0) ∧
    (∀ t, (L : ℝ) + K ≤ t → w t = 0) ∧ (∀ t, |deriv w t| ≤ 7 / K) ∧
    ∀ (t : ℝ) (M : ℕ), |t| + L + K + 2 ≤ M →
      ∑ k ∈ Finset.Ico (-M : ℤ) M, w (t + k) ^ 2 = L := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := exists_smooth_step one_pos
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKL' : (K : ℝ) ≤ L := by exact_mod_cast hKL
  have hpi := Real.pi_pos
  set θ : ℝ → ℝ := fun t => Real.pi / 2 * s (t / K) with hθ
  have θs : ContDiff ℝ ∞ θ := contDiff_const.mul (h1.comp (contDiff_id.div_const _))
  have θ0 : ∀ t ≤ 0, θ t = 0 := fun t ht => by
    simp only [hθ, h2 _ (div_nonpos_of_nonpos_of_nonneg ht hK0.le), mul_zero]
  have θ1 : ∀ t, (K : ℝ) ≤ t → θ t = Real.pi / 2 := fun t ht => by
    simp only [hθ, h3 _ ((one_le_div hK0).2 ht), mul_one]
  have θb : ∀ t, 0 ≤ θ t ∧ θ t ≤ Real.pi / 2 := fun t => by
    have := h4 (t / K)
    constructor <;> simp only [hθ] <;> nlinarith [this.1, this.2]
  have θd : ∀ t, ∃ c, HasDerivAt θ c t ∧ |c| ≤ Real.pi / K := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => t / K) (1 / K) t := (hasDerivAt_id t).div_const _
    have e2 := ((h1.differentiable (by simp) _).hasDerivAt.comp t e1).const_mul (Real.pi / 2)
    refine ⟨_, e2, ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / K)]
    calc Real.pi / 2 * (|deriv s (t / K)| * (1 / K)) ≤ Real.pi / 2 * ((1 + 1) * (1 / K)) := by
          gcongr; exact h5 _
      _ = _ := by ring
  set w : ℝ → ℝ := fun t => Real.sin (θ t) * Real.cos (θ (t - L)) with hw
  have sn : ∀ t, 0 ≤ Real.sin (θ t) := fun t =>
    Real.sin_nonneg_of_nonneg_of_le_pi (θb t).1 (by linarith [(θb t).2])
  have cn : ∀ t, 0 ≤ Real.cos (θ t) := fun t =>
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(θb t).1]) (θb t).2
  have w2 : ∀ t, w t ^ 2 = Real.sin (θ t) ^ 2 - Real.sin (θ (t - L)) ^ 2 := fun t => by
    simp only [hw]
    rcases le_total t L with h | h
    · rw [θ0 (t - L) (by linarith)]; simp
    · rw [θ1 t (hKL'.trans h), Real.sin_pi_div_two, one_mul, Real.cos_sq']; ring
  refine ⟨w, (θs.sin).mul (Real.contDiff_cos.comp (θs.comp (contDiff_id.sub contDiff_const))),
    fun t => ⟨mul_nonneg (sn _) (cn _), ?_⟩, fun t a b => ?_, fun t a => ?_, fun t a => ?_,
    fun t => ?_, fun t M hM => ?_⟩
  · exact (mul_le_of_le_one_left (cn _) (Real.sin_le_one _)).trans (Real.cos_le_one _)
  · simp only [hw]; rw [θ1 t a, θ0 (t - L) (by linarith)]; simp
  · simp only [hw]; rw [θ0 t a]; simp
  · simp only [hw]; rw [θ1 (t - L) (by linarith)]; simp
  · obtain ⟨c, c1, c2⟩ := θd t
    obtain ⟨c', c1', c2'⟩ := θd (t - L)
    have e := c1.sin.mul (HasDerivAt.cos (HasDerivAt.comp_sub_const t (L : ℝ) c1'))
    have e' : deriv w t = _ := e.deriv
    rw [e']
    have b1 := Real.abs_cos_le_one (θ t)
    have b2 := Real.abs_cos_le_one (θ (t - L))
    have b3 := Real.abs_sin_le_one (θ t)
    have b4 := Real.abs_sin_le_one (θ (t - L))
    have p : ∀ x y z : ℝ, |x| ≤ 1 → |z| ≤ 1 → |x * y * z| ≤ |y| := fun x y z hx hz => by
      rw [abs_mul, abs_mul]
      calc |x| * |y| * |z| ≤ 1 * |y| * 1 := by gcongr
        _ = |y| := by ring
    refine (abs_add_le _ _).trans ?_
    have q1 := p _ c _ b1 b2
    have q2 : |Real.sin (θ t) * (-Real.sin (θ (t - L)) * c')| ≤ |c'| := by
      rw [show Real.sin (θ t) * (-Real.sin (θ (t - L)) * c') =
        Real.sin (θ t) * c' * (-Real.sin (θ (t - L))) by ring]
      exact p _ c' _ b3 (by rwa [abs_neg])
    refine (add_le_add (q1.trans c2) (q2.trans c2')).trans ?_
    rw [← add_div]
    gcongr
    linarith [Real.pi_lt_d2]
  · set G : ℤ → ℝ := fun k => Real.sin (θ (t + k)) ^ 2 with hG
    have e1 : ∀ k : ℤ, w (t + k) ^ 2 =
        ∑ i ∈ Finset.range L, (G (k - i) - G (k - i - 1)) := fun k => by
      have e2 := Finset.sum_range_sub' (fun i : ℕ => G (k - i)) L
      rw [w2]
      have e3 : Real.sin (θ (t + k)) ^ 2 - Real.sin (θ (t + k - L)) ^ 2 =
          G (k - (0 : ℕ)) - G (k - L) := by
        simp only [hG]; push_cast; rw [sub_zero, add_sub_assoc]
      rw [e3, ← e2]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; push_cast; ring
    have hM' := abs_le.1 (le_refl |t|)
    simp_rw [e1]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hi' : (i : ℝ) + 1 ≤ L := by exact_mod_cast Finset.mem_range.1 hi
    have e4 := sum_Ico_int_telescope (fun k => G (k - i)) (-M) (2 * M)
    have e5 : (-M : ℤ) + (2 * M : ℕ) = M := by push_cast; ring
    rw [e5] at e4
    have e6 : ∀ k : ℤ, G (k - i - 1) = G (k - 1 - i) := fun k => by congr 1; ring
    simp_rw [e6]
    rw [e4]
    simp only [hG]
    push_cast
    rw [θ1 _ (by linarith [hM'.1]), θ0 _ (by linarith [hM'.2])]
    simp

/-- box cutoffs: `1` on the cells `a ∈ [K,L)^d`, `0` on the cells `a ∉ [0,L+K)^d` -/
theorem exists_box (d K L : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ ζ : Pos d → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ cell d Λ, ∀ a : Fin d → ℤ, (∀ i, a i ∈ Ico (K : ℤ) L) → ζ (x + latt Λ a) = 1) ∧
      (∀ x ∈ cell d Λ, ∀ a : Fin d → ℤ, (∃ i, a i ∉ Ico (0 : ℤ) (L + K)) → ζ (x + latt Λ a) = 0) ∧
      (∀ j x, |pd ζ j x| ≤ 7 / (K * Λ)) ∧
      ∀ x, ∑' a : Fin d → ℤ, ENNReal.ofReal (ζ (x + latt Λ a) ^ 2) = (L : ℝ≥0∞) ^ d := by
  obtain ⟨w, w1, w2, w3, w4, w5, w6, w7⟩ := exists_profile K L hK hKL
  let ζ : Pos d → ℝ := fun x => ∏ i, w (x i / Λ + 1 / 2)
  have hcoord : ∀ (x : Pos d) (a : Fin d → ℤ) i,
      (x + latt Λ a) i / Λ + 1 / 2 = (x i / Λ + 1 / 2) + a i := fun x a i => by
    simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.add_apply]
    field_simp; ring
  have hcell : ∀ x ∈ cell d Λ, ∀ i, 0 ≤ x i / Λ + 1 / 2 ∧ x i / Λ + 1 / 2 < 1 := fun x hx i => by
    have h := hx i
    have e : x i = x i / Λ * Λ := by field_simp
    constructor <;> by_contra h1 <;> nlinarith [h.1, h.2]
  have hprod : ∀ (S : Finset (Fin d)) (x : Pos d), ∏ i ∈ S, w (x i / Λ + 1 / 2) ≤ 1 := fun S x =>
    Finset.prod_le_one₀ (fun i _ => (w2 _).1) fun i _ => (w2 _).2
  have hζs : ContDiff ℝ ∞ ζ := by
    refine contDiff_prod fun i _ => w1.comp ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.div_const Λ).add contDiff_const
  refine ⟨ζ, hζs, fun x => ⟨Finset.prod_nonneg fun i _ => (w2 _).1,
    hprod Finset.univ x⟩, fun x hx a ha => ?_,
    fun x hx a ha => ?_, fun j x => ?_, fun x => ?_⟩
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [hcoord]
    have h1 := hcell x hx i
    have h2 : (K : ℝ) ≤ a i := by exact_mod_cast (ha i).1
    have h3 : (a i : ℝ) + 1 ≤ L := by exact_mod_cast (ha i).2
    exact w3 _ (by linarith [h1.1]) (by linarith [h1.2])
  · obtain ⟨i, hi⟩ := ha
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hcoord]
    have h1 := hcell x hx i
    rw [mem_Ico, not_and_or, not_le, not_lt] at hi
    rcases hi with hi | hi
    · have h2 : (a i : ℝ) + 1 ≤ 0 := by exact_mod_cast hi
      exact w4 _ (by linarith [h1.2])
    · have h2 : (L : ℝ) + K ≤ a i := by exact_mod_cast hi
      exact w5 _ (by linarith [h1.1])
  · set c : ℝ := ∏ i ∈ Finset.univ.erase j, w (x i / Λ + 1 / 2) with hc
    have hc0 : 0 ≤ c := Finset.prod_nonneg fun i _ => (w2 _).1
    have hc1 : c ≤ 1 := hprod _ x
    have e1 : HasDerivAt (fun t : ℝ => ζ (x + t • EuclideanSpace.single j (1 : ℝ)))
        (pd ζ j x) 0 := by
      have l1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add x
      have l2 : HasFDerivAt ζ (fderiv ℝ ζ x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
        simpa using (hζs.differentiable (by simp) x).hasFDerivAt
      exact l2.comp_hasDerivAt (0 : ℝ) l1
    have e2 : (fun t : ℝ => ζ (x + t • EuclideanSpace.single j (1 : ℝ))) =
        fun t => w (t / Λ + (x j / Λ + 1 / 2)) * c := funext fun t => by
      simp only [ζ]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hc]
      congr 1
      · congr 1; simp; ring
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [Finset.ne_of_mem_erase hi]
    have e3 : HasDerivAt (fun t : ℝ => w (t / Λ + (x j / Λ + 1 / 2)) * c)
        (deriv w (0 / Λ + (x j / Λ + 1 / 2)) * (1 / Λ) * c) 0 :=
      ((w1.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).div_const Λ).add_const _)).mul_const c
    rw [e2] at e1
    rw [e1.unique e3, abs_mul, abs_mul, abs_of_nonneg hc0,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Λ)]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    calc |deriv w (0 / Λ + (x j / Λ + 1 / 2))| * (1 / Λ) * c ≤ 7 / K * (1 / Λ) * 1 := by
          gcongr; exact w6 _
      _ = _ := by field_simp
  · obtain ⟨M, hM⟩ := exists_nat_ge (∑ i, |x i / Λ + 1 / 2| + L + K + 2)
    have hMi : ∀ i, |x i / Λ + 1 / 2| + L + K + 2 ≤ M := fun i => by
      have := Finset.single_le_sum (f := fun i => |x i / Λ + 1 / 2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      simp only at this
      linarith
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ => Finset.Ico (-M : ℤ) M) fun a ha => ?_]
    · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      have e1 : ∀ a : Fin d → ℤ, ζ (x + latt Λ a) ^ 2 =
          ∏ i, w ((x i / Λ + 1 / 2) + a i) ^ 2 := fun a => by
        simp only [ζ, hcoord, Finset.prod_pow]
      simp_rw [e1]
      rw [← Finset.prod_univ_sum (fun _ => Finset.Ico (-M : ℤ) M)
        fun i (k : ℤ) => w ((x i / Λ + 1 / 2) + k) ^ 2]
      simp_rw [fun i => w7 _ M (hMi i)]
      simp [ENNReal.ofReal_pow]
    · rw [Fintype.mem_piFinset] at ha
      push Not at ha
      obtain ⟨i, hi⟩ := ha
      have h0 : ζ (x + latt Λ a) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hcoord]
        have h1 := abs_le.1 (le_refl |x i / Λ + 1 / 2|)
        have h2 := hMi i
        have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        have hK' : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
        rcases hi with hi | hi
        · have h3 : (a i : ℝ) + 1 ≤ -M := by exact_mod_cast hi
          exact w4 _ (by linarith [h1.2])
        · have h3 : (M : ℝ) ≤ a i := by exact_mod_cast hi
          exact w5 _ (by linarith [h1.1])
      rw [h0]; simp

end Box

end NextOrder.Loc
