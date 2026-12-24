module

public import NextOrder.Fourth.DefsRods
public import NextOrder.Op.Propagation
public import NextOrder.Op.Decay

/-!
# Locality along an orbit

`locality`: let `U = U'` within the distance `ε` of the orbit of a point `z` up to the time `T`.
Then `e^{-iTH_U/h}u` and `e^{-iTH_{U'}/h}u` differ by `O(h^N)` for every vector `u` in the
weighted class at `z`.  By Duhamel's formula the difference is at most
`h⁻¹ ∫ ‖(U-U') e^{-itH_U/h}u‖ dt`.  By the propagation bound the vector `e^{-itH_U/h}u` is in the
class at the point of the orbit, where `U - U'` vanishes in the ball of radius `ε`; so the weight
gives the factor `(√h/ε)^{2N+2}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace NextOrder.Fourth.R5

variable {d : ℕ}

/-- **Approximate solutions**, with a bound of the error between the times `0` and `s` only. -/
theorem duhamel_uIcc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {ψ r : ℝ → H}
    (hψ : ∀ s, HasDerivAt ψ (I • A (ψ s) + r s) s) {s M : ℝ} (hr : ∀ σ ∈ uIcc 0 s, ‖r σ‖ ≤ M) :
    ‖prop A s (ψ 0) - ψ s‖ ≤ |s| * M := by
  have hd : ∀ σ : ℝ, HasDerivAt (fun σ => prop A (s - σ) (ψ σ)) (prop A (s - σ) (r σ)) σ := by
    intro σ
    have h1 : HasDerivAt (fun σ : ℝ => s - σ) (-1) σ := (hasDerivAt_id' σ).const_sub s
    refine (Kinetic.hasDerivAt_clm_apply ((Op.hasDerivAt_prop A (s - σ)).scomp σ h1)
      (hψ σ)).congr_deriv ?_
    have h2 := Op.apply_prop_apply A (s - σ) (ψ σ)
    simp only [Function.comp_apply, neg_one_smul, neg_apply, smul_apply, mul_apply_eq_comp, h2,
      map_add, map_smul, neg_add_cancel_left]
  have h1 := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := M)
    (fun σ _ => (hd σ).hasDerivWithinAt) (fun σ hσ => by
      rw [Op.norm_prop_apply hA]; exact hr σ hσ) left_mem_uIcc right_mem_uIcc
  simp only [sub_self, Op.prop_zero, sub_zero, one_apply_eq_self, Real.norm_eq_abs] at h1
  rw [norm_sub_rev, mul_comm]
  exact h1

/-- A function that vanishes in the ball of radius `ε` around the centre is small on the class. -/
theorem norm_opX_le_of_vanish {B : ℕ → ℝ} {F : Pos d → ℝ} (hF : CbB 1 B F) {b ε : ℝ} (hb : 0 ≤ b)
    (hε : 0 < ε) (hFb : ∀ x, |F x| ≤ b) {c : Cen d} (ha : 0 < c.a)
    (hF0 : ∀ x, ‖x - c.q‖ ≤ ε → F x = 0) {k : ℕ} {C : ℝ} (hC : 0 ≤ C) {u : L2 d}
    (hu : c.InW k C u) :
    ‖opX F u‖ ≤ b * (c.a / ε) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * C) := by
  obtain ⟨v, hv, hae⟩ := Op.Point.exists_ae_weight_le hC hu
  have hm : ∀ i, MemLp (fun x => ‖v i x‖) 2 (volume : Measure (Pos d)) := fun i =>
    (Lp.memLp (v i)).norm
  let g : Lp ℝ 2 (volume : Measure (Pos d)) := ∑ i, (hm i).toLp
  have hg : ∀ᵐ x, g x = ∑ i, ‖v i x‖ := by
    have h1 := Lp.coeFn_finsetSum Finset.univ fun i => (hm i).toLp
    filter_upwards [h1, ae_all_iff.2 fun i => (hm i).coeFn_toLp] with x h2 h3
    rw [h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h3 i
  have hgn : ‖g‖ ≤ (d + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _i : Option (Fin d), C := Finset.sum_le_sum fun i _ => by
          rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]; exact hv i
      _ = _ := by simp
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := g) ?_).trans
    (mul_le_mul_of_nonneg_left hgn (by positivity))
  filter_upwards [Op.opX_ae hF u, hae, hg] with x h1 h2 h3
  have hS : 0 ≤ ∑ i, ‖v i x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [h1, h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS]
  by_cases hx : ‖x - c.q‖ ≤ ε
  · rw [hF0 x hx, abs_zero, zero_mul]
    positivity
  · have h4 : ε / c.a ≤ 1 + ‖c.a⁻¹ • (x - c.q)‖ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha, ← div_eq_inv_mul]
      have : ε / c.a ≤ ‖x - c.q‖ / c.a := by gcongr; exact (not_le.1 hx).le
      linarith
    have h5 : (ε / c.a) ^ k * ‖u x‖ ≤ (d + 1 : ℝ) ^ k * ∑ i, ‖v i x‖ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 k) (norm_nonneg _)).trans h2
    have h6 : ‖u x‖ ≤ (c.a / ε) ^ k * ((d + 1 : ℝ) ^ k * ∑ i, ‖v i x‖) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (by positivity))
      rw [← mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm c.a, div_self (by positivity), one_pow,
        one_mul]
    calc _ ≤ b * ((c.a / ε) ^ k * ((d + 1 : ℝ) ^ k * ∑ i, ‖v i x‖)) := by gcongr; exact hFb x
      _ = _ := by ring

/-- The zero function is in every bounded set. -/
theorem CbB_zero {B : ℕ → ℝ} (hB : ∀ n, 0 ≤ B n) : CbB 1 B fun _ : Pos d => 0 :=
  (CbB.const 1 0).mono fun n => by split_ifs <;> simp [hB]

/-- The propagation bound with both scales `√h` and without a potential of order `h`. -/
theorem propagation_one (B : ℕ → ℝ) (k : ℕ) (M : ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ m W : Pos d → ℝ, CbB 1 B m → CbB 1 B W →
    ∀ q p : ℝ → Pos d, Traj m W q p → ∀ t, |t| ≤ M → ∀ (C : ℝ) (u : L2 d), 0 ≤ C →
      (cen h (q 0, p 0)).InW k C u → (cen h (q t, p t)).InW k (A * C) (Ug h m W (-t) u) := by
  obtain ⟨A, hA, H⟩ := Op.propagation (d := d) B k M
  refine ⟨A, hA, fun h hh hh1 m W hm hW q p hT t ht C u hC hu => ?_⟩
  have h1 := H h 1 hh hh1 le_rfl m W (fun _ => 0) hm hW (CbB_zero (hW.nonneg zero_le_one)) q p hT t
    (by simpa using ht) C u hC (by simpa [cen] using hu)
  simpa [cen] using h1

/-- `H_{U'}/h - H_U/h = h⁻¹ (U - U')`. -/
theorem hamh_sub {B B' : ℕ → ℝ} {h : ℝ} {m U U' : Pos d → ℝ} (hU : CbB 1 B U) (hU' : CbB 1 B' U')
    (u : L2 d) : hamh h m U' u - hamh h m U u =
      ((h⁻¹ : ℝ) : ℂ) • opX (fun x => U x - U' x) u := by
  have e : ∀ V : Pos d → ℝ, hamh h m V u = ((h⁻¹ : ℝ) : ℂ) • (opP h m u - opX V u) := fun V => by
    rw [hamh, smul_apply, ham, sub_apply]
  rw [e, e, ← smul_sub, Op.opX_sub hU hU', sub_apply, sub_sub_sub_cancel_left]

end NextOrder.Fourth.R5

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

open R5

/-- F2.  **Locality**: two potentials that agree within the distance `ε` of the orbit give the same
result up to `O(h^N)`, for every vector that is concentrated at the initial point. -/
theorem locality (B : ℕ → ℝ) (M ε : ℝ) (hε : 0 < ε) (N : ℕ) : ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧
    ∀ m U U' : Pos d → ℝ, CbB 1 B m → CbB 1 B U → CbB 1 B U' → ∀ q p : ℝ → Pos d, Traj m U q p →
    ∀ T, |T| ≤ M → (∀ t ∈ uIcc 0 T, ∀ x, ‖x - q t‖ ≤ ε → U x = U' x) → ∀ h, 0 < h → h ≤ 1 →
    ∀ (C₁ : ℝ) (u : L2 d), 0 ≤ C₁ → (cen h (q 0, p 0)).InW k C₁ u →
      ‖Ug h m U (-T) u - Ug h m U' (-T) u‖ ≤ A * C₁ * h ^ N := by
  obtain ⟨P, hP, H⟩ := propagation_one (d := d) B (2 * (N + 1)) M
  set k := 2 * (N + 1) with hk
  refine ⟨k, |M| * (2 * |B 0| * (ε⁻¹) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * P)), by positivity,
    fun m U U' hm hU hU' q p hT T hTM hag h hh hh1 C₁ u hC₁ hu => ?_⟩
  set ψ : ℝ → L2 d := fun t => Ug h m U (-t) u with hψdef
  set r : ℝ → L2 d := fun t => I • ((h⁻¹ : ℝ) : ℂ) • opX (fun x => U x - U' x) (ψ t) with hrdef
  have hψ : ∀ t, HasDerivAt ψ (I • (-hamh h m U') (ψ t) + r t) t := fun t => by
    have h1 := Op.hasDerivAt_prop_apply (-hamh h m U) u t
    simp only [Op.prop_neg] at h1
    refine h1.congr_deriv ?_
    rw [hrdef]
    simp only
    rw [← hamh_sub hU hU', ← smul_add, neg_apply, neg_apply]
    congr 1
    simp only [hψdef, Ug]
    abel
  have hb : ∀ t ∈ uIcc 0 T, ‖r t‖ ≤
      2 * |B 0| * (ε⁻¹) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * P) * C₁ * h ^ N := fun t ht => by
    have ht' : |t| ≤ M := by
      have := abs_sub_left_of_mem_uIcc ht
      simp only [sub_zero] at this
      exact this.trans hTM
    have h1 := H h hh hh1 m U hm hU q p hT t ht' C₁ u hC₁ hu
    have h2 := norm_opX_le_of_vanish (hU.sub zero_le_one hU') (b := 2 * |B 0|) (by positivity) hε
      (fun x => by
        have e1 := (hU.abs_le x).trans (le_abs_self _)
        have e2 := (hU'.abs_le x).trans (le_abs_self _)
        exact (abs_sub _ _).trans (by linarith))
      (c := cen h (q t, p t)) (Real.sqrt_pos.2 hh)
      (fun x hx => sub_eq_zero.2 (hag t ht x hx)) (by positivity) h1
    have e : (√h / ε) ^ k = (ε⁻¹) ^ k * (h ^ N * h) := by
      rw [div_eq_inv_mul, mul_pow, hk, pow_mul √h, Real.sq_sqrt hh.le, pow_succ h]
    rw [hrdef]
    simp only
    rw [norm_smul, norm_I, one_mul, norm_smul, Complex.norm_real, norm_inv, Real.norm_eq_abs,
      abs_of_pos hh, inv_mul_le_iff₀ hh]
    refine h2.trans (le_of_eq ?_)
    simp only [cen]
    rw [e]
    ring
  have h3 := duhamel_uIcc (Op.isSelfAdjoint_hamh h m U').neg hψ hb
  have e0 : ψ 0 = u := by simp [hψdef]
  rw [e0, Op.prop_neg, norm_sub_rev] at h3
  refine h3.trans ?_
  calc _ ≤ |M| * (2 * |B 0| * (ε⁻¹) ^ k * (d + 1 : ℝ) ^ k * ((d + 1) * P) * C₁ * h ^ N) :=
        mul_le_mul_of_nonneg_right (hTM.trans (le_abs_self M)) (by positivity)
    _ = _ := by ring

end NextOrder.Fourth.Rods
