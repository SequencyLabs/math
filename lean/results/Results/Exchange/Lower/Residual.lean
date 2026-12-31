import Results.Exchange.Lower.Barrier
import Results.Exchange.Calculus

/-! Package B17, "Lower": `(H - E) z ≤ 0` on `Ω`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Low

variable {n : ℕ}

/-- `cos γ_p`, the angle at electron `p` between its nucleus `c` and the nucleus `d`. -/
def cg (c d y : E3) : ℝ := inner ℝ (‖y - c‖⁻¹ • (y - c)) (‖y - d‖⁻¹ • (y - d))

/-- A cosine. -/
theorem abs_cg_le (c d : E3) {y : E3} (hc : y ≠ c) (hd : y ≠ d) : |cg c d y| ≤ 1 := by
  have h : ∀ e : E3, y ≠ e → ‖‖y - e‖⁻¹ • (y - e)‖ = 1 := fun e he =>
    norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 he)
  have := abs_real_inner_le_norm (‖y - c‖⁻¹ • (y - c)) (‖y - d‖⁻¹ • (y - d))
  rwa [h c hc, h d hd, mul_one] at this

/-- `1 + cos γ = E (2a + E) / (2 r R)`. -/
theorem one_add_cg {c d y : E3} {a : ℝ} (hcd : ‖c - d‖ = a) (hc : y ≠ c) (hd : y ≠ d) :
    1 + cg c d y = exc c d a y * (2 * a + exc c d a y) / (2 * (‖y - c‖ * ‖y - d‖)) := by
  have h1 : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have h2 : 0 < ‖y - d‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  have h := norm_sub_sq_real (y - c) (y - d)
  rw [sub_sub_sub_cancel_left, norm_sub_rev, hcd] at h
  have e : inner ℝ (y - c) (y - d) = (‖y - c‖ ^ 2 + ‖y - d‖ ^ 2 - a ^ 2) / 2 := by linarith
  unfold cg exc
  rw [real_inner_smul_left, real_inner_smul_right, e]
  field_simp
  ring

/-- `𝓛` of the exponent of the barrier `S_p`, with `c = 1/50`. -/
theorem Lc_Gb {C : Fin n → E3} {a : ℝ} {p q : Fin n} {x : Pos n} (hq : x p ≠ C q) :
    Lc C (Gb (C q) a p) x
      = 1 / 50 / ‖x p - C q‖ - 1 / 50 * cg (C p) (C q) (x p) - (1 / 50) ^ 2 / 2 := by
  have hother : ∀ i : Fin n, i ≠ p →
      (fun y => Gb (C q) a p (Function.update x i y)) = fun _ => Gb (C q) a p x := fun i hi => by
    funext y
    unfold Gb
    rw [Function.update_of_ne (Ne.symm hi)]
  unfold Lc
  rw [Finset.sum_eq_single p]
  · have hg : (fun y => Gb (C q) a p (Function.update x p y))
        = fun z => (fun r => -(r - 2 * mm a) / 50) ‖z - C q‖ := by
      funext y
      unfold Gb
      rw [Function.update_self]
    have hd : ∀ r : ℝ, HasDerivAt (fun r => -(r - 2 * mm a) / 50) (-(1 / 50)) r := fun r => by
      have := (((hasDerivAt_id r).sub_const (2 * mm a)).neg).div_const 50
      exact this.congr_deriv (by ring)
    have hd1 : deriv (fun r => -(r - 2 * mm a) / 50) = fun _ => -(1 / 50) :=
      funext fun r => (hd r).deriv
    have hsm : ContDiffAt ℝ 2 (fun r => -(r - 2 * mm a) / 50) ‖x p - C q‖ :=
      ((contDiffAt_id.sub contDiffAt_const).neg).div_const _
    obtain ⟨h1, h2⟩ := radial (g := fun r => -(r - 2 * mm a) / 50) (c := C q) (y := x p) hq hsm
    unfold gradi lapi
    rw [hg, h1, h2, hd1]
    have hR : 0 < ‖x p - C q‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
    have hn : ‖(-(1 / 50) / ‖x p - C q‖) • (x p - C q)‖ = 1 / 50 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hR,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50), div_mul_cancel₀ _ hR.ne']
    have hi : inner ℝ (‖x p - C p‖⁻¹ • (x p - C p))
        ((-(1 / 50) / ‖x p - C q‖) • (x p - C q)) = -(1 / 50) * cg (C p) (C q) (x p) := by
      unfold cg
      rw [div_eq_mul_inv, mul_smul, real_inner_smul_right]
    rw [hn, hi, deriv_const]
    ring
  · intro i _ hi
    unfold gradi lapi
    rw [hother i hi]
    have h1 : gradient (fun _ : E3 => Gb (C q) a p x) (x i) = 0 := by
      simp [gradient, fderiv_const_apply]
    have h2 : Laplacian.laplacian (fun _ : E3 => Gb (C q) a p x) (x i) = 0 := by
      rw [InnerProductSpace.laplacian_const]; rfl
    rw [h1, h2]
    simp
  · simp

/-- The barrier `S_p` is almost a supersolution. -/
theorem barrier_res {a A K δ : ℝ} (L : Lg a A K) {C : Fin n → E3} (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) {x : Pos n} (hx : x ∉ sing C) (hpen : pen C a x = 0)
    (hm : mm a ≤ ‖x p - C q‖) (he : exc (C p) (C q) a (x p) ≤ Lam a)
    (hW : -(9 / mm a) ≤ Wpot C a x) (hδ : |δ| ≤ A0 a / 1000) :
    -(1 / 20) * Real.exp (-a / 200) * Uprod C x
      ≤ Hcl (pot1 C a) (Sb C a p q) x - (δ - n / 2) * Sb C a p q x := by
  have ha := L.a0
  have hinj : Function.Injective C := fun i j hij => by
    by_contra hc
    have := hC i j hc
    rw [hij, sub_self, norm_zero] at this
    exact ha.ne this
  have hne : ∀ i j, x i ≠ C j := fun i j h => hx (Or.inl ⟨i, j, h⟩)
  have h1 : Hcl (pot1 C a) (Sb C a p q) x = Hcl (pot C a) (Sb C a p q) x := by
    unfold Hcl pot1
    rw [hpen, add_zero]
  have h2 := hcl_exp hinj a hx (G := Gb (C q) a p) (contDiffAt_Gb (hne p q))
  have h3 : Hcl (pot1 C a) (Sb C a p q) x - (δ - n / 2) * Sb C a p q x
      = (Wpot C a x - δ + Lc C (Gb (C q) a p) x) * Sb C a p q x := by
    rw [h1]
    unfold Sb
    rw [h2]
    ring
  rw [h3, Lc_Gb (hne p q)]
  have hS : 0 < Sb C a p q x := mul_pos (Uprod_pos C x) (Real.exp_pos _)
  have hU := Uprod_pos C x
  have hmm := L.mm_ge
  have h9 : 9 / mm a ≤ 1 / 10000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hδ' : δ ≤ 1 / 10000 := by
    have := (abs_le.1 hδ).2
    have := L.A0_le
    linarith
  have hR : 0 < ‖x p - C q‖ := by linarith
  have hr : 0 < ‖x p - C p‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne p p))
  have hinv : 0 ≤ 1 / 50 / ‖x p - C q‖ := by positivity
  have hcg := abs_le.1 (abs_cg_le (C p) (C q) (hne p p) (hne p q))
  set Q := Wpot C a x - δ
    + (1 / 50 / ‖x p - C q‖ - 1 / 50 * cg (C p) (C q) (x p) - (1 / 50) ^ 2 / 2) with hQ
  have hE := Real.exp_pos (-a / 200)
  by_cases hfar : ‖x p - C q‖ ≤ a / 2
  · have hQ0 : 0 ≤ Q := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (C p) (x p) (C q)
      rw [hC p q hpq, norm_sub_rev (C p) (x p)] at htri
      have hra : a / 2 ≤ ‖x p - C p‖ := by linarith
      have hE0 : 0 ≤ exc (C p) (C q) a (x p) := by unfold exc; linarith
      have hLm := L.Lam_mm
      have hLg := L.Lam_ge
      have hm100 := L.hm
      have hEa : exc (C p) (C q) a (x p) ≤ a := by linarith
      have hcos : 1 + cg (C p) (C q) (x p) ≤ 1 / 100 := by
        rw [one_add_cg (hC p q hpq) (hne p p) (hne p q), div_le_iff₀ (by positivity)]
        have u1 : exc (C p) (C q) a (x p) * (2 * a + exc (C p) (C q) a (x p))
            ≤ Lam a * (3 * a) :=
          mul_le_mul he (by linarith) (by linarith) (by linarith)
        have u2 : a / 2 * mm a ≤ ‖x p - C p‖ * ‖x p - C q‖ :=
          mul_le_mul hra hm (by linarith) hr.le
        have u3 : (1000000 * Lam a) * a ≤ mm a * a := mul_le_mul_of_nonneg_right hLm ha.le
        have u4 : 0 ≤ Lam a * a := mul_nonneg (by linarith) ha.le
        linarith
      linarith
    have : 0 ≤ Q * Sb C a p q x := mul_nonneg hQ0 hS.le
    have : 0 ≤ Real.exp (-a / 200) * Uprod C x := mul_nonneg hE.le hU.le
    linarith
  · have hQ0 : -(1 / 20) ≤ Q := by linarith
    have hSle : Sb C a p q x ≤ Real.exp (-a / 200) * Uprod C x := by
      unfold Sb
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hU.le
      have hm100 := L.hm
      push Not at hfar
      unfold Gb
      linarith
    have u1 := mul_le_mul_of_nonneg_right hQ0 hS.le
    linarith

end Results.Exchange.Low
