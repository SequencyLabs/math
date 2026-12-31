import Results.Wall.Carleman.Energy
import Results.Wall.Weights

/-! The localisation formula for the form `q` (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ} {R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- `gradZ` depends only on the germ of the function. -/
theorem gradZ_congr {F F' : Pos (n + 2) → ℝ} {z : Pos (n + 2)} (h : F =ᶠ[𝓝 z] F') :
    gradZ F z = gradZ F' z := by
  unfold gradZ
  simp only [pd_congr h]

/-- `gradZ` is nonnegative. -/
theorem gradZ_nonneg (F : Pos (n + 2) → ℝ) (z : Pos (n + 2)) : 0 ≤ gradZ F z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (wt_pos _).le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `gradZ g |h|²` is integrable. -/
theorem gradZ_int {F : Pos (n + 2) → ℝ} (hF : SmoothBdd F) {v : Pos (n + 2) → ℂ}
    (hv : MemLp v 2 volume) : Integrable fun z => gradZ F z * ‖v z‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := pd_bdd hF
  have hm : Measurable (gradZ F) := by
    unfold gradZ
    exact Finset.measurable_sum _ fun j _ => (Finset.measurable_sum _ fun a _ =>
      (meas_pd F j.succ a).pow_const 2).const_mul _
  refine int_of_le (u := v) hv (hm.aestronglyMeasurable.mul (hv.aestronglyMeasurable.norm.pow 2))
    (∑ j : Fin (n + 1), wt j.succ * ∑ _a : Fin 3, C ^ 2) (Eventually.of_forall fun z => ?_)
  rw [abs_of_nonneg (mul_nonneg (gradZ_nonneg F z) (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => ?_) (wt_pos _).le
  have h := hC j.succ a z
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Pointwise square identity for the localisation formula. -/
theorem sq_split (g g' p p' κ : ℝ) (ξ w : ℂ) (h1 : g ^ 2 + g' ^ 2 = κ)
    (h2 : g * p + g' * p' = 0) :
    ‖(g : ℂ) * ξ + (p : ℂ) * w‖ ^ 2 + ‖(g' : ℂ) * ξ + (p' : ℂ) * w‖ ^ 2
      = κ * ‖ξ‖ ^ 2 + (p ^ 2 + p' ^ 2) * ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  linear_combination (ξ.re * ξ.re + ξ.im * ξ.im) * h1
    + (2 * (ξ.re * w.re + ξ.im * w.im)) * h2

variable (G : Good ρ r₀ δ) (A : PairSys ρ R C₁ K₀ ε u)

include G in
/-- `q(gh) + q(g'h) = κ q(h) + ∫(|∇g|² + |∇g'|²)|h|²` if `g² + g'² = κ` near the support. -/
theorem localisation (h : Lab r n → H2Fun (n + 2)) (ha : TailAnti fun l => (h l).u)
    (hs : Supp (Sset ρ r₀ δ n) fun l => (h l).toH1Fun)
    {g g' : Pos (n + 2) → ℝ} (hg : SmoothBdd g) (hg' : SmoothBdd g') (hb : Blind ρ g)
    (hb' : Blind ρ g') (κ : ℝ) (hk : ∀ z ∈ Uset ρ r₀ δ n, g z ^ 2 + g' z ^ 2 = κ) :
    A.q id (zs (fun l => (famMul g hg h l).toH1Fun) (famMul_anti hg hb ha))
      + A.q id (zs (fun l => (famMul g' hg' h l).toH1Fun) (famMul_anti hg' hb' ha))
      = κ * A.q id (zs (fun l => (h l).toH1Fun) ha)
        + ∑ l, ∫ z, (gradZ g z + gradZ g' z) * ‖(h l).u z‖ ^ 2 := by
  rw [q_eq, q_eq, q_eq]
  -- kinetic energy
  have kin : (∑ l, ∫ z, kd (famMul g hg h l).toH1Fun z)
      + (∑ l, ∫ z, kd (famMul g' hg' h l).toH1Fun z)
      = κ * (∑ l, ∫ z, kd (h l).toH1Fun z)
        + ∑ l, ∫ z, (gradZ g z + gradZ g' z) * ‖(h l).u z‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have i1 := kd_int (famMul g hg h l).toH1Fun
    have i2 := kd_int (famMul g' hg' h l).toH1Fun
    have i3 := (kd_int (h l).toH1Fun).const_mul κ
    have i4 : Integrable fun z => (gradZ g z + gradZ g' z) * ‖(h l).u z‖ ^ 2 := by
      refine ((gradZ_int hg (h l).u_memLp).add (gradZ_int hg' (h l).u_memLp)).congr
        (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply, add_mul]
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i3 i4]
    refine integral_congr_ae ?_
    filter_upwards [d_zero (isClosed_S G.ρ0) hs] with z hz
    have hd : ∀ (F : Pos (n + 2) → ℝ) (hF : SmoothBdd F) j a,
        (famMul F hF h l).d j a z = (F z : ℂ) * (h l).d j a z + (pd F j a z : ℂ) * (h l).u z :=
      fun F hF j a => prodH_d hF (h l) j a z
    by_cases hzS : z ∈ Sset ρ r₀ δ n
    · have hU := InU.of_mem (S_sub_U G hzS)
      have dg : DifferentiableAt ℝ g z := (hg.1.differentiable (by simp)) z
      have dg' : DifferentiableAt ℝ g' z := (hg'.1.differentiable (by simp)) z
      have cross : ∀ j a, g z * pd g j a z + g' z * pd g' j a z = 0 := by
        intro j a
        have e : (fun y => g y * g y - (-(g' y * g' y))) =ᶠ[𝓝 z] fun _ => κ := by
          filter_upwards [U_nhds G hU] with y hy
          have := hk y hy
          linear_combination this
        have h1 := pd_congr (j := j) (a := a) e
        have d1 : DifferentiableAt ℝ (fun y => g y * g y) z := dg.fun_mul dg
        have d2 : DifferentiableAt ℝ (fun y => -(g' y * g' y)) z := (dg'.fun_mul dg').fun_neg
        have h2 : pd (fun y => -(g' y * g' y)) j a z = -pd (fun y => g' y * g' y) j a z := by
          unfold pd
          rw [fderiv_fun_neg]
          rfl
        have h3 : pd (fun _ : Pos (n + 2) => κ) j a z = 0 := by
          unfold pd
          simp
        rw [pd_sub d1 d2, h2, h3, pd_mul dg dg, pd_mul dg' dg'] at h1
        linear_combination h1 / 2
      have key : ∀ (j : Fin (n + 1)),
          wt j.succ * ∑ a, ‖(famMul g hg h l).d j.succ a z‖ ^ 2
            + wt j.succ * ∑ a, ‖(famMul g' hg' h l).d j.succ a z‖ ^ 2
          = κ * (wt j.succ * ∑ a, ‖(h l).d j.succ a z‖ ^ 2)
            + (wt j.succ * ∑ a, pd g j.succ a z ^ 2 + wt j.succ * ∑ a, pd g' j.succ a z ^ 2)
              * ‖(h l).u z‖ ^ 2 := by
        intro j
        have : ∑ a, ‖(famMul g hg h l).d j.succ a z‖ ^ 2
              + ∑ a, ‖(famMul g' hg' h l).d j.succ a z‖ ^ 2
            = κ * ∑ a, ‖(h l).d j.succ a z‖ ^ 2
              + (∑ a, pd g j.succ a z ^ 2 + ∑ a, pd g' j.succ a z ^ 2) * ‖(h l).u z‖ ^ 2 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
            Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hd g hg, hd g' hg']
          exact sq_split _ _ _ _ _ _ _ (hk z (S_sub_U G hzS)) (cross _ _)
        linear_combination wt j.succ * this
      have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => key j
      simp only [Finset.sum_add_distrib, add_mul, ← Finset.mul_sum, ← Finset.sum_mul] at this
      simp only [kd, gradZ, add_mul]
      linear_combination this
    · have hu : (h l).u z = 0 := hs l z hzS
      have hd0 : ∀ j a, (h l).d j a z = 0 := fun j a => hz hzS l j a
      simp [kd, hd, hu, hd0]
  -- potential energy
  have pot : (∑ l, ∫ z, (Zf A.mol A.E z + C₁) * ‖(famMul g hg h l).u z‖ ^ 2)
      + (∑ l, ∫ z, (Zf A.mol A.E z + C₁) * ‖(famMul g' hg' h l).u z‖ ^ 2)
      = κ * ∑ l, ∫ z, (Zf A.mol A.E z + C₁) * ‖(h l).u z‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have i : ∀ w : H1Fun (n + 2), Integrable fun z => (Zf A.mol A.E z + C₁) * ‖w.u z‖ ^ 2 := by
      intro w
      refine ((Zf_integrable A.mol A.E w).add ((int_sq w.u_memLp).const_mul C₁)).congr
        (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply, add_mul]
    rw [← integral_const_mul, ← integral_add (i (famMul g hg h l).toH1Fun)
      (i (famMul g' hg' h l).toH1Fun)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [famMul_u, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hzS : z ∈ Sset ρ r₀ δ n
    · rw [← hk z (S_sub_U G hzS)]
      ring
    · have hu : (h l).u z = 0 := hs l z hzS
      simp [hu]
  -- remote operators
  have rem : (inner ℂ (zs (fun l => (famMul g hg h l).toH1Fun) (famMul_anti hg hb ha)).toZL
        (A.𝔇 (zs (fun l => (famMul g hg h l).toH1Fun) (famMul_anti hg hb ha)).toZL)).re
      + (inner ℂ (zs (fun l => (famMul g' hg' h l).toH1Fun) (famMul_anti hg' hb' ha)).toZL
        (A.𝔇 (zs (fun l => (famMul g' hg' h l).toH1Fun) (famMul_anti hg' hb' ha)).toZL)).re
      = κ * (inner ℂ (zs (fun l => (h l).toH1Fun) ha).toZL
        (A.𝔇 (zs (fun l => (h l).toH1Fun) ha).toZL)).re := by
    set a0 := (zs (fun l => (h l).toH1Fun) ha).toZL with ha0
    set a1 := (zs (fun l => (famMul g hg h l).toH1Fun) (famMul_anti hg hb ha)).toZL with ha1
    set a2 := (zs (fun l => (famMul g' hg' h l).toH1Fun) (famMul_anti hg' hb' ha)).toZL with ha2
    have e0 : ∀ l, (a0 l : Pos (n + 2) → ℂ) =ᵐ[volume] (h l).u := fun l =>
      zs_ae (fun l => (h l).toH1Fun) ha l
    have e1 : ∀ l, (a1 l : Pos (n + 2) → ℂ) =ᵐ[volume] (famMul g hg h l).u := fun l =>
      zs_ae (fun l => (famMul g hg h l).toH1Fun) (famMul_anti hg hb ha) l
    have e2 : ∀ l, (a2 l : Pos (n + 2) → ℂ) =ᵐ[volume] (famMul g' hg' h l).u := fun l =>
      zs_ae (fun l => (famMul g' hg' h l).toH1Fun) (famMul_anti hg' hb' ha) l
    have d1 := D_smooth A hg hb a0 a1 ha e0 e1 fun l z => famMul_u _ _ _ _
    have d2 := D_smooth A hg' hb' a0 a2 ha e0 e2 fun l z => famMul_u _ _ _ _
    rw [inner_ZL, inner_ZL, inner_ZL, Complex.re_sum, Complex.re_sum, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have i : ∀ (a b : ZL r n), Integrable fun z =>
        (A.𝔇 a l : Pos (n + 2) → ℂ) z * conj ((b l : Pos (n + 2) → ℂ) z) := fun a b =>
      (Lp.memLp (A.𝔇 a l)).integrable_mul (Lp.memLp (b l)).star
    have re : ∀ (a b : ZL r n), (∫ z, (A.𝔇 a l : Pos (n + 2) → ℂ) z
          * conj ((b l : Pos (n + 2) → ℂ) z)).re
        = ∫ z, ((A.𝔇 a l : Pos (n + 2) → ℂ) z * conj ((b l : Pos (n + 2) → ℂ) z)).re := by
      intro a b
      have := integral_re (i a b)
      simp only [RCLike.re_to_complex] at this
      exact this.symm
    have ire : ∀ (a b : ZL r n), Integrable fun z =>
        ((A.𝔇 a l : Pos (n + 2) → ℂ) z * conj ((b l : Pos (n + 2) → ℂ) z)).re := fun a b =>
      (i a b).re
    rw [re, re, re, ← integral_const_mul, ← integral_add (ire a1 a1) (ire a2 a2)]
    refine integral_congr_ae ?_
    filter_upwards [d1, d2, e0 l, e1 l, e2 l] with z z1 z2 y0 y1 y2
    rw [z1 l, z2 l, y0, y1, y2, famMul_u, famMul_u, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
    by_cases hzS : z ∈ Sset ρ r₀ δ n
    · have h1 : (g z : ℂ) * (g z : ℂ) + (g' z : ℂ) * (g' z : ℂ) = (κ : ℂ) := by
        have := hk z (S_sub_U G hzS)
        rw [pow_two, pow_two] at this
        exact_mod_cast this
      rw [← Complex.re_ofReal_mul, ← Complex.add_re, ← h1]
      congr 1
      ring
    · have hu : (h l).u z = 0 := hs l z hzS
      simp [hu]
  linear_combination kin + pot + rem

end Results.Wall.Carl
