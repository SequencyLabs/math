import Results.Wall.Carleman.Local

/-! Pointwise bounds of the integrands of the virial theorem (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ}

/-! ### The potential terms -/

/-- The direction `x/|x|` of the first particle. -/
def Vx {n : ℕ} (z : Pos (n + 2)) : Pos (n + 2) := Pi.single 0 (‖z 0‖⁻¹ • z 0)

/-- The field `A∇ℓ`. -/
def Vl (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : Pos (n + 2) := Fin.cons 0 fun j => gl ρ j z

/-- The field `ℓ`-gradient equals its explicit form `Vl`. -/
theorem Vl_eq (ρ : ℝ) (z : Pos (n + 2)) : ellField ρ z = Vl ρ z := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change WithLp.toLp 2 (fun a => wt j.succ * pd (ell ρ) j.succ a z) = gl ρ j z
  ext a
  exact pd_ell j a z

/-- The unit radial field in `x` is measurable. -/
theorem Vx_meas : Measurable (Vx : Pos (n + 2) → Pos (n + 2)) := by
  have h : Measurable fun z : Pos (n + 2) => ‖z 0‖⁻¹ • z 0 :=
    ((measurable_pi_apply 0).norm.inv).smul (measurable_pi_apply 0)
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 2) => E3) 0).continuous.measurable.comp h

/-- The normalised vector has norm at most one. -/
theorem unit_le (x : E3) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- The field `Vx` has norm at most one. -/
theorem Vx_le (z : Pos (n + 2)) : ‖Vx z‖ ≤ 1 := by
  rw [Vx, Pi.norm_single]
  exact unit_le _

/-- The field `Vl` is measurable. -/
theorem Vl_meas (hρ : 0 < ρ) : Measurable (Vl ρ : Pos (n + 2) → Pos (n + 2)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const
  · exact (sb_gl hρ j).1.continuous.measurable

/-- The field `Vl` is bounded. -/
theorem Vl_le (hρ : 0 < ρ) : ∃ C : ℝ, ∀ z : Pos (n + 2), ‖Vl ρ z‖ ≤ C := by
  have h := fun j : Fin (n + 1) => sb_bound (sb_gl (n := n) hρ j)
  choose C hC using h
  refine ⟨∑ j, |C j|, fun z => (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · change ‖(0 : E3)‖ ≤ _
    rw [norm_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · change ‖gl ρ j z‖ ≤ _
    exact (hC j z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)))

/-- Derivative of `Zf` along a line at a point away from the poles. -/
theorem Zf_line (mol : Molecule) (E : ℝ) {z : Pos (n + 2)}
    (h : ∀ i : Idx n mol.M, (pole mol i).y z ≠ 0) (V : Pos (n + 2)) :
    HasDerivAt (fun t : ℝ => Zf mol E (z + t • V)) (fderiv ℝ (Zf mol E) z V) 0 := by
  have hf : HasFDerivAt (Zf mol E) (fderiv ℝ (Zf mol E) z) (z + (0 : ℝ) • V) := by
    rw [zero_smul, add_zero]
    exact (Zf_hasFDerivAt mol E h).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => z + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add z
  exact hf.comp_hasDerivAt 0 hl

/-- The `x`-derivative of `wpot` is the derivative of `Zf` in the direction `Vx`. -/
theorem deriv_wpot (mol : Molecule) (E : ℝ) {z : Pos (n + 2)}
    (h : ∀ i : Idx n mol.M, (pole mol i).y z ≠ 0) :
    deriv (fun t : ℝ => wpot mol (z 0 + t • (‖z 0‖⁻¹ • z 0)) (z 1) (spec z)) 0
      = fderiv ℝ (Zf mol E) z (Vx z) := by
  have e : (fun t : ℝ => wpot mol (z 0 + t • (‖z 0‖⁻¹ • z 0)) (z 1) (spec z))
      = fun t => Zf mol E (z + t • Vx z) - (D69N.coulomb mol n (spec z) - E) := by
    funext t
    have h0 : (z + t • Vx z) 0 = z 0 + t • (‖z 0‖⁻¹ • z 0) := by
      simp only [Vx, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
    have hne : ∀ i : Fin (n + 2), i ≠ 0 → (z + t • Vx z) i = z i := by
      intro i hi
      rw [Pi.add_apply, Pi.smul_apply, Vx, Pi.single_eq_of_ne hi, smul_zero, add_zero]
    have h1 : (z + t • Vx z) 1 = z 1 := hne 1 one_ne_zero
    have h2 : spec (z + t • Vx z) = spec z := funext fun a => hne _ (Fin.succ_ne_zero _)
    unfold Zf zpot
    rw [h0, h1, h2]
    ring
  rw [e]
  exact ((Zf_line mol E h (Vx z)).sub_const _).deriv

/-- The `ℓ`-field derivative of `zpot` is the derivative of `Zf` in the direction `Vl`. -/
theorem deriv_zpot (ρ : ℝ) (mol : Molecule) (E : ℝ) {z : Pos (n + 2)}
    (h : ∀ i : Idx n mol.M, (pole mol i).y z ≠ 0) :
    deriv (fun t : ℝ => zpot mol E ((z + t • ellField ρ z) 0) ((z + t • ellField ρ z) 1)
        (spec (z + t • ellField ρ z))) 0 = fderiv ℝ (Zf mol E) z (Vl ρ z) := by
  rw [← Vl_eq]
  exact (Zf_line mol E h (ellField ρ z)).deriv

variable (G : Good ρ r₀ δ) (τ : ℝ)

include G in
/-- The energy weight is differentiable on the region. -/
theorem differentiableAt_carE {z : Pos (n + 2)} (h : InU ρ r₀ δ z) :
    DifferentiableAt ℝ (carE ρ : Pos (n + 2) → ℝ) z := by
  have e : (carE ρ : Pos (n + 2) → ℝ) =ᶠ[𝓝 z] fun y =>
      (1 - qf r₀ δ (sx (y 0), ell ρ y)) ^ 2
        * (1 + qf r₀ δ (sx (y 0), ell ρ y) ^ 2 * lsq ρ y) := by
    filter_upwards [U_nhds G h] with y hy
    have hy' := InU.of_mem hy
    rw [carE_eq G hy', sx_eq (hy'.le1 G), qf_eq G hy']
  have hq : DifferentiableAt ℝ (fun y : Pos (n + 2) => qf r₀ δ (sx (y 0), ell ρ y)) z :=
    (((qf_smooth G).comp ((sb_sx.1).prodMk (sb_ell G.ρ0).1)).differentiable (by simp)) z
  have hl : DifferentiableAt ℝ (lsq ρ : Pos (n + 2) → ℝ) z :=
    ((sb_lsq G.ρ0).1.differentiable (by simp)) z
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  exact ((hq.const_sub 1).fun_pow 2).mul ((( hq.fun_pow 2).fun_mul hl).const_add 1)

include G in
/-- The derivatives of the potentials in `𝔖` along the field. -/
theorem pot_id (mol : Molecule) (E : ℝ) {z : Pos (n + 2)} (hz : z ∈ Sset ρ r₀ δ n)
    (hp : ∀ i : Idx n mol.M, (pole mol i).y z ≠ 0) :
    -(2 * fderiv ℝ (Bs ρ r₀ δ τ (nuclearRepulsion mol - E)) z (Xg ρ r₀ δ z))
      + ∑ i, -(2 * fderiv ℝ (fun y => kap mol i * B2 ρ r₀ y
          * cou ((pole mol i).L y + (pole mol i).b)) z (Xg ρ r₀ δ z))
      = 2 * (1 - qq ρ z) * ‖z 0‖ + 4 * (1 - qq ρ z) * ‖z 0‖ ^ 2 * Zf mol E z
        + 2 * (1 - qq ρ z) * ‖z 0‖ ^ 3 * fderiv ℝ (Zf mol E) z (Vx z)
        - 2 * (1 - qq ρ z) * (‖z 0‖ ^ 3 * qq ρ z) * fderiv ℝ (Zf mol E) z (Vl ρ z)
        + 2 * τ ^ 2 * fderiv ℝ (carE ρ) z (carX ρ z) := by
  have hU := InU.of_mem (S_sub_U G hz)
  have hr := hU.r G
  have hl := hU.l G
  set κ0 := nuclearRepulsion mol - E with hκ
  set X := Xg ρ r₀ δ z with hX
  have dB : DifferentiableAt ℝ (Bs ρ r₀ δ τ κ0 : Pos (n + 2) → ℝ) z :=
    ((Bs_sb G τ κ0).1.differentiable (by simp)) z
  have dP : ∀ i ∈ (Finset.univ : Finset (Idx n mol.M)), DifferentiableAt ℝ
      (fun y => kap mol i * B2 ρ r₀ y * cou ((pole mol i).L y + (pole mol i).b)) z :=
    fun i _ => (((B_sb G mol i).1.differentiable (by simp)) z).fun_mul
      ((pole mol i).diff (hp i))
  have dS : DifferentiableAt ℝ (fun y => ∑ i, kap mol i * B2 ρ r₀ y
      * cou ((pole mol i).L y + (pole mol i).b)) z := DifferentiableAt.fun_sum dP
  have dn : DifferentiableAt ℝ (fun y : Pos (n + 2) => ‖y 0‖ ^ 2) z := differentiableAt_normSq z
  have hsq : ‖z 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have ds : DifferentiableAt ℝ (fun y : Pos (n + 2) => √(‖y 0‖ ^ 2)) z := dn.sqrt hsq
  have dZ : DifferentiableAt ℝ (Zf mol E) z := (Zf_hasFDerivAt mol E hp).differentiableAt
  have dE := differentiableAt_carE G hU
  have e : (fun y => Bs ρ r₀ δ τ κ0 y + ∑ i, kap mol i * B2 ρ r₀ y
        * cou ((pole mol i).L y + (pole mol i).b))
      =ᶠ[𝓝 z] fun y => -2 + √(‖y 0‖ ^ 2) + ‖y 0‖ ^ 2 * Zf mol E y - τ ^ 2 * carE ρ y := by
    filter_upwards [U_nhds G hU] with y hy
    have hy' := InU.of_mem hy
    have h1 : ∑ i, kap mol i * B2 ρ r₀ y * cou ((pole mol i).L y + (pole mol i).b)
        = ‖y 0‖ ^ 2 * (Zf mol E y - κ0) := by
      have : Zf mol E y - κ0 = ∑ i : Idx n mol.M, kap mol i * (pole mol i).v y := by
        rw [Zf_eq, hκ]; ring
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [B2_eq G hy']
      unfold Pole.v Pole.y
      ring
    rw [h1, Bs_eq G _ _ hy', Real.sqrt_sq (norm_nonneg _)]
    ring
  have h1 := congrArg (fun L : Pos (n + 2) →L[ℝ] ℝ => L X) e.fderiv_eq
  have dnZ : DifferentiableAt ℝ (fun y => ‖y 0‖ ^ 2 * Zf mol E y) z := dn.fun_mul dZ
  have d1 : DifferentiableAt ℝ (fun y : Pos (n + 2) => -2 + √(‖y 0‖ ^ 2)) z := ds.const_add _
  have d2 : DifferentiableAt ℝ (fun y => -2 + √(‖y 0‖ ^ 2) + ‖y 0‖ ^ 2 * Zf mol E y) z :=
    d1.fun_add dnZ
  have d3 : DifferentiableAt ℝ (fun y => τ ^ 2 * carE ρ y) z := dE.const_mul _
  rw [fderiv_fun_add dB dS, fderiv_fun_sum dP, fderiv_fun_sub d2 d3, fderiv_fun_add d1 dnZ,
    fderiv_const_add, fderiv_fun_mul dn dZ, fderiv_const_mul dE,
    (dn.hasFDerivAt.sqrt hsq).fderiv] at h1
  simp only [add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul] at h1
  have hX0 : X 0 = -(1 - qq ρ z) • z 0 := by rw [hX, Xg_eq G hU]; rfl
  have hn : fderiv ℝ (fun y : Pos (n + 2) => ‖y 0‖ ^ 2) z X
      = -(2 * (1 - qq ρ z) * ‖z 0‖ ^ 2) := by
    rw [fderiv_normSq, hX0, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hXd : X = (-(1 - qq ρ z) * ‖z 0‖) • Vx z
      + (‖z 0‖ ^ 2 * (1 - qq ρ z) / ell ρ z) • Vl ρ z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hX0]
      have h0 : Vl ρ z 0 = 0 := rfl
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h0, smul_zero, add_zero, Vx,
        Pi.single_eq_same, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    · have h0 : Vx z j.succ = 0 := Pi.single_eq_of_ne (M := fun _ : Fin (n + 2) => E3)
        (Fin.succ_ne_zero j) _
      have h2 : Vl ρ z j.succ = gl ρ j z := rfl
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h0, h2, smul_zero, zero_add, hX,
        Xg_succ, cutF_eq (hU.le1 G), qf_eq G hU, ll_eq G hU]
  have hZ : fderiv ℝ (Zf mol E) z X
      = (-(1 - qq ρ z) * ‖z 0‖) * fderiv ℝ (Zf mol E) z (Vx z)
        + (‖z 0‖ ^ 2 * (1 - qq ρ z) / ell ρ z) * fderiv ℝ (Zf mol E) z (Vl ρ z) := by
    conv_lhs => rw [hXd]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hc : fderiv ℝ (carE ρ) z X = fderiv ℝ (carE ρ) z (carX ρ z) := by
    rw [hX, Xg_eq G hU]
  rw [hn, hZ, hc, Real.sqrt_sq (norm_nonneg _)] at h1
  have hq : qq ρ z = ‖z 0‖ / ell ρ z := rfl
  have h2 : ‖z 0‖ ^ 3 * qq ρ z = ‖z 0‖ ^ 2 * (‖z 0‖ ^ 2 / ell ρ z) := by rw [hq]; ring
  have h3 : 1 / (2 * ‖z 0‖) * -(2 * (1 - qq ρ z) * ‖z 0‖ ^ 2) = -((1 - qq ρ z) * ‖z 0‖) := by
    field_simp
  rw [h3] at h1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← neg_add, ← mul_add, h1, h2]
  ring

/-! ### The kinetic terms -/

/-- 1 for `c` and for the spectators in `B(0,s)`. -/
def near (s : ℝ) {n : ℕ} (z : Pos (n + 2)) (j : Fin (n + 1)) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) 1
    (fun b => (Metric.ball (0 : E3) s).indicator (fun _ => (1 : ℝ)) (spec z b)) j

/-- The near indicator is nonnegative. -/
theorem near_nonneg (s : ℝ) (z : Pos (n + 2)) (j : Fin (n + 1)) : 0 ≤ near s z j := by
  refine Fin.cases ?_ (fun b => ?_) j
  · exact zero_le_one
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The near indicator grows with the radius. -/
theorem near_mono {s t : ℝ} (h : s ≤ t) (z : Pos (n + 2)) (j : Fin (n + 1)) :
    near s z j ≤ near t z j := by
  refine Fin.cases ?_ (fun b => ?_) j
  · exact le_rfl
  · exact Set.indicator_le_indicator_of_subset (Metric.ball_subset_ball h)
      (fun _ => zero_le_one) _

/-- `nearSq` written with the near indicators. -/
theorem nearSq_eq (z : Pos (n + 2)) (ξ : Fin (n + 2) → Fin 3 → ℂ) :
    nearSq ρ z ξ = ∑ j : Fin (n + 1), near (6 * ρ) z j * ∑ a, ‖ξ j.succ a‖ ^ 2 := by
  rw [Fin.sum_univ_succ]
  have h0 : near (6 * ρ) z (0 : Fin (n + 1)) = 1 := rfl
  have h1 : (Fin.succ 0 : Fin (n + 2)) = 1 := rfl
  rw [h0, one_mul, h1]
  rfl

/-- The weights lie between `1/4` and `1`. -/
theorem wt_le (j : Fin (n + 1)) : wt j.succ ≤ 1 ∧ 1 / 4 ≤ wt j.succ := by
  refine Fin.cases ?_ (fun b => ?_) j
  · have : wt (Fin.succ 0 : Fin (n + 2)) = 1 / 4 := rfl
    rw [this]; norm_num
  · have : wt b.succ.succ = 1 / 2 := by simp [wt]
    rw [this]; norm_num

include G in
/-- `h` does not depend on the spectators outside `B(0,6ρ)`. -/
theorem pd_Fh_far {z : Pos (n + 2)} {j : Fin (n + 1)} (hj : near (6 * ρ) z j = 0) (a : Fin 3) :
    pd (Fh ρ r₀ δ) j.succ a z = 0 := by
  revert hj
  refine Fin.cases ?_ (fun b => ?_) j
  · intro h
    exact absurd h one_ne_zero
  · intro h
    have h6 : 6 * ρ ≤ ‖spec z b‖ := by
      by_contra hc
      push Not at hc
      have hm : spec z b ∈ Metric.ball (0 : E3) (6 * ρ) := by simpa using hc
      have : near (6 * ρ) z b.succ = 1 := by
        change (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (spec z b) = 1
        rw [Set.indicator_of_mem hm]
      rw [this] at h
      exact one_ne_zero h
    have hf : Differentiable ℝ fun p : E3 × ℝ => √(fl (1 / 2) (1 - qf r₀ δ p)) :=
      (((fl_contDiff _).comp (contDiff_const.sub (qf_smooth G))).sqrt
        fun _ => (fl_pos (by norm_num) _).ne').differentiable (by simp)
    rw [Fh, pd_cutF_succ G.ρ0 hf, pd_ell_far G.ρ0 h6, mul_zero]

include G in
/-- A function of `|x|` alone has no derivative in `(c, y)`. -/
theorem pd_radial {f : E3 × ℝ → ℝ} {g : E3 → ℝ} (hg : Differentiable ℝ f)
    (h : ∀ x l, f (x, l) = g x) (j : Fin (n + 1)) (a : Fin 3) (z : Pos (n + 2)) :
    pd (cutF ρ f) j.succ a z = 0 := by
  have h0 : fderiv ℝ f (sx (z 0), ell ρ z) (0, 1) = 0 := by
    have e : f = g ∘ Prod.fst := funext fun p => h p.1 p.2
    have hgd : Differentiable ℝ g := by
      have : g = fun x => f (x, 0) := funext fun x => (h x 0).symm
      rw [this]
      exact hg.comp (differentiable_id.prodMk (differentiable_const _))
    have hd : HasFDerivAt (g ∘ Prod.fst)
        ((fderiv ℝ g (sx (z 0))).comp (ContinuousLinearMap.fst ℝ E3 ℝ))
        (sx (z 0), ell ρ z) :=
      HasFDerivAt.comp (g := g) (f := Prod.fst) (sx (z 0), ell ρ z)
        (hgd (sx (z 0))).hasFDerivAt hasFDerivAt_fst
    rw [e, hd.fderiv]
    simp
  rw [pd_cutF_succ G.ρ0 hg, h0, mul_zero, zero_mul]

end Results.Wall.Carl
