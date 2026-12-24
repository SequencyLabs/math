module

public import NextOrder.OneTheorem.Checks.ConverseData
public import NextOrder.OneTheorem.Checks.Examples
public import NextOrder.Results.FishEye

/-!
# The density of Theorem 10.1 is in the class `𝒟`

The potential is `W(x) = (1-ζ)² e^{-2cτ(ζ)}` with `ζ = Z(x)`, `s(ζ) = |x|²` (`Ex.Conv.pot`).  Let
`v = (1-ζ) e^{-2cτ(ζ)}`, so that `W = (1-ζ) v` and `v |x|² = 1+ζ`.  Then

* `DZ = v a(Z) D|x|²`, `Dv = v · v b(Z) D|x|²`, `DW = W · v g(Z) D|x|²`

with functions `a`, `b`, `g` that are smooth on a neighbourhood of `[-1,1]`.  So by induction
`|D^n G(Z)| ≤ C (1+|x|)^{-n}` for every such function `G`, and `|D^n v| ≤ C (1+|x|)^{-n-2}`
(`symK_pair`).  This gives (R1) for `ρ = L₀ W^{d/2}`.  For (R2): `x·∇ρ = d g(Z)(1+Z) ρ`, and
`d g(Z)(1+Z) → -(d + d/(1+2c))` for `|x| → ∞`, because `Z → 1`.

`converseInClassD : ConverseInClassD`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open NextOrder.Ex NextOrder.Ex.Conv
open NextOrder.Loc (dSq dSq_apply hasFDerivAt_sq)
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem

variable {d : ℕ} {q : ℝ → ℝ} {c M : ℝ}

/-- `Z(x)`, the point `ζ ∈ [-1,1)` with `s(ζ) = |x|²`. -/
def zz (q : ℝ → ℝ) (c : ℝ) (x : Pos d) : ℝ := zOf q c (‖x‖ ^ 2)

/-- `v(x) = (1-ζ) e^{-2cτ(ζ)}`, `ζ = Z(x)`. -/
def vv (q : ℝ → ℝ) (c : ℝ) (x : Pos d) : ℝ :=
  (1 - zz q c x) * Real.exp (-(2 * c * tau q (zz q c x)))

/-- The set where the denominator `fac` is positive, a neighbourhood of `[-1,1]`. -/
def dom (q : ℝ → ℝ) (c : ℝ) : Set ℝ := {ζ | 0 < fac q c ζ}

/-- The functions `a`, `b`, `g`. -/
def aa (q : ℝ → ℝ) (c ζ : ℝ) : ℝ := (1 - ζ) / (2 * fac q c ζ)

def bb (q : ℝ → ℝ) (c ζ : ℝ) : ℝ :=
  -(1 + 2 * c * ζ + 2 * c * (1 - ζ) * deriv q ζ) / (2 * fac q c ζ)

def gg (q : ℝ → ℝ) (c ζ : ℝ) : ℝ :=
  -(2 + 2 * c * ζ + 2 * c * (1 - ζ) * deriv q ζ) / (2 * fac q c ζ)

section

variable (h : Pert q c M)
include h

theorem contDiff_deriv_q : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.1 h.smooth).2

theorem contDiff_fac : ContDiff ℝ ∞ (fac q c) := by
  have := contDiff_deriv_q h
  unfold fac
  fun_prop

theorem isOpen_dom : IsOpen (dom q c) := isOpen_lt continuous_const (contDiff_fac h).continuous

theorem Icc_subset_dom : Icc (-1) 1 ⊆ dom q c := fun ζ hζ => by
  rcases hζ.2.eq_or_lt with rfl | h1
  · have := h.c_pos
    simp only [dom, mem_ofPred_eq, fac]
    norm_num
    linarith
  · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_fac h h1)

theorem contDiffOn_quot {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun ζ => f ζ / (2 * fac q c ζ)) (dom q c) :=
  hf.contDiffOn.div (contDiff_const.mul (contDiff_fac h)).contDiffOn fun ζ hζ => by
    have : 0 < fac q c ζ := hζ
    positivity

theorem contDiffOn_aa : ContDiffOn ℝ ∞ (aa q c) (dom q c) :=
  contDiffOn_quot h (contDiff_const.sub contDiff_id)

theorem contDiffOn_bb : ContDiffOn ℝ ∞ (bb q c) (dom q c) := by
  have := contDiff_deriv_q h
  exact contDiffOn_quot h (f := fun ζ => -(1 + 2 * c * ζ + 2 * c * (1 - ζ) * deriv q ζ))
    (by fun_prop)

theorem contDiffOn_gg : ContDiffOn ℝ ∞ (gg q c) (dom q c) := by
  have := contDiff_deriv_q h
  exact contDiffOn_quot h (f := fun ζ => -(2 + 2 * c * ζ + 2 * c * (1 - ζ) * deriv q ζ))
    (by fun_prop)

/-! ## The functions `Z` and `v` -/

theorem zz_mem (x : Pos d) : zz q c x ∈ Ico (-1 : ℝ) 1 := (zOf_spec h (sq_nonneg ‖x‖)).1

theorem zz_mem_dom (x : Pos d) : zz q c x ∈ dom q c :=
  Icc_subset_dom h (Ico_subset_Icc_self (zz_mem h x))

theorem vv_pos (x : Pos d) : 0 < vv q c x :=
  mul_pos (by linarith [(zz_mem h x).2]) (Real.exp_pos _)

theorem vv_mul_sq (x : Pos d) : vv q c x * ‖x‖ ^ 2 = 1 + zz q c x := by
  have h1 := zOf_spec h (sq_nonneg ‖x‖)
  unfold vv zz
  generalize zOf q c (‖x‖ ^ 2) = ζ at h1 ⊢
  have h2 : 1 - ζ ≠ 0 := by linarith [h1.1.2]
  rw [← h1.2.1, prS, Real.exp_neg]
  field_simp

theorem vv_le (x : Pos d) : vv q c x ≤ (4 * Real.exp M + 4) * gain x ^ 2 := by
  have h1 := zz_mem h x
  have h2 := vv_mul_sq h x
  have h3 : vv q c x ≤ 2 * Real.exp M :=
    mul_le_mul (by linarith [h1.1]) (Real.exp_le_exp.2 (by
      have := neg_le_mul_tau h h1.2
      unfold zz at this ⊢
      linarith)) (Real.exp_pos _).le two_pos.le
  have h4 : vv q c x ≤ (2 * Real.exp M + 2) * recip x := by
    rw [recip, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [h1.2]
  refine h4.trans ?_
  have := mul_le_mul_of_nonneg_left (recip_le x) (by positivity : 0 ≤ 2 * Real.exp M + 2)
  linarith

omit h in
theorem pot_eq (x : Pos d) : pot d q c x = (1 - zz q c x) * vv q c x := by
  unfold pot vv zz; ring

/-- `DZ = v a(Z) D|x|²`. -/
theorem hasFDerivAt_zz (x : Pos d) :
    HasFDerivAt (zz q c) (aa q c (zz q c x) • vv q c x • dSq d x) x := by
  obtain ⟨h1, h2, h3⟩ := zOf_spec h (sq_nonneg ‖x‖)
  -- the derivative of the inverse function
  have h4 : HasDerivAt (zOf q c) (aa q c (zz q c x) * vv q c x) (‖x‖ ^ 2) := by
    have h5 := (h3.differentiableAt (by simp)).hasDerivAt
    have h6 : HasDerivAt (prS q c) _ (zOf q c (‖x‖ ^ 2)) := hasDerivAt_prS h.smooth h1.2
    have h7 := HasDerivAt.comp (‖x‖ ^ 2) h6 h5
    have h8 : (prS q c ∘ zOf q c) =ᶠ[𝓝 (‖x‖ ^ 2)] id := by
      -- `s` maps a neighbourhood of `ζ` onto a neighbourhood of `|x|²`
      have h10 : 𝓝 (‖x‖ ^ 2) = map (prS q c) (𝓝 (zOf q c (‖x‖ ^ 2))) := by
        have h11 : HasStrictDerivAt (prS q c) _ (zOf q c (‖x‖ ^ 2)) :=
          (contDiffAt_prS h.smooth h1.2).hasStrictDerivAt h6 (by simp)
        have h12 := h11.map_nhds_eq (by
          have := (hasDerivAt_prS (c := c) h.smooth h1.2).deriv ▸ deriv_prS_pos h h1.2
          exact this.ne')
        rw [h12, h2]
      rw [h10, EventuallyEq, eventually_map]
      filter_upwards [Ioo_mem_nhds (by linarith [h1.1] : (-2 : ℝ) < zOf q c (‖x‖ ^ 2)) h1.2]
        with ζ hζ
      simp only [Function.comp_apply, id]
      rw [(zOf_prS h hζ).1]
    have h9 := h7.congr_of_eventuallyEq h8.symm |>.unique (hasDerivAt_id _)
    refine h5.congr_deriv ?_
    have h10 := half_le_fac h h1.2
    have h11 : 1 - zOf q c (‖x‖ ^ 2) ≠ 0 := by linarith [h1.2]
    have h12 : fac q c (zOf q c (‖x‖ ^ 2)) ≠ 0 := by linarith
    have h13 := Real.exp_pos (2 * c * tau q (zOf q c (‖x‖ ^ 2)))
    unfold aa vv zz
    rw [Real.exp_neg]
    field_simp at h9 ⊢
    linear_combination h9
  refine (h4.comp_hasFDerivAt x (hasFDerivAt_sq x)).congr_fderiv ?_
  rw [smul_smul]

theorem contDiff_zz : ContDiff ℝ ∞ (zz q c : Pos d → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => ContDiffAt.comp (g := zOf q c) x (zOf_spec h (sq_nonneg ‖x‖)).2.2
    (contDiff_norm_sq ℝ).contDiffAt

/-- `Dv = v · v b(Z) D|x|²`. -/
theorem hasFDerivAt_vv (x : Pos d) :
    HasFDerivAt (vv q c) (vv q c x • bb q c (zz q c x) • vv q c x • dSq d x) x := by
  have h1 := zz_mem h x
  have h2 := ((hasDerivAt_id (zz q c x)).const_sub 1).mul
    ((hasDerivAt_tau h.smooth h1.2).const_mul (2 * c)).neg.exp
  refine (h2.comp_hasFDerivAt x (hasFDerivAt_zz h x)).congr_fderiv ?_
  simp only [smul_smul]
  congr 1
  have h10 := half_le_fac h h1.2
  have h11 : 1 - zz q c x ≠ 0 := by linarith [h1.2]
  have h12 : fac q c (zz q c x) ≠ 0 := by linarith
  unfold aa bb vv
  simp only [id, Pi.neg_apply]
  field_simp
  ring

theorem contDiff_vv : ContDiff ℝ ∞ (vv q c : Pos d → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 := (contDiff_zz h).contDiffAt (x := x)
  exact (contDiffAt_const.sub h1).mul (contDiffAt_const.mul
    (ContDiffAt.comp (g := tau q) x (contDiffAt_tau h.smooth (zz_mem h x).2) h1)).neg.exp

/-! ## Derivatives of all orders -/

theorem contDiff_comp_zz {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (dom q c)) :
    ContDiff ℝ ∞ fun x : Pos d => G (zz q c x) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => ContDiffAt.comp (g := G) x
    (hG.contDiffAt ((isOpen_dom h).mem_nhds (zz_mem_dom h x))) (contDiff_zz h).contDiffAt

theorem fderiv_comp_zz {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (dom q c)) (x : Pos d) :
    fderiv ℝ (fun x : Pos d => G (zz q c x)) x =
      (deriv G (zz q c x) * aa q c (zz q c x)) • vv q c x • dSq d x := by
  have h1 := ((hG.contDiffAt ((isOpen_dom h).mem_nhds (zz_mem_dom h x))).differentiableAt
    (by simp)).hasDerivAt
  refine ((h1.comp_hasFDerivAt x (hasFDerivAt_zz h x)).fderiv).trans ?_
  rw [smul_smul]

/-- **All derivatives** of `G(Z)` and of `v`, by induction on the order. -/
theorem symK_pair (n : ℕ) :
    (∀ G : ℝ → ℝ, ContDiffOn ℝ ∞ G (dom q c) →
      SymK gain n (fun _ => 1) fun x : Pos d => G (zz q c x)) ∧
    SymK gain n (fun x => gain x ^ 2) (vv q c : Pos d → ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨fun G hG => ?_, 4 * Real.exp M + 4, by positivity, fun x => ?_⟩
      · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hG.continuousOn.mono (Icc_subset_dom h))
        refine ⟨|C|, abs_nonneg C, fun x => ?_⟩
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, mul_one]
        exact (hC _ (Ico_subset_Icc_self (zz_mem h x))).trans (le_abs_self C)
      · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_of_nonneg (vv_pos h x).le]
        exact vv_le h x
    | succ n =>
      have h1 : ∀ i ≤ n, SymK gain i (gain : Pos d → ℝ) fun x : Pos d => vv q c x • dSq d x :=
        fun i hi => (symK_smul (contDiff_vv h) (dSq d).contDiff
          (fun j hj => (ih j (by omega)).2) fun j _ => symK_dSq j).mono zero_le_one fun x => by
            have := gain_mul x
            rw [one_mul, pow_two, mul_assoc (gain x), this, mul_one]
      have h2 : ContDiff ℝ ∞ fun x : Pos d => vv q c x • dSq d x :=
        (contDiff_vv h).fun_smul (dSq d).contDiff
      constructor
      · intro G hG
        have h3 : ContDiffOn ℝ ∞ (fun ζ => deriv G ζ * aa q c ζ) (dom q c) :=
          (hG.deriv_of_isOpen (isOpen_dom h) (by simp)).mul (contDiffOn_aa h)
        obtain ⟨C, C0, hC⟩ := symK_smul (n := n) (contDiff_comp_zz h h3) h2
          (fun i hi => (ih i (by omega)).1 _ h3) h1
        refine ⟨C, C0, fun x => ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x : Pos d => G (zz q c x)) = _ from
          funext (fderiv_comp_zz h hG)]
        refine (hC x).trans (le_of_eq ?_)
        ring
      · have h3 := contDiffOn_bb h
        have h4 : ∀ i ≤ n, SymK gain i (gain : Pos d → ℝ)
            fun x : Pos d => bb q c (zz q c x) • vv q c x • dSq d x := fun i hi =>
          (symK_smul (contDiff_comp_zz h h3) h2 (fun j hj => (ih j (by omega)).1 _ h3)
            fun j hj => h1 j (by omega)).mono zero_le_one fun x => by rw [one_mul, one_mul]
        obtain ⟨C, C0, hC⟩ := symK_smul (n := n) (contDiff_vv h)
          ((contDiff_comp_zz h h3).fun_smul h2) (fun i hi => (ih i (by omega)).2) h4
        refine ⟨C, C0, fun x => ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (vv q c : Pos d → ℝ) = _ from
          funext fun x => (hasFDerivAt_vv h x).fderiv]
        refine (hC x).trans (le_of_eq ?_)
        ring

/-! ## The density -/

/-- `Dρ = ρ · (d/2) v g(Z) D|x|²` for `ρ = L₀ W^{d/2}`. -/
theorem fderiv_densityOf (x : Pos d) : fderiv ℝ (densityOf (pot d q c)) x =
    densityOf (pot d q c) x • (((d : ℝ) / 2) • gg q c (zz q c x) • vv q c x • dSq d x) := by
  have hW := pot_pos (d := d) h x
  have h1 : HasFDerivAt (pot d q c)
      (pot d q c x • gg q c (zz q c x) • vv q c x • dSq d x) x := by
    have h2 := ((hasFDerivAt_zz h x).const_sub 1).mul (hasFDerivAt_vv h x)
    refine (h2.congr_of_eventuallyEq (.of_forall fun y => pot_eq y)).congr_fderiv ?_
    simp only [pot_eq, smul_smul, smul_neg, ← neg_smul, ← add_smul]
    congr 1
    have h10 := half_le_fac h (zz_mem h x).2
    have h12 : fac q c (zz q c x) ≠ 0 := by linarith
    unfold aa bb gg
    field_simp
    ring
  refine ((h1.rpow_const (p := (d : ℝ) / 2) (.inl hW.ne')).const_mul (L0 d)).fderiv.trans ?_
  simp only [smul_smul, densityOf]
  congr 1
  rw [Real.rpow_sub_one hW.ne']
  field_simp

theorem dSq_self' (x : Pos d) : vv q c x * dSq d x x = 2 * (1 + zz q c x) := by
  rw [dSq_self, ← vv_mul_sq h]; ring

/-- `Z(x) → 1` for `|x| → ∞`. -/
theorem exists_radius {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, ∀ x : Pos d, r ≤ ‖x‖ → 1 - zz q c x < δ := by
  refine ⟨2 * Real.exp ((1 + M) / 2) / δ + 1, fun x hx => ?_⟩
  have h1 := mul_norm_le h x
  have h2 : 0 < ‖x‖ := by
    have : 0 < 2 * Real.exp ((1 + M) / 2) / δ := by positivity
    linarith
  have h3 : 2 * Real.exp ((1 + M) / 2) / δ < ‖x‖ := by linarith
  rw [div_lt_iff₀ hδ] at h3
  have h4 : (1 - zz q c x) * ‖x‖ < δ * ‖x‖ := by
    change (1 - zOf q c (‖x‖ ^ 2)) * ‖x‖ < _
    linarith
  exact lt_of_mul_lt_mul_right h4 h2.le

/-- **The density of the potential `pot d q c` is in `𝒟`.** -/
theorem classD_pot (hd : 1 ≤ d) : ClassD (densityOf (pot d q c)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := h.c_pos
  have hL := Dyn.L0_pos d
  have hsm : ContDiff ℝ ∞ (densityOf (pot d q c)) :=
    contDiff_const.mul ((contDiff_pot h).rpow_const_of_ne fun x => (pot_pos h x).ne')
  have hpos : ∀ x, 0 < densityOf (pot d q c) x := fun x =>
    mul_pos hL (Real.rpow_pos_of_pos (pot_pos h x) _)
  -- the limit of `d g(ζ)(1+ζ)` for `ζ → 1`
  set ε : ℝ := d / (2 * (1 + 2 * c)) with hε
  have hε0 : 0 < ε := by positivity
  have hlim : ∃ δ : ℝ, 0 < δ ∧ ∀ ζ : ℝ, |ζ - 1| < δ →
      d * (gg q c ζ * (1 + ζ)) < -(d + ε) := by
    have h1 : ContinuousAt (fun ζ => d * (gg q c ζ * (1 + ζ))) 1 := by
      have h2 := ((contDiffOn_gg h).contDiffAt ((isOpen_dom h).mem_nhds
        (Icc_subset_dom h ⟨by norm_num, le_rfl⟩))).continuousAt
      exact continuousAt_const.mul (h2.mul (by fun_prop))
    have h3 : d * (gg q c 1 * (1 + 1)) < -(d + ε) := by
      have h4 : fac q c 1 = 1 + 2 * c := by unfold fac; ring
      have h5 : gg q c 1 = -(1 + c) / (1 + 2 * c) := by
        rw [gg, h4]; field_simp; ring
      have h6 : d * (gg q c 1 * (1 + 1)) = -(d + 2 * ε) := by
        rw [h5, hε]; field_simp; ring
      rw [h6]; linarith
    obtain ⟨δ, h4, h5⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds h3))
    exact ⟨δ, h4, fun ζ hζ => h5 (by rwa [Real.dist_eq])⟩
  obtain ⟨δ, hδ, hδ'⟩ := hlim
  obtain ⟨r, hr⟩ := exists_radius (d := d) h hδ
  refine .of_sharp hsm hpos (M := L0 d * (4 * Real.exp M) ^ (d / 2 : ℝ)) (fun x => ?_) (fun n => ?_)
    hε0 (r₀ := r) fun x hx => ?_
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pot_pos h x).le (pot_le h x)
      (by positivity)) hL.le
  · have h1 : ContDiff ℝ ∞ fun x : Pos d => vv q c x • dSq d x :=
      (contDiff_vv h).fun_smul (dSq d).contDiff
    have h2 := contDiffOn_gg h
    refine symK_of_logDeriv hsm (fun x => (hpos x).le)
      (contDiff_const.fun_smul ((contDiff_comp_zz h h2).fun_smul h1)) (fun n => ?_)
      (fderiv_densityOf h) n
    refine symK_const_smul ((contDiff_comp_zz h h2).fun_smul h1) ((symK_smul (contDiff_comp_zz h h2)
      h1 (fun i _ => (symK_pair h i).1 _ h2) (w₂ := gain) fun i _ => ?_).mono zero_le_one
        fun x => le_of_eq (by rw [one_mul, one_mul]; rfl)) _
    exact (symK_smul (contDiff_vv h) (dSq d).contDiff (fun j _ => (symK_pair h j).2)
      fun j _ => symK_dSq j).mono zero_le_one fun x => by
        have := gain_mul x
        rw [one_mul, pow_two, mul_assoc (gain x), this, mul_one]
  · have h1 := hδ' (zz q c x) (by
      rw [abs_sub_comm, abs_of_pos (by linarith [(zz_mem h x).2])]; exact hr x hx)
    rw [fderiv_densityOf h]
    simp only [smul_apply, smul_eq_mul]
    rw [dSq_self' h, mul_comm (densityOf (pot d q c) x)]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) h1.le) (hpos x).le
    ring

end

/-- **The density of Theorem 10.1 is in `𝒟`.** -/
theorem converseInClassD : ConverseInClassD := fun d hd => by
  obtain ⟨q, c, M, hP, h3, h4, h5⟩ := exists_converse_pot hd
  have h2 := pot_pos (d := d) hP
  have hρ := classD_pot (d := d) hP (by omega)
  have e := potential_densityOf (by omega) h2
  have hW := hρ.inClass.adm hd
  rw [e] at hW
  obtain ⟨f, hf⟩ := radial_pot (d := d) (q := q) (c := c)
  refine ⟨densityOf (pot d q c), ⟨fun r => L0 d * f r ^ (d / 2 : ℝ), fun x => by
    rw [densityOf, hf]⟩, hρ, by rwa [e], by rwa [e], (criterion d hd _ _ hρ.inClass).1 ?_⟩
  rw [e]
  exact (isRajchman_iff hd hW).2 h5

end NextOrder.OneTheorem
