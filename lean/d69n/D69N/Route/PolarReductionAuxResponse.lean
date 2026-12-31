/-
D69N formalization, node C9 (`C9_PolarReduction`): the response of dimer plus atom to the
displacement of the electrons.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.PolarReductionAuxLocal
public import D69N.Route.ResponsePropsAuxPoly

/-!
# C9: the response `k = k_X + k_D ⊗ φ`

Let `W = (x₁)₃ + (x₂)₃ - L + X₃` (`obs L`).

* `exists_kD`: `k_D ∈ H¹((ℝ³)²)`, `k_D ⟂ f`, `(H_D - E_D(2)) k_D = ((x₁)₃ + (x₂)₃ - L) f`: the
  source is in `L²` by T1 and orthogonal to `f` by the reflection that exchanges the protons of the
  dimer (`C10.integral_dipole`); the inverse on `f^⟂` exists because of the gap.
* `exists_response`: `k = f (1 + |X|/2) X₃ φ + k_D φ` is in `H¹`, orthogonal to `u₀`, and
  `T k = W u₀` (H6 and F7).
* `integral_obs_gs`: `∫ W |u₀|² = 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C9

section

variable {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}

/-! ## The dimer -/

/-- `O f ∈ L²`, `O = (x₁)₃ + (x₂)₃ - L`. -/
theorem memLp_dip (hD : IsDimerUnit L g c u f) :
    MemLp (fun x : Pos 2 => ((x 0 2 + x 1 2 - L : ℝ) : ℂ) * f.ψ x) 2 volume := by
  have hc : Continuous fun x : Pos 2 => x 0 2 + x 1 2 - L := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm ((Complex.continuous_ofReal.comp
    hc).aestronglyMeasurable.mul f.ψ_memLp.aestronglyMeasurable)).2 ?_
  have h := C10.integrable_growth T1_Tails_holds hD (G := fun x => (x 0 2 + x 1 2 - L) ^ 2)
    (by fun_prop) (K := (2 + L) ^ 2) (n := 2) fun x => by
      have h0 := abs_le.1 (C10.abs_coord_le x 0 2)
      have h1 := abs_le.1 (C10.abs_coord_le x 1 2)
      have hw := C10.one_le_wt2 x
      have hL := hD.pos
      rw [abs_sq, ← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (2 + L) * C10.wt2 x),
        abs_le]
      constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  refine h.congr (ae_of_all _ fun x => ?_)
  change _ = ‖((x 0 2 + x 1 2 - L : ℝ) : ℂ) * f.ψ x‖ ^ 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem dimForm_nonneg_gap (hD : IsDimerUnit L g c u f) (v : ScalarSpace 2) :
    g * (‖scalarIncl 2 v‖ ^ 2 - ‖(inner ℂ (scalarIncl 2 f.toS) (scalarIncl 2 v) : ℂ)‖ ^ 2)
      ≤ (dimForm L v v).re := by
  obtain ⟨h, rfl⟩ := ScalarSpace.exists_h1Fun v
  rw [ScalarSpace.norm_incl_toS_sq, ScalarSpace.inner_incl_toS, dimForm, ScalarSpace.labForm_self,
    Complex.ofReal_re]
  have := dim_gap hD h
  linarith

/-- **The response of the dimer**: `k_D ⟂ f` with `(H_D - E_D(2)) k_D = ((x₁)₃ + (x₂)₃ - L) f`. -/
theorem exists_kD (hD : IsDimerUnit L g c u f) : ∃ k : H1Fun 2, f.ovl k = 0 ∧
    WeakEq (labPot (fun _ => dimer L) (allPairs 2) (cD L)) k
      fun x => ((x 0 2 + x 1 2 - L : ℝ) : ℂ) * f.ψ x := by
  have hG := memLp_dip hD
  have hn : ‖scalarIncl 2 f.toS‖ = 1 := by
    have h := ScalarSpace.norm_incl_toS_sq f
    rw [hD.norm] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hker : ∀ v : ScalarSpace 2, dimForm L f.toS v = 0 := fun v => by
    rw [dimForm, (weakEq_iff_labForm _ _ _ f (MemLp.zero' (p := 2))).1 (weakEq_dim hD) v,
      toLp_zero_fun, inner_zero_left]
  have horth : inner ℂ (scalarIncl 2 f.toS) (hG.toLp _) = 0 := by
    rw [ScalarSpace.incl_toS, inner_toLp f.ψ_memLp hG]
    have h : ∀ x : Pos 2, conj (f.ψ x) * (((x 0 2 + x 1 2 - L : ℝ) : ℂ) * f.ψ x)
        = (((x 0 2 + x 1 2 - L) * ‖f.ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.ofReal_mul, ← conj_mul_self_eq]
      ring
    simp only [h]
    rw [integral_complex_ofReal, C10.integral_dipole hD, Complex.ofReal_zero]
  have hg := hD.good.gap_pos
  have hnn : ∀ v : ScalarSpace 2, 0 ≤ (dimForm L v v).re := fun v => by
    have h1 := dimForm_nonneg_gap hD v
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (scalarIncl 2 f.toS) (scalarIncl 2 v)
    rw [hn, one_mul] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    exact (mul_nonneg hg.le (sub_nonneg.2 h3)).trans h1
  have h0 := @FormGap.exists_solution_of_gap (Lp ℂ 2 (volume : Measure (Pos 2))) (ScalarSpace 2)
    _ _ _ _ (scalarIncl 2) (dimForm L) _ _
  obtain ⟨w, h1, h2⟩ := h0 (ScalarSpace.labForm_hermitian _ _ _) hnn
    ⟨1 / 4, by norm_num, _, ScalarSpace.labForm_garding _ _ _⟩ hn hker hg
    (dimForm_nonneg_gap hD) horth
  obtain ⟨k, rfl⟩ := ScalarSpace.exists_h1Fun w
  exact ⟨k, (ScalarSpace.inner_incl_toS f k).symm.trans h1, (weakEq_iff_labForm _ _ _ k hG).2 h2⟩

/-- The equation of `k_D` with the potential of the statement. -/
theorem weakEq_kD {k : H1Fun 2} {G : Pos 2 → ℂ}
    (h : WeakEq (labPot (fun _ => dimer L) (allPairs 2) (cD L)) k G) :
    WeakEq (fun x => coulOn (dimer L) Finset.univ x - gsE 2 (dimer L)) k G := by
  rwa [← funext (dimPot_eq L)]

/-! ## Dimer and atom -/

/-- `W = (x₁)₃ + (x₂)₃ - L + X₃`. -/
noncomputable def obs (L : ℝ) (x : Pos 3) : ℝ := x 0 2 + x 1 2 - L + x 2 2

theorem continuous_obs (L : ℝ) : Continuous (obs L) := by
  unfold obs
  fun_prop

theorem abs_obs_le (hL : 0 < L) (x : Pos 3) : |obs L x| ≤ ‖x 0‖ + ‖x 1‖ + ‖x 2‖ + L := by
  have h0 := abs_le.1 (C10.abs_apply_le (x 0) 2)
  have h1 := abs_le.1 (C10.abs_apply_le (x 1) 2)
  have h2 := abs_le.1 (C10.abs_apply_le (x 2) 2)
  rw [obs, abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem abs_obs_le_wt (hL : 0 < L) (x : Pos 3) : |obs L x| ≤ (1 + L) * C10.wt x := by
  have h := abs_obs_le hL x
  have h1 := C10.one_le_wt x
  have h2 : C10.wt x = 1 + ‖x 0‖ + ‖x 1‖ + ‖x 2‖ := rfl
  nlinarith

/-- `W u₀ ∈ L²`. -/
theorem memLp_obs (hD : IsDimerUnit L g c u f) :
    MemLp (fun x => (obs L x : ℂ) * polGs f x) 2 volume := by
  have hu : AEStronglyMeasurable (polGs f) volume :=
    (gs f).ψ_memLp.aestronglyMeasurable.congr (ae_of_all _ (gs_ψ f))
  refine (memLp_two_iff_integrable_sq_norm ((Complex.continuous_ofReal.comp
    (continuous_obs L)).aestronglyMeasurable.mul hu)).2 ?_
  refine ((integrable_wt_gs hD 2).const_mul ((1 + L) ^ 2)).mono'
    (((Complex.continuous_ofReal.comp (continuous_obs L)).aestronglyMeasurable.mul hu).norm.pow 2)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖(obs L x : ℂ) * polGs f x‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc,
    ← mul_pow (1 + L)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_obs_le_wt hD.pos x) 2)
    (sq_nonneg _)

/-- `∫ W |u₀|² = 0`, with integrability. -/
theorem integral_obs_gs (hD : IsDimerUnit L g c u f) :
    ∫ x, obs L x * ‖polGs f x‖ ^ 2 = 0 := by
  have m := C10.mom_dens T1_Tails_holds hD
  have hd : ∀ y, C10.dens f y * (C10.dipD L y : ℂ)
      = (((y 0 2 + y 1 2 - L) * ‖f.ψ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [C10.dens, C10.dipD]
    push_cast
    ring
  have h1 : ∫ y, C10.dens f y * (C10.dipD L y : ℂ) = 0 := by
    simp only [hd]
    rw [integral_complex_ofReal, C10.integral_dipole hD, Complex.ofReal_zero]
  have i1 := C10.integrable_dipD m L
  have i2 : Integrable fun X : E3 => (((fun _ => (1 : ℝ)) X * C10.wt0 X : ℝ) : ℂ) :=
    C10.sym_wt0.mul continuous_const (K := 1) (n := 0) fun X => by simp
  have i3 : Integrable fun y : Pos 2 => C10.dens f y * (((fun _ => (1 : ℝ)) y : ℝ) : ℂ) :=
    m.mul continuous_const (K := 1) (n := 0) fun X => by simp
  obtain ⟨j1, e1⟩ := C10.term i1 i2
  obtain ⟨j2, e2⟩ := C10.term i3 (C10.integrable_coord C10.sym_wt0 2)
  rw [h1, zero_mul] at e1
  rw [C10.sym_wt0.x2, Complex.ofReal_zero, mul_zero] at e2
  have e : ∀ x, ((obs L x * ‖polGs f x‖ ^ 2 : ℝ) : ℂ)
      = C10.prodF (C10.dens f) C10.wt0 x * ((C10.dipD L (C10.el x) * 1 : ℝ) : ℂ)
        + C10.prodF (C10.dens f) C10.wt0 x * ((1 * x 2 2 : ℝ) : ℂ) := fun x => by
    have h : ‖polGs f x‖ ^ 2 = ‖f.ψ ![x 0, x 1]‖ ^ 2 * hyd (x 2) ^ 2 := by
      rw [polGs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [h, C10.prodF, C10.dens, C10.wt0, C10.dipD, C10.el, obs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    ring
  have h2 : ∫ x, ((obs L x * ‖polGs f x‖ ^ 2 : ℝ) : ℂ) = 0 := by
    simp only [e]
    exact (integral_add j1 j2).trans (by rw [e1, e2, add_zero])
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

/-- **The response of dimer and atom** to `W`: `k = k_X + k_D ⊗ φ` is in `H¹`, `k ⟂ u₀`, and
`T k = W u₀`. -/
theorem exists_response (hD : IsDimerUnit L g c u f) {kD : H1Fun 2} (h0 : f.ovl kD = 0)
    (hk : WeakEq (labPot (fun _ => dimer L) (allPairs 2) (cD L)) kD
      fun x => ((x 0 2 + x 1 2 - L : ℝ) : ℂ) * f.ψ x) :
    ∃ k : H1Fun 3, (∀ x, k.ψ x = polResp f x + kD.ψ ![x 0, x 1] * (hyd (x 2) : ℂ)) ∧
      ∫ x, conj (polGs f x) * k.ψ x = 0 ∧
      WeakEq (polPot L) k fun x => (obs L x : ℂ) * polGs f x := by
  obtain ⟨r, hr, er⟩ := H6_of_harm (ResponseProps.harmData_coord 2) 1 (1 / 2)
  have er' : WeakEq (labPot (fun _ => {0}) ∅ (1 / 2)) r
      fun x => ((Gr (fun z => z 2) 1 1 (1 / 2) (x 0) : ℝ) : ℂ) := by
    rw [funext HydrogenGap.labPot_atom]
    exact er
  have mr := ResponseProps.memLp_Gr (ResponseProps.harmData_coord 2)
    (ResponseProps.coord_bound 2) 1 (1 / 2)
  have hGr : ∀ z : E3, Gr (fun z => z 2) 1 1 (1 / 2) z = z 2 * hyd z := fun z => by
    rw [Gr]
    push_cast
    ring
  have w1 := weakEq_tens blk (MemLp.zero' (p := 2)) mr (weakEq_dim hD) er'
  have w2 := weakEq_tens blk (memLp_dip hD) (MemLp.zero' (p := 2)) hk PairGap.weakEq_hydFun
  simp only [labPot_blk] at w1 w2
  have m1 : MemLp (fun x => tens blk (fun _ => (0 : ℂ)) r.ψ x + tens blk f.ψ
      (fun x => ((Gr (fun z => z 2) 1 1 (1 / 2) (x 0) : ℝ) : ℂ)) x) 2 volume :=
    (memLp_tens blk (MemLp.zero' (p := 2)) r.ψ_memLp).add (memLp_tens blk f.ψ_memLp mr)
  have m2 : MemLp (fun x => tens blk (fun x : Pos 2 => ((x 0 2 + x 1 2 - L : ℝ) : ℂ) * f.ψ x)
      HydrogenGap.hydFun.ψ x + tens blk kD.ψ (fun _ => (0 : ℂ)) x) 2 volume :=
    (memLp_tens blk (memLp_dip hD) HydrogenGap.hydFun.ψ_memLp).add
      (memLp_tens blk kD.ψ_memLp (MemLp.zero' (p := 2)))
  have w3 := weakEq_comb 1 1 m1 m2 w1 w2
  have hψ : ∀ x, (H1Fun.comb 1 1 (H1Fun.tens blk f r) (H1Fun.tens blk kD HydrogenGap.hydFun)).ψ x
      = polResp f x + kD.ψ ![x 0, x 1] * (hyd (x 2) : ℂ) := fun x => by
    change 1 * (f.ψ (resL blk x) * r.ψ (resR blk x))
      + 1 * (kD.ψ (resL blk x) * HydrogenGap.hydFun.ψ (resR blk x)) = _
    rw [HydrogenGap.hydFun_ψ, resL_blk, hr, resp, resR_blk, polResp]
    push_cast
    ring
  refine ⟨_, hψ, ?_, ?_⟩
  · have a1 : ∫ x : Pos 3, C10.dens f (C10.el x) * ((C10.wtX (x 2) : ℝ) : ℂ) = 0 := by
      rw [C10.integral_prod3 (C10.dens f) fun X => ((C10.wtX X : ℝ) : ℂ), integral_complex_ofReal,
        C10.zero_of_odd 2 C10.wtX_refl_two, Complex.ofReal_zero, mul_zero]
    have a2 : ∫ x : Pos 3, (fun y => conj (f.ψ y) * kD.ψ y) (C10.el x)
        * ((C10.wt0 (x 2) : ℝ) : ℂ) = 0 := by
      have h1 : ∫ y, conj (f.ψ y) * kD.ψ y = 0 := h0
      rw [C10.integral_prod3 (fun y => conj (f.ψ y) * kD.ψ y) fun X => ((C10.wt0 X : ℝ) : ℂ), h1,
        zero_mul]
    have i1 : Integrable fun x : Pos 3 => C10.dens f (C10.el x) * ((C10.wtX (x 2) : ℝ) : ℂ) := by
      refine C10.integrable_prod (B := fun X => ((C10.wtX X : ℝ) : ℂ))
        (C10.integrable_sq f).ofReal ?_
      have := C10.sym_wtX.mul (G := fun _ => 1) continuous_const (K := 1) (n := 0)
        fun X => by simp
      simpa only [one_mul] using this
    have i2 : Integrable fun x : Pos 3 => (fun y => conj (f.ψ y) * kD.ψ y) (C10.el x)
        * ((C10.wt0 (x 2) : ℝ) : ℂ) := by
      refine C10.integrable_prod (B := fun X => ((C10.wt0 X : ℝ) : ℂ))
        (integrable_conj_mul f.ψ_memLp kD.ψ_memLp) ?_
      have := C10.sym_wt0.mul (G := fun _ => 1) continuous_const (K := 1) (n := 0)
        fun X => by simp
      simpa only [one_mul] using this
    rw [← add_zero (0 : ℂ)]
    nth_rw 1 [← a1]
    rw [← a2, ← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h : ((‖f.ψ ![x 0, x 1]‖ ^ 2 : ℝ) : ℂ) = conj (f.ψ ![x 0, x 1]) * f.ψ ![x 0, x 1] :=
      (conj_mul_self_eq _).symm
    simp only [hψ, C10.dens, C10.el, h, polResp, polGs, C10.wtX, C10.wt0, map_mul,
      Complex.conj_ofReal]
    push_cast
    ring
  · rw [polPot_eq]
    convert w3 using 1
    funext x
    simp only [tens, hGr, resL_blk, resR_blk, HydrogenGap.hydFun_ψ, obs, polGs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring

end

end C9

end D69N
