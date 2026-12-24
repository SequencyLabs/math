module

public import NextOrder.Fourth.Statement
public import NextOrder.Fourth.OneVariable.SmoothPotential

/-!
# The second-order and the fourth-order coefficient for densities of one variable

* `lap_one`, `norm_gradient_one`: `Δρ(x) = r''(x_i)` and `|∇ρ(x)| = |r'(x_i)|` for `ρ(x) = r(x_i)`.
* `fourth_identity`: the algebraic identity between the coefficient that the proof produces,
  `-p₄ + D₂²/(2n')`, and the formula of Hodges, up to the derivative of an explicit function.
* `integral_psi1`, `integral_psi2`: the same for the integrals over one period.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped Real ContDiff

namespace NextOrder.Fourth.OV

/-! ## Densities of one variable -/

section Coordinate
variable {d : ℕ} {ρ : Pos d → ℝ} {r : ℝ → ℝ} {i : Fin d}

theorem lap_one (hr : ContDiff ℝ 2 r) (h : ∀ x, ρ x = r (x i)) (x : Pos d) :
    lap ρ x = iteratedDeriv 2 r (x i) := by
  have e1 : ρ = r ∘ (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ) := funext h
  have e2 (j : Fin d) : iteratedFDeriv ℝ 2 (r ∘ (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ)) x
      ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] =
      if i = j then iteratedDeriv 2 r (x i) else 0 := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hr x le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [iteratedDeriv_eq_iteratedFDeriv]
    split_ifs with hij
    · subst hij
      refine congrArg _ (funext fun k => ?_)
      fin_cases k <;> simp
    · refine ContinuousMultilinearMap.map_coord_zero _ 0 ?_
      simp [hij]
  rw [lap, e1]
  simp_rw [e2]
  simp

theorem norm_gradient_one (hr : ContDiff ℝ 2 r) (h : ∀ x, ρ x = r (x i)) (x : Pos d) :
    ‖gradient ρ x‖ = |iteratedDeriv 1 r (x i)| ∧
      ‖fderiv ℝ ρ x‖ = |iteratedDeriv 1 r (x i)| := by
  have e1 : ρ = r ∘ (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ) := funext h
  have h1 : HasDerivAt r (deriv r (x i)) (x i) :=
    ((hr.differentiable two_ne_zero) (x i)).hasDerivAt
  have h2 : fderiv ℝ ρ x = deriv r (x i) • (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ) := by
    rw [e1]
    exact (h1.comp_hasFDerivAt x (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).hasFDerivAt).fderiv
  have h3 : ‖(EuclideanSpace.proj i : Pos d →L[ℝ] ℝ)‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_) ?_
    · rw [one_mul]; exact PiLp.norm_apply_le y i
    · have := (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).le_opNorm (EuclideanSpace.single i 1)
      simpa using this
  have h4 : ‖fderiv ℝ ρ x‖ = |iteratedDeriv 1 r (x i)| := by
    rw [h2, norm_smul, Real.norm_eq_abs, h3, mul_one, iteratedDeriv_one]
  exact ⟨by rw [gradient, LinearIsometryEquiv.norm_map, h4], h4⟩

end Coordinate

/-! ## The algebra -/

/-- **Pointwise identity.**  `a = d/2`, `w = W(x)`, `w1, ..., w4` its derivatives,
`u = w^{a-4}`; all densities are divided by `L₀`.  On the left: `-p₄ + D₂²/(2n')` plus the
derivative of the flux `a(a-1)/60 W^{a-2}W''' + a(a-1)(a-2)/60 W^{a-3}W'W''
+ a(a-1)(a-2)(a-3)/360 W^{a-4}W'³`. -/
theorem fourth_identity {a w w1 w2 w3 w4 u : ℝ} (ha : 0 < a) (hw : 0 < w) (hu : 0 < u) :
    -((w4/60) * (a*(a-1)*u*w^2) + (w1*w3/30 + w2^2/40) * (a*(a-1)*(a-2)*u*w)
        + (11*w1^2*w2/360) * (a*(a-1)*(a-2)*(a-3)*u)
        + (w1^4/288) * (a*(a-1)*(a-2)*(a-3)*(a-4)*(u/w)))
      + ((w2/6) * (a*(a-1)*u*w^2) + (w1^2/12) * (a*(a-1)*(a-2)*u*w))^2 / (2*(a*u*w^3))
      + (a*(a-1)/60 * ((a-2)*(u*w)*w1*w3 + u*w^2*w4)
        + a*(a-1)*(a-2)/60 * ((a-3)*u*w1^2*w2 + u*w*(w2^2 + w1*w3))
        + a*(a-1)*(a-2)*(a-3)/360 * ((a-4)*(u/w)*w1^4 + 3*u*w1^2*w2)) =
    (2*a-2)*(2*a+1)/(360*(2*a)) * (u*w^3) * ((a*w2/w + a*(a-1)*w1^2/w^2)^2
      - (2*a+6)/(2*(2*a+1)) * ((a*w2/w + a*(a-1)*w1^2/w^2) * (a*w1/w)^2)
      + 1/(2*a) * (a*w1/w)^4) := by
  have h1 : (2*a+1) ≠ 0 := by positivity
  field_simp
  ring

/-- The derivatives of `v ↦ L v^a` in terms of `u = v^{a-4}`. -/
theorem mN_values (L a : ℝ) {v : ℝ} (hv : 0 < v) :
    mN L a 0 v = L * (v ^ (a-4 : ℝ) * v^4) ∧
    mN L a 1 v = L * (a * v ^ (a-4 : ℝ) * v^3) ∧
    mN L a 2 v = L * (a*(a-1) * v ^ (a-4 : ℝ) * v^2) ∧
    mN L a 3 v = L * (a*(a-1)*(a-2) * v ^ (a-4 : ℝ) * v) ∧
    mN L a 4 v = L * (a*(a-1)*(a-2)*(a-3) * v ^ (a-4 : ℝ)) ∧
    mN L a 5 v = L * (a*(a-1)*(a-2)*(a-3)*(a-4) * (v ^ (a-4 : ℝ) / v)) := by
  have e (k j : ℕ) (h : k + j = 4) : v ^ (a - k : ℝ) = v ^ (a-4 : ℝ) * v^j := by
    rw [← Real.rpow_natCast v j, ← Real.rpow_add hv]
    congr 1
    have : (k:ℝ) + j = 4 := by exact_mod_cast h
    linarith
  have e5 : v ^ (a - (5:ℕ) : ℝ) = v ^ (a-4 : ℝ) / v := by
    rw [← Real.rpow_sub_one hv.ne']; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mN, e 0 4 rfl]; simp
  · rw [mN, e 1 3 rfl]; simp; ring
  · rw [mN, e 2 2 rfl]; simp [Finset.prod_range_succ]; ring
  · rw [mN, e 3 1 rfl]; simp [Finset.prod_range_succ]; ring
  · rw [mN, e 4 0 rfl]; simp [Finset.prod_range_succ]; ring
  · rw [mN, e5]; simp [Finset.prod_range_succ]; ring

/-! ## Integrals over one period -/

section Period
variable {Λ L a : ℝ} {W : ℝ → ℝ} (hW : SmPer Λ W) (h0 : ∀ x, 0 < W x) (hL : 0 < L) (ha : 0 < a)
include hW h0 hL ha

/-- The coefficient of `ε`: `∫ψ₁ = ((a-1)/(3a)) ∫ r'²/(4r)` with `r = n(W)`. -/
theorem integral_psi1 : ∫ x in 0..Λ, -(1/6 * iteratedDeriv 2 W x * mN L a 1 (W x) +
      1/12 * iteratedDeriv 1 W x^2 * mN L a 2 (W x)) =
    ∫ x in 0..Λ, (a-1)/(3*a) * ((mN L a 1 (W x) * iteratedDeriv 1 W x)^2 /
      (4 * mN L a 0 (W x))) := by
  have w := fun k => hW.iter k
  have m := fun k => hW.mN h0 L a k
  have hW1 := hW.hasDerivAt 0
  simp only [iteratedDeriv_zero] at hW1
  have hG : SmPer Λ fun x => 1/6 * (mN L a 1 (W x) * iteratedDeriv 1 W x) :=
    (SmPer.const Λ (1/6)).mul ((m 1).mul (w 1))
  have hd (x : ℝ) : HasDerivAt (fun x => 1/6 * (mN L a 1 (W x) * iteratedDeriv 1 W x))
      (1/6 * (mN L a 2 (W x) * iteratedDeriv 1 W x * iteratedDeriv 1 W x +
        mN L a 1 (W x) * iteratedDeriv 2 W x)) x :=
    ((hasDerivAt_mN L a 1 (hW1 x) (h0 x).ne').mul (hW.hasDerivAt 1 x)).const_mul _
  have cm := fun k => (m k).smooth.continuous
  have cw := fun k => (w k).smooth.continuous
  have hc : Continuous fun x => 1/6 * (mN L a 2 (W x) * iteratedDeriv 1 W x *
      iteratedDeriv 1 W x + mN L a 1 (W x) * iteratedDeriv 2 W x) :=
    continuous_const.mul ((((cm 2).mul (cw 1)).mul (cw 1)).add ((cm 1).mul (cw 2)))
  have c1 : Continuous fun x => -(1/6 * iteratedDeriv 2 W x * mN L a 1 (W x) +
      1/12 * iteratedDeriv 1 W x^2 * mN L a 2 (W x)) :=
    (((continuous_const.mul (cw 2)).mul (cm 1)).add
      ((continuous_const.mul ((cw 1).pow 2)).mul (cm 2))).neg
  refine hG.integral_congr_deriv hd hc c1 fun x => ?_
  obtain ⟨v0, v1, v2, -, -, -⟩ := mN_values L a (h0 x)
  have hw := h0 x
  have hu := Real.rpow_pos_of_pos hw (a-4)
  rw [v0, v1, v2]
  field_simp
  ring

/-- The coefficient of `ε²`: with `U = -D₂/n'(W)` it is the formula of Hodges, up to the derivative
of a periodic function.  Here `S = r'/r` and `T = r''/r`, `r = n(W)`. -/
theorem integral_psi2 {S T : ℝ → ℝ} (hS : ∀ x, S x = a * iteratedDeriv 1 W x / W x)
    (hT : ∀ x, T x = a * iteratedDeriv 2 W x / W x +
      a*(a-1) * iteratedDeriv 1 W x^2 / W x^2) :
    ∫ x in 0..Λ, -(mN L a 1 (W x) * Ucorr L a W x^2 / 2 +
      1/6 * (iteratedDeriv 2 (Ucorr L a W) x * mN L a 1 (W x) +
        iteratedDeriv 2 W x * mN L a 2 (W x) * Ucorr L a W x) +
      1/12 * (2 * iteratedDeriv 1 W x * iteratedDeriv 1 (Ucorr L a W) x * mN L a 2 (W x) +
        iteratedDeriv 1 W x^2 * mN L a 3 (W x) * Ucorr L a W x) +
      (1/60 * iteratedDeriv 4 W x * mN L a 2 (W x) +
        (1/30 * (iteratedDeriv 1 W x * iteratedDeriv 3 W x) + 1/40 * iteratedDeriv 2 W x^2) *
          mN L a 3 (W x) +
        11/360 * (iteratedDeriv 1 W x^2 * iteratedDeriv 2 W x) * mN L a 4 (W x) +
        1/288 * iteratedDeriv 1 W x^4 * mN L a 5 (W x))) =
    ∫ x in 0..Λ, (2*a-2)*(2*a+1)/(360*(2*a)) * (mN L a 1 (W x) / a * (T x^2 -
      (2*a+6)/(2*(2*a+1)) * (T x * S x^2) + 1/(2*a) * S x^4)) := by
  set U := Ucorr L a W with hU
  have hUs : SmPer Λ U := smPer_Ucorr hW h0 hL ha
  have w := fun k => hW.iter k
  have u := fun k => hUs.iter k
  have m := fun k => hW.mN h0 L a k
  have hW1 := hW.hasDerivAt 0
  simp only [iteratedDeriv_zero] at hW1
  have cm := fun k => (m k).smooth.continuous
  have cw := fun k => (w k).smooth.continuous
  have cu := fun k => (u k).smooth.continuous
  have cU := hUs.smooth.continuous
  have dm (k : ℕ) (x : ℝ) := hasDerivAt_mN L a k (hW1 x) (h0 x).ne'
  -- the flux
  have hG : SmPer Λ fun x => 1/60 * (mN L a 2 (W x) * iteratedDeriv 3 W x) +
      1/60 * (mN L a 3 (W x) * (iteratedDeriv 1 W x * iteratedDeriv 2 W x)) +
      1/360 * (mN L a 4 (W x) * (iteratedDeriv 1 W x * (iteratedDeriv 1 W x *
        iteratedDeriv 1 W x))) + 1/6 * (iteratedDeriv 1 U x * mN L a 1 (W x)) :=
    ((((SmPer.const Λ _).mul ((m 2).mul (w 3))).add
      ((SmPer.const Λ _).mul ((m 3).mul ((w 1).mul (w 2))))).add
      ((SmPer.const Λ _).mul ((m 4).mul ((w 1).mul ((w 1).mul (w 1)))))).add
      ((SmPer.const Λ _).mul ((u 1).mul (m 1)))
  have hd' (x : ℝ) := ((((((dm 2 x).mul (hW.hasDerivAt 3 x)).const_mul (1/60 : ℝ)).add
      (((dm 3 x).mul ((hW.hasDerivAt 1 x).mul (hW.hasDerivAt 2 x))).const_mul (1/60 : ℝ))).add
      (((dm 4 x).mul ((hW.hasDerivAt 1 x).mul ((hW.hasDerivAt 1 x).mul
        (hW.hasDerivAt 1 x)))).const_mul (1/360 : ℝ))).add
      (((hUs.hasDerivAt 1 x).mul (dm 1 x)).const_mul (1/6 : ℝ)))
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ → ℝ, G' = fun x => 1/60 * (mN L a 3 (W x) * iteratedDeriv 1 W x *
      iteratedDeriv 3 W x + mN L a 2 (W x) * iteratedDeriv 4 W x) +
      1/60 * (mN L a 4 (W x) * iteratedDeriv 1 W x * (iteratedDeriv 1 W x * iteratedDeriv 2 W x) +
        mN L a 3 (W x) * (iteratedDeriv 2 W x * iteratedDeriv 2 W x +
          iteratedDeriv 1 W x * iteratedDeriv 3 W x)) +
      1/360 * (mN L a 5 (W x) * iteratedDeriv 1 W x * (iteratedDeriv 1 W x * (iteratedDeriv 1 W x *
        iteratedDeriv 1 W x)) + mN L a 4 (W x) * (iteratedDeriv 2 W x * (iteratedDeriv 1 W x *
          iteratedDeriv 1 W x) + iteratedDeriv 1 W x * (iteratedDeriv 2 W x * iteratedDeriv 1 W x +
            iteratedDeriv 1 W x * iteratedDeriv 2 W x))) +
      1/6 * (iteratedDeriv 2 U x * mN L a 1 (W x) + iteratedDeriv 1 U x *
        (mN L a 2 (W x) * iteratedDeriv 1 W x)) := ⟨_, rfl⟩
  have hd := fun x => (hd' x).congr_deriv (g' := G' x) (by rw [hG']; rfl)
  have hc : Continuous G' := by
    rw [hG']
    have := cm 1; have := cm 2; have := cm 3; have := cm 4; have := cm 5
    have := cw 1; have := cw 2; have := cw 3; have := cw 4; have := cu 1; have := cu 2
    fun_prop
  have c1 : Continuous fun x : ℝ => -(mN L a 1 (W x) * U x^2 / 2 +
      1/6 * (iteratedDeriv 2 U x * mN L a 1 (W x) +
        iteratedDeriv 2 W x * mN L a 2 (W x) * U x) +
      1/12 * (2 * iteratedDeriv 1 W x * iteratedDeriv 1 U x * mN L a 2 (W x) +
        iteratedDeriv 1 W x^2 * mN L a 3 (W x) * U x) +
      (1/60 * iteratedDeriv 4 W x * mN L a 2 (W x) +
        (1/30 * (iteratedDeriv 1 W x * iteratedDeriv 3 W x) + 1/40 * iteratedDeriv 2 W x^2) *
          mN L a 3 (W x) +
        11/360 * (iteratedDeriv 1 W x^2 * iteratedDeriv 2 W x) * mN L a 4 (W x) +
        1/288 * iteratedDeriv 1 W x^4 * mN L a 5 (W x))) := by
    have := cm 1; have := cm 2; have := cm 3; have := cm 4; have := cm 5
    have := cw 1; have := cw 2; have := cw 3; have := cw 4; have := cu 1; have := cu 2
    fun_prop
  refine hG.integral_congr_deriv hd hc c1 fun x => ?_
  rw [hG']
  beta_reduce
  have hw := h0 x
  have hn := mN_pos hL ha hw
  have hUD := mN_mul_Ucorr h0 hL ha x
  rw [← hU, D2] at hUD
  obtain ⟨-, v1, v2, v3, v4, v5⟩ := mN_values L a hw
  have hu := Real.rpow_pos_of_pos hw (a-4)
  have key := fourth_identity (w1 := iteratedDeriv 1 W x) (w2 := iteratedDeriv 2 W x)
    (w3 := iteratedDeriv 3 W x) (w4 := iteratedDeriv 4 W x) ha hw hu
  rw [hS, hT]
  set z := W x ^ (a-4 : ℝ) with hz
  set v := W x with hv
  generalize iteratedDeriv 1 W x = w1 at *
  generalize iteratedDeriv 2 W x = w2 at *
  generalize iteratedDeriv 3 W x = w3 at *
  generalize iteratedDeriv 4 W x = w4 at *
  generalize iteratedDeriv 1 U x = u1 at *
  generalize iteratedDeriv 2 U x = u2 at *
  have hU2 : U x = -((w2/6) * (a*(a-1)*z*v^2) + (w1^2/12) * (a*(a-1)*(a-2)*z*v)) / (a*z*v^3) := by
    rw [eq_div_iff (by positivity)]
    rw [v1, v2, v3] at hUD
    have h3 : L * (U x * (a*z*v^3)) =
        L * -((w2/6) * (a*(a-1)*z*v^2) + (w1^2/12) * (a*(a-1)*(a-2)*z*v)) := by linarith
    exact mul_left_cancel₀ hL.ne' h3
  have hsq : -(a*z*v^3 * U x^2/2) - U x * ((w2/6) * (a*(a-1)*z*v^2) +
      (w1^2/12) * (a*(a-1)*(a-2)*z*v)) = ((w2/6) * (a*(a-1)*z*v^2) +
        (w1^2/12) * (a*(a-1)*(a-2)*z*v))^2 / (2*(a*z*v^3)) := by
    rw [hU2]; field_simp; ring
  have hla : mN L a 1 v / a = L * (z * v^3) := by rw [v1]; field_simp
  rw [hla, v1, v2, v3, v4, v5]
  linear_combination L * key + L * hsq

end Period

end NextOrder.Fourth.OV
