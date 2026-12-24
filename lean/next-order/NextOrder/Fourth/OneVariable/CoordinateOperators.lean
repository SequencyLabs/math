module

public import NextOrder.Fourth.OneVariable.Slice
public import NextOrder.Fourth.OneVariable.Tensor
public import NextOrder.Assembly.Cell
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Operators on `L²(ℝ^{n+1})` that act on one coordinate

* `fcal_intertwine`: if `BT = TA`, then `f(B)T = Tf(A)`.
* `AP_tensL`: `(-h²∂_i² - V(x_i) + c)⁻¹ (f ⊗ w) = ((-h²∂² - V + c)⁻¹ f) ⊗ w`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform NextOrder.Asm Polynomial
open Kinetic (Pos fourierMul mulFn)
open scoped InnerProductSpace ComplexConjugate Real ENNReal

namespace NextOrder.Fourth.OV

section Intertwine
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem fcal_near {D : E →L[ℂ] E} {f : ℝ → ℝ} (hf : Continuous f) (hD : IsSelfAdjoint D) {R : ℝ}
    (hDR : ‖D‖ ≤ R) {ε : ℝ} (hε : 0 ≤ ε) {p : ℝ[X]}
    (hpf : ∀ x ∈ Icc (-R) R, |p.eval x - f x| ≤ ε) : ‖aeval D p - fcal f D‖ ≤ ε := by
  have e1 : aeval D p = fcal (fun x => p.eval x) D := (cfc_polynomial p D hD).symm
  have hpc : Continuous fun x => p.eval x := p.continuous
  rw [e1, ← fcal_sub hpc hf]
  refine norm_fcal_le_on hε fun x hx => hpf x ?_
  have := (spectrum.norm_le_norm_of_mem hx).trans hDR
  rw [Real.norm_eq_abs, abs_le] at this
  exact this

/-- Functions of the operators are intertwined if the operators are. -/
theorem fcal_intertwine {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B)
    {T : E →L[ℂ] F} (h : ∀ u, B (T u) = T (A u)) {f : ℝ → ℝ} (hf : Continuous f) (u : E) :
    fcal f B (T u) = T (fcal f A u) := by
  -- polynomials
  have hp (p : ℝ[X]) (u : E) : (aeval B p) (T u) = T ((aeval A p) u) := by
    induction p using Polynomial.induction_on' generalizing u with
    | add p q h1 h2 => simp only [map_add, add_apply, h1, h2]
    | monomial k a =>
      have hk (k : ℕ) (u : E) : (B^k) (T u) = T ((A^k) u) := by
        induction k generalizing u with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, pow_succ]
          change (B^k) (B (T u)) = T ((A^k) (A u))
          rw [h, ih]
      rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_one_mul]
      change a • (B^k) (T u) = T (a • (A^k) u)
      rw [hk, T.map_smul_of_tower]
  set R := max ‖A‖ ‖B‖ with hR
  have key (ε : ℝ) (hε : 0 < ε) : ‖fcal f B (T u) - T (fcal f A u)‖ ≤ ε * (2 * ‖T‖ * ‖u‖) := by
    obtain ⟨p, hpf⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn ε hε
    have n1 := fcal_near hf hA (le_max_left _ _) hε.le fun x hx => (hpf x hx).le
    have n2 := fcal_near hf hB (le_max_right _ _) hε.le fun x hx => (hpf x hx).le
    have e : fcal f B (T u) - T (fcal f A u) =
        T ((aeval A p - fcal f A) u) - (aeval B p - fcal f B) (T u) := by
      change _ = T ((aeval A p) u - fcal f A u) - ((aeval B p) (T u) - fcal f B (T u))
      rw [hp, map_sub]; abel
    rw [e]
    have b1 := T.le_of_opNorm_le le_rfl ((aeval A p - fcal f A) u)
    have b2 := ContinuousLinearMap.le_of_opNorm_le _ n1 u
    have b3 := ContinuousLinearMap.le_of_opNorm_le _ n2 (T u)
    have b4 := T.le_opNorm u
    calc _ ≤ ‖T‖ * (ε * ‖u‖) + ε * (‖T‖ * ‖u‖) := (norm_sub_le _ _).trans (add_le_add
          (b1.trans (by gcongr)) (b3.trans (by gcongr)))
      _ = _ := by ring
  have h0 : ‖fcal f B (T u) - T (fcal f A u)‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := key (δ/(2 * ‖T‖ * ‖u‖ + 1)) (by positivity)
    refine this.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end Intertwine

/-- `(-h²∂_i² + c)^{-1/2}` on `L²(ℝ^{n+1})`. -/
def SP {n : ℕ} (i : Fin (n+1)) (h c : ℝ) : L2 (n+1) →L[ℂ] L2 (n+1) :=
  fourierMul fun ζ : Pos (n+1) => (symS h c (ζ i) : ℂ)

/-- Multiplication by `V(x_i)` on `L²(ℝ^{n+1})`. -/
def WP {n : ℕ} (i : Fin (n+1)) (V : ℝ → ℝ) : L2 (n+1) →L[ℂ] L2 (n+1) :=
  mulFn fun x : Pos (n+1) => (V (x i) : ℂ)

/-- `(-h²∂_i² - V(x_i) + c)⁻¹` on `L²(ℝ^{n+1})`. -/
def AP {n : ℕ} (i : Fin (n+1)) (h c : ℝ) (V : ℝ → ℝ) : L2 (n+1) →L[ℂ] L2 (n+1) :=
  resA (SP i h c) (WP i V)

section Dim
variable {n : ℕ} {h c : ℝ} {V : ℝ → ℝ} {v1 : ℝ} (P : PotR V v1 c)
include P

omit P in
/-- The `i`-th coordinate function through `tens`. -/
theorem tens_one_right (i : Fin (n+1)) (f : ℝ → ℂ) :
    tens i f (fun _ : Pos n => 1) = fun x : Pos (n+1) => f (x i) := by
  funext x; simp [tens, spl]

theorem SP_tensL (i : Fin (n+1)) (h : ℝ) (f : LR) (w : L2 n) :
    SP i h c (tensL i f w) = tensL i (SR h c f) w := by
  have h1 := fourierMul_tensL (n := n) i (m1 := fun t => (symS h c t : ℂ)) (m2 := fun _ => 1)
    (continuous_ofReal.comp (continuous_symS h P.c_pos)).measurable measurable_const
    (C1 := (√c)⁻¹) (C2 := 1) (fun t => by rw [norm_real]; exact abs_symS_le h P.c_pos t)
    (fun y => by simp) f w
  rw [tens_one_right i, Kinetic.fourierMul_one] at h1
  exact h1

theorem WP_tensL (i : Fin (n+1)) (f : LR) (w : L2 n) :
    WP i V (tensL i f w) = tensL i (WR V f) w := by
  have hm : MemLp (fun x : Pos (n+1) => (V (x i) : ℂ)) ∞ (volume : Measure (Pos (n+1))) :=
    Kinetic.memLp_top_ofReal (P.cont.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable
      fun x => by rw [abs_of_nonneg (P.nonneg _)]; exact P.upper _
  refine Lp.ext ?_
  filter_upwards [Kinetic.mulFn_ae hm (tensL i f w), tensL_ae i f w, tensL_ae i (WR V f) w,
    tens_congr i (Kinetic.mulFn_ae P.memLp f) (ae_eq_refl w)] with x h1 h2 h3 h4
  rw [WP, h1, h2, h3]
  refine Eq.trans ?_ h4.symm
  simp only [tens, smul_eq_mul, spl]; ring

theorem norm_KP_le (i : Fin (n+1)) (h : ℝ) : ‖SP i h c * WP i V * SP i h c‖ ≤ 1/2 := by
  have hc := P.c_pos
  have hv : 0 ≤ v1 := (P.nonneg 0).trans (P.upper 0)
  have h1 : ‖SP i h c‖ ≤ (√c)⁻¹ := Kinetic.norm_fourierMul_le (by positivity)
    (.of_forall fun t => by rw [norm_real]; exact abs_symS_le h hc _)
  have h2 : ‖WP i V‖ ≤ v1 := Kinetic.norm_mulFn_le hv (.of_forall fun t => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]; exact P.upper _)
  calc _ ≤ ‖SP i h c‖ * ‖WP i V‖ * ‖SP i h c‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ (√c)⁻¹ * v1 * (√c)⁻¹ := by gcongr
    _ = v1 / c := by
        have : (√c)⁻¹ * (√c)⁻¹ = c⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc.le]
        rw [mul_right_comm, this]; ring
    _ ≤ _ := by rw [div_le_iff₀ hc]; linarith [P.gap]

/-- **The operator in `n+1` dimensions acts on the first factor.** -/
theorem AP_tensL (i : Fin (n+1)) (h : ℝ) (f : LR) (w : L2 n) :
    AP i h c V (tensL i f w) = tensL i (AR h c V f) w := by
  have uP := isUnit_res (norm_KP_le P i h)
  have uR := isUnit_res (norm_K_le P h)
  set y := Ring.inverse (1 - SR h c * WR V * SR h c) (SR h c f) with hy
  have h1 : SR h c f = (1 - SR h c * WR V * SR h c : LR →L[ℂ] LR) y := by
    have := congrArg (fun L : LR →L[ℂ] LR => L (SR h c f)) (Ring.mul_inverse_cancel _ uR)
    exact this.symm
  have h2 : (1 - SP i h c * WP i V * SP i h c : L2 (n+1) →L[ℂ] L2 (n+1)) (tensL i y w) =
      tensL i (SR h c f) w := by
    rw [h1]
    change tensL i y w - SP i h c (WP i V (SP i h c (tensL i y w))) =
      tensL i (y - SR h c (WR V (SR h c y))) w
    rw [SP_tensL P, WP_tensL P, SP_tensL P, ← tensB_apply, ← tensB_apply, ← tensB_apply, map_sub]
    rfl
  have h3 : Ring.inverse (1 - SP i h c * WP i V * SP i h c) (tensL i (SR h c f) w) =
      tensL i y w := by
    rw [← h2]
    exact congrArg (fun L : L2 (n+1) →L[ℂ] L2 (n+1) => L (tensL i y w))
      (Ring.inverse_mul_cancel _ uP)
  change SP i h c (Ring.inverse (1 - SP i h c * WP i V * SP i h c) (SP i h c (tensL i f w))) =
    tensL i (SR h c y) w
  rw [SP_tensL P, h3, SP_tensL P]

end Dim

end NextOrder.Fourth.OV
