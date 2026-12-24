module

public import NextOrder.Fourth.OneVariable.KernelVector
public import NextOrder.Fourth.OneVariable.Contour
public import NextOrder.Assembly.Calculus

/-!
# The resolvent on the line

`AR h c V = (-h²∂² - V + c)⁻¹` on `L²(ℝ)`, for a bounded continuous `V ≥ 0` and `c ≥ 2 sup V`
(`PotR V v1 c`), and the vectors `eR h c V x = (-h²∂² - V + c)⁻¹δ_x`, with `(AR u)(x) = ⟨eR x, u⟩`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform NextOrder.Asm
open Kinetic (fourierMul mulFn)
open scoped InnerProductSpace ComplexConjugate Real ENNReal SchwartzMap Laplacian ContDiff

namespace NextOrder.Fourth.OV

section Algebra

theorem slice_ring {R : Type*} [Ring R] [Algebra ℂ R] {A A0 W B q M : R} {ζ : ℂ}
    (hA : A = A0 + A * W * A0) (hB : B = (1 + ζ • B) * A) (hM : M = q - ζ • 1 - W) :
    (1 + ζ • B) * ((1 + A * W) * (1 + A0 * M)) = 1 + B * q := by
  have h1 : (1 + A * W) * (1 + A0 * M) = 1 + A * q - ζ • A := by
    calc (1 + A * W) * (1 + A0 * M) = 1 + A * W + (A0 + A * W * A0) * M := by noncomm_ring
      _ = 1 + A * W + A * (q - ζ • 1 - W) := by rw [← hA, ← hM]
      _ = 1 + A * q - ζ • (A * 1) := by rw [mul_sub, mul_sub, mul_smul_comm]; abel
      _ = _ := by rw [mul_one]
  rw [h1]
  calc (1 + ζ • B) * (1 + A * q - ζ • A) =
        (1 + ζ • B) + ((1 + ζ • B) * A) * q - ζ • ((1 + ζ • B) * A) := by
          rw [mul_sub, mul_add, mul_one, mul_smul_comm, mul_assoc]
    _ = _ := by rw [← hB]; abel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem slice_vec {A A0 W B q M : E →L[ℂ] E} {ζ : ℂ} (hA : A = A0 + A * W * A0)
    (hB : B = (1 + ζ • B) * A) (hM : M = q - ζ • 1 - W) {g e0 : E} (hg : g + A0 (M g) = e0) :
    (1 + B * q) g = (1 + ζ • B) ((1 + A * W) e0) := by
  rw [← slice_ring hA hB hM, ← hg]; rfl

omit [CompleteSpace E] in
theorem apply_of_eq {A A0 W : E →L[ℂ] E} (h : A = A0 + A0 * W * A) (u : E) :
    A u = A0 ((1 + W * A) u) := by
  conv_lhs => rw [h]
  change A0 u + A0 (W (A u)) = A0 (u + W (A u))
  rw [map_add]

theorem inner_one_add {A W : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hW : IsSelfAdjoint W) (e u : E) :
    ⟪(1 + A * W) e, u⟫_ℂ = ⟪e, (1 + W * A) u⟫_ℂ := by
  rw [inner_one_add_mul, hA.star_eq, hW.star_eq]

end Algebra

/-- The symbol of `(-h²∂² + c)^{-1/2}`. -/
def symS (h c t : ℝ) : ℝ := (√((2*π*h*t)^2 + c))⁻¹

theorem symS_mul (h : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) : symS h c t * symS h c t = a0 h c t := by
  rw [symS, a0, ← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem abs_symS_le (h : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) : |symS h c t| ≤ (√c)⁻¹ := by
  rw [symS, abs_of_nonneg (by positivity)]
  exact inv_anti₀ (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2*π*h*t)]))

theorem continuous_symS (h : ℝ) {c : ℝ} (hc : 0 < c) : Continuous (symS h c) := by
  unfold symS
  exact (by fun_prop : Continuous fun t : ℝ => √((2*π*h*t)^2 + c)).inv₀ fun t =>
    (Real.sqrt_pos.2 (by positivity)).ne'

/-- `(-h²∂² + c)^{-1/2}` on `L²(ℝ)`. -/
def SR (h c : ℝ) : LR →L[ℂ] LR := fourierMul fun t => (symS h c t : ℂ)

/-- Multiplication by `V` on `L²(ℝ)`. -/
def WR (V : ℝ → ℝ) : LR →L[ℂ] LR := mulFn fun t => (V t : ℂ)

/-- `(-h²∂² - V + c)⁻¹` on `L²(ℝ)`. -/
def AR (h c : ℝ) (V : ℝ → ℝ) : LR →L[ℂ] LR := resA (SR h c) (WR V)

/-- `(-h²∂² - V + c)⁻¹ δ_x`. -/
def eR (h c : ℝ) (V : ℝ → ℝ) (x : ℝ) : LR :=
  (1 + AR h c V * WR V) (Kinetic.shift x (symL fun t => (a0 h c t : ℂ)))

section Line
variable {h c : ℝ} {V : ℝ → ℝ} {v1 : ℝ}

/-- The standing assumptions on `V` and `c`. -/
structure PotR (V : ℝ → ℝ) (v1 c : ℝ) : Prop where
  cont : Continuous V
  nonneg : ∀ x, 0 ≤ V x
  upper : ∀ x, V x ≤ v1
  c_pos : 0 < c
  gap : 2 * v1 ≤ c

variable (P : PotR V v1 c)
include P

theorem PotR.memLp : MemLp (fun t => (V t : ℂ)) ∞ (volume : Measure ℝ) :=
  Kinetic.memLp_top_ofReal P.cont.measurable fun x => by
    rw [abs_of_nonneg (P.nonneg x)]; exact P.upper x

theorem SR_mul_SR (h : ℝ) : SR h c * SR h c = fourierMul fun t => (a0 h c t : ℂ) := by
  have h1 : MemLp (fun t => (symS h c t : ℂ)) ∞ (volume : Measure ℝ) :=
    Kinetic.memLp_top_ofReal (continuous_symS h P.c_pos).measurable (abs_symS_le h P.c_pos)
  rw [SR, ← Kinetic.fourierMul_mul h1 h1]
  congr 1; funext t
  rw [← ofReal_mul, symS_mul h P.c_pos]

theorem norm_K_le (h : ℝ) : ‖SR h c * WR V * SR h c‖ ≤ 1/2 := by
  have hc := P.c_pos
  have hv : 0 ≤ v1 := (P.nonneg 0).trans (P.upper 0)
  have h1 : ‖SR h c‖ ≤ (√c)⁻¹ := Kinetic.norm_fourierMul_le (by positivity)
    (.of_forall fun t => by rw [norm_real]; exact abs_symS_le h hc t)
  have h2 : ‖WR V‖ ≤ v1 := Kinetic.norm_mulFn_le hv
    (.of_forall fun t => by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg t)]; exact P.upper t)
  calc _ ≤ ‖SR h c‖ * ‖WR V‖ * ‖SR h c‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ (√c)⁻¹ * v1 * (√c)⁻¹ := by gcongr
    _ = v1 / c := by
        have : (√c)⁻¹ * (√c)⁻¹ = c⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc.le]
        rw [mul_right_comm, this]; ring
    _ ≤ _ := by rw [div_le_iff₀ hc]; linarith [P.gap]

omit P in
theorem isSelfAdjoint_AR (h c : ℝ) (V : ℝ → ℝ) : IsSelfAdjoint (AR h c V) :=
  isSelfAdjoint_resA (Kinetic.isSelfAdjoint_fourierMul _) (Kinetic.isSelfAdjoint_mulFn _)

/-- `A ≥ 0` and `‖A‖ ≤ (c - r/2)⁻¹` for `sup V ≤ r/2 < c`. -/
theorem AR_bounds (h : ℝ) {r : ℝ} (hr : 2 * v1 ≤ r) (hc' : r < 2 * c) :
    (∀ w, 0 ≤ (⟪w, AR h c V w⟫_ℂ).re) ∧ ‖AR h c V‖ ≤ (c - r/2)⁻¹ := by
  have hc := P.c_pos
  have hv : v1 ≤ r/2 := by linarith
  have hSc (y : LR) : c * ‖SR h c y‖^2 ≤ ‖y‖^2 := by
    have h1 : ‖SR h c‖ ≤ (√c)⁻¹ := Kinetic.norm_fourierMul_le (by positivity)
      (.of_forall fun t => by rw [norm_real]; exact abs_symS_le h hc t)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ h1 y) 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hc.le] at h2
    calc _ ≤ c * (c⁻¹ * ‖y‖^2) := by gcongr
      _ = _ := by field_simp
  have hWv (y : LR) : (⟪y, WR V y⟫_ℂ).re ≤ (r/2) * ‖y‖^2 := by
    have h2 : ‖WR V‖ ≤ r/2 := Kinetic.norm_mulFn_le ((P.nonneg 0).trans ((P.upper 0).trans hv))
      (.of_forall fun t => by
        rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg t)]; exact (P.upper t).trans hv)
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := ContinuousLinearMap.le_of_opNorm_le _ h2 y
    nlinarith [norm_nonneg y]
  exact resA_bounds (Kinetic.isSelfAdjoint_fourierMul _) (norm_K_le P h)
    (by linarith : r/2 < c) hSc hWv

/-- The spectral condition, for a circle of radius `r ≥ 2 sup V`. -/
theorem specIn_AR (h : ℝ) {r : ℝ} (hr : 2 * v1 ≤ r) (hc' : r < 2 * c) :
    SpecIn (AR h c V) r c := by
  obtain ⟨h1, h2⟩ := AR_bounds P h hr hc'
  intro a ha
  refine ⟨le_of_mem_spectrum (isSelfAdjoint_AR h c V)
    (fun f => by rw [zero_mul]; exact h1 f) a ha, ?_⟩
  have h3 : a ≤ (c - r/2)⁻¹ := (le_abs_self a).trans ((spectrum.norm_le_norm_of_mem ha).trans h2)
  have h4 : 0 < c - r/2 := by linarith
  calc a * (c - r/2) ≤ (c - r/2)⁻¹ * (c - r/2) := by gcongr
    _ = 1 := inv_mul_cancel₀ h4.ne'

/-- **Point evaluation**: `(Au)(x) = ⟨e_x, u⟩`. -/
theorem AR_ae (hh : 0 < h) (u : LR) :
    AR h c V u =ᵐ[volume] fun x => ⟪eR h c V x, u⟫_ℂ := by
  have hc := P.c_pos
  have h1 := resA_eq (norm_K_le P h)
  rw [SR_mul_SR P h] at h1
  have e1 : AR h c V u = fourierMul (fun t => (a0 h c t : ℂ)) ((1 + WR V * AR h c V) u) :=
    apply_of_eq h1 u
  rw [e1]
  refine (fourierMul_ae_eq_shift (memLp_two_a0 hh hc) (memLp_top_a0 hc) _).trans
    (.of_forall fun x => ?_)
  exact (inner_one_add (isSelfAdjoint_AR h c V) (Kinetic.isSelfAdjoint_mulFn _) _ u).symm

omit P in
theorem continuous_eR (h c : ℝ) (V : ℝ → ℝ) : Continuous (eR h c V) :=
  (1 + AR h c V * WR V).continuous.comp (Kinetic.continuous_shift _)

/-- What is needed of the approximate diagonal at one `z`. -/
structure Appr (h β c' C : ℝ) (V : ℝ → ℝ) (z : ℂ) (γ γ1 γ2 q : ℝ → ℂ) : Prop where
  dat : Dat h β c' C γ γ1 γ2
  cont : Continuous q
  bdd : ∃ K, ∀ x, ‖q x‖ ≤ K
  eq : ∀ x, QN h γ γ1 γ2 x = -(V x : ℂ) - z + q x

omit P in
theorem Appr.conj {β c' C : ℝ} {z : ℂ} {γ γ1 γ2 q : ℝ → ℂ} (H : Appr h β c' C V z γ γ1 γ2 q) :
    Appr h β c' C V (conj z) (fun x => conj (γ x)) (fun x => conj (γ1 x)) (fun x => conj (γ2 x))
      (fun x => conj (q x)) where
  dat := H.dat.conjD
  cont := continuous_conj.comp H.cont
  bdd := by obtain ⟨K, hK⟩ := H.bdd; exact ⟨K, fun x => by rw [norm_conj]; exact hK x⟩
  eq x := by rw [Dat.QN_conj, H.eq]; simp

omit P in
theorem Appr.memLp {β c' C : ℝ} {z : ℂ} {γ γ1 γ2 q : ℝ → ℂ} (H : Appr h β c' C V z γ γ1 γ2 q) :
    MemLp q ∞ (volume : Measure ℝ) := by
  obtain ⟨K, hK⟩ := H.bdd
  exact memLp_top_of_bound H.cont.aestronglyMeasurable K (.of_forall hK)

/-- The equation of the slice. -/
theorem Appr.slice_eq {β c' C r : ℝ} {z : ℂ} {γ γ1 γ2 q : ℝ → ℂ} (H : Appr h β c' C V z γ γ1 γ2 q)
    (hr : 0 < r) (hsp : SpecIn (AR h c V) r c) (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) (x : ℝ) :
    (1 + resB (AR h c V) c z * mulFn q : LR →L[ℂ] LR) (H.dat.vec x) =
      (1 + (z + c) • resB (AR h c V) c z : LR →L[ℂ] LR) (eR h c V x) := by
  have hc := P.c_pos
  have hAs := isSelfAdjoint_AR h c V
  have hA := resA_eq' (norm_K_le P h)
  rw [SR_mul_SR P h] at hA
  have hB : resB (AR h c V) c z = (1 + (z + c) • resB (AR h c V) c z) * AR h c V := by
    have hzc : ‖conj z + r‖ = r := by
      have e : conj z + (r:ℂ) = conj (z + r) := by simp
      rw [e, norm_conj, hz]
    have h1 := congrArg star (resB_eq hr hAs hsp hzc (by simpa using hz0))
    rw [star_resB _ hAs, conj_conj] at h1
    conv_lhs => rw [h1]
    rw [star_mul, hAs.star_eq, star_add, star_one, star_smul, star_resB _ hAs, conj_conj]
    congr 3
    simp
  have m1 : MemLp (fun _ : ℝ => (z + c : ℂ)) ∞ (volume : Measure ℝ) := memLp_top_const _
  have hM : mulFn (fun x => q x - (z + c) - (V x : ℂ)) =
      (mulFn q - (z + c) • 1 - WR V : LR →L[ℂ] LR) := by
    have m2 : MemLp (fun x => q x - (z + c)) ∞ (volume : Measure ℝ) := H.memLp.sub m1
    rw [Kinetic.mulFn_sub m2 P.memLp, Kinetic.mulFn_sub H.memLp m1, Kinetic.mulFn_const, WR]
  refine slice_vec hA hB hM ?_
  obtain ⟨K, hK⟩ := H.bdd
  have cm : Continuous fun x => q x - (z + c) - (V x : ℂ) :=
    (H.cont.sub continuous_const).sub (continuous_ofReal.comp P.cont)
  refine H.dat.vec_eq hc cm
    ⟨K + ‖z + c‖ + v1, fun x => ?_⟩ (fun x => ?_) x
  · refine (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (hK x) le_rfl)) ?_)
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg x)]; exact P.upper x
  · rw [H.eq]; ring

/-- **The slice for one `z`.** -/
theorem Appr.slice {β c' C r : ℝ} {z : ℂ} {γ γ1 γ2 q : ℝ → ℂ} (H : Appr h β c' C V z γ γ1 γ2 q)
    (hr : 0 < r) (hsp : SpecIn (AR h c V) r c) (hz : ‖z + r‖ = r) (hz0 : z ≠ 0) :
    Slice (AR h c V) (eR h c V) (z + c) (resB (AR h c V) c z) (mulFn q) (ker h γ) H.dat.vec
      H.conj.dat.vec where
  res := resB_eq hr (isSelfAdjoint_AR h c V) hsp hz hz0
  eq := H.slice_eq P hr hsp hz hz0
  eq' y := by
    have hzc : ‖conj z + r‖ = r := by
      have e : conj z + (r:ℂ) = conj (z + r) := by simp
      rw [e, norm_conj, hz]
    have h1 := H.conj.slice_eq P hr hsp hzc (by simpa using hz0) y
    rw [star_resB _ (isSelfAdjoint_AR h c V)]
    have h2 : star (mulFn q : LR →L[ℂ] LR) = mulFn fun x => conj (q x) := by
      rw [ContinuousLinearMap.star_eq_adjoint, Kinetic.adjoint_mulFn]
    have h3 : star (z + c : ℂ) = conj z + c := by simp
    rw [h2, h3]; exact h1
  coe x := (H.dat.memLp_ker x).coeFn_toLp
  cont x := H.dat.continuous_ker x
  cont' := H.conj.dat.continuous_vec

end Line

end NextOrder.Fourth.OV
