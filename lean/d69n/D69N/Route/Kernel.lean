/-
D69N formalization, node K1 (`K1_KernelExists`): existence of a smeared Coulomb kernel, that is, a
positive semidefinite radial function on `ℝ³` equal to `1/|x|` for `|x| ≥ s`, at most `1/|x|`
everywhere and at most `c₀/s`.  Proved here, without other nodes.
-/
module

public import D69N.Route.Statements
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# K1: the smeared Coulomb kernel

For `r ≥ 0` and `x ∈ ℝ³` put

`F(r, x) = ∫ max(|x - z|, |z|, r)⁻⁴ dz`.

This is `4 ∫_r^∞ t⁻⁵ vol(B(x,t) ∩ B(0,t)) dt` with the `t`-integration carried out, so it is the
kernel of the written proof up to a factor; neither the volume of a lens nor an integral over `t` is
needed.  The facts used are:

* `F(λr, λx) = λ⁻¹ F(r, x)` for `λ > 0`, and `F(r, x)` depends on `x` only through `|x|`;
* `max(|x - z|, |z|) ≥ |x|/2`, so `F(r, x) = F(|x|/2, x) = a/|x|` for `|x| ≥ 2r`, with the number
  `a = F(1/2, e) > 0`, `|e| = 1`; and `F(r, x) ≤ F(|x|/2, x)` for `|x| ≤ 2r`;
* `F(r, x) ≤ F(r, 0) = F(1, 0)/r`;
* after a translation, `F(r, x_i - x_j) = ∫ min(h_i(z), h_j(z)) dz`,
  `h_i(z) = max(|x_i - z|, r)⁻⁴`, and the matrix `min(h_i, h_j)` is positive semidefinite, because
  `min(h, h') = ∫_0^∞ 1{u < h} 1{u < h'} du`.

The kernel is `w_s(x) = F(s/2, x)/a`, with `c₀ = 2 F(1, 0)/a`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace K1

/-! ## The integrand -/

/-- The integrand `max(|x - z|, |z|, r)⁻⁴`. -/
noncomputable def integrand (r : ℝ) (x z : E3) : ℝ := ((max (max ‖x - z‖ ‖z‖) r) ^ 4)⁻¹

/-- The integral `F(r, x) = ∫ max(|x - z|, |z|, r)⁻⁴ dz`. -/
noncomputable def F (r : ℝ) (x : E3) : ℝ := ∫ z, integrand r x z

theorem integrand_nonneg (r : ℝ) (x z : E3) : 0 ≤ integrand r x z := by
  unfold integrand; positivity

theorem integrand_pos {r : ℝ} (hr : 0 < r) (x z : E3) : 0 < integrand r x z := by
  have : 0 < max (max ‖x - z‖ ‖z‖) r := lt_of_lt_of_le hr (le_max_right _ _)
  unfold integrand; positivity

/-- The integrand is continuous in `(x, z)`. -/
theorem continuous_integrand {r : ℝ} (hr : 0 < r) :
    Continuous fun p : E3 × E3 => integrand r p.1 p.2 := by
  unfold integrand
  refine Continuous.inv₀ (by fun_prop) fun p => ?_
  have : 0 < max (max ‖p.1 - p.2‖ ‖p.2‖) r := lt_of_lt_of_le hr (le_max_right _ _)
  positivity

/-- The integrand decreases in `r`. -/
theorem integrand_anti {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (x z : E3) :
    integrand r' x z ≤ integrand r x z := by
  have h0 : 0 < max (max ‖x - z‖ ‖z‖) r := lt_of_lt_of_le hr (le_max_right _ _)
  unfold integrand
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le (max_le_max le_rfl h) 4)

/-- The integrand is largest for `x = 0`. -/
theorem integrand_le_zero {r : ℝ} (hr : 0 < r) (x z : E3) :
    integrand r x z ≤ integrand r 0 z := by
  have h0 : 0 < max (max ‖(0 : E3) - z‖ ‖z‖) r := lt_of_lt_of_le hr (le_max_right _ _)
  unfold integrand
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le (max_le_max ?_ le_rfl) 4)
  rw [zero_sub, norm_neg, max_self]
  exact le_max_right _ _

/-- `max(|x - z|, |z|) ≥ |x|/2`: a cut-off below `|x|/2` is not seen. -/
theorem integrand_eq {r : ℝ} {x : E3} (h : r ≤ ‖x‖ / 2) (z : E3) :
    integrand r x z = integrand (‖x‖ / 2) x z := by
  have h1 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
  have h2 : ‖x‖ / 2 ≤ max ‖x - z‖ ‖z‖ := by
    rcases le_total ‖x - z‖ ‖z‖ with h3 | h3
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  unfold integrand
  rw [max_eq_left (h.trans h2), max_eq_left h2]

/-- The integrand is integrable, being at most a multiple of `(1 + |z|)⁻⁴`. -/
theorem integrable_integrand {r : ℝ} (hr : 0 < r) (x : E3) : Integrable (integrand r x) := by
  have hd : (Module.finrank ℝ E3 : ℝ) < ((4 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hi := (integrable_one_add_norm (E := E3) (μ := volume) hd).const_mul ((1 + 1 / r) ^ 4)
  refine hi.mono' ((continuous_integrand hr).comp (by fun_prop :
    Continuous fun z : E3 => (x, z))).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (integrand_nonneg r x z), Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  have hm : 0 < max (max ‖x - z‖ ‖z‖) r := lt_of_lt_of_le hr (le_max_right _ _)
  have h1 : 1 + ‖z‖ ≤ (1 + 1 / r) * max (max ‖x - z‖ ‖z‖) r := by
    have h2 : ‖z‖ ≤ max (max ‖x - z‖ ‖z‖) r := (le_max_right _ _).trans (le_max_left _ _)
    have h3 : 1 ≤ 1 / r * max (max ‖x - z‖ ‖z‖) r := by
      rw [one_div, inv_mul_eq_div, one_le_div hr]
      exact le_max_right _ _
    linarith
  have h4 := pow_le_pow_left₀ (by positivity) h1 4
  unfold integrand
  rw [mul_pow] at h4
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-! ## Scaling and rotation -/

/-- `F(λr, λx) = λ⁻¹ F(r, x)`. -/
theorem F_smul {l : ℝ} (hl : 0 < l) (r : ℝ) (x : E3) : F (l * r) (l • x) = l⁻¹ * F r x := by
  have h1 : ∀ z : E3, integrand (l * r) (l • x) (l • z) = (l ^ 4)⁻¹ * integrand r x z := by
    intro z
    unfold integrand
    rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hl.le, ← mul_max_of_nonneg _ _ hl.le,
      ← mul_max_of_nonneg _ _ hl.le, mul_pow, mul_inv]
  have h2 := Measure.integral_comp_smul (volume : Measure E3) (integrand (l * r) (l • x)) l
  simp only [h1] at h2
  rw [integral_const_mul, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]
    at h2
  unfold F
  have h3 : (l ^ 3)⁻¹ ≠ 0 := by positivity
  refine mul_left_cancel₀ h3 ?_
  rw [← h2]
  field_simp

/-- `F(r, x)` depends on `x` only through its length. -/
theorem F_radial (r : ℝ) {x y : E3} (h : ‖x‖ = ‖y‖) : F r x = F r y := by
  set R := (ℝ ∙ (x - y))ᗮ.reflection with hR
  have hxy : R x = y := Submodule.reflection_sub h
  have h1 : ∀ z : E3, integrand r y (R z) = integrand r x z := by
    intro z
    unfold integrand
    rw [← hxy, ← map_sub, R.norm_map, R.norm_map]
  have h2 := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (integrand r y)
  unfold F
  rw [← h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (h1 z).symm)

/-- A unit vector of `ℝ³`. -/
noncomputable def unitVec : E3 := EuclideanSpace.single 0 1

theorem norm_unitVec : ‖unitVec‖ = 1 := by simp [unitVec]

/-- The normalisation constant `a = F(1/2, e)`. -/
noncomputable def a : ℝ := F (1 / 2) unitVec

theorem F_pos {r : ℝ} (hr : 0 < r) (x : E3) : 0 < F r x := by
  unfold F
  rw [integral_pos_iff_support_of_nonneg (integrand_nonneg r x) (integrable_integrand hr x)]
  have : Function.support (integrand r x) = Set.univ :=
    Set.eq_univ_of_forall fun z => (integrand_pos hr x z).ne'
  rw [this]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

theorem a_pos : 0 < a := F_pos (by norm_num) _

/-- `F(|x|/2, x) = a/|x|`: the Coulomb kernel. -/
theorem F_half {x : E3} (hx : x ≠ 0) : F (‖x‖ / 2) x = a / ‖x‖ := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : F (‖x‖ / 2) x = F (‖x‖ * (1 / 2)) (‖x‖ • unitVec) := by
    rw [mul_one_div]
    exact F_radial _ (by rw [norm_smul, norm_unitVec, norm_norm, mul_one])
  rw [h1, F_smul h0, a, inv_mul_eq_div]

theorem F_eq {r : ℝ} {x : E3} (hx : x ≠ 0) (h : r ≤ ‖x‖ / 2) : F r x = a / ‖x‖ := by
  rw [← F_half hx]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => integrand_eq h z)

theorem F_le {r : ℝ} (hr : 0 < r) {x : E3} (hx : x ≠ 0) : F r x ≤ a / ‖x‖ := by
  rcases le_total r (‖x‖ / 2) with h | h
  · exact (F_eq hx h).le
  · have h0 : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.2 hx)
    rw [← F_half hx]
    exact integral_mono (integrable_integrand hr x) (integrable_integrand h0 x)
      fun z => integrand_anti h0 h x z

theorem F_le_const {r : ℝ} (hr : 0 < r) (x : E3) : F r x ≤ F 1 0 / r := by
  have h1 : F r x ≤ F r 0 := integral_mono (integrable_integrand hr x) (integrable_integrand hr 0)
    fun z => integrand_le_zero hr x z
  have h2 := F_smul hr 1 0
  rw [mul_one, smul_zero, inv_mul_eq_div] at h2
  rwa [h2] at h1

theorem measurable_F {r : ℝ} (hr : 0 < r) : Measurable (F r) :=
  ((continuous_integrand hr).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ## Positivity -/

/-- The matrix `min(h_i, h_j)`, `h_i ≥ 0`, is positive semidefinite. -/
theorem sum_min_nonneg {n : ℕ} (q h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) :
    0 ≤ ∑ i, ∑ j, q i * q j * min (h i) (h j) := by
  let f : Fin n → ℝ → ℝ := fun i => (Set.Ioc 0 (h i)).indicator fun _ => 1
  have hmul : ∀ i j u, f i u * f j u = (Set.Ioc 0 (min (h i) (h j))).indicator (fun _ => 1) u := by
    intro i j u
    simp only [f, Set.indicator_apply, Set.mem_Ioc, le_min_iff]
    split_ifs <;> first | tauto | simp
  have hint : ∀ i j, Integrable fun u => q i * q j * (f i u * f j u) := by
    intro i j
    simp only [hmul]
    exact ((integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (by simp))).const_mul _
  have hval : ∀ i j, ∫ u, f i u * f j u = min (h i) (h j) := by
    intro i j
    simp only [hmul]
    rw [integral_indicator measurableSet_Ioc, setIntegral_const]
    simp [le_min (hh i) (hh j)]
  have hsum : ∑ i, ∑ j, q i * q j * min (h i) (h j) = ∫ u, (∑ i, q i * f i u) ^ 2 := by
    simp_rw [← hval, ← integral_const_mul]
    simp_rw [← integral_finsetSum _ fun j _ => hint _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  exact integral_nonneg fun u => sq_nonneg _

/-- The function `h(x, z) = max(|x - z|, r)⁻⁴`. -/
noncomputable def half (r : ℝ) (x z : E3) : ℝ := ((max ‖x - z‖ r) ^ 4)⁻¹

/-- After a translation the integrand of `F(r, x - y)` is a minimum. -/
theorem integrand_sub {r : ℝ} (hr : 0 < r) (x y z : E3) :
    integrand r (x - y) (z - y) = min (half r x z) (half r y z) := by
  have h0 : ∀ v : E3, 0 < max ‖v - z‖ r := fun v => lt_of_lt_of_le hr (le_max_right _ _)
  have key : ∀ u v : E3, ‖u - z‖ ≤ ‖v - z‖ → half r v z ≤ half r u z := fun u v h =>
    inv_anti₀ (pow_pos (h0 u) 4) (pow_le_pow_left₀ (h0 u).le (max_le_max h le_rfl) 4)
  unfold integrand
  rw [sub_sub_sub_cancel_right, norm_sub_rev z y]
  rcases le_total ‖x - z‖ ‖y - z‖ with h | h
  · rw [max_eq_right h, min_eq_right (key x y h), half]
  · rw [max_eq_left h, min_eq_left (key y x h), half]

/-- `F(r, x - y) = ∫ min(h(x, z), h(y, z)) dz`. -/
theorem F_sub {r : ℝ} (hr : 0 < r) (x y : E3) :
    F r (x - y) = ∫ z, min (half r x z) (half r y z) := by
  unfold F
  rw [← integral_sub_right_eq_self _ y]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => integrand_sub hr x y z)

theorem integrable_min {r : ℝ} (hr : 0 < r) (x y : E3) :
    Integrable fun z => min (half r x z) (half r y z) := by
  have h := (integrable_integrand hr (x - y)).comp_sub_right y
  simpa only [integrand_sub hr] using h

/-- `F(r, ·)` is a positive semidefinite kernel. -/
theorem F_posDef {r : ℝ} (hr : 0 < r) (n : ℕ) (q : Fin n → ℝ) (x : Fin n → E3) :
    0 ≤ ∑ i, ∑ j, q i * q j * F r (x i - x j) := by
  have hint : ∀ i j, Integrable fun z => q i * q j * min (half r (x i) z) (half r (x j) z) :=
    fun i j => (integrable_min hr (x i) (x j)).const_mul _
  simp_rw [F_sub hr, ← integral_const_mul]
  simp_rw [← integral_finsetSum _ fun j _ => hint _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  exact integral_nonneg fun z => sum_min_nonneg q (fun i => half r (x i) z)
    fun i => by unfold half; positivity

end K1

/-- The smeared Coulomb kernel
`w_s(x) = a⁻¹ ∫ max(|x - z|, |z|, s/2)⁻⁴ dz`, `a = ∫ max(|e - z|, |z|)⁻⁴ dz`, `|e| = 1`. -/
noncomputable def smearedCoulomb (s : ℝ) (x : E3) : ℝ := K1.F (s / 2) x / K1.a

/-- The constant `c₀ = (2/a) ∫ max(|z|, 1)⁻⁴ dz` of the smeared Coulomb kernel. -/
noncomputable def smearedCoulombConst : ℝ := 2 * K1.F 1 0 / K1.a

theorem smearedCoulombConst_pos : 0 < smearedCoulombConst :=
  div_pos (mul_pos two_pos (K1.F_pos one_pos 0)) K1.a_pos

/-- `w_s(x)` depends on `x` only through `|x|`. -/
theorem smearedCoulomb_radial (s : ℝ) {x y : E3} (h : ‖x‖ = ‖y‖) :
    smearedCoulomb s x = smearedCoulomb s y := by
  unfold smearedCoulomb
  rw [K1.F_radial _ h]

/-- `w_s` is a positive semidefinite kernel, equal to `1/|x|` for `|x| ≥ s`, at most `1/|x|`
everywhere and at most `c₀/s`. -/
theorem isKernel_smearedCoulomb {s : ℝ} (hs : 0 < s) :
    IsKernel smearedCoulombConst s (smearedCoulomb s) where
  meas := (K1.measurable_F (half_pos hs)).div_const _
  nonneg x := (div_pos (K1.F_pos (half_pos hs) x) K1.a_pos).le
  even x := smearedCoulomb_radial s (norm_neg x)
  eq_coulomb x hx := by
    have h0 : x ≠ 0 := norm_pos_iff.1 (hs.trans_le hx)
    have ha := K1.a_pos.ne'
    unfold smearedCoulomb
    rw [K1.F_eq h0 (by linarith)]
    field_simp
  le_coulomb x hx := by
    unfold smearedCoulomb
    rw [div_le_iff₀ K1.a_pos, one_div_mul_eq_div]
    exact K1.F_le (half_pos hs) hx
  le_const x := by
    have ha := K1.a_pos.ne'
    have h := K1.F_le_const (half_pos hs) x
    unfold smearedCoulomb smearedCoulombConst
    rw [div_le_iff₀ K1.a_pos]
    refine h.trans_eq ?_
    field_simp
  posDef n q x := by
    have h := div_nonneg (K1.F_posDef (half_pos hs) n q x) K1.a_pos.le
    simpa only [smearedCoulomb, Finset.sum_div, mul_div_assoc] using h

/-- **K1, the kernel.**  There is an absolute constant `c₀` such that for every `s > 0` there is a
positive semidefinite kernel `w` on `ℝ³` with `w(x) = 1/|x|` for `|x| ≥ s`, `w(x) ≤ 1/|x|` for
`x ≠ 0` and `0 ≤ w ≤ c₀/s`. -/
theorem K1_KernelExists_holds : K1_KernelExists :=
  ⟨smearedCoulombConst, smearedCoulombConst_pos, fun s hs =>
    ⟨smearedCoulomb s, isKernel_smearedCoulomb hs⟩⟩

end D69N
