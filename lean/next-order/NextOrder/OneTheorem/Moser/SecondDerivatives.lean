module

public import NextOrder.OneTheorem.Moser.Hardy
public import NextOrder.OneTheorem.Stub.B5

/-!
# Second derivatives in `L²`; the weighted bounds (Lemma 14)

Node N17; `notes/onetheorem/PROOF.md`, Section 9, and `LEAN-ROUTE.md`, formula (F1.1).

* `F1.second_identity`: the pointwise form of (F1.1),
  `ω ∑ (∂_{ij}z)² = ω (Δz)² + (∇ω·∇z) Δz - ∑ ∂_jω ∂_iz ∂_{ij}z + div V`;
* `F1.second_le`: `∫ ω|D²z|² ≤ C (∫ a|∇z|² + ∫ r² s²/a)` with the weight `ω = a s²`, if `a` and `ω`
  vary slowly on the scale `s`. This is a global identity on the torus: no covering by balls;
* `F1.weights`: the identities between the weights `a`, `M^{ups}`, `s = j M^δ`;
* `weighted_bounds`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F1

/-! ## Partial derivatives of second order -/

theorem pd_pd {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (i j : Fin d) (x : Pos d) :
    pd i (pd j U) x = fderiv ℝ (fderiv ℝ U) x (eb i) (eb j) := by
  have h1 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x :=
    ((hU.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (pd j U) _ x := h1.clm_apply (hasFDerivAt_const (eb j) x)
  rw [pd, h2.fderiv]
  simp

theorem pd_comm {U : Pos d → ℝ} (hU : ContDiff ℝ ∞ U) (i j : Fin d) :
    pd i (pd j U) = pd j (pd i U) := by
  funext x
  rw [pd_pd hU, pd_pd hU]
  exact (hU.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem pd_sum {f : Fin d → Pos d → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (j : Fin d) (x : Pos d) :
    pd j (fun y => ∑ i, f i y) x = ∑ i, pd j (f i) x := by
  simp only [pd]
  rw [fderiv_fun_sum fun i _ => ((hf i).differentiable (by simp)) x]
  simp

theorem pd_sub {u v : Pos d → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Fin d)
    (x : Pos d) : pd j (fun y => u y - v y) x = pd j u x - pd j v x := by
  have h : HasFDerivAt (fun y => u y - v y) _ x :=
    ((hu.differentiable (by simp)) x).hasFDerivAt.sub ((hv.differentiable (by simp)) x).hasFDerivAt
  rw [pd, h.fderiv]
  rfl

theorem sum_pd_sq (z : Pos d → ℝ) (x : Pos d) : ∑ i, pd i z x ^ 2 = ‖fderiv ℝ z x‖ ^ 2 := by
  rw [← norm_grad, ← Op.Cell.sum_pd_sq]

/-- `∑_{ij} (∂_j∂_i z)²`. -/
noncomputable def hess2 (z : Pos d → ℝ) (x : Pos d) : ℝ := ∑ i, ∑ j, pd j (pd i z) x ^ 2

/-- The vector field in the pointwise form of (F1.1). -/
noncomputable def fieldV (om z : Pos d → ℝ) (j : Fin d) (x : Pos d) : ℝ :=
  (∑ i, om x * pd i z x * pd j (pd i z) x) - om x * pd j z x * lapl z x

theorem smooth_fieldV {om z : Pos d → ℝ} (hom : ContDiff ℝ ∞ om) (hz : ContDiff ℝ ∞ z)
    (j : Fin d) : ContDiff ℝ ∞ (fieldV om z j) :=
  (ContDiff.sum fun i _ => (hom.mul (smooth_pd hz i)).mul (smooth_pd (smooth_pd hz i) j)).sub
    ((hom.mul (smooth_pd hz j)).mul (smooth_lapl hz))

theorem per_fieldV {ℓ : ℝ} {om z : Pos d → ℝ} (hom : Geom.Invariant om (.periodic ℓ))
    (hz : Geom.Invariant z (.periodic ℓ)) (j : Fin d) :
    Geom.Invariant (fieldV om z j) (.periodic ℓ) := fun k x => by
  have h1 : ∀ i, pd i z (x + latticeVec ℓ k) = pd i z x := fun i => per_pd hz i k x
  have h2 : ∀ i, pd j (pd i z) (x + latticeVec ℓ k) = pd j (pd i z) x :=
    fun i => per_pd (per_pd hz i) j k x
  simp only [fieldV, hom k x, h1, h2, per_lapl hz k x]

/-- **The pointwise form of (F1.1).** -/
theorem second_identity {om z : Pos d → ℝ} (hom : ContDiff ℝ ∞ om) (hz : ContDiff ℝ ∞ z)
    (x : Pos d) : om x * hess2 z x = om x * lapl z x ^ 2 +
      (∑ i, pd i om x * pd i z x) * lapl z x -
      (∑ i, ∑ j, pd j om x * pd i z x * pd j (pd i z) x) + ∑ j, pd j (fieldV om z j) x := by
  have h1 : ∀ j, pd j (fieldV om z j) x =
      (∑ i, (pd j om x * pd i z x * pd j (pd i z) x + om x * pd j (pd i z) x ^ 2 +
        om x * pd i z x * pd i (pd j (pd j z)) x)) -
      (pd j om x * pd j z x * lapl z x + om x * pd j (pd j z) x * lapl z x +
        om x * pd j z x * pd j (lapl z) x) := fun j => by
    have s1 : ∀ i, ContDiff ℝ ∞ fun y => om y * pd i z y * pd j (pd i z) y := fun i =>
      (hom.mul (smooth_pd hz i)).mul (smooth_pd (smooth_pd hz i) j)
    have s2 : ContDiff ℝ ∞ fun y => om y * pd j z y * lapl z y :=
      (hom.mul (smooth_pd hz j)).mul (smooth_lapl hz)
    unfold fieldV
    rw [pd_sub (ContDiff.sum fun i _ => s1 i) s2, pd_sum s1,
      pd_mul (hom.mul (smooth_pd hz j)) (smooth_lapl hz), pd_mul hom (smooth_pd hz j)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_mul (hom.mul (smooth_pd hz i)) (smooth_pd (smooth_pd hz i) j),
        pd_mul hom (smooth_pd hz i), pd_comm hz j i, pd_comm (smooth_pd hz j) j i]
      ring
    · ring
  have h2 : ∀ i, pd i (lapl z) x = ∑ j, pd i (pd j (pd j z)) x := fun i =>
    pd_sum (fun j => smooth_pd (smooth_pd hz j) j) i x
  have h3 : ∑ j, ∑ i, om x * pd i z x * pd i (pd j (pd j z)) x =
      ∑ i, om x * pd i z x * pd i (lapl z) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [h2, Finset.mul_sum]
  have h4 : om x * lapl z x ^ 2 = ∑ j, om x * pd j (pd j z) x * lapl z x := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sq, ← mul_assoc]; rfl
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3]
  rw [← h4, Finset.sum_mul, hess2, Finset.mul_sum, Finset.sum_comm (f := fun j i =>
    pd j om x * pd i z x * pd j (pd i z) x), Finset.sum_comm (f := fun j i =>
    om x * pd j (pd i z) x ^ 2)]
  simp only [Finset.mul_sum]
  ring

theorem abs_dot_le (u v : Pos d → ℝ) (x : Pos d) :
    (∑ i, pd i u x * pd i v x) ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 * ‖fderiv ℝ v x‖ ^ 2 := by
  rw [← sum_pd_sq, ← sum_pd_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The bound for `ω|D²z|²` at one point, up to a divergence. -/
theorem second_pointwise {a om z r : Pos d → ℝ} {s C : ℝ} (ha : ContDiff ℝ ∞ a)
    (hom : ContDiff ℝ ∞ om) (hz : ContDiff ℝ ∞ z) (x : Pos d) (ha0 : 0 < a x) (hs : 0 < s)
    (ho : om x = a x * s ^ 2) (hda : ‖fderiv ℝ a x‖ ≤ C * s⁻¹ * a x)
    (hdo : ‖fderiv ℝ om x‖ ≤ C * s⁻¹ * om x)
    (heq : ∑ i, pd i (fun y => a y * pd i z y) x = r x) :
    om x * hess2 z x ≤ 6 * (r x ^ 2 * (s ^ 2 / a x)) + 8 * C ^ 2 * (a x * ‖fderiv ℝ z x‖ ^ 2) +
      2 * ∑ j, pd j (fieldV om z j) x := by
  have ho0 : 0 < om x := by rw [ho]; positivity
  set G := ‖fderiv ℝ z x‖ ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  set L := lapl z x with hL
  set Ta := ∑ i, pd i a x * pd i z x with hTa
  set To := ∑ i, pd i om x * pd i z x with hTo
  -- the equation
  have e1 : a x * L + Ta = r x := by
    rw [← heq, hTa, hL, lapl, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [pd_mul ha (smooth_pd hz i)]; ring
  have b1 : Ta ^ 2 ≤ (C * s⁻¹ * a x) ^ 2 * G :=
    (abs_dot_le a z x).trans (by rw [← hG]; gcongr)
  have b2 : To ^ 2 ≤ (C * s⁻¹ * om x) ^ 2 * G :=
    (abs_dot_le om z x).trans (by rw [← hG]; gcongr)
  have b3 : ‖fderiv ℝ om x‖ ^ 2 ≤ (C * s⁻¹ * om x) ^ 2 := by gcongr
  -- `ω L²`
  have b4 : om x * L ^ 2 ≤ 2 * (r x ^ 2 * (s ^ 2 / a x)) + 2 * C ^ 2 * (a x * G) := by
    have h1 : om x * L ^ 2 = (r x - Ta) ^ 2 * (s ^ 2 / a x) := by
      rw [ho, ← e1]; field_simp; ring
    have h2 : (r x - Ta) ^ 2 ≤ 2 * r x ^ 2 + 2 * Ta ^ 2 := by nlinarith [sq_nonneg (r x + Ta)]
    have h3 : (C * s⁻¹ * a x) ^ 2 * G * (s ^ 2 / a x) = C ^ 2 * (a x * G) := by field_simp
    calc om x * L ^ 2 = (r x - Ta) ^ 2 * (s ^ 2 / a x) := h1
      _ ≤ (2 * r x ^ 2 + 2 * ((C * s⁻¹ * a x) ^ 2 * G)) * (s ^ 2 / a x) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 2 * (r x ^ 2 * (s ^ 2 / a x)) + 2 * ((C * s⁻¹ * a x) ^ 2 * G * (s ^ 2 / a x)) := by ring
      _ = _ := by rw [h3]; ring
  -- the terms with a derivative of `ω`
  have h5 : (C * s⁻¹ * om x) ^ 2 * G * (om x)⁻¹ = C ^ 2 * (a x * G) := by
    rw [ho]; field_simp
  have b5 : To * L ≤ om x * L ^ 2 / 2 + C ^ 2 * (a x * G) / 2 := by
    have h6 : To * L ≤ om x * L ^ 2 / 2 + To ^ 2 * (om x)⁻¹ / 2 := by
      have h7 : om x * L ^ 2 / 2 + To ^ 2 * (om x)⁻¹ / 2 - To * L =
          (om x * L - To) ^ 2 * (om x)⁻¹ / 2 := by field_simp; ring
      have h8 : 0 ≤ (om x * L - To) ^ 2 * (om x)⁻¹ / 2 := by positivity
      linarith
    have h9 : To ^ 2 * (om x)⁻¹ ≤ (C * s⁻¹ * om x) ^ 2 * G * (om x)⁻¹ := by gcongr
    linarith
  have b6 : -(∑ i, ∑ j, pd j om x * pd i z x * pd j (pd i z) x) ≤
      om x * hess2 z x / 2 + C ^ 2 * (a x * G) / 2 := by
    have h6 : ∀ i j, -(pd j om x * pd i z x * pd j (pd i z) x) ≤
        om x * pd j (pd i z) x ^ 2 / 2 + pd j om x ^ 2 * pd i z x ^ 2 * ((om x)⁻¹ / 2) :=
      fun i j => by
        have h7 : om x * pd j (pd i z) x ^ 2 / 2 + pd j om x ^ 2 * pd i z x ^ 2 * ((om x)⁻¹ / 2) +
            pd j om x * pd i z x * pd j (pd i z) x =
              (om x * pd j (pd i z) x + pd j om x * pd i z x) ^ 2 * (om x)⁻¹ / 2 := by
          field_simp; ring
        have h8 : 0 ≤ (om x * pd j (pd i z) x + pd j om x * pd i z x) ^ 2 * (om x)⁻¹ / 2 := by
          positivity
        linarith
    have h9 : ∑ i, ∑ j, pd j om x ^ 2 * pd i z x ^ 2 * ((om x)⁻¹ / 2) =
        ‖fderiv ℝ om x‖ ^ 2 * G * ((om x)⁻¹ / 2) := by
      rw [hG, ← sum_pd_sq, ← sum_pd_sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    have h10 : ∑ i, ∑ j, om x * pd j (pd i z) x ^ 2 / 2 = om x * hess2 z x / 2 := by
      simp only [hess2, Finset.mul_sum, Finset.sum_div]
    have h11 : ‖fderiv ℝ om x‖ ^ 2 * G * ((om x)⁻¹ / 2) ≤
        (C * s⁻¹ * om x) ^ 2 * G * ((om x)⁻¹ / 2) := by gcongr
    calc _ = ∑ i, ∑ j, -(pd j om x * pd i z x * pd j (pd i z) x) := by
          simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ i, ∑ j, (om x * pd j (pd i z) x ^ 2 / 2 +
            pd j om x ^ 2 * pd i z x ^ 2 * ((om x)⁻¹ / 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h6 i j
      _ = om x * hess2 z x / 2 + ‖fderiv ℝ om x‖ ^ 2 * G * ((om x)⁻¹ / 2) := by
          simp only [Finset.sum_add_distrib, h9, h10]
      _ ≤ _ := by linarith
  have e2 := second_identity hom hz x
  rw [← hL, ← hTo] at e2
  linarith

theorem cont_hess2 {z : Pos d → ℝ} (hz : ContDiff ℝ ∞ z) : Continuous (hess2 z) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (smooth_pd (smooth_pd hz i) j).continuous.pow 2

theorem per_hess2 {ℓ : ℝ} {z : Pos d → ℝ} (hz : Geom.Invariant z (.periodic ℓ)) :
    Geom.Invariant (hess2 z) (.periodic ℓ) := fun k x => by
  have h2 : ∀ i j, pd j (pd i z) (x + latticeVec ℓ k) = pd j (pd i z) x :=
    fun i j => per_pd (per_pd hz i) j k x
  simp only [hess2, h2]

theorem per_norm {ℓ : ℝ} {z : Pos d → ℝ} (hz : Geom.Invariant z (.periodic ℓ)) :
    Geom.Invariant (fun x => ‖fderiv ℝ z x‖) (.periodic ℓ) := fun k x => by
  have h1 : fderiv ℝ z (x + latticeVec ℓ k) = fderiv ℝ z x := by
    rw [← fderiv_comp_add_right]
    congr 1; funext y; exact hz k y
  simp only [h1]

/-- **Second derivatives in `L²`**: `∫ ω|D²z|² ≤ C (∫ a|∇z|² + ∫ r² s²/a)`, `ω = a s²`. -/
theorem second_le {ℓ C : ℝ} (hℓ : 0 < ℓ) {a om s z r : Pos d → ℝ} (ha : ContDiff ℝ ∞ a)
    (hom : ContDiff ℝ ∞ om) (hz : ContDiff ℝ ∞ z) (hr : ContDiff ℝ ∞ r) (hs : Continuous s)
    (hap : Geom.Invariant a (.periodic ℓ)) (hop : Geom.Invariant om (.periodic ℓ))
    (hzp : Geom.Invariant z (.periodic ℓ)) (hrp : Geom.Invariant r (.periodic ℓ))
    (hsp : Geom.Invariant s (.periodic ℓ)) (ha0 : ∀ x, 0 < a x) (hs0 : ∀ x, 0 < s x)
    (ho : ∀ x, om x = a x * s x ^ 2) (hda : ∀ x, ‖fderiv ℝ a x‖ ≤ C * (s x)⁻¹ * a x)
    (hdo : ∀ x, ‖fderiv ℝ om x‖ ≤ C * (s x)⁻¹ * om x)
    (heq : ∀ x, ∑ i, pd i (fun y => a y * pd i z y) x = r x) :
    ∫ x in centredCell d ℓ, om x * hess2 z x ≤
      6 * (∫ x in centredCell d ℓ, r x ^ 2 * (s x ^ 2 / a x)) +
        8 * C ^ 2 * ∫ x in centredCell d ℓ, a x * ‖fderiv ℝ z x‖ ^ 2 := by
  have c0 : Continuous fun x => om x * hess2 z x := hom.continuous.mul (cont_hess2 hz)
  have c1 : Continuous fun x => r x ^ 2 * (s x ^ 2 / a x) :=
    (hr.continuous.pow 2).mul ((hs.pow 2).div ha.continuous fun x => (ha0 x).ne')
  have c2 : Continuous fun x => a x * ‖fderiv ℝ z x‖ ^ 2 :=
    ha.continuous.mul ((hz.continuous_fderiv (by simp)).norm.pow 2)
  have c3 : ∀ j, Continuous (pd j (fieldV om z j)) := fun j =>
    (smooth_pd (smooth_fieldV hom hz j) j).continuous
  have hN := per_norm hzp
  rw [← integral_two_cells hℓ c0 fun k x => by simp only [hop k x, per_hess2 hzp k x],
    ← integral_two_cells hℓ c1 fun k x => by simp only [hrp k x, hsp k x, hap k x],
    ← integral_two_cells hℓ c2 fun k x => by simp only [hap k x, hN k x]]
  have h1 : ∫ x in tcell d ℓ, ∑ j, pd j (fieldV om z j) x = 0 := by
    rw [integral_finsetSum _ fun j _ => intT (c3 j)]
    exact Finset.sum_eq_zero fun j _ =>
      integral_pd hℓ (smooth_fieldV hom hz j) (per_fieldV hop hzp j) j
  have i1 : IntegrableOn (fun x => 6 * (r x ^ 2 * (s x ^ 2 / a x))) (tcell d ℓ) :=
    intT (continuous_const.mul c1)
  have i2 : IntegrableOn (fun x => 8 * C ^ 2 * (a x * ‖fderiv ℝ z x‖ ^ 2)) (tcell d ℓ) :=
    intT (continuous_const.mul c2)
  have i3 : IntegrableOn (fun x => 2 * ∑ j, pd j (fieldV om z j) x) (tcell d ℓ) :=
    intT (continuous_const.mul (continuous_finsetSum _ fun j _ => c3 j))
  have h2 : ∫ x in tcell d ℓ, om x * hess2 z x ≤
      ∫ x in tcell d ℓ, (6 * (r x ^ 2 * (s x ^ 2 / a x)) + 8 * C ^ 2 * (a x * ‖fderiv ℝ z x‖ ^ 2) +
        2 * ∑ j, pd j (fieldV om z j) x) :=
    setIntegral_mono (intT c0) ((i1.add i2).add i3) fun x =>
      second_pointwise ha hom hz x (ha0 x) (hs0 x) (ho x) (hda x) (hdo x) (heq x)
  have i4 : IntegrableOn (fun x => 6 * (r x ^ 2 * (s x ^ 2 / a x)) +
      8 * C ^ 2 * (a x * ‖fderiv ℝ z x‖ ^ 2)) (tcell d ℓ) := i1.add i2
  rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, h1, mul_zero, add_zero] at h2
  exact h2

/-! ## The vector field `Z = f⁻¹a∇z` -/

/-- The norm of a linear map is at most the norm of its matrix. -/
theorem opNorm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Pos d →L[ℝ] E) :
    ‖L‖ ^ 2 ≤ ∑ a, ‖L (eb a)‖ ^ 2 := by
  have h0 : 0 ≤ ∑ a, ‖L (eb a)‖ ^ 2 := by positivity
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  have h1 : L x = ∑ a, x a • L (eb a) := by
    conv_lhs => rw [show x = ∑ a, x a • eb a by ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  rw [h1, EuclideanSpace.norm_eq, mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖x a‖) fun a => ‖L (eb a)‖

theorem hasFDerivAt_gradient {z : Pos d → ℝ} (hz : ContDiff ℝ ∞ z) (x : Pos d) :
    ∃ L : Pos d →L[ℝ] Pos d, HasFDerivAt (gradient z) L x ∧ ‖L‖ ^ 2 ≤ hess2 z x := by
  have h1 : ContDiff ℝ ∞ (gradient z) := by
    refine contDiff_euclidean.2 fun i => ?_
    rw [show (fun y => gradient z y i) = pd i z from funext fun y => Op.gradient_coord z y i]
    exact smooth_pd hz i
  have h2 := ((h1.differentiable (by simp)) x).hasFDerivAt
  refine ⟨_, h2, (opNorm_sq_le _).trans (le_of_eq ?_)⟩
  rw [hess2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : HasFDerivAt (fun y => gradient z y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (gradient z) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h2
  have h4 : (fun y => gradient z y i) = pd i z := by
    funext y; exact Op.gradient_coord z y i
  rw [h4] at h3
  rw [pd, h3.fderiv, Real.norm_eq_abs, sq_abs]
  rfl

/-- The derivative of `Z = β∇z`. -/
theorem field_deriv {β z : Pos d → ℝ} (hβ : ContDiff ℝ ∞ β) (hz : ContDiff ℝ ∞ z) (x : Pos d) :
    ‖fderiv ℝ (fun y => β y • gradient z y) x‖ ^ 2 ≤
      2 * β x ^ 2 * hess2 z x + 2 * ‖fderiv ℝ β x‖ ^ 2 * ‖fderiv ℝ z x‖ ^ 2 := by
  obtain ⟨L, hL, hLn⟩ := hasFDerivAt_gradient hz x
  have h1 := ((hβ.differentiable (by simp)) x).hasFDerivAt.smul hL
  have h2 : HasFDerivAt (fun y => β y • gradient z y) _ x := h1
  rw [h2.fderiv]
  have h3 : ‖β x • L + (fderiv ℝ β x).smulRight (gradient z x)‖ ≤
      |β x| * ‖L‖ + ‖fderiv ℝ β x‖ * ‖fderiv ℝ z x‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_grad, Real.norm_eq_abs]
  calc _ ≤ (|β x| * ‖L‖ + ‖fderiv ℝ β x‖ * ‖fderiv ℝ z x‖) ^ 2 := by gcongr
    _ ≤ 2 * (|β x| * ‖L‖) ^ 2 + 2 * (‖fderiv ℝ β x‖ * ‖fderiv ℝ z x‖) ^ 2 := by
        nlinarith [sq_nonneg (|β x| * ‖L‖ - ‖fderiv ℝ β x‖ * ‖fderiv ℝ z x‖)]
    _ = 2 * β x ^ 2 * ‖L‖ ^ 2 + 2 * ‖fderiv ℝ β x‖ ^ 2 * ‖fderiv ℝ z x‖ ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
    _ ≤ _ := by gcongr

/-! ## The weights -/

/-- `a = M^{ups} j² j^{-d}`. -/
theorem aC_eq (hd : 1 ≤ d) {f j : Pos d → ℝ} {x : Pos d} (hf : 0 < f x) (hj : 0 < j x) :
    aC d f j x = Mt f j x ^ (7 / 4 - 2 / d : ℝ) * j x ^ 2 * (j x ^ d)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hp : 0 < j x ^ d := by positivity
  have hM : 0 < Mt f j x := mul_pos hp hf
  have h1 : f x = Mt f j x * (j x ^ d)⁻¹ := by rw [Mt]; field_simp
  have h2 : f x ^ (2 - 2 / d : ℝ) = Mt f j x ^ (2 - 2 / d : ℝ) * (j x ^ 2 * (j x ^ d)⁻¹ ^ 2) := by
    conv_lhs => rw [h1]
    rw [Real.mul_rpow hM.le (by positivity)]
    congr 1
    rw [Real.inv_rpow hp.le, Real.rpow_sub hp, Real.rpow_two, ← Real.rpow_natCast (j x) d,
      ← Real.rpow_mul hj.le, mul_div_cancel₀ _ hd0, Real.rpow_two]
    field_simp
  have h3 : Mt f j x ^ (7 / 4 - 2 / d : ℝ) =
      Mt f j x ^ (2 - 2 / d : ℝ) * Mt f j x ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  rw [aC, h2, h3]
  field_simp

/-- **The identities between the weights**, with `s = j M^δ`: `s²/a = M^{-ups+2δ}j^d` and
`M^{2-ups+2δ}j^{-d}(a/f)² = a s²`. -/
theorem weights (hd : 1 ≤ d) (δ : ℝ) {f j : Pos d → ℝ} {x : Pos d} (hf : 0 < f x)
    (hj : 0 < j x) :
    (j x * Mt f j x ^ δ) ^ 2 / aC d f j x =
        Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d ∧
      Mt f j x ^ (2 - (7 / 4 - 2 / d) + 2 * δ : ℝ) * (j x ^ d)⁻¹ * (aC d f j x / f x) ^ 2 =
        aC d f j x * (j x * Mt f j x ^ δ) ^ 2 := by
  have hp : 0 < j x ^ d := by positivity
  have hM : 0 < Mt f j x := mul_pos hp hf
  have h1 : f x = Mt f j x * (j x ^ d)⁻¹ := by rw [Mt]; field_simp
  have e1 : Mt f j x ^ (2 * δ) = (Mt f j x ^ δ) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hM.le, Real.rpow_two]
  have e2 : Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) =
      (Mt f j x ^ (7 / 4 - 2 / d : ℝ))⁻¹ * (Mt f j x ^ δ) ^ 2 := by
    rw [Real.rpow_add hM, Real.rpow_neg hM.le, e1]
  have e3 : Mt f j x ^ (2 - (7 / 4 - 2 / d) + 2 * δ : ℝ) =
      Mt f j x ^ 2 * (Mt f j x ^ (7 / 4 - 2 / d : ℝ))⁻¹ * (Mt f j x ^ δ) ^ 2 := by
    rw [Real.rpow_add hM, Real.rpow_sub hM, Real.rpow_two, e1, div_eq_mul_inv]
  have hU : 0 < Mt f j x ^ (7 / 4 - 2 / d : ℝ) := Real.rpow_pos_of_pos hM _
  rw [e2, e3, aC_eq hd hf hj]
  set U := Mt f j x ^ (7 / 4 - 2 / d : ℝ)
  set D := Mt f j x ^ δ
  constructor
  · field_simp
  · rw [h1]
    field_simp

/-- A continuous positive function has bounds on a ball. -/
theorem exists_bounds (R : ℝ) {F : Pos d → ℝ} (hF : Continuous F) (h0 : ∀ x, 0 < F x) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ x ∈ BR d R, b ≤ F x ∧ F x ≤ C := by
  rcases (Metric.closedBall (0 : Pos d) R).eq_empty_or_nonempty with he | hne
  · refine ⟨1, 1, one_pos, one_pos, fun x hx => ?_⟩
    have := Metric.ball_subset_closedBall hx
    rw [he] at this
    exact this.elim
  · obtain ⟨x₁, -, h1⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMinOn hne hF.continuousOn
    obtain ⟨x₂, -, h2⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMaxOn hne hF.continuousOn
    exact ⟨F x₁, F x₂, h0 _, h0 _, fun x hx =>
      ⟨h1 (Metric.ball_subset_closedBall hx), h2 (Metric.ball_subset_closedBall hx)⟩⟩

theorem cont_jb : Continuous (jb (d := d)) := by unfold jb; fun_prop

theorem jb_le {x : Pos d} (hx : 1 ≤ ‖x‖) : jb x ≤ 2 * ‖x‖ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-- The first-order bound of a slowly varying function. -/
theorem sv_fderiv {s g : Pos d → ℝ} {C : ℕ → ℝ} {K : ℝ} (h : SV s C g) (hs : ∀ x, 0 < s x)
    (hK : C 1 ≤ K) (x : Pos d) : ‖fderiv ℝ g x‖ ≤ K * (s x)⁻¹ * g x := by
  have h1 := h.deriv 1 x
  rw [norm_iteratedFDeriv_one, pow_one] at h1
  have := hs x
  have := h.pos x
  exact h1.trans (by gcongr)

end F1

/-- **The weighted bounds**: every smooth periodic solution `z` of `div(a∇z) = r` satisfies
`∫ a|∇z|² ≤ A' NN(r)²`, and `Z = f⁻¹a∇z` satisfies `|Z|₂² ≤ A' NN(r)²`. -/
theorem weighted_bounds (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) {ε r₀ : ℝ} (_hε : 0 < ε)
    (hr₀ : 1 ≤ r₀) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∃ A' : ℝ, 0 ≤ A' ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F,
    Torus ρ ε r₀ δ A h ℓ f j F → ∀ r z : Pos d → ℝ, ContDiff ℝ ∞ r →
      Geom.Invariant r (.periodic ℓ) → ContDiff ℝ ∞ z → Geom.Invariant z (.periodic ℓ) →
      (∀ x, ∑ i, pd i (fun y => aC d f j y * pd i z y) x = r x) →
      ENNReal.ofReal (∫ x in tcell d ℓ, aC d f j x * ‖gradient z x‖ ^ 2) ≤
        ENNReal.ofReal A' * NN2 r₀ δ ℓ f j r ∧
      Z2 c₀ δ ℓ f j (fun x => (aC d f j x / f x) • gradient z x) ≤
        ENNReal.ofReal A' * NN2 r₀ δ ℓ f j r := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨1, one_pos, fun δ hδ _ A => ⟨1, one_pos, fun c₀ hc₀ _ => ?_⟩⟩
  -- slowly varying functions
  obtain ⟨Cs, hsv⟩ := TorusD.sv' hd1 ρ ε r₀ hδ A
  obtain ⟨C₂, hss⟩ := SV.mul (d := d) Cs Cs
  obtain ⟨C₃, hom'⟩ := SV.mul (d := d) Cs C₂
  obtain ⟨C₄, hfi⟩ := SV.rpow (d := d) Cs (-1)
  obtain ⟨C₅, hβ'⟩ := SV.mul (d := d) Cs C₄
  set K : ℝ := max (max (Cs 1) (C₃ 1)) (max (C₅ 1) 0) with hK
  have hK0 : 0 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKs : Cs 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK3 : C₃ 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK5 : C₅ 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  -- bounds near `0`
  have hMρ : ∀ x, 0 < Mt ρ jb x := fun x => mul_pos (pow_pos (jb_pos x) _) (hρ.pos x)
  have cM : Continuous (Mt ρ jb) := (F1.cont_jb.pow d).mul hρ.smooth.continuous
  have ca : Continuous (aC d ρ jb) :=
    ((hρ.smooth.continuous.rpow_const fun x => .inl (hρ.pos x).ne').mul (F1.cont_jb.pow d)).mul
      (cM.rpow_const fun x => .inl (hMρ x).ne')
  have ha0ρ : ∀ x, 0 < aC d ρ jb x := fun x => mul_pos (mul_pos
    (Real.rpow_pos_of_pos (hρ.pos x) _) (pow_pos (jb_pos x) _)) (Real.rpow_pos_of_pos (hMρ x) _)
  obtain ⟨b₁, D₁, hb₁, hD₁, hB₁⟩ := F1.exists_bounds (r₀ + 2) ca ha0ρ
  obtain ⟨b₂, D₂, hb₂, hD₂, hB₂⟩ := F1.exists_bounds (r₀ + 2)
    (F := fun x => Mt ρ jb x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * jb x ^ d)
    ((cM.rpow_const fun x => .inl (hMρ x).ne').mul (F1.cont_jb.pow d))
    fun x => mul_pos (Real.rpow_pos_of_pos (hMρ x) _) (pow_pos (jb_pos x) _)
  obtain ⟨E, hE0, hE⟩ := F1.energy_le (d := d) hd1 hr₀ (lt_min hb₁ hb₂)
    (C := max D₁ ((2 * |A 0|) ^ (d - 2))) (hD₁.le.trans (le_max_left _ _))
  set A' : ℝ := max E (12 + (18 * K ^ 2 + c₀⁻¹ ^ 2) * E) with hA'
  have hA'E : E ≤ A' := le_max_left _ _
  refine ⟨A', hE0.le.trans hA'E, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ball_in_Omega hd1 hρ (r₀ + 2)] with h hh hΩ ℓ f j F T r z
    hr hrp hz hzp heq
  have hh0 : 0 < h := hh
  have hℓ : 0 < ℓ := by linarith [T.side]
  have hf0 : ∀ x, 0 < f x := fun x => (T.pos x).1
  have hj0 : ∀ x, 0 < j x := fun x => (T.pos x).2
  have hM0 : ∀ x, 0 < Mt f j x := fun x => mul_pos (pow_pos (hj0 x) _) (hf0 x)
  set a := aC d f j with ha
  set s : Pos d → ℝ := fun x => j x * Mt f j x ^ δ with hs
  have hs0 : ∀ x, 0 < s x := fun x => mul_pos (hj0 x) (Real.rpow_pos_of_pos (hM0 x) _)
  obtain ⟨sv1, sv2, -, -, -, sv6⟩ := hsv h ℓ f j T.toTorusD
  have svo := hom' s a _ hs0 sv6 (hss s s s hs0 sv1 sv1)
  have svβ := hβ' s a _ hs0 sv6 (hfi s f hs0 sv2)
  have ha0 := sv6.pos
  have hMp : Geom.Invariant (Mt f j) (.periodic ℓ) := fun k x => by
    simp only [Mt, T.f_per k x, T.j_per k x]
  have hap : Geom.Invariant a (.periodic ℓ) := fun k x => by
    simp only [ha, aC, T.f_per k x, T.j_per k x, hMp k x]
  have hsp : Geom.Invariant s (.periodic ℓ) := fun k x => by
    simp only [hs, T.j_per k x, hMp k x]
  have hBQ := ball_in_cell T hh0 hΩ
  -- the energy
  set N := NN2 r₀ δ ℓ f j r with hN
  set q₂ : Pos d → ℝ := fun x => Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d with hq₂
  have hNe : N = (∫⁻ x in centredCell d ℓ ∩ {x | r₀ < ‖x‖}, ENNReal.ofReal
      (rayMass ℓ r x ^ 2 * (Mt f j x ^ (7 / 4 - 2 / d : ℝ))⁻¹ * (‖x‖ ^ d)⁻¹)) +
      ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (r x ^ 2 * q₂ x) := by
    rw [hN, NN2]
    congr 1
    · refine lintegral_congr fun x => ?_
      rw [Real.rpow_neg (hM0 x).le]
    · refine lintegral_congr fun x => ?_
      rw [hq₂, mul_assoc]
  have hI := hE ℓ a (fun x => Mt f j x ^ (7 / 4 - 2 / d : ℝ)) q₂ r z hℓ hBQ sv6.smooth ha0 hap
    (fun x => Real.rpow_pos_of_pos (hM0 x) _) (fun x hx => by
      obtain ⟨e1, e2⟩ := T.eq x (hΩ x hx)
      have e3 : Mt f j x = Mt ρ jb x := by simp only [Mt, e1, e2]
      have e4 : a x = aC d ρ jb x := by simp only [ha, aC, e1, e2, e3]
      have e5 : q₂ x = Mt ρ jb x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * jb x ^ d := by
        simp only [hq₂, e2, e3]
      rw [e4, e5]
      exact ⟨(min_le_left _ _).trans (hB₁ x hx).1, (hB₁ x hx).2.trans (le_max_left _ _),
        (min_le_right _ _).trans (hB₂ x hx).1⟩) (fun x hx hx0 => by
      have hx1 : 0 < ‖x‖ := by linarith
      have h1 : j x ≤ 2 * |A 0| * ‖x‖ := by
        have h2 := (T.j_comp x hx).2
        have h3 := F1.jb_le (x := x) (by linarith)
        calc j x ≤ A 0 * jb x := h2
          _ ≤ |A 0| * jb x := by gcongr; exacts [(jb_pos x).le, le_abs_self _]
          _ ≤ |A 0| * (2 * ‖x‖) := by gcongr
          _ = _ := by ring
      have hU := Real.rpow_pos_of_pos (hM0 x) (7 / 4 - 2 / d : ℝ)
      have hj := hj0 x
      rw [ha, F1.aC_eq hd1 (hf0 x) hj]
      set U := Mt f j x ^ (7 / 4 - 2 / d : ℝ)
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
      have h4 : (‖x‖ ^ m)⁻¹ ≤ (2 * |A 0|) ^ m * (j x ^ m)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
          mul_comm, ← mul_pow]
        gcongr
      calc U * ‖x‖ ^ 2 * (‖x‖ ^ (m + 2))⁻¹ = U * (‖x‖ ^ m)⁻¹ := by rw [pow_add]; field_simp
        _ ≤ U * ((2 * |A 0|) ^ m * (j x ^ m)⁻¹) := by gcongr
        _ = (2 * |A 0|) ^ m * (U * j x ^ 2 * (j x ^ (m + 2))⁻¹) := by rw [pow_add]; field_simp
        _ ≤ _ := by
            gcongr
            exact le_max_right _ _) hr hrp hz hzp heq
  rw [← hNe] at hI
  refine ⟨hI.trans (by gcongr), ?_⟩
  -- second derivatives
  set om : Pos d → ℝ := fun x => a x * (s x * s x) with hom
  have hoe : ∀ x, om x = a x * s x ^ 2 := fun x => by rw [hom, sq]
  have hop : Geom.Invariant om (.periodic ℓ) := fun k x => by simp only [hom, hap k x, hsp k x]
  have h2 := F1.second_le hℓ (C := K) sv6.smooth svo.smooth hz hr sv1.smooth.continuous hap hop
    hzp hrp hsp ha0 hs0 hoe (F1.sv_fderiv sv6 hs0 hKs) (F1.sv_fderiv svo hs0 hK3) heq
  set I : ℝ := ∫ x in centredCell d ℓ, a x * ‖fderiv ℝ z x‖ ^ 2 with hIdef
  have cI : Continuous fun x => a x * ‖fderiv ℝ z x‖ ^ 2 :=
    sv6.smooth.continuous.mul ((hz.continuous_fderiv (by simp)).norm.pow 2)
  have hIe : ∫ x in tcell d ℓ, a x * ‖gradient z x‖ ^ 2 = I := by
    simp only [F1.norm_grad]
    have hN := F1.per_norm hzp
    exact integral_two_cells hℓ cI fun k x => by simp only [hap k x, hN k x]
  rw [hIe] at hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg (ha0 x).le (sq_nonneg _)
  set J : ℝ := ∫ x in centredCell d ℓ, r x ^ 2 * (s x ^ 2 / a x) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (ha0 x).le)
  have cJ : Continuous fun x => r x ^ 2 * (s x ^ 2 / a x) := (hr.continuous.pow 2).mul
    ((sv1.smooth.continuous.pow 2).div sv6.smooth.continuous fun x => (ha0 x).ne')
  have hJN : ENNReal.ofReal J ≤ N := by
    rw [hJ, ofReal_integral_eq_lintegral_ofReal (intCell cJ) (.of_forall fun x =>
      mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (ha0 x).le)), hNe]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) le_add_self
    simp only [hq₂, hs, ha]
    rw [(F1.weights hd1 δ (hf0 x) (hj0 x)).1]
  have cH : Continuous fun x => om x * F1.hess2 z x :=
    svo.smooth.continuous.mul (F1.cont_hess2 hz)
  have hH0 : ∀ x, 0 ≤ om x * F1.hess2 z x := fun x => mul_nonneg (svo.pos x).le
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  -- the integrand of `|Z|₂²`
  have hpt : ∀ x, Mt f j x ^ (2 - (7 / 4 - 2 / d) + 2 * δ : ℝ) * (j x ^ d)⁻¹ *
      (‖fderiv ℝ (fun x => (a x / f x) • gradient z x) x‖ ^ 2 +
        (len c₀ δ f j x)⁻¹ ^ 2 * ‖(a x / f x) • gradient z x‖ ^ 2) ≤
      2 * (om x * F1.hess2 z x) + (2 * K ^ 2 + c₀⁻¹ ^ 2) * (a x * ‖fderiv ℝ z x‖ ^ 2) := fun x => by
    have hw := (F1.weights hd1 δ (hf0 x) (hj0 x)).2
    set w := Mt f j x ^ (2 - (7 / 4 - 2 / d) + 2 * δ : ℝ) * (j x ^ d)⁻¹ with hwdef
    have hw0 : 0 < w := mul_pos (Real.rpow_pos_of_pos (hM0 x) _) (inv_pos.2 (pow_pos (hj0 x) _))
    have eβ : (fun y => a y * f y ^ (-1 : ℝ)) = fun y => a y / f y := by
      funext y; rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [eβ] at svβ
    have g1 := F1.field_deriv svβ.smooth hz x
    have g2 := F1.sv_fderiv svβ hs0 hK5 x
    set β := a x / f x with hβ
    have hβ0 : 0 < β := div_pos (ha0 x) (hf0 x)
    have hsx := hs0 x
    have e1 : w * β ^ 2 = a x * s x ^ 2 := hw
    have e2 : len c₀ δ f j x = c₀ * s x := by rw [len, hs, mul_assoc]
    have e3 : ‖β • gradient z x‖ ^ 2 = β ^ 2 * ‖fderiv ℝ z x‖ ^ 2 := by
      rw [norm_smul, F1.norm_grad, mul_pow, Real.norm_eq_abs, sq_abs]
    set G := ‖fderiv ℝ z x‖ ^ 2 with hG
    have hG0 : 0 ≤ G := by positivity
    have g3 : ‖fderiv ℝ (fun y => a y / f y) x‖ ^ 2 ≤ (K * (s x)⁻¹ * β) ^ 2 := by gcongr
    calc w * (‖fderiv ℝ (fun x => (a x / f x) • gradient z x) x‖ ^ 2 +
          (len c₀ δ f j x)⁻¹ ^ 2 * ‖β • gradient z x‖ ^ 2)
        ≤ w * (2 * β ^ 2 * F1.hess2 z x + 2 * (K * (s x)⁻¹ * β) ^ 2 * G +
            (c₀ * s x)⁻¹ ^ 2 * (β ^ 2 * G)) := by
          rw [e2, e3]
          gcongr
          exact g1.trans (by gcongr)
      _ = 2 * (w * β ^ 2 * F1.hess2 z x) +
            (2 * K ^ 2 + c₀⁻¹ ^ 2) * (w * β ^ 2 * (s x)⁻¹ ^ 2 * G) := by
          rw [mul_inv]; ring
      _ = _ := by rw [e1, hoe x]; field_simp
  have cT : Continuous fun x => 2 * (om x * F1.hess2 z x) +
      (2 * K ^ 2 + c₀⁻¹ ^ 2) * (a x * ‖fderiv ℝ z x‖ ^ 2) :=
    (continuous_const.mul cH).add (continuous_const.mul cI)
  have i1 : IntegrableOn (fun x => 2 * (om x * F1.hess2 z x)) (centredCell d ℓ) :=
    intCell (continuous_const.mul cH)
  have i2 : IntegrableOn (fun x => (2 * K ^ 2 + c₀⁻¹ ^ 2) * (a x * ‖fderiv ℝ z x‖ ^ 2))
      (centredCell d ℓ) := intCell (continuous_const.mul cI)
  calc Z2 c₀ δ ℓ f j (fun x => (a x / f x) • gradient z x)
      ≤ ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (2 * (om x * F1.hess2 z x) +
          (2 * K ^ 2 + c₀⁻¹ ^ 2) * (a x * ‖fderiv ℝ z x‖ ^ 2)) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (2 * (∫ x in centredCell d ℓ, om x * F1.hess2 z x) +
          (2 * K ^ 2 + c₀⁻¹ ^ 2) * I) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (intCell cT) (.of_forall fun x => by
          have := hH0 x
          have := (ha0 x).le
          positivity), integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ ENNReal.ofReal (12 * J + (18 * K ^ 2 + c₀⁻¹ ^ 2) * I) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal 12 * ENNReal.ofReal J +
          ENNReal.ofReal (18 * K ^ 2 + c₀⁻¹ ^ 2) * ENNReal.ofReal I := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal 12 * N +
          ENNReal.ofReal (18 * K ^ 2 + c₀⁻¹ ^ 2) * (ENNReal.ofReal E * N) := by gcongr
    _ = ENNReal.ofReal (12 + (18 * K ^ 2 + c₀⁻¹ ^ 2) * E) * N := by
        rw [ENNReal.ofReal_add (p := 12) (by norm_num) (by positivity),
          ENNReal.ofReal_mul (p := 18 * K ^ 2 + c₀⁻¹ ^ 2) (by positivity), add_mul, mul_assoc]
    _ ≤ _ := by
        gcongr
        exact le_max_right _ _

end NextOrder.OneTheorem.Upper
