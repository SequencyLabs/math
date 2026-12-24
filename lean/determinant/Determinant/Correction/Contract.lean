/-
The contraction whose fixed point corrects the Gram matrix.
-/
module

public import Determinant.Correction.Estimate
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The contraction

For `p = (H, T)` let `y = corr u v H T`.  The map
`step p = (H + (D - gram y y) / 2, T - gram y v / 2)`
contracts distances by the factor `7 / 8` on pairs of operators of norm at most `r`.
No inverse of `gram v v` is needed: `1 - gram v v / 2` has norm at most `3 / 4`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Determinant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
  {u v : Ω → Vec N} {r : ℝ}

/-- One step of the iteration. -/
def step (μ : Measure Ω) (u v : Ω → Vec N) (D : Vec N →L[ℝ] Vec N)
    (p : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N)) :
    (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N) :=
  (p.1 + (1 / 2 : ℝ) • (D - gram μ (corr u v p.1 p.2) (corr u v p.1 p.2)),
    p.2 - (1 / 2 : ℝ) • gram μ (corr u v p.1 p.2) v)

namespace Fields

variable [IsFiniteMeasure μ]

/-- The Gram matrix of `u` is close to one, in norm. -/
theorem norm_gram_u_sub_one_le (F : Fields μ u v r) : ‖gram μ u u - 1‖ ≤ r ^ 2 := by
  refine opNorm_le_of_symm (sq_nonneg r) (fun a b => ?_) fun a => ?_
  · simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      gram_symm F.bu]
  · simp only [sub_apply, one_apply_eq_self, inner_sub_right]
    rw [inner_gram F.bu F.bu, real_inner_self_eq_norm_sq]
    simpa only [sq] using F.spread.gram a

/-- The Gram matrix of `u` is close to one, as a bilinear form. -/
theorem abs_gram_u_sub_le (F : Fields μ u v r) (a b : Vec N) :
    |∫ x, ⟪a, u x⟫_ℝ * ⟪b, u x⟫_ℝ ∂μ - ⟪a, b⟫_ℝ| ≤ r ^ 2 * (‖a‖ * ‖b‖) := by
  have h1 : ⟪a, (gram μ u u - 1) b⟫_ℝ = ∫ x, ⟪a, u x⟫_ℝ * ⟪b, u x⟫_ℝ ∂μ - ⟪a, b⟫_ℝ := by
    simp only [sub_apply, one_apply_eq_self, inner_sub_right, inner_gram F.bu F.bu]
  rw [← h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h2 := ContinuousLinearMap.le_of_opNorm_le _ F.norm_gram_u_sub_one_le b
  nlinarith [norm_nonneg a]

/-- `1 - gram v v / 2` has norm at most `3 / 4`, as a bilinear form. -/
theorem abs_sub_gram_v_le (F : Fields μ u v r) (a b : Vec N) :
    |⟪a, b⟫_ℝ - 1 / 2 * ∫ x, ⟪a, v x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ| ≤ 3 / 4 * (‖a‖ * ‖b‖) := by
  have h1 : ∀ a b : Vec N, ⟪a, (1 - (1 / 2 : ℝ) • gram μ v v) b⟫_ℝ
      = ⟪a, b⟫_ℝ - 1 / 2 * ∫ x, ⟪a, v x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ := fun a b => by
    simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right,
      inner_gram F.bv F.bv]
  rw [← h1]
  refine abs_inner_le_of_symm (fun a b => ?_) (fun a => ?_) a b
  · simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, gram_symm F.bv]
  · rw [h1, real_inner_self_eq_norm_sq]
    have h2 := F.lower a
    have h3 := F.upper a
    simp only [← sq]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖a‖]

section Pair

variable {H T H' T' : Vec N →L[ℝ] Vec N} {e : ℝ}

/-- The first component of the step: quadratic form estimate. -/
theorem abs_quad_le (F : Fields μ u v r) (hH : ‖H‖ ≤ r) (hT : ‖T‖ ≤ r) (hH' : ‖H'‖ ≤ r)
    (hT' : ‖T'‖ ≤ r) (hHe : ‖H - H'‖ ≤ e) (hTe : ‖T - T'‖ ≤ e)
    (hs : ∀ x y, ⟪(H - H') x, y⟫_ℝ = ⟪x, (H - H') y⟫_ℝ)
    (ht : LinearMap.trace ℝ (Vec N) ((H - H' : Vec N →L[ℝ] Vec N) : Vec N →ₗ[ℝ] Vec N) = 0)
    (a : Vec N) :
    |⟪a, (H - H') a⟫_ℝ - 1 / 2 * (∫ x, ⟪a, corr u v H T x⟫_ℝ * ⟪a, corr u v H T x⟫_ℝ ∂μ
      - ∫ x, ⟪a, corr u v H' T' x⟫_ℝ * ⟪a, corr u v H' T' x⟫_ℝ ∂μ)| ≤ 370 * r * e * ‖a‖ ^ 2 := by
  have hr := F.pos
  have hr1 := F.small
  have he : 0 ≤ e := (norm_nonneg _).trans hHe
  have hE := F.sb_main hH hT hH' hT' hHe hTe hs ht a
  have hg := F.sb_xi hHe hTe a
  have hS := (F.sb_corr_sub hH hT a).add (F.sb_corr_sub hH' hT' a)
  have hU := ((F.sb_u a).add (F.sb_u a)).add hS
  have ha1 := norm_adjoint_apply_le hHe a
  have ha2 := norm_adjoint_apply_le hTe a
  -- the three parts of the difference of the quadratic forms
  have i1 := hg.integrable_mul (F.sb_u a)
  have i2 := hg.integrable_mul hS
  have i3 := hE.integrable_mul hU
  have b2 := abs_le.1 (hg.abs_integral_mul_le hS)
  have b3 := abs_le.1 (hE.abs_integral_mul_le hU)
  have hb := (F.bcorr H T).memLp a
  have hb' := (F.bcorr H' T').memLp a
  have k1 : Integrable (fun x => ⟪a, corr u v H T x⟫_ℝ * ⟪a, corr u v H T x⟫_ℝ) μ :=
    hb.integrable_mul hb
  have k2 : Integrable (fun x => ⟪a, corr u v H' T' x⟫_ℝ * ⟪a, corr u v H' T' x⟫_ℝ) μ :=
    hb'.integrable_mul hb'
  have k3 : Integrable (fun x => 2 * (⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ * ⟪a, u x⟫_ℝ)
      + ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ * ((⟪a, corr u v H T x⟫_ℝ - ⟪a, u x⟫_ℝ)
          + (⟪a, corr u v H' T' x⟫_ℝ - ⟪a, u x⟫_ℝ))) μ := (i1.const_mul 2).add i2
  have split : ∫ x, ⟪a, corr u v H T x⟫_ℝ * ⟪a, corr u v H T x⟫_ℝ ∂μ
      - ∫ x, ⟪a, corr u v H' T' x⟫_ℝ * ⟪a, corr u v H' T' x⟫_ℝ ∂μ
      = 2 * ∫ x, ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ * ⟪a, u x⟫_ℝ ∂μ
        + ∫ x, ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ * ((⟪a, corr u v H T x⟫_ℝ - ⟪a, u x⟫_ℝ)
          + (⟪a, corr u v H' T' x⟫_ℝ - ⟪a, u x⟫_ℝ)) ∂μ
        + ∫ x, (⟪a, corr u v H T x⟫_ℝ - ⟪a, corr u v H' T' x⟫_ℝ
          - ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ) * ((⟪a, u x⟫_ℝ + ⟪a, u x⟫_ℝ)
            + ((⟪a, corr u v H T x⟫_ℝ - ⟪a, u x⟫_ℝ)
              + (⟪a, corr u v H' T' x⟫_ℝ - ⟪a, u x⟫_ℝ))) ∂μ := by
    rw [← integral_sub k1 k2, ← integral_const_mul, ← integral_add (i1.const_mul 2) i2,
      ← integral_add k3 i3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  -- the main term
  have main : |∫ x, ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ * ⟪a, u x⟫_ℝ ∂μ
      - ⟪a, (H - H') a⟫_ℝ| ≤ 2 * r ^ 2 * e * ‖a‖ ^ 2 := by
    have j1 := (F.sb_u (ContinuousLinearMap.adjoint (H - H') a)).integrable_mul (F.sb_u a)
    have j2 := (F.sb_v (ContinuousLinearMap.adjoint (T - T') a)).integrable_mul (F.sb_u a)
    simp only [inner_xi, add_mul]
    rw [integral_add j1 j2]
    have c1 := F.abs_gram_u_sub_le (ContinuousLinearMap.adjoint (H - H') a) a
    have c2 := F.spread.cross a (ContinuousLinearMap.adjoint (T - T') a)
    rw [ContinuousLinearMap.adjoint_inner_left] at c1
    simp only [mul_comm ⟪a, u _⟫_ℝ] at c2
    have d1 : r ^ 2 * (‖ContinuousLinearMap.adjoint (H - H') a‖ * ‖a‖)
        ≤ r ^ 2 * (e * ‖a‖ * ‖a‖) := by gcongr
    have d2 : r ^ 2 * (‖a‖ * ‖ContinuousLinearMap.adjoint (T - T') a‖)
        ≤ r ^ 2 * (‖a‖ * (e * ‖a‖)) := by gcongr
    have c1' := abs_le.1 (c1.trans d1)
    have c2' := abs_le.1 (c2.trans d2)
    rw [abs_le]
    constructor <;> linarith [c1'.1, c1'.2, c2'.1, c2'.2]
  have main' := abs_le.1 main
  have hx : 0 ≤ r * e * ‖a‖ ^ 2 := by positivity
  have n1 : 2 * r ^ 2 * e * ‖a‖ ^ 2 ≤ r * e * ‖a‖ ^ 2 := by nlinarith
  have n2 : 4 * e * ‖a‖ * (16 * r * ‖a‖ + 16 * r * ‖a‖) = 128 * (r * e * ‖a‖ ^ 2) := by ring
  have n3 : 74 * r * e * ‖a‖ * (2 * ‖a‖ + 2 * ‖a‖ + (16 * r * ‖a‖ + 16 * r * ‖a‖))
      ≤ 600 * (r * e * ‖a‖ ^ 2) := by nlinarith
  rw [split, abs_le]
  constructor <;> linarith [b2.1, b2.2, b3.1, b3.2, main'.1, main'.2]

/-- The second component of the step: bilinear form estimate. -/
theorem abs_cross_le (F : Fields μ u v r) (hH : ‖H‖ ≤ r) (hT : ‖T‖ ≤ r) (hH' : ‖H'‖ ≤ r)
    (hT' : ‖T'‖ ≤ r) (hHe : ‖H - H'‖ ≤ e) (hTe : ‖T - T'‖ ≤ e)
    (hs : ∀ x y, ⟪(H - H') x, y⟫_ℝ = ⟪x, (H - H') y⟫_ℝ)
    (ht : LinearMap.trace ℝ (Vec N) ((H - H' : Vec N →L[ℝ] Vec N) : Vec N →ₗ[ℝ] Vec N) = 0)
    (a b : Vec N) :
    |⟪a, (T - T') b⟫_ℝ - 1 / 2 * (∫ x, ⟪a, corr u v H T x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ
      - ∫ x, ⟪a, corr u v H' T' x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ)|
      ≤ (3 / 4 + 80 * r) * e * (‖a‖ * ‖b‖) := by
  have hr := F.pos
  have hr1 := F.small
  have he : 0 ≤ e := (norm_nonneg _).trans hHe
  have hE := F.sb_main hH hT hH' hT' hHe hTe hs ht a
  have ha1 := norm_adjoint_apply_le hHe a
  have ha2 := norm_adjoint_apply_le hTe a
  have i3 := hE.integrable_mul (F.sb_v b)
  have b3 := abs_le.1 (hE.abs_integral_mul_le (F.sb_v b))
  have hb := (F.bcorr H T).memLp a
  have hb' := (F.bcorr H' T').memLp a
  have hv := F.bv.memLp b
  have j1 := (F.sb_u (ContinuousLinearMap.adjoint (H - H') a)).integrable_mul (F.sb_v b)
  have j2 := (F.sb_v (ContinuousLinearMap.adjoint (T - T') a)).integrable_mul (F.sb_v b)
  have k1 : Integrable (fun x => ⟪a, corr u v H T x⟫_ℝ * ⟪b, v x⟫_ℝ) μ := hb.integrable_mul hv
  have k2 : Integrable (fun x => ⟪a, corr u v H' T' x⟫_ℝ * ⟪b, v x⟫_ℝ) μ :=
    hb'.integrable_mul hv
  have k3 : Integrable (fun x => ⟪ContinuousLinearMap.adjoint (H - H') a, u x⟫_ℝ * ⟪b, v x⟫_ℝ
      + ⟪ContinuousLinearMap.adjoint (T - T') a, v x⟫_ℝ * ⟪b, v x⟫_ℝ) μ := j1.add j2
  have split : ∫ x, ⟪a, corr u v H T x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ
      - ∫ x, ⟪a, corr u v H' T' x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ
      = ∫ x, ⟪ContinuousLinearMap.adjoint (H - H') a, u x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ
        + ∫ x, ⟪ContinuousLinearMap.adjoint (T - T') a, v x⟫_ℝ * ⟪b, v x⟫_ℝ ∂μ
        + ∫ x, (⟪a, corr u v H T x⟫_ℝ - ⟪a, corr u v H' T' x⟫_ℝ
          - ⟪a, (H - H') (u x) + (T - T') (v x)⟫_ℝ) * ⟪b, v x⟫_ℝ ∂μ := by
    rw [← integral_sub k1 k2, ← integral_add j1 j2, ← integral_add k3 i3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_xi]
    ring
  have c1 := F.spread.cross (ContinuousLinearMap.adjoint (H - H') a) b
  have c2 := F.abs_sub_gram_v_le (ContinuousLinearMap.adjoint (T - T') a) b
  rw [ContinuousLinearMap.adjoint_inner_left] at c2
  have d1 : r ^ 2 * (‖ContinuousLinearMap.adjoint (H - H') a‖ * ‖b‖)
      ≤ r ^ 2 * (e * ‖a‖ * ‖b‖) := by gcongr
  have d2 : 3 / 4 * (‖ContinuousLinearMap.adjoint (T - T') a‖ * ‖b‖)
      ≤ 3 / 4 * (e * ‖a‖ * ‖b‖) := by gcongr
  have c1' := abs_le.1 (c1.trans d1)
  have c2' := abs_le.1 (c2.trans d2)
  have hx : 0 ≤ r * (e * ‖a‖ * ‖b‖) := by positivity
  have n1 : r ^ 2 * (e * ‖a‖ * ‖b‖) ≤ r * (e * ‖a‖ * ‖b‖) := by nlinarith
  rw [split, abs_le]
  constructor <;> linarith [c1'.1, c1'.2, c2'.1, c2'.2, b3.1, b3.2]

end Pair

/-- The set of admissible pairs `(H, T)`. -/
def _root_.Determinant.pairs (N : ℕ) (r : ℝ) :
    Set ((Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N)) :=
  {p | (∀ x y, ⟪p.1 x, y⟫_ℝ = ⟪x, p.1 y⟫_ℝ) ∧
    LinearMap.trace ℝ (Vec N) (p.1 : Vec N →ₗ[ℝ] Vec N) = 0 ∧ ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r}

/-- The set of admissible pairs is closed. -/
theorem _root_.Determinant.isClosed_pairs (N : ℕ) (r : ℝ) : IsClosed (pairs N r) := by
  let L : (Vec N →L[ℝ] Vec N) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (Vec N)) ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hL : Continuous fun A : Vec N →L[ℝ] Vec N =>
      LinearMap.trace ℝ (Vec N) (A : Vec N →ₗ[ℝ] Vec N) := L.continuous
  have hap' : ∀ x : Vec N, Continuous fun A : Vec N →L[ℝ] Vec N => A x := fun x =>
    (ContinuousLinearMap.apply ℝ (Vec N) x).continuous
  have hap : ∀ x : Vec N, Continuous fun p : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N) =>
      p.1 x := fun x => (hap' x).comp continuous_fst
  have c1 : IsClosed {p : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N) |
      ∀ x y, ⟪p.1 x, y⟫_ℝ = ⟪x, p.1 y⟫_ℝ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ((hap x).inner continuous_const) (continuous_const.inner (hap y))
  have c2 : IsClosed {p : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N) |
      LinearMap.trace ℝ (Vec N) (p.1 : Vec N →ₗ[ℝ] Vec N) = 0} :=
    isClosed_eq (hL.comp continuous_fst) continuous_const
  have c3 : IsClosed {p : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N) | ‖p.1‖ ≤ r} :=
    isClosed_le continuous_fst.norm continuous_const
  have c4 : IsClosed {p : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N) | ‖p.2‖ ≤ r} :=
    isClosed_le continuous_snd.norm continuous_const
  exact c1.inter (c2.inter (c3.inter c4))

/-- The step contracts distances by the factor `7 / 8`. -/
theorem norm_step_sub_le (F : Fields μ u v r) (D : Vec N →L[ℝ] Vec N)
    {p q : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N)} (hp : p ∈ pairs N r) (hq : q ∈ pairs N r) :
    ‖step μ u v D p - step μ u v D q‖ ≤ 7 / 8 * ‖p - q‖ := by
  obtain ⟨H, T⟩ := p
  obtain ⟨H', T'⟩ := q
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  simp only at p1 p2 p3 p4 q1 q2 q3 q4
  have hr := F.pos
  have hr1 := F.small
  have hHe : ‖H - H'‖ ≤ ‖(H, T) - (H', T')‖ := norm_fst_le ((H, T) - (H', T'))
  have hTe : ‖T - T'‖ ≤ ‖(H, T) - (H', T')‖ := norm_snd_le ((H, T) - (H', T'))
  generalize ‖(H, T) - (H', T')‖ = e at hHe hTe ⊢
  have he : 0 ≤ e := (norm_nonneg _).trans hHe
  have hs : ∀ x y, ⟪(H - H') x, y⟫_ℝ = ⟪x, (H - H') y⟫_ℝ := fun x y => by
    simp only [sub_apply, inner_sub_left, inner_sub_right, p1, q1]
  have ht : LinearMap.trace ℝ (Vec N)
      ((H - H' : Vec N →L[ℝ] Vec N) : Vec N →ₗ[ℝ] Vec N) = 0 := by
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub, p2, q2, sub_zero]
  have hy := F.bcorr H T
  have hy' := F.bcorr H' T'
  have e1 : (step μ u v D (H, T) - step μ u v D (H', T')).1 = (H - H') - (1 / 2 : ℝ) •
      (gram μ (corr u v H T) (corr u v H T) - gram μ (corr u v H' T') (corr u v H' T')) := by
    simp only [step, Prod.fst_sub]
    module
  have e2 : (step μ u v D (H, T) - step μ u v D (H', T')).2 = (T - T') - (1 / 2 : ℝ) •
      (gram μ (corr u v H T) v - gram μ (corr u v H' T') v) := by
    simp only [step, Prod.snd_sub]
    module
  rw [Prod.norm_def, e1, e2]
  refine max_le ?_ ?_
  · refine opNorm_le_of_symm (by positivity) (fun a b => ?_) fun a => ?_
    · simp only [smul_apply, sub_apply, real_inner_smul_left, real_inner_smul_right,
        inner_sub_left, inner_sub_right, p1, q1, gram_symm hy, gram_symm hy']
    · have h := F.abs_quad_le p3 p4 q3 q4 hHe hTe hs ht a
      rw [sub_apply, inner_sub_right, smul_apply, real_inner_smul_right, sub_apply (gram μ _ _),
        inner_sub_right, inner_gram hy hy, inner_gram hy' hy']
      refine h.trans ?_
      have : 0 ≤ e * ‖a‖ ^ 2 := by positivity
      nlinarith
  · refine opNorm_le_of_inner (by positivity) fun a b => ?_
    have h := F.abs_cross_le p3 p4 q3 q4 hHe hTe hs ht a b
    rw [sub_apply, inner_sub_right, smul_apply, real_inner_smul_right, sub_apply (gram μ _ _),
      inner_sub_right, inner_gram hy F.bv, inner_gram hy' F.bv]
    refine h.trans ?_
    have : 0 ≤ e * (‖a‖ * ‖b‖) := by positivity
    nlinarith

omit [IsFiniteMeasure μ] in
/-- Without correction the corrected field is `u`. -/
theorem corr_zero (F : Fields μ u v r) : corr u v 0 0 =ᵐ[μ] u := by
  filter_upwards [F.nu] with x hx
  simp [corr, hx]

/-- The first step is small. -/
theorem norm_step_zero_le (F : Fields μ u v r) {D : Vec N →L[ℝ] Vec N} (hD : ‖D - 1‖ ≤ r / 8) :
    ‖step μ u v D 0‖ ≤ r / 8 := by
  have hr := F.pos
  have hr1 := F.small
  have h0 := F.corr_zero
  have g1 : gram μ (corr u v 0 0) (corr u v 0 0) = gram μ u u :=
    integral_congr_ae (h0.mono fun x hx => by simp only [hx])
  have g2 : gram μ (corr u v 0 0) v = gram μ u v :=
    integral_congr_ae (h0.mono fun x hx => by simp only [hx])
  have g3 : ‖gram μ u v‖ ≤ r ^ 2 := opNorm_le_of_inner (sq_nonneg r) fun a b => by
    rw [inner_gram F.bu F.bv]
    exact F.spread.cross a b
  have hr2 : r ^ 2 ≤ r / 8 := by nlinarith
  rw [Prod.norm_def]
  simp only [step, Prod.fst_zero, Prod.snd_zero, g1, g2, zero_add, zero_sub, norm_neg, norm_smul]
  have hh : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [hh]
  refine max_le ?_ (by linarith [norm_nonneg (gram μ u v)])
  have h1 : ‖D - gram μ u u‖ ≤ ‖D - 1‖ + ‖gram μ u u - 1‖ := by
    have := norm_sub_le (D - 1) (gram μ u u - 1)
    rwa [sub_sub_sub_cancel_right] at this
  linarith [F.norm_gram_u_sub_one_le]

/-- The step maps the admissible pairs to themselves. -/
theorem mapsTo_step (F : Fields μ u v r) {D : Vec N →L[ℝ] Vec N}
    (hDs : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ)
    (hDt : LinearMap.trace ℝ (Vec N) (D : Vec N →ₗ[ℝ] Vec N) = μ.real Set.univ)
    (hD : ‖D - 1‖ ≤ r / 8) : Set.MapsTo (step μ u v D) (pairs N r) (pairs N r) := by
  intro p hp
  have hr := F.pos
  have h0 : (0 : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N)) ∈ pairs N r := by
    refine ⟨fun x y => by simp, by simp, ?_, ?_⟩ <;> simp [hr.le]
  have hn : ‖step μ u v D p‖ ≤ r := by
    have h1 := F.norm_step_sub_le D hp h0
    have h2 := F.norm_step_zero_le hD
    have h3 : ‖p‖ ≤ r := max_le hp.2.2.1 hp.2.2.2
    have h4 := norm_le_norm_sub_add (step μ u v D p) (step μ u v D 0)
    rw [sub_zero] at h1
    linarith
  have hy := F.bcorr p.1 p.2
  refine ⟨fun x y => ?_, ?_, (norm_fst_le _).trans hn, (norm_snd_le _).trans hn⟩
  · simp only [step, add_apply, smul_apply, sub_apply, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hp.1 x y,
      hDs x y, gram_symm hy]
  · have := trace_gram (F.meas_corr p.1 p.2) (F.norm_corr hp.2.2.1 hp.2.2.2)
    simp only [step, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_sub, map_add, map_smul, map_sub, hp.2.1, hDt, this,
      sub_self, smul_zero, add_zero]

/-- **The fixed point.**  There are small operators `H`, `T` for which the corrected field has the
Gram matrix `D` and is orthogonal to `v`. -/
theorem exists_fixed (F : Fields μ u v r) {D : Vec N →L[ℝ] Vec N}
    (hDs : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ)
    (hDt : LinearMap.trace ℝ (Vec N) (D : Vec N →ₗ[ℝ] Vec N) = μ.real Set.univ)
    (hD : ‖D - 1‖ ≤ r / 8) : ∃ H T : Vec N →L[ℝ] Vec N, ‖H‖ ≤ r ∧ ‖T‖ ≤ r ∧
      gram μ (corr u v H T) (corr u v H T) = D ∧ gram μ (corr u v H T) v = 0 := by
  have hr := F.pos
  have h0 : (0 : (Vec N →L[ℝ] Vec N) × (Vec N →L[ℝ] Vec N)) ∈ pairs N r := by
    refine ⟨fun x y => by simp, by simp, ?_, ?_⟩ <;> simp [hr.le]
  have hm := F.mapsTo_step hDs hDt hD
  have hc : ContractingWith (7 / 8 : NNReal) (hm.restrict (step μ u v D) _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact F.norm_step_sub_le D p.2 q.2
  obtain ⟨p, hp, hfix, -⟩ := hc.exists_fixedPoint' (isClosed_pairs N r).isComplete hm h0
    (edist_ne_top _ _)
  refine ⟨p.1, p.2, hp.2.2.1, hp.2.2.2, ?_, ?_⟩
  · have h1 : p.1 + (1 / 2 : ℝ) • (D - gram μ (corr u v p.1 p.2) (corr u v p.1 p.2)) = p.1 :=
      congrArg Prod.fst hfix
    have h2 := (smul_eq_zero.1 (add_eq_left.1 h1)).resolve_left (by norm_num)
    exact (sub_eq_zero.1 h2).symm
  · have h1 : p.2 - (1 / 2 : ℝ) • gram μ (corr u v p.1 p.2) v = p.2 := congrArg Prod.snd hfix
    exact (smul_eq_zero.1 (sub_eq_self.1 h1)).resolve_left (by norm_num)

end Fields

end Determinant
