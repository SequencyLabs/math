module

public import NextOrder.Defs

/-!
# The superposition operator `α ↦ v ∘ α` on `C(K, E)`

For a compact space `K` and a map `v : E → F` between normed spaces, `α ↦ v ∘ α` is `C^n` from
`C(K,E)` to `C(K,F)` if `v` is `C^n`, `n < ∞` (`contDiff_nem_nat`).  If `v` is analytic at `z`, then
it is analytic at the constant function `z` (`analyticAt_nem_const`).  This is used for the smooth
dependence of a flow on time and initial point (`NextOrder.Dynamics.Flow`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

universe u

namespace NextOrder.Dyn

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

/-- The superposition operator `α ↦ v ∘ α`. -/
def nem (v : C(E, F)) (α : C(K, E)) : C(K, F) := v.comp α

/-- pointwise application of operators, as a bilinear map -/
def lapLin : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) where
  toFun A :=
    { toFun := fun β => (⟨fun s => A s (β s), by fun_prop⟩ : C(K, F))
      map_add' := by intro a b; ext s; simp
      map_smul' := by intro a b; ext s; simp }
  map_add' := by intro a b; ext β s; simp
  map_smul' := by intro a b; ext β s; simp

/-- pointwise application of operators, as a bounded bilinear map -/
noncomputable def lap : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F)) lapLin 1 (by
    intro A β
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    exact ((A s).le_opNorm _).trans
      (by gcongr <;> exact ContinuousMap.norm_coe_le_norm _ s))

@[simp] lemma lap_apply (A : C(K, E →L[ℝ] F)) (β : C(K, E)) (s : K) : lap A β s = A s (β s) := rfl

lemma hasFDerivAt_nem (v : C(E, F)) (v' : C(E, E →L[ℝ] F))
    (h : ∀ x, HasFDerivAt v (v' x) x) (α : C(K, E)) :
    HasFDerivAt (nem v : C(K, E) → C(K, F)) (lap (nem v' α)) α := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcomp : IsCompact (range α) := isCompact_range α.continuous
  have hu := hcomp.uniformContinuousAt_of_continuousAt v' (fun a _ => v'.continuous.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.1 hu
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) hδ] with β hβ
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  have hβs : ‖β s‖ < δ := (β.norm_coe_le_norm s).trans_lt (by simpa using hβ)
  have key : ‖v (α s + β s) - v (α s) - v' (α s) (α s + β s - α s)‖ ≤ ε * ‖α s + β s - α s‖ := by
    refine (convex_ball (α s) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := v) (f' := v') (φ := v' (α s)) (fun x _ => (h x).hasFDerivWithinAt) (fun x hx => ?_)
      (Metric.mem_ball_self hδ) (by simpa using hβs)
    have h2 : dist (v' (α s)) (v' x) < ε :=
      hd (by simpa [dist_comm] using hx) (mem_range_self s)
    rw [dist_eq_norm, norm_sub_rev] at h2
    exact h2.le
  calc _ = ‖v (α s + β s) - v (α s) - v' (α s) (α s + β s - α s)‖ := by simp [nem]
    _ ≤ ε * ‖β s‖ := by simpa using key
    _ ≤ _ := by gcongr; exact β.norm_coe_le_norm s

/-- `α ↦ v ∘ α` is `C^n` if `v` is `C^n`, `n < ∞`. -/
theorem contDiff_nem_nat (n : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : C(E, F)), ContDiff ℝ n v → ContDiff ℝ n (nem v : C(K, E) → C(K, F)) := by
  induction n with
  | zero =>
    intro F _ _ v _
    exact contDiff_zero.2 (ContinuousMap.continuous_postcomp v)
  | succ n ih =>
    intro F _ _ v hv
    have h1 := (contDiff_succ_iff_fderiv.1 (by exact_mod_cast hv : ContDiff ℝ ((n : ℕ∞ω) + 1) v))
    let v' : C(E, E →L[ℝ] F) := ⟨fderiv ℝ v, h1.2.2.continuous⟩
    have : ContDiff ℝ ((n : ℕ∞ω) + 1) (nem v : C(K, E) → C(K, F)) := by
      refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun α => lap (nem v' α), ?_, fun α => ?_⟩
      · exact (lap (K := K) (E := E) (F := F)).contDiff.comp (ih v' h1.2.2)
      · exact hasFDerivAt_nem v v' (fun x => (h1.1 x).hasFDerivAt) α
    exact_mod_cast this

/-- the power series of the superposition operator at a constant function -/
noncomputable def nemSeries (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(K, E) C(K, F) := fun k =>
  MultilinearMap.mkContinuous
    { toFun := fun β => (⟨fun s => p k fun i => β i s, by fun_prop⟩ : C(K, F))
      map_update_add' := by
        intro _ m i x y; ext s
        have := (p k).map_update_add (fun j => m j s) i (x s) (y s)
        simp only [ContinuousMap.coe_mk, add_apply]
        convert this using 2 <;> ·
          congr 1; ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
      map_update_smul' := by
        intro _ m i c x; ext s
        have := (p k).map_update_smul (fun j => m j s) i c (x s)
        simp only [ContinuousMap.coe_mk, smul_apply]
        convert this using 2 <;> ·
          try congr 1
          ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*] }
    ‖p k‖ (by
      intro β
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
      refine ((p k).le_opNorm _).trans ?_
      gcongr with i _
      exact (β i).norm_coe_le_norm s)

lemma norm_nemSeries_le (p : FormalMultilinearSeries ℝ E F) (k : ℕ) :
    ‖(nemSeries p : FormalMultilinearSeries ℝ C(K, E) C(K, F)) k‖ ≤ ‖p k‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- `α ↦ v ∘ α` is analytic at the constant function `z` if `v` is analytic at `z`. -/
theorem analyticAt_nem_const [CompleteSpace F] (v : C(E, F)) (z : E) (hv : AnalyticAt ℝ v z) :
    AnalyticAt ℝ (nem v : C(K, E) → C(K, F)) (ContinuousMap.const K z) := by
  obtain ⟨p, r, hp⟩ := hv
  refine ⟨nemSeries p, r, ?_, hp.r_pos, ?_⟩
  · refine hp.r_le.trans ?_
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (p.summable_norm_mul_pow
        hs)
    gcongr
    exact norm_nemSeries_le p n
  · intro β hβ
    have hβ' : (‖β‖₊ : ENNReal) < r := by simpa [← eNorm_eq_nnNorm] using hβ
    have hsum : Summable fun n => (nemSeries p : FormalMultilinearSeries ℝ C(K, E) C(K, F)) n
        fun _ => β := by
      refine Summable.of_norm_bounded (p.summable_norm_mul_pow (hβ'.trans_le hp.r_le)) fun n => ?_
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, coe_nnNorm]
      gcongr
      exact norm_nemSeries_le p n
    convert hsum.hasSum using 1
    ext s
    have h1 := (hsum.hasSum.map (ContinuousMap.evalCLM ℝ s : C(K, F) →L[ℝ] F)
      (ContinuousMap.evalCLM ℝ s : C(K, F) →L[ℝ] F).continuous)
    have h2 := hp.hasSum (y := β s) (by
      have : (‖β s‖₊ : ENNReal) ≤ ‖β‖₊ := by exact_mod_cast β.norm_coe_le_norm s
      simpa [← eNorm_eq_nnNorm] using this.trans_lt hβ')
    exact h2.unique h1

end NextOrder.Dyn
