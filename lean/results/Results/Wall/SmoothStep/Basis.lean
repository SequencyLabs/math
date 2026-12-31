import Results.Wall.SmoothStep.Key

/-! The rescaled test functions, and Parseval for polynomials in `x`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {r n : ℕ}

/-- Rescaling keeps smoothness. -/
theorem sc_smooth (h : ℝ) {g : E3 → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (sc h g) :=
  contDiff_const.mul (hg.comp (contDiff_const_smul h⁻¹))

/-- The support of a rescaled test function. -/
theorem sc_tsupport {h : ℝ} (h0 : 0 < h) {g : E3 → ℂ}
    (hg : tsupport g ⊆ Metric.ball 0 1 \ {0}) : tsupport (sc h g) ⊆ Metric.ball 0 h := by
  have h1 : tsupport (sc h g) ⊆ (fun x : E3 => h⁻¹ • x) ⁻¹' tsupport g := by
    refine closure_minimal (fun x hx => ?_)
      ((isClosed_tsupport g).preimage (continuous_const_smul h⁻¹))
    refine subset_tsupport g fun e => hx ?_
    simp [sc, e]
  exact fun x hx => (smul_mem_ball h0 x).1 (hg (h1 hx)).1

/-- A rescaled test function has compact support. -/
theorem sc_compactSupport {h : ℝ} (h0 : 0 < h) {g : E3 → ℂ}
    (hg : tsupport g ⊆ Metric.ball 0 1 \ {0}) : HasCompactSupport (sc h g) :=
  (isCompact_closedBall (0 : E3) h).of_isClosed_subset (isClosed_tsupport _)
    ((sc_tsupport h0 hg).trans Metric.ball_subset_closedBall)

/-- Second derivatives of a rescaled function. -/
theorem fderiv2_sc {h : ℝ} {g : E3 → ℂ} (hg : ContDiff ℝ ∞ g) (b : Fin 3) :
    (fun x => fderiv ℝ (fun y => fderiv ℝ (sc h g) y (EuclideanSpace.single b 1)) x
        (EuclideanSpace.single b 1))
      = fun x => ((h⁻¹ : ℝ) : ℂ) * (((h⁻¹ : ℝ) : ℂ) * sc h (fun t => fderiv ℝ (fun s =>
          fderiv ℝ g s (EuclideanSpace.single b 1)) t (EuclideanSpace.single b 1)) x) := by
  have hg1 : ContDiff ℝ ∞ fun s => fderiv ℝ g s (EuclideanSpace.single b 1) :=
    (hg.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  rw [fderiv_sc (hg.differentiable (by simp)) b]
  funext x
  have d : DifferentiableAt ℝ (sc h fun s => fderiv ℝ g s (EuclideanSpace.single b 1)) x :=
    (sc_smooth h hg1).differentiable (by simp) x
  rw [fderiv_const_mul d, smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (fderiv_sc (h := h) (hg1.differentiable (by simp)) b) x)

/-- The norm of `eh h g` is the norm of `g` on the unit ball. -/
theorem int_eh_eh {h : ℝ} (h0 : 0 < h) {g g' : E3 → ℂ} :
    ∫ y, conj (eh h g y) * eh h g' y = ∫ t in Metric.ball (0 : E3) 1, conj (g t) * g' t := by
  have e : ∫ t in Metric.ball (0 : E3) 1, conj (g t) * eh h g' (h • t)
      = (((Real.sqrt (h ^ 3))⁻¹ : ℝ) : ℂ)
        * ∫ t in Metric.ball (0 : E3) 1, conj (g t) * g' t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun t ht => ?_
    have h1 : h⁻¹ • (h • t) = t := inv_smul_smul₀ h0.ne' t
    have h2 : h • t ∈ Metric.ball (0 : E3) h := (smul_mem_ball h0 _).1 (by rw [h1]; exact ht)
    unfold eh
    rw [Set.indicator_of_mem h2]
    simp only [sc, h1]
    ring
  rw [int_eh h0, e]
  linear_combination (∫ t in Metric.ball (0 : E3) 1, conj (g t) * g' t) * sc_const h0

/-- `eh h g` lives in `|x| < h`. -/
theorem eh_supp {h : ℝ} {g : E3 → ℂ} {x : E3} (hx : eh h g x ≠ 0) : ‖x‖ < h := by
  by_contra hc
  exact hx (Set.indicator_of_notMem (by simpa using hc) _)

/-- Parseval in `x` for a function which is a polynomial on `|x| < h` and vanishes outside. -/
theorem parseval {d K : ℕ} {e : Fin K → E3 → ℂ} (he : ∀ β, IsPoly d (e β))
    (hexp : ∀ F, IsPoly d F → ∀ x, F x = ∑ β, (∫ y in Metric.ball (0 : E3) 1,
      conj (e β y) * F y) * e β x) {h : ℝ} (h0 : 0 < h) {Z p H : Pos (n + 2) → ℂ}
    (hZ : ∀ z x, Z (Function.update z 0 x) = Z z)
    (hp : ∀ z, IsPoly d fun x => p (Function.update z 0 x))
    (hH : ∀ z, H z = ((ix h (z 0) : ℝ) : ℂ) * (Z z * p z)) (mH : MemLp H 2 volume) :
    ∫ z, ‖H z‖ ^ 2
      = ∑ β, ∫ z, ‖ten (bb h) (fun x => conj (eh h (e β) x)) H z‖ ^ 2 := by
  have hee := memLp_bb h
  have meb : ∀ β, MemLp (eh h (e β)) 2 volume := fun β => memLp_eh h0 (he β)
  have pt : ∀ z, H z = ∑ β, ten (eh h (e β)) (fun x => conj (eh h (e β) x)) H z := by
    intro z
    have xi : ∀ β, xint (fun x => conj (eh h (e β) x)) H z
        = Z z * ∫ y, conj (eh h (e β) y) * p (Function.update z 0 y) := by
      intro β
      unfold xint
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : eh h (e β) y = 0
      · simp [hy]
      · have e1 : ix h y = 1 := by
          rcases ix_cases h y with ⟨_, e⟩ | ⟨e, _⟩
          · exact e
          · exact absurd (eh_supp hy) e
        simp only [hH, Function.update_self, e1, Complex.ofReal_one, one_mul, hZ]
        ring
    rcases ix_cases h (z 0) with ⟨hx, e1⟩ | ⟨hx, e1⟩
    · have h1 := eh_expand (e := e) hexp h0 (hp z) hx
      simp only [Function.update_eq_self] at h1
      rw [hH, e1, Complex.ofReal_one, one_mul, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      unfold ten
      rw [xi]
      ring
    · have h1 : ∀ β, eh h (e β) (z 0) = 0 := fun β => by
        by_contra hc
        exact hx (eh_supp hc)
      rw [hH, e1]
      simp [ten, h1]
  have mt : ∀ β, MemLp (ten (eh h (e β)) (fun x => conj (eh h (e β) x)) H) 2 volume := fun β =>
    (ten_bound (meb β) (memLp_conj (meb β)) mH).1
  have one : ∀ β, ((∫ z, ‖ten (bb h) (fun x => conj (eh h (e β) x)) H z‖ ^ 2 : ℝ) : ℂ)
      = ∫ z, conj (H z) * ten (eh h (e β)) (fun x => conj (eh h (e β) x)) H z := by
    intro β
    have mv : MemLp (ten (bb h) (fun x => conj (eh h (e β) x)) H) 2 volume :=
      (ten_bound hee (memLp_conj (meb β)) mH).1
    have h1 : ∫ z, conj (ten (bb h) (fun x => conj (eh h (e β) x)) H z)
          * ten (bb h) (fun x => conj (eh h (e β) x)) H z
        = ∫ z, conj (ten (eh h (e β)) (fun x => conj (eh h (e β) x)) H z) * H z := by
      rw [adj1 hee (memLp_conj (meb β)) mv mH]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      simp only [Complex.conj_conj, conj_bb]
      rw [ten_ten, int_bb h0, one_mul]
    rw [← int_conj_self]
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [← integral_conj, ← integral_conj] at h2
    simp only [map_mul, Complex.conj_conj] at h2
    calc ∫ z, conj (ten (bb h) (fun x => conj (eh h (e β) x)) H z)
          * ten (bb h) (fun x => conj (eh h (e β) x)) H z
        = ∫ z, ten (bb h) (fun x => conj (eh h (e β) x)) H z
          * conj (ten (bb h) (fun x => conj (eh h (e β) x)) H z) :=
          integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
      _ = ∫ z, ten (eh h (e β)) (fun x => conj (eh h (e β) x)) H z * conj (H z) := h2
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  have total : ((∫ z, ‖H z‖ ^ 2 : ℝ) : ℂ)
      = ((∑ β, ∫ z, ‖ten (bb h) (fun x => conj (eh h (e β) x)) H z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← int_conj_self, Complex.ofReal_sum]
    simp only [one]
    rw [← integral_finsetSum _ fun β _ => int_conj_mul mH (mt β)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← Finset.mul_sum, ← pt z]
  exact_mod_cast total

end Results.Wall.SS
