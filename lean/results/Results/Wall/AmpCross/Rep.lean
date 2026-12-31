import Results.Wall.AmpCross.Taylor
import Results.Wall.AmpCross.Poly

/-! Polynomial expansion in the translation parameter (package A53). -/

set_option autoImplicit false

open MeasureTheory Metric Filter Topology
open scoped ContDiff ComplexConjugate Nat

noncomputable section

namespace Results.Wall.AmpCross

open D69N (E3)

/-! ### Restriction to a ball -/

/-- The indicator of a ball times an orbital is square integrable. -/
theorem memLp_ball (z : E3) (r : ℝ) (q : Orbital) : MemLp ((ball z r).indicator q) 2 volume :=
  (Lp.memLp q).indicator measurableSet_ball.nullMeasurableSet

/-- Restriction to a ball, as a linear map. -/
def resL (z : E3) (r : ℝ) : Orbital →ₗ[ℂ] Orbital where
  toFun q := (memLp_ball z r q).toLp _
  map_add' q ψ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add q ψ] with x hx
    by_cases h : x ∈ ball z r
    · simp only [Set.indicator_of_mem h, Pi.add_apply]
      exact hx
    · simp [h]
  map_smul' a q := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul a q] with x hx
    by_cases h : x ∈ ball z r <;> simp [h, hx]

/-- `resL` does not increase the norm. -/
theorem norm_resL_le (z : E3) (r : ℝ) (q : Orbital) : ‖resL z r q‖ ≤ 1 * ‖q‖ := by
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  have := MemLp.coeFn_toLp (memLp_ball z r q)
  filter_upwards [this] with x hx
  change ‖(resL z r q : E3 → EuclideanSpace ℂ (Fin 2)) x‖ ≤ _
  rw [show (resL z r q : E3 → EuclideanSpace ℂ (Fin 2)) x = _ from hx]
  exact norm_indicator_le_norm_self _ _

/-- Restriction to a ball. -/
def res (z : E3) (r : ℝ) : Orbital →L[ℂ] Orbital :=
  (resL z r).mkContinuous 1 (norm_resL_le z r)

/-- `res` is the indicator, almost everywhere. -/
theorem res_ae (z : E3) (r : ℝ) (q : Orbital) :
    ∀ᵐ x, res z r q x = (ball z r).indicator q x :=
  MemLp.coeFn_toLp (memLp_ball z r q)

/-- A restriction is supported in the ball. -/
theorem suppIn_res (z : E3) (r : ℝ) (q : Orbital) : SuppIn (ball z r) (res z r q) := by
  filter_upwards [res_ae z r q] with x hx h
  rw [hx, Set.indicator_of_notMem h]

/-- Restriction does nothing to a function supported in the ball. -/
theorem res_of_suppIn {z : E3} {r : ℝ} {q : Orbital} (h : SuppIn (ball z r) q) :
    res z r q = q := by
  refine Lp.ext ?_
  filter_upwards [res_ae z r q, h] with x hx h
  rw [hx]
  by_cases hm : x ∈ ball z r
  · rw [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, h hm]

/-- Restriction does not increase the norm. -/
theorem norm_res_le (z : E3) (r : ℝ) (q : Orbital) : ‖res z r q‖ ≤ ‖q‖ :=
  (norm_resL_le z r q).trans_eq (one_mul _)

/-! ### Translations -/

/-- `shiftOrb p` is translation by `p`, almost everywhere. -/
theorem shift_ae (p : E3) (q : Orbital) : ∀ᵐ x, shiftOrb p q x = q (x - p) :=
  Lp.coeFn_compMeasurePreserving q (measurePreserving_sub_right volume p)

/-- Translation is additive. -/
theorem shift_add (p : E3) (q ψ : Orbital) :
    shiftOrb p (q + ψ) = shiftOrb p q + shiftOrb p ψ :=
  map_add (Lp.compMeasurePreserving _ (measurePreserving_sub_right volume p)) q ψ

/-- Translation is homogeneous. -/
theorem shift_smul (p : E3) (a : ℂ) (q : Orbital) : shiftOrb p (a • q) = a • shiftOrb p q :=
  map_smul (Lp.compMeasurePreservingₗ ℂ _ (measurePreserving_sub_right volume p)) a q

/-! ### Derivatives along lines -/

/-- Every translation coefficient of `F` against a function supported in `B(z,r)` is holomorphic on
the disc of radius `R`, with a bound. -/
def Hol (F : Orbital) (z : E3) (r R N : ℝ) : Prop :=
  ∀ q : Orbital, SuppIn (ball z r) q → ∀ e : E3, ‖e‖ = 1 → ∃ Ψ : ℂ → ℂ,
    DifferentiableOn ℂ Ψ (ball 0 R) ∧ (∀ t ∈ ball (0 : ℂ) R, ‖Ψ t‖ ≤ N * ‖q‖) ∧
      ∀ t : ℝ, |t| < R → Ψ t = inner ℂ (shiftOrb (t • e) q) F

/-- The `k`-th derivative at `0` of `t ↦ ⟨q(· - t e), F⟩`. -/
def der (F : Orbital) (k : ℕ) (e : E3) (q : Orbital) : ℂ :=
  iteratedDeriv k (fun t : ℝ => inner ℂ (shiftOrb (t • e) q) F) 0

variable {F : Orbital} {z : E3} {r R N : ℝ}

/-- Cauchy's estimate for `der`. -/
theorem der_bound (H : Hol F z r R N) (hR : 0 < R) {q : Orbital} (hq : SuppIn (ball z r) q)
    {e : E3} (he : ‖e‖ = 1) (k : ℕ) : ‖der F k e q‖ ≤ k ! * (N * ‖q‖) / (R / 2) ^ k := by
  obtain ⟨Ψ, hd, hb, hv⟩ := H q hq e he
  have := iteratedDeriv_real hR hd (g := fun t : ℝ => inner ℂ (shiftOrb (t • e) q) F)
    (fun t ht => (hv t ht).symm) k
  rw [der, this]
  exact coeff_bound hR hd hb k

/-- Taylor expansion along a line. -/
theorem der_expansion (H : Hol F z r R N) (hR : 0 < R) {q : Orbital} (hq : SuppIn (ball z r) q)
    {e : E3} (he : ‖e‖ = 1) {t : ℝ} (ht : |t| ≤ R / 4) (m : ℕ) :
    ‖inner ℂ (shiftOrb (t • e) q) F
        - ∑ k ∈ Finset.range m, (k ! : ℂ)⁻¹ * (t : ℂ) ^ k * der F k e q‖
      ≤ 2 * (N * ‖q‖) * (2 * |t| / R) ^ m := by
  obtain ⟨Ψ, hd, hb, hv⟩ := H q hq e he
  have htn : ‖(t : ℂ)‖ = |t| := by simp
  have h1 := taylor_bound hR hd hb (t := (t : ℂ)) (by rwa [htn]) m
  rw [htn, hv t (by linarith)] at h1
  have h2 : ∀ k, der F k e q = iteratedDeriv k Ψ 0 := fun k =>
    iteratedDeriv_real hR hd (g := fun t : ℝ => inner ℂ (shiftOrb (t • e) q) F)
      (fun t ht => (hv t ht).symm) k
  simpa only [h2] using h1

/-- The pairing is smooth along lines. -/
theorem der_contDiffAt (H : Hol F z r R N) (hR : 0 < R) {q : Orbital} (hq : SuppIn (ball z r) q)
    {e : E3} (he : ‖e‖ = 1) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ => inner ℂ (shiftOrb (t • e) q) F) 0 := by
  obtain ⟨Ψ, hd, -, hv⟩ := H q hq e he
  exact contDiffAt_real hR hd (fun t ht => (hv t ht).symm) n

/-- `der` is additive on functions supported in the ball. -/
theorem der_add (H : Hol F z r R N) (hR : 0 < R) {q ψ : Orbital} (hq : SuppIn (ball z r) q)
    (hψ : SuppIn (ball z r) ψ) {e : E3} (he : ‖e‖ = 1) (k : ℕ) :
    der F k e (q + ψ) = der F k e q + der F k e ψ := by
  have h : (fun t : ℝ => inner ℂ (shiftOrb (t • e) (q + ψ)) F)
      = (fun t : ℝ => inner ℂ (shiftOrb (t • e) q) F)
        + fun t : ℝ => inner ℂ (shiftOrb (t • e) ψ) F := by
    funext t
    rw [Pi.add_apply, shift_add, inner_add_left]
  rw [der, h]
  exact iteratedDeriv_add (der_contDiffAt H hR hq he k) (der_contDiffAt H hR hψ he k)

/-- `der` is conjugate homogeneous. -/
theorem der_smul (k : ℕ) (e : E3) (a : ℂ) (q : Orbital) :
    der F k e (a • q) = conj a * der F k e q := by
  have h : (fun t : ℝ => inner ℂ (shiftOrb (t • e) (a • q)) F)
      = fun t : ℝ => conj a * inner ℂ (shiftOrb (t • e) q) F := by
    funext t
    rw [shift_smul, inner_smul_left]
  rw [der, h, iteratedDeriv_const_mul_field]
  rfl

/-- The derivative, as a linear functional of the restriction (conjugated). -/
def derL (H : Hol F z r R N) (hR : 0 < R) (k : ℕ) (e : E3) (he : ‖e‖ = 1) : Orbital →ₗ[ℂ] ℂ where
  toFun q := conj (der F k e (res z r q))
  map_add' q ψ := by
    rw [map_add, der_add H hR (suppIn_res _ _ _) (suppIn_res _ _ _) he, map_add]
  map_smul' a q := by
    rw [map_smul, der_smul, map_mul, Complex.conj_conj]
    rfl

/-- `derL` is bounded. -/
theorem norm_derL_le (H : Hol F z r R N) (hR : 0 < R) (hN : 0 ≤ N) (k : ℕ) (e : E3)
    (he : ‖e‖ = 1) (q : Orbital) : ‖derL H hR k e he q‖ ≤ k ! * N / (R / 2) ^ k * ‖q‖ := by
  change ‖conj (der F k e (res z r q))‖ ≤ _
  rw [RCLike.norm_conj]
  refine (der_bound H hR (suppIn_res _ _ _) he k).trans ?_
  have h1 := norm_res_le z r q
  calc (k ! : ℝ) * (N * ‖res z r q‖) / (R / 2) ^ k
      ≤ (k ! : ℝ) * (N * ‖q‖) / (R / 2) ^ k := by gcongr
    _ = k ! * N / (R / 2) ^ k * ‖q‖ := by ring

/-- The Riesz representative of the derivative. -/
def rep (H : Hol F z r R N) (hR : 0 < R) (hN : 0 ≤ N) (k : ℕ) (e : E3) (he : ‖e‖ = 1) : Orbital :=
  (InnerProductSpace.toDual ℂ Orbital).symm
    ((derL H hR k e he).mkContinuous _ (norm_derL_le H hR hN k e he))

/-- The defining property of `rep`. -/
theorem inner_rep (H : Hol F z r R N) (hR : 0 < R) (hN : 0 ≤ N) (k : ℕ) (e : E3) (he : ‖e‖ = 1)
    (q : Orbital) : inner ℂ q (rep H hR hN k e he) = der F k e (res z r q) := by
  rw [← inner_conj_symm, rep, InnerProductSpace.toDual_symm_apply]
  change conj (conj (der F k e (res z r q))) = _
  rw [Complex.conj_conj]

/-! ### Smooth test functions -/

/-- Pairing with a smooth test function in the spin component `s`. -/
theorem inner_test (p : E3) (g : E3 → ℝ) (s : Fin 2) (q χ : Orbital)
    (hq : ∀ᵐ x, q x = (g x : ℂ) • EuclideanSpace.single s (1 : ℂ)) :
    inner ℂ (shiftOrb p q) χ = ∫ x, χ x s * (g (x - p) : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have h2 := (measurePreserving_sub_right volume p).quasiMeasurePreserving.ae hq
  filter_upwards [shift_ae p q, h2] with x h1 h2
  rw [h1, h2, inner_smul_left, EuclideanSpace.inner_single_left]
  simp [mul_comm]

/-- Spin components are square integrable. -/
theorem memLp_comp (χ : Orbital) (s : Fin 2) : MemLp (fun x => χ x s) 2 volume :=
  (EuclideanSpace.proj s : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).comp_memLp' (Lp.memLp χ)

/-- For a smooth test function the pairing is a smooth function of the translation. -/
theorem contDiff_test (g : E3 → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (s : Fin 2)
    (q : Orbital) (hq : ∀ᵐ x, q x = (g x : ℂ) • EuclideanSpace.single s (1 : ℂ)) (n : ℕ) :
    ContDiff ℝ n fun v : E3 => inner ℂ (shiftOrb v q) F := by
  set g' : E3 → ℂ := fun u => (g (-u) : ℂ) with hg'
  have h1 : HasCompactSupport g' :=
    (hc.comp_homeomorph (Homeomorph.neg E3)).comp_left Complex.ofReal_zero
  have h2 : ContDiff ℝ n g' :=
    Complex.ofRealCLM.contDiff.comp ((hg.of_le (by exact_mod_cast le_top)).comp contDiff_neg)
  have h3 := h1.contDiff_convolution_right (𝕜 := ℝ) (n := n) (μ := volume)
    (ContinuousLinearMap.mul ℝ ℂ)
    ((memLp_comp F s).locallyIntegrable (by norm_num)) h2
  have h4 : (fun v : E3 => inner ℂ (shiftOrb v q) F)
      = convolution (fun x => F x s) g' (ContinuousLinearMap.mul ℝ ℂ) volume := by
    funext v
    rw [inner_test v g s q F hq, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [hg']
  rw [h4]
  exact h3

/-- For a smooth test function the derivatives are homogeneous polynomials of the direction. -/
theorem der_test_mem (g : E3 → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (s : Fin 2)
    (q : Orbital) (hq : ∀ᵐ x, q x = (g x : ℂ) • EuclideanSpace.single s (1 : ℂ)) (k : ℕ) :
    (fun v => der F k v q) ∈ Hom k := by
  set G : E3 → ℂ := fun v => inner ℂ (shiftOrb v q) F with hG
  have hGs : ContDiff ℝ k G := contDiff_test g hg hc s q hq k
  have h : (fun v => der F k v q) = fun v => iteratedFDeriv ℝ k G 0 fun _ => v := by
    funext v
    set L : ℝ →L[ℝ] E3 := ContinuousLinearMap.toSpanSingleton ℝ v with hL
    have h1 : (fun t : ℝ => inner ℂ (shiftOrb (t • v) q) F) = G ∘ L := by
      funext t
      simp [hG, hL]
    rw [der, h1, iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_right hGs 0 le_rfl, map_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp [hL]
  rw [h]
  exact diag_mem _

/-! ### The expansion -/

/-- The representatives in any direction are combinations of those in finitely many directions. -/
theorem rep_interp (H : Hol F z r R N) (hR : 0 < R) (hN : 0 ≤ N) (k : ℕ) (s : Finset E3)
    (lam : E3 → E3 → ℂ) (hs : ∀ e ∈ s, ‖e‖ = 1)
    (hlam : ∀ p ∈ Hom k, ∀ v, p v = ∑ e ∈ s, lam e v * p e) (v : E3) (hv : ‖v‖ = 1) :
    rep H hR hN k v hv = ∑ e : s, lam e v • rep H hR hN k e (hs e e.2) := by
  set d := rep H hR hN k v hv - ∑ e : s, lam e v • rep H hR hN k e (hs e e.2) with hd
  have hin : ∀ q, inner ℂ q d
      = der F k v (res z r q) - ∑ e : s, lam e v * der F k e (res z r q) := by
    intro q
    simp only [hd, inner_sub_right, inner_sum, inner_smul_right, inner_rep]
  have hzero : ∀ t : Fin 2, ∀ᵐ x, x ∈ ball z r → d x t = 0 := by
    intro t
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((memLp_comp d t).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
      fun g hg hc hsupp => ?_
    have hm : MemLp (fun x => (g x : ℂ) • EuclideanSpace.single t (1 : ℂ)) 2 volume := by
      refine Continuous.memLp_of_hasCompactSupport ?_ ?_
      · exact (Complex.continuous_ofReal.comp hg.continuous).smul continuous_const
      · exact (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).smul_right
    set q := hm.toLp _ with hqd
    have hq : ∀ᵐ x, q x = (g x : ℂ) • EuclideanSpace.single t (1 : ℂ) := hm.coeFn_toLp
    have hsq : SuppIn (ball z r) q := by
      filter_upwards [hq] with x hx hxm
      have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxm (hsupp h)
      simp [hx, this]
    have h0 : inner ℂ q d = 0 := by
      rw [hin, res_of_suppIn hsq, sub_eq_zero,
        hlam _ (der_test_mem g hg hc t q hq k) v, Finset.sum_coe_sort s
          (fun e => lam e v * der F k e q)]
    have h1 := inner_test 0 g t q d hq
    have h2 : shiftOrb (0 : E3) q = q := by
      refine Lp.ext ?_
      filter_upwards [shift_ae 0 q] with x hx
      rw [hx, sub_zero]
    rw [h2, h0] at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have hres : res z r d = 0 := by
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    filter_upwards [res_ae z r d, hzero 0, hzero 1] with x hx h0 h1
    rw [hx, Pi.zero_apply]
    by_cases hm : x ∈ ball z r
    · rw [Set.indicator_of_mem hm]
      ext t
      fin_cases t
      exacts [h0 hm, h1 hm]
    · rw [Set.indicator_of_notMem hm]
  have hdd : inner ℂ d d = 0 := by
    have h1 : inner ℂ d d = inner ℂ (res z r d) d := by
      rw [hin d, hin (res z r d), res_of_suppIn (suppIn_res z r d)]
    rw [h1, hres, inner_zero_left]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hdd)

/-- The translation coefficient is a polynomial of degree `< m` in the translation, up to an error
of order `m`, with coefficients bounded functionals. -/
theorem expansion (H : Hol F z r R N) (hR : 0 < R) (hN : 0 ≤ N) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → E3 → ℂ) (c : ι → Orbital),
      (∀ i, Continuous (P i)) ∧ (∀ i y, IsPoly m fun x => P i (x - y)) ∧
        ∀ q : Orbital, SuppIn (ball z r) q → ∀ v : E3, ‖v‖ ≤ R / 4 →
          ‖inner ℂ (shiftOrb v q) F - ∑ i, P i v * inner ℂ q (c i)‖
            ≤ 2 * (N * ‖q‖) * (2 * ‖v‖ / R) ^ m := by
  choose s lam hs hlamm hlam using fun k => exists_interp k
  have hmem : ∀ k (e : E3), (k ! : ℂ)⁻¹ • lam k e ∈ Hom k := fun k e =>
    Submodule.smul_mem _ _ (hlamm k e)
  refine ⟨(k : Fin m) × s k, inferInstance, fun i => ((i.1 : ℕ) ! : ℂ)⁻¹ • lam i.1 i.2,
    fun i => rep H hR hN i.1 i.2 (hs _ _ i.2.2), fun i => Hom.continuous (hmem _ _),
    fun i y => Hom.isPoly (hmem _ _) i.1.2 y, fun q hq v hv => ?_⟩
  obtain ⟨u, hu, hvu⟩ := exists_unit v
  have h1 := der_expansion H hR hq hu (t := ‖v‖) (by rwa [abs_norm]) m
  rw [abs_norm, ← hvu] at h1
  have h2 : ∑ i : (k : Fin m) × s k,
      (((i.1 : ℕ) ! : ℂ)⁻¹ • lam i.1 i.2) v * inner ℂ q (rep H hR hN i.1 i.2 (hs _ _ i.2.2))
        = ∑ k ∈ Finset.range m, (k ! : ℂ)⁻¹ * (‖v‖ : ℂ) ^ k * der F k u q := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : der F k u q = inner ℂ q (rep H hR hN k u hu) := by
      rw [inner_rep, res_of_suppIn hq]
    rw [h3, rep_interp H hR hN k (s k) (lam k) (hs k) (hlam k) u hu, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h4 : lam k e v = (‖v‖ : ℂ) ^ (k : ℕ) * lam k e u := by
      conv_lhs => rw [hvu]
      exact Hom.smul_eq (hlamm k e) _ _
    rw [inner_smul_right, Pi.smul_apply, smul_eq_mul, h4]
    ring
  rw [h2]
  exact h1

end Results.Wall.AmpCross
