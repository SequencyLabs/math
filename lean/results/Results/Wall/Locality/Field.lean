import Results.Wall.Locality.Basic
import Results.Wall.Locality.Commute
import Results.Wall.Locality.Mul

/-! Package A3: the field outside the region, functions of the electrons, and the estimates. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall

open Loc

namespace Loc

/-- Smearing the field with a function of one spin component. -/
theorem ann_single {n : ℕ} {g : E3 → ℂ} (hg : MemLp g 2 volume) (σ₀ : Fin 2) :
    ∃ f : Orbital, (∀ᵐ x, f x = EuclideanSpace.single σ₀ (g x)) ∧
      ∀ Ψ : Sec (n + 1), ann f Ψ = ∫ x, conj (g x) • fld Ψ x σ₀ := by
  have hm : MemLp (fun x => EuclideanSpace.single σ₀ (g x)) 2 volume := by
    refine hg.of_le ?_ (.of_forall fun x => by rw [PiLp.norm_single])
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_single σ₀)).comp_aestronglyMeasurable
      hg.aestronglyMeasurable
  refine ⟨hm.toLp _, hm.coeFn_toLp, fun Ψ => ?_⟩
  rw [(isFld_fld Ψ).ann_eq, Finset.sum_eq_single σ₀]
  · refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, PiLp.single_apply, ite_eq_left rfl]
  · intro σ _ hσ
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, PiLp.single_apply, ite_eq_right hσ, map_zero, zero_smul, Pi.zero_apply]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `conj g • G` is integrable for `g`, `G` in `L²`. -/
theorem integrable_conj_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E3 → ℂ}
    (hg : MemLp g 2 volume) {G : E3 → E} (hG : MemLp G 2 volume) :
    Integrable (fun x => conj (g x) • G x) volume := by
  have mc : MemLp (fun x => conj (g x)) 2 volume := hg.star
  have h : MemLp ((fun x => conj (g x)) • G) 1 volume := mc.smul hG
  exact memLp_one_iff_integrable.1 h

/-- A function in `L²` that integrates to zero against all `L²` functions vanishing on `U`
vanishes outside `U`. -/
theorem ae_eq_zero_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Set E3} (hU : MeasurableSet U) {D : E3 → E} (mD : MemLp D 2 volume)
    (h : ∀ g : E3 → ℂ, MemLp g 2 volume → (∀ x ∈ U, g x = 0) → ∫ x, conj (g x) • D x = 0) :
    ∀ᵐ x, x ∉ U → D x = 0 := by
  have h0 : Uᶜ.indicator D =ᵐ[volume] 0 := by
    have mD' : MemLp (Uᶜ.indicator D) 2 volume := mD.indicator hU.compl.nullMeasurableSet
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hs => ?_) fun s hs hμ => ?_
    · have : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact (mD'.restrict s).integrable one_le_two
    · set g : E3 → ℂ := (s ∩ Uᶜ).indicator fun _ => (1 : ℂ) with hg
      have mg : MemLp g 2 volume :=
        memLp_indicator_const 2 (hs.inter hU.compl).nullMeasurableSet 1
          (Or.inr ((measure_mono Set.inter_subset_left).trans_lt hμ).ne)
      have e := h g mg fun x hx =>
        Set.indicator_of_notMem (show x ∉ s ∩ Uᶜ from fun k => k.2 hx) _
      rw [← integral_indicator hs, ← e]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ U <;> simp [hg, h1, h2]
  filter_upwards [h0] with x hx hxU
  rwa [Set.indicator_of_mem (Set.mem_compl hxU)] at hx

end Loc

/-- `a(x) M = M a(x)` for `x ∉ U`. -/
theorem LocalIn.fld {U : Set E3} (hU : MeasurableSet U) {M : Op} (h : LocalIn U M) {n : ℕ}
    (Ψ : Sec (n + 1)) (σ : Fin 2) :
    ∀ᵐ x, x ∉ U → Results.Wall.fld (M (n + 1) Ψ) x σ = M n (Results.Wall.fld Ψ x σ) := by
  have m1 : MemLp (fun x => Results.Wall.fld (M (n + 1) Ψ) x σ) 2 volume :=
    (isFld_fld (M (n + 1) Ψ)).memLp σ
  have m0 : MemLp (fun x => Results.Wall.fld Ψ x σ) 2 volume := (isFld_fld Ψ).memLp σ
  have m2 : MemLp (fun x => M n (Results.Wall.fld Ψ x σ)) 2 volume := (M n).comp_memLp' m0
  have key := ae_eq_zero_off hU (m1.sub m2) fun g mg hgU => by
    obtain ⟨f, hf, hann⟩ := ann_single (n := n) mg σ
    have hfU : SuppIn Uᶜ f := by
      filter_upwards [hf] with x hx hxU
      rw [hx, hgU x (not_not.1 hxU), PiLp.single_eq_zero_iff]
    have e1 : ann f (M (n + 1) Ψ) = M n (ann f Ψ) := DFunLike.congr_fun (h n f hfU).1 Ψ
    have e2 : ∫ x, conj (g x) • Results.Wall.fld (M (n + 1) Ψ) x σ
        = ∫ x, conj (g x) • M n (Results.Wall.fld Ψ x σ) := by
      rw [← hann (M (n + 1) Ψ), e1, hann Ψ,
        ← (M n).integral_comp_comm (integrable_conj_smul mg m0)]
      simp only [map_smul]
    simp only [Pi.sub_apply, smul_sub]
    exact (integral_sub (integrable_conj_smul mg m1) (integrable_conj_smul mg m2)).trans
      (sub_eq_zero.2 e2)
  filter_upwards [key] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)

/-- `M` commutes with functions of the number of electrons in `U` and of the electrons outside. -/
theorem LocalIn.comm_mul {U : Set E3} (hU : MeasurableSet U) {M : Op} (h : LocalIn U M) {n : ℕ}
    {F : Pos n → ℂ} (hm : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x)
    (hF : ∀ x x' : Pos n, (∀ i, x i ∈ U ↔ x' i ∈ U) → (∀ i, x i ∉ U → x' i = x i) → F x = F x') :
    Commute (M n) (mulOp F) := by
  have main : ∀ (n : ℕ) (F : Pos n → ℂ), Sym F C →
      (∀ x x' : Pos n, (∀ i, x i ∈ U ↔ x' i ∈ U) → (∀ i, x i ∉ U → x' i = x i) → F x = F x') →
      ∀ Ψ : Sec n, M n (mulOp F Ψ) = mulOp F (M n Ψ) := by
    -- on the vectors inside `U` the function is a number
    have base : ∀ (n : ℕ) (F : Pos n → ℂ), Sym F C →
        (∀ x x' : Pos n, (∀ i, x i ∈ U ↔ x' i ∈ U) → (∀ i, x i ∉ U → x' i = x i) → F x = F x') →
        ∀ (Ψ D : Sec n), Inside U n D →
          (inner ℂ D (M n (mulOp F Ψ) - mulOp F (M n Ψ)) : ℂ) = 0 := by
      intro n F hsym hF Ψ D hD
      obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ x : Pos n, (∀ i, x i ∈ U) → F x = c := by
        by_cases hx : ∃ x : Pos n, ∀ i, x i ∈ U
        · obtain ⟨x0, h0⟩ := hx
          exact ⟨F x0, fun x hx => hF _ _ (fun i => iff_of_true (hx i) (h0 i))
            fun i hi => absurd (hx i) hi⟩
        · exact ⟨0, fun x h => absurd ⟨x, h⟩ hx⟩
      have hsym' : Sym (fun x => conj (F x)) C :=
        ⟨Complex.continuous_conj.measurable.comp hsym.meas,
          fun x => by rw [RCLike.norm_conj]; exact hsym.bound x,
          fun π x => by rw [hsym.symm]⟩
      have key : ∀ η : Sec n, Inside U n η → ∀ χ : Sec n,
          (inner ℂ η (mulOp F χ) : ℂ) = c * inner ℂ η χ := by
        intro η hη χ
        have e : mulOp (fun x => conj (F x)) η = conj c • η :=
          mulOp_inside hU hsym' (fun x hx => by rw [hc x hx]) hη
        rw [← inner_conj_symm, inner_mulOp hsym, e, inner_smul_right, map_mul, Complex.conj_conj,
          inner_conj_symm]
      have h1 : Inside U n (ContinuousLinearMap.adjoint (M n) D) := hD.map h.adj
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left (M n), key _ h1, key _ hD,
        ContinuousLinearMap.adjoint_inner_left, sub_self]
    intro n
    induction n with
    | zero =>
      intro F hsym hF Ψ
      exact sub_eq_zero.1 (inner_self_eq_zero.1 (base 0 F hsym hF Ψ _ trivial))
    | succ n ih =>
      intro F hsym hF Ψ
      refine sub_eq_zero.1 (inner_self_eq_zero.1 (base (n + 1) F hsym hF Ψ _ fun g hg => ?_))
      rw [map_sub, sub_eq_zero, (isFld_fld _).ann_eq, (isFld_fld _).ann_eq]
      refine Finset.sum_congr rfl fun σ _ => integral_congr_ae ?_
      filter_upwards [hg, h.fld hU (mulOp F Ψ) σ, h.fld hU Ψ σ, fld_mulOp hsym Ψ σ,
        fld_mulOp hsym (M (n + 1) Ψ) σ] with x g0 h1 h2 h3 h4
      by_cases hx : x ∈ U
      · rw [g0 (not_not.2 hx)]
        simp
      · have hFx : ∀ y y' : Pos n, (∀ i, y i ∈ U ↔ y' i ∈ U) → (∀ i, y i ∉ U → y' i = y i) →
            F (Fin.cons x y) = F (Fin.cons x y') := by
          intro y y' a b
          refine hF _ _ (fun i => ?_) (fun i => ?_)
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero]
            · simp only [Fin.cons_succ]; exact a j
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero, implies_true]
            · simp only [Fin.cons_succ]; exact b j
        rw [h1 hx, h3, h4, h2 hx, ih _ (hsym.cons x) hFx]
  exact ContinuousLinearMap.ext fun Ψ => main n F ⟨hm, hC, hs⟩ hF Ψ

/-- The projection onto "no electron in `U`" acts outside `U` only. -/
theorem out_local {U : Set E3} (hU : MeasurableSet U) : LocalIn U (out U) := by
  set G : (m : ℕ) → Pos m → ℂ := fun _ => {x | ∀ i, x i ∉ U}.indicator fun _ => (1 : ℂ) with hG
  have hout : ∀ m, out U m = mulOp (G m) := fun m => rfl
  have hsym : ∀ m, Sym (G m) 1 := by
    intro m
    have hmeas : MeasurableSet {x : Pos m | ∀ i, x i ∉ U} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply i hU).compl
    refine ⟨measurable_const.indicator hmeas, fun x => ?_, fun π x => ?_⟩
    · exact (norm_indicator_le_norm_self _ _).trans (by simp)
    · have e : (∀ i, (x ∘ π) i ∉ U) ↔ ∀ i, x i ∉ U :=
        ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
      simp only [hG]
      by_cases hx : ∀ i, x i ∉ U
      · exact (Set.indicator_of_mem (e.2 hx) _).trans
          (Set.indicator_of_mem hx fun _ => (1 : ℂ)).symm
      · exact (Set.indicator_of_notMem (mt e.1 hx) _).trans
          (Set.indicator_of_notMem hx fun _ => (1 : ℂ)).symm
  have hsa : ∀ (m : ℕ) (a b : Sec m), (inner ℂ (out U m a) b : ℂ) = inner ℂ a (out U m b) := by
    intro m a b
    have e : (fun x => conj (G m x)) = G m := by
      funext x
      by_cases hx : x ∈ {x : Pos m | ∀ i, x i ∉ U}
      · simp only [hG, Set.indicator_of_mem hx, map_one]
      · simp only [hG, Set.indicator_of_notMem hx, map_zero]
    rw [hout, inner_mulOp (hsym m), e]
  have hann : ∀ (m : ℕ) (f : Orbital), SuppIn Uᶜ f → ∀ Ψ : Sec (m + 1),
      ann f (out U (m + 1) Ψ) = out U m (ann f Ψ) := by
    intro m f hf Ψ
    have i1 : ∀ σ : Fin 2, Integrable (fun x => conj (f x σ) • Results.Wall.fld Ψ x σ) volume :=
      fun σ => integrable_conj_smul (memLp_component f σ) ((isFld_fld Ψ).memLp σ)
    rw [(isFld_fld _).ann_eq, (isFld_fld Ψ).ann_eq, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← (out U m).integral_comp_comm (i1 σ)]
    refine integral_congr_ae ?_
    filter_upwards [hf, fld_mulOp (hsym (m + 1)) Ψ σ] with x f0 h1
    rw [map_smul]
    by_cases hx : x ∈ U
    · rw [f0 (not_not.2 hx)]
      simp
    · have e : (fun y : Pos m => G (m + 1) (Fin.cons x y)) = G m := by
        funext y
        have e : (∀ i : Fin (m + 1), Fin.cons (α := fun _ => E3) x y i ∉ U) ↔ ∀ i, y i ∉ U := by
          rw [Fin.forall_fin_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hx, not_false_eq_true, true_and]
        simp only [hG]
        by_cases hy : ∀ i, y i ∉ U
        · exact (Set.indicator_of_mem (s := {z : Pos (m + 1) | ∀ i, z i ∉ U}) (e.2 hy) _).trans
            (Set.indicator_of_mem (s := {z : Pos m | ∀ i, z i ∉ U}) hy fun _ => (1 : ℂ)).symm
        · exact (Set.indicator_of_notMem (s := {z : Pos (m + 1) | ∀ i, z i ∉ U})
              (mt e.1 hy) _).trans
            (Set.indicator_of_notMem (s := {z : Pos m | ∀ i, z i ∉ U}) hy fun _ => (1 : ℂ)).symm
      rw [hout (m + 1), h1, e, hout m]
  intro m f hf
  refine ⟨ContinuousLinearMap.ext fun Ψ => hann m f hf Ψ, ContinuousLinearMap.ext fun w => ?_⟩
  show out U (m + 1) (cre f w) = cre f (out U m w)
  refine ext_inner_left ℂ fun y => ?_
  rw [← hsa, inner_cre_right, hann m f hf, hsa, ← inner_cre_right]

/-- `⟨n_U^2⟩` and `⟨n_U⟩` do not grow by more than `‖M‖²`. -/
theorem LocalIn.avg_cnt_le {U : Set E3} (hU : MeasurableSet U) {M : Op} (h : LocalIn U M) {n : ℕ}
    (Ψ : Sec n) (k : ℕ) :
    avg (fun x => cnt U x ^ k) (wf (M n Ψ)) ≤ ‖M n‖ ^ 2 * avg (fun x => cnt U x ^ k) (wf Ψ) := by
  set G : Pos n → ℂ := fun x => ((Real.sqrt (cnt U x ^ k) : ℝ) : ℂ) with hG
  have h0 : ∀ x : Pos n, 0 ≤ cnt U x := fun x =>
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : ∀ x : Pos n, cnt U x ≤ n := fun x => by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
    exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have hn : ∀ x, ‖G x‖ = Real.sqrt (cnt U x ^ k) := fun x => by
    rw [hG, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hm : Measurable G := by
    have : Measurable fun x : Pos n => cnt U x :=
      Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator hU).comp (measurable_pi_apply i)
    exact Complex.measurable_ofReal.comp (this.pow_const k).sqrt
  have hb : ∀ x, ‖G x‖ ≤ Real.sqrt ((n : ℝ) ^ k) := fun x => by
    rw [hn]
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (h0 x) (h1 x) k)
  have hs : ∀ (π : Equiv.Perm (Fin n)) x, G (x ∘ π) = G x := fun π x => by
    have : cnt U (x ∘ π) = cnt U x :=
      Equiv.sum_comp π fun i => U.indicator (fun _ => (1 : ℝ)) (x i)
    simp only [hG, this]
  have hc : Commute (M n) (mulOp G) := h.comm_mul hU hm hb hs fun x x' e _ => by
    have : cnt U x = cnt U x' := Finset.sum_congr rfl fun i _ => by
      classical
      simp only [Set.indicator_apply, e i]
    simp only [hG, this]
  have key : ∀ Φ : Sec n, ‖mulOp G Φ‖ ^ 2 = avg (fun x => cnt U x ^ k) (wf Φ) := by
    intro Φ
    rw [← avg_one]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
    filter_upwards [wf_mulOp ⟨hm, hb, hs⟩ Φ s] with x hx
    rw [hx, norm_mul, mul_pow, hn, Real.sq_sqrt (pow_nonneg (h0 x) k), one_mul]
  have e : mulOp G (M n Ψ) = M n (mulOp G Ψ) := (DFunLike.congr_fun hc.eq Ψ).symm
  rw [← key, ← key, e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((M n).le_opNorm _) 2

/-- The commutator with the field in the window: `Σ_σ ∫_U ‖[a(x), M]Ψ‖² ≤ 4‖M‖² ⟨n_U⟩`. -/
theorem LocalIn.comm_fld_le {U : Set E3} (hU : MeasurableSet U) {M : Op} (h : LocalIn U M)
    {C : ℝ} (hC : ∀ n, ‖M n‖ ≤ C) {n : ℕ} (Ψ : Sec (n + 1)) :
    ∑ σ, ∫ x in U, ‖Results.Wall.fld (M (n + 1) Ψ) x σ - M n (Results.Wall.fld Ψ x σ)‖ ^ 2
      ≤ 4 * C ^ 2 * avg (cnt U) (wf Ψ) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have sq : ∀ {G : E3 → Sec n}, MemLp G 2 volume → IntegrableOn (fun x => ‖G x‖ ^ 2) U :=
    fun mG => (mG.integrable_norm_pow two_ne_zero).integrableOn
  have tot : ∀ Φ : Sec (n + 1), ∑ σ, ∫ x in U, ‖Results.Wall.fld Φ x σ‖ ^ 2
      = avg (cnt U) (wf Φ) := by
    intro Φ
    have e := integral_fld_sq Φ (χ := U.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hU) (C := 1) fun x => by
        rw [← Real.norm_eq_abs]
        exact (norm_indicator_le_norm_self _ _).trans (by simp)
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) e
    rw [← integral_indicator hU]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ U <;> simp [hx]
  have hA : 0 ≤ avg (cnt U) (wf Ψ) := by
    rw [← tot]
    exact Finset.sum_nonneg fun σ _ => integral_nonneg fun x => by positivity
  have hM : avg (cnt U) (wf (M (n + 1) Ψ)) ≤ C ^ 2 * avg (cnt U) (wf Ψ) := by
    have e := h.avg_cnt_le hU Ψ 1
    simp only [pow_one] at e
    exact e.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC _) 2) hA)
  have each : ∀ σ : Fin 2,
      ∫ x in U, ‖Results.Wall.fld (M (n + 1) Ψ) x σ - M n (Results.Wall.fld Ψ x σ)‖ ^ 2
        ≤ 2 * (∫ x in U, ‖Results.Wall.fld (M (n + 1) Ψ) x σ‖ ^ 2)
          + 2 * C ^ 2 * ∫ x in U, ‖Results.Wall.fld Ψ x σ‖ ^ 2 := by
    intro σ
    have m1 := (isFld_fld (M (n + 1) Ψ)).memLp σ
    have m0 := (isFld_fld Ψ).memLp σ
    have m2 : MemLp (fun x => M n (Results.Wall.fld Ψ x σ)) 2 volume := (M n).comp_memLp' m0
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((sq m1).const_mul _) ((sq m0).const_mul _)]
    refine integral_mono (sq (m1.sub m2)) (((sq m1).const_mul _).add ((sq m0).const_mul _))
      fun x => ?_
    have a1 := norm_sub_le (Results.Wall.fld (M (n + 1) Ψ) x σ) (M n (Results.Wall.fld Ψ x σ))
    have a2 : ‖M n (Results.Wall.fld Ψ x σ)‖ ≤ C * ‖Results.Wall.fld Ψ x σ‖ :=
      (M n).le_of_opNorm_le (hC n) _
    have a3 := pow_le_pow_left₀ (norm_nonneg _)
      (a1.trans (add_le_add_right a2 ‖Results.Wall.fld (M (n + 1) Ψ) x σ‖)) 2
    exact a3.trans (le_of_le_of_eq add_sq_le (by ring))
  refine (Finset.sum_le_sum fun σ _ => each σ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tot, tot]
  linarith

end Results.Wall
