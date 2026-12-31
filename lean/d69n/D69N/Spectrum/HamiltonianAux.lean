/-
D69N formalization, spectral bridge: auxiliary facts for `D69N/Spectrum/Hamiltonian.lean`.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Spectrum.EnergyForm
public import D69N.Spectrum.FormOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Auxiliary facts for the Hamiltonian

* The spectrum of a self-adjoint operator is real (`mem_resolventSet_of_im_ne_zero`).
* `1/|x_j − y|²` and `1/|x_j − x_k|²` are locally integrable on `(ℝ³)^N`, so the Coulomb potential
  times a function in `C_c^∞` is square integrable (`memLp_coulomb_mul`).
* The Coulomb potential and the second derivatives under a relabelling of the electrons
  (`coulomb_comp_perm`, `partialDeriv_perm_relation`).
* Integration by parts of a weak derivative against the gradient of a test function
  (`integral_conj_partialDeriv_mul`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## Self-adjoint operators have real spectrum -/

section SelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a symmetric operator `T`: `|Im z| ‖x‖ ≤ ‖z x − T x‖` for all `x ∈ D(T)`. -/
theorem abs_im_mul_norm_le {T : H →ₗ.[ℂ] H} (hT : T.IsFormalAdjoint T) (z : ℂ) (x : T.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖z • (x : H) - T x‖ := by
  rcases eq_or_ne (x : H) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero]
    exact norm_nonneg _
  have h1 : (inner ℂ (x : H) (T x)).im = 0 := by
    have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (x : H) (T x))
    rw [hT x x, Complex.conj_im] at h
    linarith
  have h2 : (inner ℂ (x : H) (z • (x : H) - T x)).im = z.im * ‖(x : H)‖ ^ 2 := by
    have h : inner ℂ (x : H) (x : H) = ((‖(x : H)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [inner_sub_right, inner_smul_right, h, Complex.sub_im, h1, sub_zero, Complex.im_mul_ofReal]
  have h3 : |z.im| * ‖(x : H)‖ ^ 2 ≤ ‖(x : H)‖ * ‖z • (x : H) - T x‖ := by
    rw [← abs_of_nonneg (sq_nonneg ‖(x : H)‖), ← abs_mul, ← h2]
    exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  have h4 : 0 < ‖(x : H)‖ := norm_pos_iff.2 h0
  refine le_of_mul_le_mul_left ?_ h4
  calc ‖(x : H)‖ * (|z.im| * ‖(x : H)‖) = |z.im| * ‖(x : H)‖ ^ 2 := by ring
    _ ≤ _ := h3

/-- **The spectrum of a self-adjoint operator is real**: `z` is in the resolvent set as soon as
`Im z ≠ 0`. -/
theorem mem_resolventSet_of_im_ne_zero [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z.im ≠ 0) : z ∈ T.resolventSet := by
  have hsymm : T.IsFormalAdjoint T := by
    have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at h
  have hz0 : 0 < |z.im| := abs_pos.2 hz
  rw [mem_resolventSet_iff_bijective_sub]
  constructor
  · intro x y hxy
    have h := abs_im_mul_norm_le hsymm z (x - y)
    have h0 : z • ((x - y : T.domain) : H) - T (x - y) = 0 := by
      rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub, sub_sub_sub_comm]
      exact sub_eq_zero.2 hxy
    rw [h0, norm_zero] at h
    have h1 := nonpos_of_mul_nonpos_right h hz0
    exact sub_eq_zero.1 (Subtype.ext (norm_le_zero_iff.1 h1))
  · -- `(x, T x) ↦ z x − T x` on the graph, which is a Hilbert space
    have : CompleteSpace T.graph := (show _root_.IsClosed _ from hT.isClosed).completeSpace_coe
    let F : T.graph →L[ℂ] H :=
      (z • ContinuousLinearMap.fst ℂ H H - ContinuousLinearMap.snd ℂ H H).comp T.graph.subtypeL
    have hF : ∀ x : T.domain, F ⟨((x : H), T x), T.mem_graph x⟩ = z • (x : H) - T x := fun _ => rfl
    have hex : ∀ p : T.graph, ∃ x : T.domain, p = ⟨((x : H), T x), T.mem_graph x⟩ := by
      intro p
      obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff T).1 p.2
      exact ⟨x, Subtype.ext (Prod.ext h1.symm h2.symm)⟩
    have hbd : ∀ p, ‖p‖ ≤ (⟨|z.im|⁻¹ + ‖z‖ * |z.im|⁻¹ + 1, by positivity⟩ : NNReal) * ‖F p‖ := by
      intro p
      obtain ⟨x, rfl⟩ := hex p
      rw [hF]
      have h1 : ‖(x : H)‖ ≤ |z.im|⁻¹ * ‖z • (x : H) - T x‖ := by
        rw [le_inv_mul_iff₀ hz0]
        exact abs_im_mul_norm_le hsymm z x
      have h2 : ‖T x‖ ≤ ‖z‖ * ‖(x : H)‖ + ‖z • (x : H) - T x‖ := by
        rw [← norm_smul]
        exact norm_le_norm_add_norm_sub _ _
      have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
      have h4 : 0 ≤ |z.im|⁻¹ * ‖z • (x : H) - T x‖ := by positivity
      refine max_le ?_ ?_
      · change ‖(x : H)‖ ≤ (|z.im|⁻¹ + ‖z‖ * |z.im|⁻¹ + 1) * _
        nlinarith [norm_nonneg (z • (x : H) - T x), mul_nonneg (norm_nonneg z) h4]
      · change ‖T x‖ ≤ (|z.im|⁻¹ + ‖z‖ * |z.im|⁻¹ + 1) * _
        nlinarith
    have hcl : IsClosed (F.range : Set H) := by
      have h := (F.antilipschitz_of_bound hbd).isClosed_range F.uniformContinuous
      rw [LinearMap.coe_range]
      exact h
    have htop : F.range = ⊤ := by
      rw [← hcl.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff,
        Submodule.eq_bot_iff]
      intro y hy
      have hy' : ∀ x : T.domain, inner ℂ (starRingEnd ℂ z • y) (x : H) = inner ℂ y (T x) := by
        intro x
        have h : inner ℂ y (z • (x : H) - T x) = 0 :=
          Submodule.inner_left_of_mem_orthogonal (K := F.range) ⟨_, hF x⟩ hy
        rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h
        rw [inner_smul_left, Complex.conj_conj, h]
      have hmem := LinearPMap.mem_adjoint_domain_of_exists y ⟨_, hy'⟩
      have hval := LinearPMap.adjoint_apply_eq hT.dense_domain ⟨y, hmem⟩ hy'
      have key : ∃ x : T.domain, (x : H) = y ∧ T x = starRingEnd ℂ z • y := by
        have h : (y, starRingEnd ℂ z • y) ∈ T.adjoint.graph := by
          rw [← hval]
          exact T.adjoint.mem_graph ⟨y, hmem⟩
        rw [LinearPMap.isSelfAdjoint_def.mp hT] at h
        exact (LinearPMap.mem_graph_iff T).1 h
      obtain ⟨x, h1, h2⟩ := key
      have h := abs_im_mul_norm_le hsymm (starRingEnd ℂ z) x
      rw [h2, h1, sub_self, norm_zero, Complex.conj_im, abs_neg] at h
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hz0)
    intro g
    obtain ⟨p, hp⟩ := (LinearMap.range_eq_top.1 htop) g
    obtain ⟨x, rfl⟩ := hex p
    exact ⟨x, hp⟩

end SelfAdjoint

/-! ## The Coulomb potential times a test function -/

variable {N : ℕ}

/-- `1/|x − y|²` is locally integrable on `ℝ³`. -/
theorem locallyIntegrable_inv_norm_sub_sq (y : E3) :
    LocallyIntegrable fun x : E3 => (1 / ‖x - y‖) ^ 2 := by
  have h0 : LocallyIntegrable fun x : E3 => (1 / ‖x‖) ^ 2 := by
    refine locallyIntegrable_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by simp) (by rw [finrank_euclideanSpace_fin]; norm_num) (.of_forall fun x => ?_)
      (by fun_prop : Measurable _).aestronglyMeasurable
    rw [Real.rpow_neg (norm_nonneg x)]
    simp
  have h := (locallyIntegrable_map_homeomorph (Homeomorph.subRight y) (μ := volume)
    (f := fun x : E3 => (1 / ‖x‖) ^ 2)).mp
  rw [show ⇑(Homeomorph.subRight y) = fun x => x - y from rfl, map_sub_right_eq_self] at h
  exact h h0

/-- If `f` is locally integrable on `ℝ³`, then `x ↦ f(x_j)` is locally integrable on `(ℝ³)^N`. -/
theorem locallyIntegrable_comp_electron {f : E3 → ℝ} (hf : LocallyIntegrable f) (j : Fin N) :
    LocallyIntegrable fun x : Pos N => f (x j) := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  rcases lt_or_ge R 0 with hR0 | hR0
  · rw [Metric.closedBall_eq_empty.2 hR0, Set.subset_empty_iff] at hR
    rw [hR]
    exact integrableOn_empty
  refine IntegrableOn.mono_set ?_ hR
  rw [closedBall_pi _ hR0, IntegrableOn, volume_pos_eq_pi, Measure.restrict_pi_pi]
  let μ : Fin N → Measure E3 := fun _ => volume.restrict (Metric.closedBall 0 R)
  have : ∀ i, IsFiniteMeasure (μ i) := fun _ =>
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact @integrable_comp_eval (Fin N) _ (fun _ => E3) _ μ ℝ _ this j f
    (hf.integrableOn_isCompact (isCompact_closedBall 0 R))

/-- The shear `x_j ↦ x_j − x_k` (`j ≠ k`) of `(ℝ³)^N`; the other coordinates are not moved. -/
noncomputable def shear {j k : Fin N} (hjk : j ≠ k) : Pos N ≃L[ℝ] Pos N :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ (Pos N) -
      (ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) j).comp (ContinuousLinearMap.proj k))
    (ContinuousLinearMap.id ℝ (Pos N) +
      (ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) j).comp (ContinuousLinearMap.proj k))
    (by ext x : 1; simp [hjk.symm])
    (by ext x : 1; simp [hjk.symm])

/-- The `j`-th coordinate of the shear is `x_j − x_k`. -/
theorem shear_apply_self {j k : Fin N} (hjk : j ≠ k) (x : Pos N) : shear hjk x j = x j - x k := by
  simp [shear]

/-- If `f` is locally integrable on `ℝ³` and `j ≠ k`, then `x ↦ f(x_j − x_k)` is locally integrable
on `(ℝ³)^N`. -/
theorem locallyIntegrable_comp_electron_sub {f : E3 → ℝ} (hf : LocallyIntegrable f)
    {j k : Fin N} (hjk : j ≠ k) : LocallyIntegrable fun x : Pos N => f (x j - x k) := by
  have h1 := locallyIntegrable_comp_electron hf j
  have h2 : LocallyIntegrable (fun x : Pos N => f (x j)) (Measure.map (shear hjk) volume) := by
    have hh : (Measure.map (shear hjk) (volume : Measure (Pos N))).IsAddHaarMeasure :=
      (shear hjk).isAddHaarMeasure_map volume
    rw [Measure.isAddLeftInvariant_eq_smul (Measure.map (shear hjk) (volume : Measure (Pos N)))
      volume]
    refine locallyIntegrable_iff.2 fun K hK => ?_
    rw [IntegrableOn, Measure.restrict_smul]
    exact (h1.integrableOn_isCompact hK).smul_measure_nnreal
  have h3 := (locallyIntegrable_map_homeomorph (shear hjk).toHomeomorph).1 h2
  refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
  change f (shear hjk x j) = _
  rw [shear_apply_self]

/-- If `w²` is locally integrable and `φ ∈ C_c^∞`, then `w φ ∈ L²`. -/
theorem memLp_weight_mul {w : Pos N → ℝ} (hw : Measurable w)
    (h : LocallyIntegrable fun x => w x ^ 2) {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    MemLp (fun x => (w x : ℂ) * φ x) 2 volume := by
  refine (memLp_two_iff _).2 ⟨(Complex.measurable_ofReal.comp hw).aestronglyMeasurable.mul
    hφ.1.continuous.aestronglyMeasurable, ?_⟩
  have h1 : HasCompactSupport fun x => ‖φ x‖ ^ 2 :=
    hφ.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have h2 : Continuous fun x => ‖φ x‖ ^ 2 := hφ.1.continuous.norm.pow 2
  refine (h.integrable_smul_right_of_hasCompactSupport h2 h1).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul]

/-- `φ(x)/|x_j − y|` is square integrable for `φ ∈ C_c^∞`. -/
theorem memLp_attraction_mul (j : Fin N) (y : E3) {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    MemLp (fun x => ((1 / ‖x j - y‖ : ℝ) : ℂ) * φ x) 2 volume :=
  memLp_weight_mul (by fun_prop)
    (locallyIntegrable_comp_electron (locallyIntegrable_inv_norm_sub_sq y) j) hφ

/-- `φ(x)/|x_j − x_k|` is square integrable for `φ ∈ C_c^∞`. -/
theorem memLp_repulsion_mul (j k : Fin N) {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    MemLp (fun x => ((1 / ‖x j - x k‖ : ℝ) : ℂ) * φ x) 2 volume := by
  by_cases hjk : j = k
  · simp [hjk]
  · refine memLp_weight_mul (by fun_prop) ?_ hφ
    simpa only [sub_zero] using
      locallyIntegrable_comp_electron_sub (locallyIntegrable_inv_norm_sub_sq 0) hjk

/-- `I_N(Y,Z) φ ∈ L²` for `φ ∈ C_c^∞`. -/
theorem memLp_coulomb_mul (mol : Molecule) {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    MemLp (fun x => (coulomb mol N x : ℂ) * φ x) 2 volume := by
  have h1 : MemLp (fun x => ∑ j : Fin N, ∑ m : Fin mol.M,
      ((mol.charge m : ℝ) : ℂ) * (((1 / ‖x j - mol.pos m‖ : ℝ) : ℂ) * φ x)) 2 volume :=
    memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun m _ =>
      (memLp_attraction_mul j (mol.pos m) hφ).const_mul _
  have h2 : MemLp (fun x => ∑ j : Fin N, ∑ k : Fin N with j < k,
      ((1 / ‖x j - x k‖ : ℝ) : ℂ) * φ x) 2 volume :=
    memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => memLp_repulsion_mul j k hφ
  have h3 : MemLp (fun x => (nuclearRepulsion mol : ℂ) * φ x) 2 volume := hφ.memLp_two.const_mul _
  refine ((h1.neg.add h2).add h3).ae_eq (Filter.Eventually.of_forall fun x => ?_)
  simp only [coulomb, Pi.add_apply, Pi.neg_apply, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_sum, add_mul, neg_mul, Finset.sum_mul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_one_div]

/-! ## Relabelling the electrons, complex conjugation, integration by parts -/

/-- For a symmetric function `f` that vanishes on the diagonal, twice the sum over the pairs `j < k`
is the sum over all `j`, `k`. -/
theorem two_mul_sum_pairs (f : Fin N → Fin N → ℝ) (hs : ∀ j k, f j k = f k j)
    (h0 : ∀ j, f j j = 0) :
    2 * ∑ j : Fin N, ∑ k : Fin N with j < k, f j k = ∑ j : Fin N, ∑ k : Fin N, f j k := by
  have h1 : ∑ j : Fin N, ∑ k : Fin N with k < j, f j k
      = ∑ j : Fin N, ∑ k : Fin N with j < k, f j k := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hs]
  rw [two_mul]
  nth_rewrite 2 [← h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j k with h | h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · rw [ite_eq_right h.not_lt, ite_eq_right h.not_gt, h, h0, add_zero]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

/-- The Coulomb potential does not change when the electrons are relabelled. -/
theorem coulomb_comp_perm (mol : Molecule) (π : Equiv.Perm (Fin N)) (x : Pos N) :
    coulomb mol N (x ∘ π) = coulomb mol N x := by
  have h1 : ∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖(x ∘ π) j - mol.pos m‖
      = ∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - mol.pos m‖ :=
    Equiv.sum_comp π fun j => ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - mol.pos m‖
  have h2 : ∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖(x ∘ π) j - (x ∘ π) k‖
      = ∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖x j - x k‖ := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
    rw [two_mul_sum_pairs _ (fun j k => by rw [norm_sub_rev]) (fun j => by simp),
      two_mul_sum_pairs _ (fun j k => by rw [norm_sub_rev]) (fun j => by simp)]
    calc ∑ j, ∑ k, 1 / ‖(x ∘ π) j - (x ∘ π) k‖
        = ∑ j, ∑ k, 1 / ‖(x ∘ π) j - x k‖ :=
          Finset.sum_congr rfl fun j _ => Equiv.sum_comp π fun k => 1 / ‖(x ∘ π) j - x k‖
      _ = ∑ j, ∑ k, 1 / ‖x j - x k‖ := Equiv.sum_comp π fun j => ∑ k, 1 / ‖x j - x k‖
  rw [coulomb, coulomb, h1, h2]

/-- If `φ'(x ∘ π) = c φ(x)` for all `x`, then `(∂_{j,a}φ')(x ∘ π) = c (∂_{π j,a}φ)(x)`. -/
theorem partialDeriv_perm_relation {φ φ' : Pos N → ℂ} (hφ : IsTestFunction φ)
    (hφ' : IsTestFunction φ') {π : Equiv.Perm (Fin N)} {c : ℂ} (h : ∀ x, φ' (x ∘ π) = c * φ x)
    (j : Fin N) (a : Fin 3) (x : Pos N) :
    partialDeriv φ' j a (x ∘ π) = c * partialDeriv φ (π j) a x := by
  rw [← partialDeriv_comp_perm π x (hφ'.1.differentiable (by simp) _) j a]
  have e : (fun x : Pos N => φ' (x ∘ π)) = fun x => c * φ x := funext h
  rw [e, partialDeriv, partialDeriv, fderiv_const_mul (hφ.1.differentiable (by simp) _)]
  simp

/-- `∂_{j,a} conj(φ) = conj(∂_{j,a} φ)`. -/
theorem partialDeriv_conj {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (j : Fin N) (a : Fin 3)
    (x : Pos N) : partialDeriv (fun x => starRingEnd ℂ (φ x)) j a x
      = starRingEnd ℂ (partialDeriv φ j a x) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := φ x)).comp x
    (hφ.1.differentiable (by simp) x).hasFDerivAt
  have e : (fun x => starRingEnd ℂ (φ x)) = Complex.conjCLE.toContinuousLinearMap ∘ φ := rfl
  rw [partialDeriv, e, h.fderiv]
  rfl

/-- The complex conjugate of a test function is a test function. -/
theorem IsTestFunction.conj {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    IsTestFunction fun x => starRingEnd ℂ (φ x) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ.1, hφ.2.comp_left (map_zero _)⟩

/-- Integration by parts against a test function:
`∫ conj(∂_{j,a}φ) G = ∫ conj(−∂_{j,a}∂_{j,a}φ) F` if `G` is the weak derivative `∂F/∂x_{j,a}`. -/
theorem integral_conj_partialDeriv_mul {φ F G : Pos N → ℂ} (hφ : IsTestFunction φ) {j : Fin N}
    {a : Fin 3} (h : HasWeakPartial F G j a) :
    ∫ x, starRingEnd ℂ (partialDeriv φ j a x) * G x
      = ∫ x, starRingEnd ℂ (-partialDeriv (partialDeriv φ j a) j a x) * F x := by
  have h1 := h _ (hφ.partialDeriv j a).conj
  simp only [partialDeriv_conj (hφ.partialDeriv j a)] at h1
  simp only [map_neg, neg_mul, integral_neg]
  rw [← neg_eq_iff_eq_neg] at h1
  simp only [mul_comm (starRingEnd ℂ _)]
  exact h1.symm

end D69N
