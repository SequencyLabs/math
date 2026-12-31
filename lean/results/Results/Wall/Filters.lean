import Results.Wall.Filters.Algebra
import Results.Wall.Filters.Modes

/-! Package A4 "Filters": the operators `S`, `T`, `𝖬` of a test.

* `Filters/Algebra.lean`: projections `P = Σ A_a* Γ A_a`, `T` with `Γ A_a A_b* Γ = δ_{ab} Γ`,
  exponential and norm of `a T + b (P - T)`.
* `Filters/Modes.lean`: the anticommutation relations on vectors, `empt`, locality. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open FiltersAux
open ContinuousLinearMap (adjoint)

/-- The operator `S` of a test moved to `p`. -/
def Test.S {ρ : ℝ} (T : Test ρ) (p : E3) : Op :=
  filtS (fun i => shiftOrb p (T.f i)) (fun i => shiftOrb p (T.g i)) (empt (T.modes p))

/-- The operator `T` of a test moved to `p`. -/
def Test.T {ρ : ℝ} (T : Test ρ) (p : E3) : Op :=
  filtT (fun i => shiftOrb p (T.f i)) (fun i => shiftOrb p (T.g i)) (empt (T.modes p))

namespace FiltersAux

/-! ### The modes of a test -/

/-- All modes of a test moved to `p`, indexed. -/
def fam {ρ : ℝ} (T : Test ρ) (p : E3) (s : (Fin 8 ⊕ Fin 8) ⊕ Fin T.m) : Orbital :=
  shiftOrb p (Sum.elim (Sum.elim T.f T.g) T.h s)

/-- The moved modes of a test are orthonormal. -/
theorem orthonormal_fam {ρ : ℝ} (T : Test ρ) (p : E3) : Orthonormal ℂ (fam T p) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  unfold fam
  rw [inner_shiftOrb]
  exact (orthonormal_iff_ite.1 T.orth) a b

/-- Different modes are orthogonal. -/
theorem inner_fam {ρ : ℝ} (T : Test ρ) (p : E3) {a b : (Fin 8 ⊕ Fin 8) ⊕ Fin T.m} (h : a ≠ b) :
    (inner ℂ (fam T p a) (fam T p b) : ℂ) = 0 :=
  (orthonormal_fam T p).2 h

/-- Every mode has norm one. -/
theorem inner_fam_self {ρ : ℝ} (T : Test ρ) (p : E3) (a : (Fin 8 ⊕ Fin 8) ⊕ Fin T.m) :
    (inner ℂ (fam T p a) (fam T p a) : ℂ) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, (orthonormal_fam T p).1 a]
  simp

/-- The moved modes lie in the window. -/
theorem suppIn_fam {ρ : ℝ} (T : Test ρ) (p : E3) (a : (Fin 8 ⊕ Fin 8) ⊕ Fin T.m) :
    SuppIn (win ρ p) (fam T p a) :=
  suppIn_shiftOrb p (T.smooth a)

/-- The list of modes in terms of the indexed family. -/
theorem modes_eq {ρ : ℝ} (T : Test ρ) (p : E3) :
    T.modes p = List.ofFn (fun i => fam T p (.inl (.inl i)))
      ++ List.ofFn (fun i => fam T p (.inl (.inr i)))
      ++ List.ofFn (fun i => fam T p (.inr i)) := by
  simp only [Test.modes, List.map_append, List.map_ofFn]
  rfl

/-- Every mode of the list belongs to the family. -/
theorem exists_fam {ρ : ℝ} (T : Test ρ) (p : E3) {w : Orbital} (hw : w ∈ T.modes p) :
    ∃ a, fam T p a = w := by
  rw [modes_eq] at hw
  simp only [List.mem_append, List.mem_ofFn] at hw
  rcases hw with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩ <;> exact ⟨_, hi⟩

/-- The moved `f_i` are modes. -/
theorem mem_modes_f {ρ : ℝ} (T : Test ρ) (p : E3) (i : Fin 8) :
    shiftOrb p (T.f i) ∈ T.modes p := by
  rw [modes_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))

/-- The moved `g_i` are modes. -/
theorem mem_modes_g {ρ : ℝ} (T : Test ρ) (p : E3) (i : Fin 8) :
    shiftOrb p (T.g i) ∈ T.modes p := by
  rw [modes_eq]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))

/-- The modes of the list are unit vectors. -/
theorem inner_modes {ρ : ℝ} (T : Test ρ) (p : E3) :
    ∀ w ∈ T.modes p, (inner ℂ w w : ℂ) = 1 := by
  intro w hw
  obtain ⟨a, rfl⟩ := exists_fam T p hw
  exact inner_fam_self T p a

/-- The modes of the list are pairwise orthogonal. -/
theorem pairwise_modes {ρ : ℝ} (T : Test ρ) (p : E3) :
    (T.modes p).Pairwise fun a b => (inner ℂ a b : ℂ) = 0 := by
  rw [modes_eq]
  simp only [List.pairwise_append, List.pairwise_ofFn, List.mem_append, List.mem_ofFn]
  refine ⟨⟨fun i j h => inner_fam T p ?_, fun i j h => inner_fam T p ?_, ?_⟩,
    fun i j h => inner_fam T p ?_, ?_⟩
  · simpa using h.ne
  · simpa using h.ne
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact inner_fam T p (by simp)
  · simpa using h.ne
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ ⟨j, rfl⟩ <;> exact inner_fam T p (by simp)

/-- The modes of the list lie in the window. -/
theorem suppIn_modes {ρ : ℝ} (T : Test ρ) (p : E3) : ∀ w ∈ T.modes p, SuppIn (win ρ p) w := by
  intro w hw
  obtain ⟨a, rfl⟩ := exists_fam T p hw
  exact suppIn_fam T p a

/-! ### The projections -/

/-- `Γ a(g_l) a(f_i) a*(f_j) a*(g_k) Γ = δ_{ij} δ_{lk} Γ`. -/
theorem mode_contract {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) (a b : Fin 8 × Fin 8) (y : Sec n)
    (hy : empt (T.modes p) n y = y) :
    empt (T.modes p) n
        ((two (shiftOrb p (T.f a.1)) (shiftOrb p (T.g a.2)) : Sec (n + 2) →L[ℂ] Sec n)
          (adjoint (two (shiftOrb p (T.f b.1)) (shiftOrb p (T.g b.2))
            : Sec (n + 2) →L[ℂ] Sec n) y))
      = if a = b then y else 0 := by
  have hk : ∀ w ∈ T.modes p, Killed w n y := fun w hw => by
    rw [← hy]
    exact killed_empt (inner_modes T p) (pairwise_modes T p) hw y
  have hadj : ∀ u v : Orbital, adjoint (two u v : Sec (n + 2) →L[ℂ] Sec n) y
      = (cre u : Sec (n + 1) →L[ℂ] Sec (n + 2)) ((cre v : Sec n →L[ℂ] Sec (n + 1)) y) :=
    fun u v => by
      unfold two cre
      rw [ContinuousLinearMap.adjoint_comp]
      rfl
  have h2 : (two (shiftOrb p (T.f a.1)) (shiftOrb p (T.g a.2)) : Sec (n + 2) →L[ℂ] Sec n)
      (adjoint (two (shiftOrb p (T.f b.1)) (shiftOrb p (T.g b.2))
        : Sec (n + 2) →L[ℂ] Sec n) y)
      = ((inner ℂ (fam T p (.inl (.inl a.1))) (fam T p (.inl (.inl b.1))) : ℂ)
        * inner ℂ (fam T p (.inl (.inr a.2))) (fam T p (.inl (.inr b.2)))) • y := by
    rw [hadj]
    exact pair_contract _ _ _ _ (hk _ (mem_modes_f T p a.1)) (hk _ (mem_modes_g T p a.2))
      (inner_fam T p (a := .inl (.inl a.1)) (b := .inl (.inr b.2)) (by simp))
  rw [h2, map_smul, hy]
  by_cases hab : a = b
  · subst hab
    rw [inner_fam_self, inner_fam_self, one_mul, one_smul, ite_eq_left rfl]
  · rw [ite_eq_right hab]
    by_cases h1 : a.1 = b.1
    · have h3 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
      rw [inner_fam T p (a := .inl (.inr a.2)) (b := .inl (.inr b.2)) (by simpa using h3),
        mul_zero, zero_smul]
    · rw [inner_fam T p (a := .inl (.inl a.1)) (b := .inl (.inl b.1)) (by simpa using h1),
        zero_mul, zero_smul]

/-- `S` and `T` are projections with `T ≤ S`, for every number of electrons. -/
theorem proj_all {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) :
    IsStarProjection (T.S p n) ∧ IsStarProjection (T.T p n) ∧ T.S p n * T.T p n = T.T p n ∧
      T.T p n * T.S p n = T.T p n := by
  match n with
  | 0 =>
    have h1 : T.S p 0 = 0 := rfl
    have h2 : T.T p 0 = 0 := rfl
    rw [h1, h2]
    exact ⟨.zero _, .zero _, zero_mul _, zero_mul _⟩
  | 1 =>
    have h1 : T.S p 1 = 0 := rfl
    have h2 : T.T p 1 = 0 := rfl
    rw [h1, h2]
    exact ⟨.zero _, .zero _, zero_mul _, zero_mul _⟩
  | n + 2 =>
    refine filt_proj (H := Sec (n + 2)) (K := Sec n)
      (fun a : Fin 8 × Fin 8 => two (shiftOrb p (T.f a.1)) (shiftOrb p (T.g a.2)))
      (fun i => (i, i)) (fun i j h => (Prod.ext_iff.1 h).1) (Fintype.card_fin 8)
      (empt (T.modes p) n)
      (isStarProjection_empt (inner_modes T p) (pairwise_modes T p) n)
      (mode_contract T p n) (T.S p (n + 2)) (T.T p (n + 2)) ?_ rfl
    rw [Fintype.sum_prod_type]
    rfl

/-! ### Locality -/

/-- `S` as a sum of sandwiches. -/
theorem filtS_eq (f g : Fin 8 → Orbital) (Γ : Op) :
    filtS f g Γ = fun n => ∑ i, ∑ l, sand (f i) (f i) (sand (g l) (g l) Γ) n := by
  funext n
  match n with
  | 0 => exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => rfl).symm
  | 1 =>
    refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_).symm
    change cre (f i) ∘L (0 : Sec 0 →L[ℂ] Sec 0) ∘L ann (f i) = 0
    rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  | n + 2 =>
    change ∑ i, ∑ l, adjoint (two (f i) (g l)) ∘L Γ n ∘L two (f i) (g l) = _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    unfold two
    rw [ContinuousLinearMap.adjoint_comp]
    rfl

/-- `T` as a sum of sandwiches. -/
theorem filtT_eq (f g : Fin 8 → Orbital) (Γ : Op) :
    filtT f g Γ = fun n => (1 / 8 : ℂ) • ∑ i, ∑ j, sand (f i) (f j) (sand (g i) (g j) Γ) n := by
  funext n
  match n with
  | 0 =>
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    · rfl
    · rfl
  | 1 =>
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    · rfl
    · change cre (f i) ∘L (0 : Sec 0 →L[ℂ] Sec 0) ∘L ann (f j) = 0
      rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  | n + 2 =>
    change (1 / 8 : ℂ) • (adjoint (∑ i, two (f i) (g i)) ∘L Γ n ∘L ∑ i, two (f i) (g i)) = _
    rw [adjoint_sum_comp]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    unfold two
    rw [ContinuousLinearMap.adjoint_comp]
    rfl

/-- `𝖬 = log (4/3) T - log (3/2) (S - T)`. -/
theorem op_eq {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) :
    T.op p n = ((Real.log (4 / 3) : ℝ) : ℂ) • T.T p n
      + ((-Real.log (3 / 2) : ℝ) : ℂ) • (T.S p n - T.T p n) := by
  have h : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  change ((Real.log 2 : ℝ) : ℂ) • T.T p n - ((Real.log (3 / 2) : ℝ) : ℂ) • T.S p n = _
  rw [h]
  push_cast
  module

end FiltersAux

open FiltersAux

/-- The product of the operators `1 - a*(w) a(w)` over the modes is a projection, and "no electron
in the window" implies "no mode occupied". -/
theorem Test.empt_proj {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) :
    IsSelfAdjoint (empt (T.modes p) n) ∧ empt (T.modes p) n * empt (T.modes p) n
      = empt (T.modes p) n ∧ out (win ρ p) n * empt (T.modes p) n = out (win ρ p) n := by
  have hP := isStarProjection_empt (inner_modes T p) (pairwise_modes T p) n
  refine ⟨hP.isSelfAdjoint, hP.isIdempotentElem.eq, ?_⟩
  have hU : MeasurableSet (win ρ p) := Metric.isOpen_ball.measurableSet
  have h : empt (T.modes p) n * out (win ρ p) n = out (win ρ p) n :=
    empt_mul_eq fun w hw => num_mul_out hU (suppIn_modes T p w hw) n
  have h' := congrArg star h
  rwa [star_mul, hP.isSelfAdjoint.star_eq, (isSelfAdjoint_out hU n).star_eq] at h'

/-- `S` is a projection. -/
theorem Test.S_proj {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) :
    IsSelfAdjoint (T.S p n) ∧ T.S p n * T.S p n = T.S p n :=
  ⟨(proj_all T p n).1.isSelfAdjoint, (proj_all T p n).1.isIdempotentElem.eq⟩

/-- `T` is a projection with `T ≤ S`. -/
theorem Test.T_proj {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) :
    IsSelfAdjoint (T.T p n) ∧ T.T p n * T.T p n = T.T p n ∧ T.S p n * T.T p n = T.T p n ∧
      T.T p n * T.S p n = T.T p n :=
  ⟨(proj_all T p n).2.1.isSelfAdjoint, (proj_all T p n).2.1.isIdempotentElem.eq,
    (proj_all T p n).2.2.1, (proj_all T p n).2.2.2⟩

/-- `S` acts in the window only. -/
theorem Test.S_local {ρ : ℝ} (T : Test ρ) (p : E3) : LocalIn (win ρ p) (T.S p) := by
  have hf := fun i => suppIn_modes T p _ (mem_modes_f T p i)
  have hg := fun i => suppIn_modes T p _ (mem_modes_g T p i)
  unfold Test.S
  rw [filtS_eq]
  exact localIn_sum _ fun i _ => localIn_sum _ fun l _ =>
    localIn_sand (localIn_sand (localIn_empt (suppIn_modes T p)) (hg l) (hg l)) (hf i) (hf i)

/-- `T` acts in the window only. -/
theorem Test.T_local {ρ : ℝ} (T : Test ρ) (p : E3) : LocalIn (win ρ p) (T.T p) := by
  have hf := fun i => suppIn_modes T p _ (mem_modes_f T p i)
  have hg := fun i => suppIn_modes T p _ (mem_modes_g T p i)
  unfold Test.T
  rw [filtT_eq]
  exact (localIn_sum _ fun i _ => localIn_sum _ fun j _ =>
    localIn_sand (localIn_sand (localIn_empt (suppIn_modes T p)) (hg i) (hg j))
      (hf i) (hf j)).smul _

/-- `𝖬` acts in the window only. -/
theorem Test.op_local {ρ : ℝ} (T : Test ρ) (p : E3) : LocalIn (win ρ p) (T.op p) := by
  have e : T.op p = fun n => ((Real.log (4 / 3) : ℝ) : ℂ) • T.T p n
      + ((-Real.log (3 / 2) : ℝ) : ℂ) • (T.S p n + (-1 : ℂ) • T.T p n) := by
    funext n
    rw [op_eq, neg_one_smul, ← sub_eq_add_neg]
  rw [e]
  exact ((T.T_local p).smul _).add
    (((T.S_local p).add ((T.T_local p).smul (-1))).smul _)

/-- `𝖬` is self-adjoint. -/
theorem Test.op_sa {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) : IsSelfAdjoint (T.op p n) := by
  obtain ⟨hS, hT, -, -⟩ := proj_all T p n
  rw [op_eq]
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  exact ((hr _).smul hT.isSelfAdjoint).add
    ((hr _).smul (hS.isSelfAdjoint.sub hT.isSelfAdjoint))

/-- `‖𝖬‖ ≤ 1`. -/
theorem Test.norm_op_le {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) : ‖T.op p n‖ ≤ 1 := by
  obtain ⟨hS, hT, -, hTS⟩ := proj_all T p n
  rw [op_eq]
  refine norm_filters hS hT hTS ?_ ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  · rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

/-- `e^𝖬 = (1 + T)(1 - S/3)`. -/
theorem Test.exp_op {ρ : ℝ} (T : Test ρ) (p : E3) (n : ℕ) :
    expOp 1 (T.op p) n = (1 + T.T p n) * (1 - (1 / 3 : ℂ) • T.S p n) := by
  obtain ⟨hS, hT, hST, hTS⟩ := proj_all T p n
  have e : expOp 1 (T.op p) n = NormedSpace.exp (T.op p n) := by
    unfold expOp
    rw [Complex.ofReal_one, one_smul]
  rw [e, op_eq]
  refine exp_filters hS hT hST hTS ?_ ?_
  · rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  · rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

/-- The site operators `Σ_α w_{jα} 𝖬_{jα}` form a family of windows in the sense of `Wins`. -/
theorem exists_wins {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3)
    (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {w : Fin m → Fin k → ℝ} (hw : IsWeight w) :
    ∃ W : Wins ρ, ∃ e : W.m = m, (∀ j, W.p j = p (Fin.cast e j)) ∧
      (∀ j n, W.M j n = ∑ α, (w (Fin.cast e j) α : ℂ) • (T α).op (W.p j) n) ∧
      ∀ n, W.tot n = siteOp T p w n := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  refine ⟨{
    m := m
    p := p
    M := fun j n => ∑ α, (w j α : ℂ) • (T α).op (p j) n
    sep := hp
    loc := fun j => localIn_sum _ fun α _ => ((T α).op_local (p j)).smul _
    sa := fun j n => isSelfAdjoint_sum _ fun α _ => (hr _).smul ((T α).op_sa (p j) n)
    norm := fun j n => ?_ }, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun α _ => ?_) (hw.2 j))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw.1 j α)]
  exact mul_le_of_le_one_right (hw.1 j α) ((T α).norm_op_le (p j) n)

/-- The site operator is self-adjoint. -/
theorem siteOp_sa {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3) (w : Fin m → Fin k → ℝ)
    (n : ℕ) : IsSelfAdjoint (siteOp T p w n) := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  exact isSelfAdjoint_sum _ fun j _ => isSelfAdjoint_sum _ fun α _ =>
    (hr _).smul ((T α).op_sa (p j) n)

/-- The site operator of `m` sites has norm at most `m`. -/
theorem norm_siteOp_le {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3)
    {w : Fin m → Fin k → ℝ} (hw : IsWeight w) (n : ℕ) : ‖siteOp T p w n‖ ≤ m := by
  have h : ∀ j ∈ Finset.univ, ‖∑ α, (w j α : ℂ) • (T α).op (p j) n‖ ≤ (1 : ℝ) := by
    intro j _
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun α _ => ?_) (hw.2 j))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw.1 j α)]
    exact mul_le_of_le_one_right (hw.1 j α) ((T α).norm_op_le (p j) n)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  simp

/-- There is no test for `ρ ≤ 0`. -/
theorem Test.rho_pos {ρ : ℝ} (T : Test ρ) : 0 < ρ := by
  by_contra h
  push Not at h
  obtain ⟨φ, -, -, h1, h2⟩ := T.smooth (Sum.inl (Sum.inl 0))
  have h3 : tsupport φ = ∅ := by
    refine Set.subset_empty_iff.1 (h1.trans ?_)
    rw [win, Metric.ball_eq_empty.2 (by linarith)]
  have h4 : φ = 0 := tsupport_eq_empty_iff.1 h3
  rw [h4] at h2
  have h5 := T.orth.1 (Sum.inl (Sum.inl 0))
  have h6 : Sum.elim (Sum.elim T.f T.g) T.h (Sum.inl (Sum.inl 0)) = 0 :=
    Lp.ext (h2.trans (Lp.coeFn_zero _ _ _).symm)
  rw [h6, norm_zero] at h5
  exact zero_ne_one h5

end Results.Wall
