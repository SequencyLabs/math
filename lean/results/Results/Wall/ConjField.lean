import Results.Wall.Filters
import Results.Wall.ConjField.Alg
import Results.Wall.ConjField.Bounds
import Results.Wall.ConjField.Modes

/-! Package A13: the field rotated by `exp (t M)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- Smooth orthonormal modes whose span contains all modes of the tests. -/
structure IsBasis {ρ : ℝ} {k q : ℕ} (T : Fin k → Test ρ) (e : Fin q → Orbital) : Prop where
  orth : Orthonormal ℂ e
  smooth : ∀ i, SmoothIn (win ρ 0) (e i)
  span : ∀ α i, Sum.elim (Sum.elim (T α).f (T α).g) (T α).h i ∈ Submodule.span ℂ (Set.range e)

/-- A basis of modes exists. -/
theorem exists_basis {ρ : ℝ} {k : ℕ} (T : Fin k → Test ρ) :
    ∃ (q : ℕ) (e : Fin q → Orbital), IsBasis T e := by
  obtain ⟨q, e, h1, h2, h3⟩ := ConjFieldAux.exists_smooth_basis (win ρ 0)
    (fun x : Σ α : Fin k, (Fin 8 ⊕ Fin 8) ⊕ Fin (T α).m =>
      Sum.elim (Sum.elim (T x.1).f (T x.1).g) (T x.1).h x.2)
    (fun x => (T x.1).smooth x.2)
  exact ⟨q, e, h1, h2, fun α i => h3 ⟨α, i⟩⟩

/-- `B_{ji}(t)`. -/
def rotB {ρ : ℝ} {k q m : ℕ} (T : Fin k → Test ρ) (e : Fin q → Orbital) (p : Fin m → E3)
    (w : Fin m → Fin k → ℝ) (t : ℝ) (j : Fin m) (i : Fin q) (n : ℕ) :
    Sec (n + 1) →L[ℂ] Sec n :=
  expOp (-t) (siteOp T p w) n ∘L ann (shiftOrb (p j) (e i)) ∘L expOp t (siteOp T p w) (n + 1)
    - ann (shiftOrb (p j) (e i))

namespace ConjFieldAux

variable {ρ : ℝ} {k q m : ℕ} {T : Fin k → Test ρ} {e : Fin q → Orbital} {p : Fin m → E3}
  {w : Fin m → Fin k → ℝ}

/- The instance search for completeness is slow on these nested subtypes. -/
instance (n : ℕ) : CompleteSpace (Sec n) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (n l : ℕ) : CompleteSpace (Sec n →L[ℂ] Sec l) := inferInstance

/-- The operator of the site `j`. -/
def siteM (T : Fin k → Test ρ) (p : Fin m → E3) (w : Fin m → Fin k → ℝ) (j : Fin m) : Op :=
  fun n => ∑ α, (w j α : ℂ) • (T α).op (p j) n

/-- The copies of the modes at all sites are orthonormal. -/
theorem orth_sites (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) :
    Orthonormal ℂ (fun x : Fin m × Fin q => shiftOrb (p x.1) (e x.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨j, i⟩ ⟨j', i'⟩
  by_cases h : j = j'
  · subst h
    rw [inner_shiftOrb, orthonormal_iff_ite.1 he.orth]
    simp [Prod.ext_iff]
  · rw [ite_eq_right (fun hc => h (Prod.ext_iff.1 hc).1)]
    exact inner_shift_far (hp j j' h) (suppIn_of_smoothIn (he.smooth i))
      (suppIn_of_smoothIn (he.smooth i'))

/-- A mode of a test, moved to the site `j`, lies in the span of the modes of that site. -/
theorem mode_mem (he : IsBasis T e) (α : Fin k) (j : Fin m)
    (x : (Fin 8 ⊕ Fin 8) ⊕ Fin (T α).m) :
    shiftOrb (p j) (Sum.elim (Sum.elim (T α).f (T α).g) (T α).h x)
      ∈ Submodule.span ℂ (Set.range fun i => shiftOrb (p j) (e i)) :=
  shift_mem_span (p j) (he.span α x)

/-- All members of `Test.modes` are moved modes. -/
theorem of_mem_modes (α : Fin k) (a : E3) {v : Orbital} (hv : v ∈ (T α).modes a) :
    ∃ x, v = shiftOrb a (Sum.elim (Sum.elim (T α).f (T α).g) (T α).h x) := by
  rw [Test.modes, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  rw [List.mem_append, List.mem_append] at hu
  rcases hu with (h | h) | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨Sum.inl (Sum.inl i), rfl⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨Sum.inl (Sum.inr i), rfl⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨Sum.inr i, rfl⟩

/-- `a(g)` passes through the operator of a test at a site whose modes are orthogonal to `g`. -/
theorem ann_op (he : IsBasis T e) (α : Fin k) (j : Fin m) {g : Orbital}
    (hg : ∀ i, inner ℂ g (shiftOrb (p j) (e i)) = (0 : ℂ)) (n : ℕ) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L (T α).op (p j) (n + 1)
      = (T α).op (p j) n ∘L ann g := by
  have h0 : ∀ x, inner ℂ g (shiftOrb (p j) (Sum.elim (Sum.elim (T α).f (T α).g) (T α).h x))
      = (0 : ℂ) := fun x => inner_span_zero hg (mode_mem he α j x)
  have hf : ∀ i, inner ℂ g (shiftOrb (p j) ((T α).f i)) = (0 : ℂ) := fun i =>
    h0 (Sum.inl (Sum.inl i))
  have hg' : ∀ i, inner ℂ g (shiftOrb (p j) ((T α).g i)) = (0 : ℂ) := fun i =>
    h0 (Sum.inl (Sum.inr i))
  have hΓ : ∀ n, (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L empt ((T α).modes (p j)) (n + 1)
      = empt ((T α).modes (p j)) n ∘L ann g := by
    refine ann_empt _ fun v hv => ?_
    obtain ⟨x, rfl⟩ := of_mem_modes α (p j) hv
    exact h0 x
  have hT := ann_filtT hf hg' (empt ((T α).modes (p j))) hΓ n
  have hS := ann_filtS hf hg' (empt ((T α).modes (p j))) hΓ n
  simp only [Test.op, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  rw [hT, hS]

/-- `a(g)` passes through the operator of a site whose modes are orthogonal to `g`. -/
theorem ann_siteM (he : IsBasis T e) (j : Fin m) {g : Orbital}
    (hg : ∀ i, inner ℂ g (shiftOrb (p j) (e i)) = (0 : ℂ)) (n : ℕ) :
    (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L siteM T p w j (n + 1)
      = siteM T p w j n ∘L ann g := by
  simp only [siteM, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  exact Finset.sum_congr rfl fun α _ => by rw [ann_op he α j hg]

/-- The operators of different sites commute. -/
theorem commute_siteM (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {j j' : Fin m} (h : j ≠ j')
    (n : ℕ) : Commute (siteM T p w j n) (siteM T p w j' n) := by
  have hd : Disjoint (win ρ (p j)) (win ρ (p j')) := by
    rcases le_or_gt ρ 0 with hρ | hρ
    · have : win ρ (p j) = ∅ := Metric.ball_eq_empty.2 (by linarith)
      rw [this]
      exact Set.empty_disjoint _
    · refine Metric.ball_disjoint_ball ?_
      rw [dist_eq_norm]
      linarith [hp j j' h]
  refine Commute.sum_left _ _ _ fun α _ => Commute.sum_right _ _ _ fun β _ => ?_
  exact ((LocalIn.commute (measurableSet_ball : MeasurableSet (win ρ (p j)))
    (measurableSet_ball : MeasurableSet (win ρ (p j'))) hd
    ((T α).op_local (p j)) ((T β).op_local (p j')) n).smul_left _).smul_right _

/-- The operator of a site has norm at most one. -/
theorem norm_siteM_le (hw : IsWeight w) (j : Fin m) (n : ℕ) : ‖siteM T p w j n‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α _ => ?_).trans (hw.2 j))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw.1 j α)]
  exact mul_le_of_le_one_right (hw.1 j α) ((T α).norm_op_le (p j) n)

/-- `M` is the sum of the operators of the sites. -/
theorem siteOp_eq (n : ℕ) : siteOp T p w n = ∑ j, siteM T p w j n := rfl

/-- `a(g)` passes through `exp (t M)` when `g` is orthogonal to all modes. -/
theorem exp_conj_orth (he : IsBasis T e) {g : Orbital}
    (hg : ∀ j i, inner ℂ g (shiftOrb (p j) (e i)) = (0 : ℂ)) (t : ℝ) (n : ℕ) :
    expOp (-t) (siteOp T p w) n ∘L (ann g : Sec (n + 1) →L[ℂ] Sec n)
      ∘L expOp t (siteOp T p w) (n + 1) = ann g := by
  have h : (ann g : Sec (n + 1) →L[ℂ] Sec n) ∘L ((t : ℂ) • siteOp T p w (n + 1))
      = ((t : ℂ) • siteOp T p w n) ∘L ann g := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, siteOp_eq, siteOp_eq,
      ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => ann_siteM he j (hg j) n)
  have h' := exp_intertwine _ _ _ h
  have hi : expOp (-t) (siteOp T p w) n
      ∘L NormedSpace.exp ((t : ℂ) • siteOp T p w n) = 1 := by
    have e1 : (((-t : ℝ)) : ℂ) • siteOp T p w n = -((t : ℂ) • siteOp T p w n) := by
      rw [Complex.ofReal_neg, neg_smul]
    rw [expOp, e1]
    exact exp_neg_mul_exp _
  unfold expOp at hi ⊢
  rw [h', ← ContinuousLinearMap.comp_assoc, hi, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

/-- Only the site of the mode survives in `B_{ji}(t)`. -/
theorem rotB_eq_rot (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) (t : ℝ)
    (j : Fin m) (i : Fin q) (n : ℕ) :
    rotB T e p w t j i n = rot (siteM T p w j n) (siteM T p w j (n + 1))
      (ann (shiftOrb (p j) (e i))) t := by
  set a : Sec (n + 1) →L[ℂ] Sec n := ann (shiftOrb (p j) (e i)) with ha
  set R : Op := fun n => ∑ j' ∈ Finset.univ.erase j, siteM T p w j' n with hR
  have hM : ∀ n, siteOp T p w n = R n + siteM T p w j n := fun n => by
    rw [siteOp_eq]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  have hRA : ∀ (s : ℝ) (n : ℕ), Commute ((s : ℂ) • R n) ((s : ℂ) • siteM T p w j n) := by
    intro s n
    refine (Commute.smul_left ?_ _).smul_right _
    exact Commute.sum_left _ _ _ fun j' hj' => commute_siteM hp (Finset.ne_of_mem_erase hj') n
  have haR : a ∘L ((t : ℂ) • R (n + 1)) = ((t : ℂ) • R n) ∘L a := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    refine congrArg _ ?_
    simp only [hR, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
    refine Finset.sum_congr rfl fun j' hj' => ann_siteM he j' (fun l => ?_) n
    exact (orth_sites he hp).2 (i := (j, i)) (j := (j', l))
      (fun hc => (Finset.ne_of_mem_erase hj') (Prod.ext_iff.1 hc).1.symm)
  have h1 := exp_intertwine _ _ _ haR
  have h2 : NormedSpace.exp (((-t : ℝ) : ℂ) • R n) ∘L NormedSpace.exp ((t : ℂ) • R n) = 1 := by
    have e1 : (((-t : ℝ)) : ℂ) • R n = -((t : ℂ) • R n) := by
      rw [Complex.ofReal_neg, neg_smul]
    rw [e1]
    exact exp_neg_mul_exp _
  have e1 : NormedSpace.exp ((t : ℂ) • siteOp T p w (n + 1))
      = NormedSpace.exp ((t : ℂ) • R (n + 1))
        ∘L NormedSpace.exp ((t : ℂ) • siteM T p w j (n + 1)) := by
    rw [hM, smul_add, exp_add_comm' (hRA t (n + 1))]
    rfl
  have e2 : NormedSpace.exp (((-t : ℝ) : ℂ) • siteOp T p w n)
      = NormedSpace.exp (((-t : ℝ) : ℂ) • siteM T p w j n)
        ∘L NormedSpace.exp (((-t : ℝ) : ℂ) • R n) := by
    rw [hM, smul_add, add_comm, exp_add_comm' (hRA (-t) n).symm]
    rfl
  unfold rotB rot expOp
  rw [← ha, e1, e2]
  refine congrArg (· - a) ?_
  rw [ContinuousLinearMap.comp_assoc]
  refine congrArg _ ?_
  rw [← ContinuousLinearMap.comp_assoc a, h1, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (NormedSpace.exp (((-t : ℝ) : ℂ) • R n)), h2,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- The operator of the site `j` vanishes where no mode of the site is occupied. -/
theorem siteM_comp_empt (he : IsBasis T e) (j : Fin m) (n : ℕ)
    (P : Sec (n + 1) →L[ℂ] Sec (n + 1))
    (hP : ∀ i, (ann (shiftOrb (p j) (e i)) : Sec (n + 1) →L[ℂ] Sec n) ∘L P = 0) :
    siteM T p w j (n + 1) ∘L P = 0 := by
  rw [siteM, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_eq_zero fun α _ => ?_
  have hf : ∀ i, (ann (shiftOrb (p j) ((T α).f i)) : Sec (n + 1) →L[ℂ] Sec n) ∘L P = 0 :=
    fun i => ann_span_comp_zero P hP (mode_mem he α j (Sum.inl (Sum.inl i)))
  have h1 := filtT_comp_zero _ (fun i => shiftOrb (p j) ((T α).g i))
    (empt ((T α).modes (p j))) n P hf
  have h2 := filtS_comp_zero _ (fun i => shiftOrb (p j) ((T α).g i))
    (empt ((T α).modes (p j))) n P hf
  rw [ContinuousLinearMap.smul_comp, Test.op, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, h1, h2]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [smul_apply, sub_apply, zero_apply]
  rw [show ∀ c : ℂ, c • (0 : Sec (n + 1)) = 0 from fun c => smul_zero c,
    show ∀ c : ℂ, c • (0 : Sec (n + 1)) = 0 from fun c => smul_zero c, sub_zero]
  exact smul_zero _

/-- `Σ_σ conj (f x σ) v x σ` integrates to `⟨f, v⟩`. -/
theorem sum_integral_inner (f v : Orbital) :
    ∑ σ, ∫ x, starRingEnd ℂ (f x σ) * v x σ = inner ℂ f v := by
  have hm : ∀ (u : Orbital) (σ : Fin 2), MemLp (fun x => u x σ) 2 volume := fun u σ =>
    (EuclideanSpace.proj (𝕜 := ℂ) σ).comp_memLp' (Lp.memLp u)
  have hint : ∀ σ, Integrable (fun x => starRingEnd ℂ (f x σ) * v x σ) volume := fun σ =>
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hm f σ)).integrable_mul (hm v σ)
  rw [MeasureTheory.L2.inner_def, ← integral_finsetSum _ fun σ _ => hint σ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun σ _ => by rw [RCLike.inner_apply, mul_comm]

/-- The identity `e^{-tM} a(f) e^{tM} = a(f) + Σ ⟨f, e_{ji}⟩ B_{ji}(t)`. -/
theorem conj_ann (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) (t : ℝ) {n : ℕ}
    (Φ : Sec (n + 1)) (f : Orbital) :
    expOp (-t) (siteOp T p w) n (ann f (expOp t (siteOp T p w) (n + 1) Φ))
      = ann f Φ + ∑ j, ∑ i, inner ℂ f (shiftOrb (p j) (e i)) • rotB T e p w t j i n Φ := by
  set v : Fin m × Fin q → Orbital := fun x => shiftOrb (p x.1) (e x.2) with hv
  have ho : Orthonormal ℂ v := orth_sites he hp
  set g : Orbital := f - ∑ x, inner ℂ (v x) f • v x with hg
  have hgv : ∀ x, inner ℂ g (v x) = (0 : ℂ) := by
    intro x
    rw [inner_eq_zero_symm, hg, inner_sub_right, ho.inner_right_fintype, sub_self]
  have hf : (ann f : Sec (n + 1) →L[ℂ] Sec n)
      = ann g + ∑ x, inner ℂ f (v x) • (ann (v x) : Sec (n + 1) →L[ℂ] Sec n) := by
    have e1 : f = g + ∑ x, inner ℂ (v x) f • v x := by rw [hg, sub_add_cancel]
    conv_lhs => rw [e1]
    rw [← annL_apply, map_add, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [map_smulₛₗ, inner_conj_symm, annL_apply]
  have hC := DFunLike.congr_fun
    (exp_conj_orth (w := w) he (g := g) (fun j i => hgv (j, i)) t n) Φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hC
  have key : ∀ x : Fin m × Fin q,
      expOp (-t) (siteOp T p w) n (ann (v x) (expOp t (siteOp T p w) (n + 1) Φ))
        = ann (v x) Φ + rotB T e p w t x.1 x.2 n Φ := by
    intro x
    rw [rotB, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact (add_sub_cancel _ _).symm
  rw [← Fintype.sum_prod_type'
    (fun j i => inner ℂ f (shiftOrb (p j) (e i)) • rotB T e p w t j i n Φ), hf]
  simp only [add_apply, sum_apply, smul_apply, map_add,
    map_sum, map_smul]
  rw [hC, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [key x, smul_add]

end ConjFieldAux

open ConjFieldAux

/-- `e^{-tM} a(x) e^{tM} = a(x) + Σ_{ji} e_{ji}(x) B_{ji}(t)`. -/
theorem conj_fld {ρ : ℝ} {k q m : ℕ} {T : Fin k → Test ρ} {e : Fin q → Orbital} (he : IsBasis T e)
    {p : Fin m → E3} (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {w : Fin m → Fin k → ℝ}
    (hw : IsWeight w) (t : ℝ) {n : ℕ} (Φ : Sec (n + 1)) (σ : Fin 2) :
    ∀ᵐ x, expOp (-t) (siteOp T p w) n (fld (expOp t (siteOp T p w) (n + 1) Φ) x σ)
      = fld Φ x σ + ∑ j, ∑ i, ((shiftOrb (p j) (e i)) x σ) • rotB T e p w t j i n Φ := by
  set E := expOp (-t) (siteOp T p w) n with hE
  set Ψ := expOp t (siteOp T p w) (n + 1) Φ with hΨ
  set B : Fin m → Fin q → Sec n := fun j i => rotB T e p w t j i n Φ with hB
  set c : Fin m → Fin q → E3 → Fin 2 → ℂ := fun j i x σ => (shiftOrb (p j) (e i)) x σ with hc
  set F : E3 → Fin 2 → Sec n := fun x σ => E (fld Ψ x σ) - ∑ j, ∑ i, c j i x σ • B j i with hF
  have hcL : ∀ j i (σ : Fin 2), MemLp (fun x => c j i x σ) 2 volume := fun j i σ =>
    (EuclideanSpace.proj (𝕜 := ℂ) σ).comp_memLp' (Lp.memLp (shiftOrb (p j) (e i)))
  have hG : ∀ σ, MemLp (fun x => E (fld Ψ x σ)) 2 volume := fun σ =>
    E.comp_memLp' ((isFld_fld Ψ).memLp σ)
  have hS : ∀ j i (σ : Fin 2), MemLp (fun x => c j i x σ • B j i) 2 volume := fun j i σ =>
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (B j i)).comp_memLp' (hcL j i σ)
  have hFld : IsFld Φ F := by
    constructor
    · intro σ
      exact (hG σ).sub
        (memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun i _ => hS j i σ)
    · intro f
      have hfm : ∀ σ : Fin 2, MemLp (fun x => starRingEnd ℂ ((f x) σ)) 2 volume := fun σ =>
        Complex.conjCLE.toContinuousLinearMap.comp_memLp'
          ((EuclideanSpace.proj (𝕜 := ℂ) σ).comp_memLp' (Lp.memLp f))
      have i1 : ∀ σ : Fin 2,
          Integrable (fun x => starRingEnd ℂ ((f x) σ) • fld Ψ x σ) volume := fun σ =>
        memLp_one_iff_integrable.1 ((hfm σ).smul ((isFld_fld Ψ).memLp σ))
      have i2 : ∀ σ : Fin 2,
          Integrable (fun x => starRingEnd ℂ ((f x) σ) • E (fld Ψ x σ)) volume := fun σ =>
        memLp_one_iff_integrable.1 ((hfm σ).smul (hG σ))
      have i3 : ∀ j i (σ : Fin 2),
          Integrable (fun x => (starRingEnd ℂ ((f x) σ) * c j i x σ) • B j i) volume :=
        fun j i σ => ((hfm σ).integrable_mul (hcL j i σ)).smul_const _
      have split : ∀ σ : Fin 2, ∫ x, starRingEnd ℂ ((f x) σ) • F x σ
          = E (∫ x, starRingEnd ℂ ((f x) σ) • fld Ψ x σ)
            - ∑ j, ∑ i, (∫ x, starRingEnd ℂ ((f x) σ) * c j i x σ) • B j i := by
        intro σ
        have e1 : (fun x => starRingEnd ℂ ((f x) σ) • F x σ)
            = fun x => starRingEnd ℂ ((f x) σ) • E (fld Ψ x σ)
              - ∑ j, ∑ i, (starRingEnd ℂ ((f x) σ) * c j i x σ) • B j i := by
          funext x
          simp only [hF, smul_sub, Finset.smul_sum, smul_smul]
        have i4 : Integrable (fun x => ∑ j, ∑ i,
            (starRingEnd ℂ ((f x) σ) * c j i x σ) • B j i) volume :=
          integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => i3 j i σ
        have e2 : ∫ x, starRingEnd ℂ ((f x) σ) • E (fld Ψ x σ)
            = E (∫ x, starRingEnd ℂ ((f x) σ) • fld Ψ x σ) := by
          rw [← E.integral_comp_comm (i1 σ)]
          simp only [map_smul]
        rw [e1, integral_sub (i2 σ) i4, e2,
          integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => i3 j i σ]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [integral_finsetSum _ fun i _ => i3 j i σ]
        exact Finset.sum_congr rfl fun i _ => integral_smul_const _ _
      have total : ∑ σ : Fin 2, ∑ j, ∑ i, (∫ x, starRingEnd ℂ ((f x) σ) * c j i x σ) • B j i
          = ∑ j, ∑ i, inner ℂ f (shiftOrb (p j) (e i)) • B j i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul]
        exact congrArg (· • B j i) (sum_integral_inner f (shiftOrb (p j) (e i)))
      rw [Finset.sum_congr rfl fun σ _ => split σ, Finset.sum_sub_distrib, ← map_sum,
        ← (isFld_fld Ψ).ann_eq f, total, hE, hΨ, conj_ann he hp t Φ f]
      exact (add_sub_cancel_right _ _).symm
  filter_upwards [hFld.ae_eq σ] with x hx
  rw [← hx]
  exact (sub_add_cancel _ _).symm

/-- First and second order bounds with constants that do not depend on anything. -/
theorem rotB_le {ρ : ℝ} {k q m : ℕ} {T : Fin k → Test ρ} {e : Fin q → Orbital} (he : IsBasis T e)
    {p : Fin m → E3} (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {w : Fin m → Fin k → ℝ}
    (hw : IsWeight w) {t : ℝ} (ht : |t| ≤ 1) {n : ℕ} (Φ : Sec (n + 1)) (j : Fin m) (i : Fin q) :
    ‖rotB T e p w t j i n Φ‖ ^ 2
        ≤ (20 * t) ^ 2 * ∑ l, ‖ann (shiftOrb (p j) (e l)) Φ‖ ^ 2 ∧
      ‖rotB T e p w t j i n Φ + rotB T e p w (-t) j i n Φ‖ ^ 2
        ≤ (40 * t ^ 2) ^ 2 * ∑ l, ‖ann (shiftOrb (p j) (e l)) Φ‖ ^ 2 := by
  set v : Fin q → Orbital := fun l => shiftOrb (p j) (e l) with hv
  have hvo : Orthonormal ℂ v :=
    (orth_sites he hp).comp (fun l : Fin q => (j, l)) fun a b h => (Prod.ext_iff.1 h).2
  have h1 : ∀ u ∈ List.ofFn v, ‖u‖ = 1 := by
    intro u hu
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hu
    exact hvo.1 l
  have h2 : (List.ofFn v).Pairwise fun a b => inner ℂ a b = (0 : ℂ) :=
    List.pairwise_ofFn.2 fun a b hab => hvo.2 (ne_of_lt hab)
  set P : Sec (n + 1) →L[ℂ] Sec (n + 1) := empt (List.ofFn v) (n + 1) with hP
  have hPa : ∀ l, (ann (v l) : Sec (n + 1) →L[ℂ] Sec n) ∘L P = 0 := fun l =>
    ann_comp_empt _ h1 h2 n _ (List.mem_ofFn.2 ⟨l, rfl⟩)
  have hMP : siteM T p w j (n + 1) ∘L P = 0 := siteM_comp_empt he j n P hPa
  have hS : ‖Φ - P Φ‖ ^ 2 ≤ ∑ l, ‖(ann (v l) : Sec (n + 1) →L[ℂ] Sec n) Φ‖ ^ 2 := by
    refine (norm_sub_empt_sq _ h1 n Φ).trans (le_of_eq ?_)
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have ha : ‖(ann (v i) : Sec (n + 1) →L[ℂ] Sec n)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine (norm_ann_apply_le (v i) x).trans ?_
    rw [hvo.1 i]
  have nA := norm_siteM_le (T := T) (p := p) hw j n
  have nA' := norm_siteM_le (T := T) (p := p) hw j (n + 1)
  have z : ∀ s : ℝ, rotB T e p w s j i n ∘L P = 0 := fun s => by
    rw [rotB_eq_rot he hp]
    exact rot_comp_eq_zero _ _ _ P hMP (hPa i) s
  have zv : ∀ s : ℝ, rotB T e p w s j i n Φ = rotB T e p w s j i n (Φ - P Φ) := fun s => by
    have h0 : rotB T e p w s j i n (P Φ) = 0 := by
      have := DFunLike.congr_fun (z s) Φ
      rwa [ContinuousLinearMap.comp_apply, zero_apply] at this
    rw [map_sub, h0, sub_zero]
  have key : ∀ (X : Sec (n + 1) →L[ℂ] Sec n) (c : ℝ), ‖X‖ ≤ c →
      ‖X (Φ - P Φ)‖ ^ 2 ≤ c ^ 2 * ∑ l, ‖(ann (v l) : Sec (n + 1) →L[ℂ] Sec n) Φ‖ ^ 2 := by
    intro X c hX
    have h3 := X.le_of_opNorm_le hX (Φ - P Φ)
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  have hsum : 0 ≤ ∑ l, ‖(ann (v l) : Sec (n + 1) →L[ℂ] Sec n) Φ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [zv t]
    have hn : ‖rotB T e p w t j i n‖ ≤ 8 * |t| := by
      rw [rotB_eq_rot he hp]
      exact norm_rot_le _ _ _ nA nA' ha ht
    refine (key _ _ hn).trans (mul_le_mul_of_nonneg_right ?_ hsum)
    rw [mul_pow, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [zv t, zv (-t), ← add_apply]
    have hn : ‖rotB T e p w t j i n + rotB T e p w (-t) j i n‖ ≤ 12 * t ^ 2 := by
      rw [rotB_eq_rot he hp, rotB_eq_rot he hp]
      exact norm_rot_add_le _ _ _ nA nA' ha ht
    refine (key _ _ hn).trans (mul_le_mul_of_nonneg_right ?_ hsum)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) 2

/-- `Σ_j Σ_i ‖a(e_{ji})Φ‖² ≤ (n+1)‖Φ‖²`. -/
theorem sum_modes_le {ρ : ℝ} {k q m : ℕ} {T : Fin k → Test ρ} {e : Fin q → Orbital}
    (he : IsBasis T e) {p : Fin m → E3} (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {n : ℕ}
    (Φ : Sec (n + 1)) :
    ∑ j, ∑ i, ‖ann (shiftOrb (p j) (e i)) Φ‖ ^ 2 ≤ ((n : ℝ) + 1) * ‖Φ‖ ^ 2 := by
  have ho := (orth_sites he hp).comp finProdFinEquiv.symm finProdFinEquiv.symm.injective
  have h := sum_ann_sq_le ho MeasurableSet.univ
    (fun _ => Eventually.of_forall fun x hx => absurd (Set.mem_univ x) hx) Φ
  have e1 : ∑ x : Fin (m * q), ‖(ann (((fun x : Fin m × Fin q => shiftOrb (p x.1) (e x.2)) ∘
        finProdFinEquiv.symm) x) : Sec (n + 1) →L[ℂ] Sec n) Φ‖ ^ 2
      = ∑ j, ∑ i, ‖(ann (shiftOrb (p j) (e i)) : Sec (n + 1) →L[ℂ] Sec n) Φ‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun j i =>
      ‖(ann (shiftOrb (p j) (e i)) : Sec (n + 1) →L[ℂ] Sec n) Φ‖ ^ 2)]
    exact Equiv.sum_comp finProdFinEquiv.symm
      (fun y : Fin m × Fin q => ‖(ann (shiftOrb (p y.1) (e y.2)) : Sec (n + 1) →L[ℂ] Sec n) Φ‖ ^ 2)
  have e2 : avg (cnt Set.univ) (wf Φ) = ((n : ℝ) + 1) * ‖Φ‖ ^ 2 := by
    have hc : ∀ x : Pos (n + 1), cnt Set.univ x = (n : ℝ) + 1 := fun x => by
      simp [cnt]
    rw [← avg_one Φ, avg, avg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hc, one_mul])
  rw [e1, e2] at h
  exact h

end Results.Wall
