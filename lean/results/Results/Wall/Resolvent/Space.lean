import Results.Wall.Regularity.ZPot

/-! Package A57, helpers: the Hilbert space of functions that vanish for `|c| > 3ρ`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin HasWeakPartial IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.Res

variable {r n : ℕ} {ρ : ℝ}

/-- `L²` of all variables. -/
abbrev L2 (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (Pos (n + 2)))

/-- The components: `none` is the function, `some (j, a)` a derivative. -/
abbrev Idx (n : ℕ) : Type := Option (Fin (n + 1) × Fin 3)

/-- The function together with its derivatives. -/
abbrev Amb (r n : ℕ) : Type := PiLp 2 fun _ : Idx n => ZL r n

/-- A component. -/
def cp (i : Idx n) (l : Lab r n) : Amb r n →L[ℂ] L2 n :=
  (PiLp.proj 2 (fun _ : Lab r n => L2 n) l) ∘L (PiLp.proj 2 (fun _ : Idx n => ZL r n) i)

/-- A component is the value of the double family. -/
theorem cp_apply (i : Idx n) (l : Lab r n) (X : Amb r n) : cp i l X = X i l := rfl

/-- The permutation of the spectators preserves the volume. -/
theorem mp_lift (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Pos (n + 2) => z ∘ liftP π) volume volume := by
  have hi : Function.Injective (liftP π) := by
    refine Function.LeftInverse.injective (g := liftP π.symm) fun i => ?_
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        have h1 : ∀ σ : Equiv.Perm (Fin n), ∀ k, liftP σ k.succ.succ = (σ k).succ.succ :=
          fun _ _ => rfl
        rw [h1, h1, Equiv.symm_apply_apply]
  exact D69N.measurePreserving_comp_perm
    (Equiv.ofBijective (liftP π) (Finite.injective_iff_bijective.1 hi))

/-- `⟨conj h, f⟩ = ∫ h f`. -/
theorem inner_conj_toLp {h : Pos (n + 2) → ℂ} (hh : MemLp (fun z => conj (h z)) 2 volume)
    (f : L2 n) : (inner ℂ (hh.toLp _) f : ℂ) = ∫ z, f z * h z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with z hz
  rw [hz, RCLike.inner_apply, Complex.conj_conj]

/-- Test functions and their derivatives are in `L²`. -/
theorem memLp_test {φ : Pos (n + 2) → ℂ} (hφ : IsTestFunction φ) :
    MemLp (fun z => conj (φ z)) 2 volume :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2).star

/-- The derivative of a test function is in `L²`. -/
theorem memLp_dtest {φ : Pos (n + 2) → ℂ} (hφ : IsTestFunction φ) (j : Fin (n + 2)) (a : Fin 3) :
    MemLp (fun z => conj (partialDeriv φ j a z)) 2 volume := by
  have c : Continuous (partialDeriv φ j a) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (c.memLp_of_hasCompactSupport (hφ.2.fderiv_apply ℝ _)).star

/-- The functional which vanishes if `X (some (j, a))` is the weak derivative of `X none`. -/
def weakL (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n)
    (φ : {φ : Pos (n + 2) → ℂ // IsTestFunction φ}) : Amb r n →L[ℂ] ℂ :=
  (innerSL ℂ ((memLp_dtest φ.2 j.succ a).toLp _)) ∘L cp none l
    + (innerSL ℂ ((memLp_test φ.2).toLp _)) ∘L cp (some (j, a)) l

/-- The operator which vanishes on antisymmetric functions. -/
def antiL (π : Equiv.Perm (Fin n)) (a : Fin r) (s : Spin (n + 2)) : Amb r n →L[ℂ] L2 n :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun z : Pos (n + 2) => z ∘ liftP π)
      (mp_lift π)).toContinuousLinearMap ∘L cp none (a, s ∘ liftP π)
    - ((Equiv.Perm.sign π : ℤ) : ℂ) • cp none (a, s)

/-- The restriction to `|c| > 3ρ`. -/
def suppL (ρ : ℝ) (l : Lab r n) :
    Amb r n →L[ℂ] Lp ℂ 2 ((volume : Measure (Pos (n + 2))).restrict {z | 3 * ρ < ‖z 1‖}) :=
  LpToLpRestrictCLM (Pos (n + 2)) ℂ ℂ volume 2 {z | 3 * ρ < ‖z 1‖} ∘L cp none l

/-- Weak derivatives in `c`, `y`, antisymmetry, and the support in `c`. -/
def Sp (ρ : ℝ) (r n : ℕ) : Submodule ℂ (Amb r n) :=
  (⨅ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n)
      (φ : {φ : Pos (n + 2) → ℂ // IsTestFunction φ}), (weakL j a l φ).ker)
    ⊓ (⨅ (π : Equiv.Perm (Fin n)) (a : Fin r) (s : Spin (n + 2)), (antiL π a s).ker)
    ⊓ (⨅ l : Lab r n, (suppL ρ l).ker)

/-- The space is closed. -/
theorem isClosed_Sp : IsClosed (Sp ρ r n : Set (Amb r n)) := by
  unfold Sp
  simp only [Submodule.coe_inf, Submodule.coe_iInf]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · exact isClosed_iInter fun j => isClosed_iInter fun a => isClosed_iInter fun l =>
      isClosed_iInter fun φ => ContinuousLinearMap.isClosed_ker _
  · exact isClosed_iInter fun π => isClosed_iInter fun a => isClosed_iInter fun s =>
      ContinuousLinearMap.isClosed_ker _
  · exact isClosed_iInter fun l => ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (Sp ρ r n) := (isClosed_Sp).completeSpace_coe

/-- The functional `weakL` tests the weak derivative. -/
theorem weakL_eq_zero {j : Fin (n + 1)} {a : Fin 3} {l : Lab r n}
    {φ : {φ : Pos (n + 2) → ℂ // IsTestFunction φ}} {X : Amb r n} :
    weakL j a l φ X = 0 ↔ ∫ z, X none l z * partialDeriv φ.1 j.succ a z
      = -∫ z, X (some (j, a)) l z * φ.1 z := by
  unfold weakL
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, innerSL_apply_apply, inner_conj_toLp, inner_conj_toLp, cp_apply,
    cp_apply, add_eq_zero_iff_eq_neg]

/-- The operator `antiL` tests antisymmetry. -/
theorem antiL_eq_zero {π : Equiv.Perm (Fin n)} {a : Fin r} {s : Spin (n + 2)} {X : Amb r n} :
    antiL π a s X = 0 ↔ ∀ᵐ z, X none (a, s ∘ liftP π) (z ∘ liftP π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * X none (a, s) z := by
  unfold antiL
  rw [sub_apply, smul_apply, sub_eq_zero, ContinuousLinearMap.comp_apply, cp_apply, cp_apply,
    Lp.ext_iff]
  have h1 := Lp.coeFn_compMeasurePreserving (X none (a, s ∘ liftP π)) (mp_lift π)
  have h2 := Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) (X none (a, s))
  constructor
  · intro h
    filter_upwards [h, h1, h2] with z e e1 e2
    exact e1.symm.trans (e.trans e2)
  · intro h
    filter_upwards [h, h1, h2] with z e e1 e2
    exact e1.trans (e.trans e2.symm)

/-- The operator `suppL` tests the support. -/
theorem suppL_eq_zero {l : Lab r n} {X : Amb r n} :
    suppL ρ l X = 0 ↔ ∀ᵐ z, 3 * ρ < ‖z 1‖ → X none l z = 0 := by
  have hs : MeasurableSet {z : Pos (n + 2) | 3 * ρ < ‖z 1‖} :=
    measurableSet_lt measurable_const (measurable_pi_apply (1 : Fin (n + 2))).norm
  unfold suppL
  rw [ContinuousLinearMap.comp_apply, cp_apply, Lp.eq_zero_iff_ae_eq_zero]
  have h := LpToLpRestrictCLM_coeFn ℂ {z : Pos (n + 2) | 3 * ρ < ‖z 1‖} (X none l)
  refine Iff.trans ?_ (ae_restrict_iff' (μ := (volume : Measure (Pos (n + 2)))) hs)
  exact ⟨fun k => h.symm.trans k, fun k => h.trans k⟩

/-- Membership in the space. -/
theorem mem_Sp {X : Amb r n} : X ∈ Sp ρ r n ↔
    (∀ j a l, HasWeakPartial (X none l) (X (some (j, a)) l) j.succ a) ∧
      TailAnti (fun l => (X none l : Pos (n + 2) → ℂ)) ∧
      ∀ l, ∀ᵐ z, 3 * ρ < ‖z 1‖ → X none l z = 0 := by
  unfold Sp TailAnti HasWeakPartial
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, weakL_eq_zero, antiL_eq_zero, suppL_eq_zero, Subtype.forall,
    and_assoc]

/-! ### Passing to and from `ZState` -/

/-- `X` consists of the classes of `w` and of its derivatives. -/
def Rep (X : Sp ρ r n) (w : ZState r n) : Prop :=
  (∀ l, w.w l =ᵐ[volume] ((X : Amb r n) none l : Pos (n + 2) → ℂ)) ∧
    ∀ j a l, w.g j a l =ᵐ[volume] ((X : Amb r n) (some (j, a)) l : Pos (n + 2) → ℂ)

/-- The function component of `X`. -/
def iota (ρ : ℝ) (r n : ℕ) : Sp ρ r n →L[ℂ] ZL r n :=
  (PiLp.proj 2 (fun _ : Idx n => ZL r n) none) ∘L (Sp ρ r n).subtypeL

theorem iota_apply (X : Sp ρ r n) : iota ρ r n X = (X : Amb r n) none := rfl

/-- A represented `X` has the class of `w` as function component. -/
theorem Rep.toZL {X : Sp ρ r n} {w : ZState r n} (h : Rep X w) : w.toZL = iota ρ r n X := by
  refine PiLp.ext fun l => Lp.ext ?_
  exact (MemLp.coeFn_toLp (w.w_memLp l)).trans (h.1 l)

/-- The family of classes of `w` and of its derivatives. -/
def ofZ (w : ZState r n) : Amb r n :=
  WithLp.toLp 2 fun i => match i with
    | none => w.toZL
    | some p => WithLp.toLp 2 fun l => (w.g_memLp p.1 p.2 l).toLp _

/-- A `ZState` with support in `|c| ≤ 3ρ` gives an element of the space. -/
theorem exists_rep (w : ZState r n) (hs : ∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) :
    ∃ X : Sp ρ r n, Rep X w := by
  have e0 : ∀ l, ofZ w none l =ᵐ[volume] w.w l := fun l => (w.w_memLp l).coeFn_toLp
  have e1 : ∀ j a l, ofZ w (some (j, a)) l =ᵐ[volume] w.g j a l := fun j a l =>
    (w.g_memLp j a l).coeFn_toLp
  refine ⟨⟨ofZ w, mem_Sp.2 ⟨fun j a l => ?_, fun π a s => ?_, fun l => ?_⟩⟩,
    fun l => (e0 l).symm, fun j a l => (e1 j a l).symm⟩
  · exact (w.weak j a l).congr_ae (e0 l).symm (e1 j a l).symm
  · filter_upwards [w.anti π a s, (mp_lift π).quasiMeasurePreserving.ae (e0 (a, s ∘ liftP π)),
      e0 (a, s)] with z h h1 h2
    rw [h1, h2, h]
  · filter_upwards [e0 l] with z h hz
    rw [h]
    by_contra hne
    exact absurd (hs l z hne) (not_le.2 hz)

/-- Every element of the space is represented by a `ZState` with support in `|c| ≤ 3ρ`. -/
theorem exists_state (X : Sp ρ r n) :
    ∃ w : ZState r n, (∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) ∧ Rep X w := by
  obtain ⟨hw, ha, hs⟩ := mem_Sp.1 X.2
  set f : Lab r n → Pos (n + 2) → ℂ := fun l =>
    {z : Pos (n + 2) | ‖z 1‖ ≤ 3 * ρ}.indicator ((X : Amb r n) none l) with hf
  have e : ∀ l, f l =ᵐ[volume] ((X : Amb r n) none l : Pos (n + 2) → ℂ) := by
    intro l
    filter_upwards [hs l] with z hz
    by_cases h : ‖z 1‖ ≤ 3 * ρ
    · exact Set.indicator_of_mem (s := {z : Pos (n + 2) | ‖z 1‖ ≤ 3 * ρ}) h _
    · rw [hz (not_le.1 h)]
      exact Set.indicator_of_notMem (s := {z : Pos (n + 2) | ‖z 1‖ ≤ 3 * ρ}) h _
  refine ⟨{ w := f
            g := fun j a l => (X : Amb r n) (some (j, a)) l
            w_memLp := fun l => (memLp_congr_ae (e l)).2 (Lp.memLp _)
            g_memLp := fun j a l => Lp.memLp _
            weak := fun j a l => (hw j a l).congr_ae (e l).symm (EventuallyEq.refl _ _)
            anti := fun π a s => ?_ }, fun l z hz => ?_, e, fun _ _ _ => EventuallyEq.refl _ _⟩
  · filter_upwards [ha π a s, (mp_lift π).quasiMeasurePreserving.ae (e (a, s ∘ liftP π)),
      e (a, s)] with z h h1 h2
    rw [h1, h2, h]
  · exact Set.mem_of_indicator_ne_zero hz

end Results.Wall.Res
