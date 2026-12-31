/-
D69N formalization, spectral bridge: the Hilbert spaces `L²_a` and `H¹_a`.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.Core
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The Hilbert spaces `L²_a` and `H¹_a = H¹ ∩ L²_a`

The states `H1State N` of `D69N/Statement.lean` are functions, not classes modulo null sets.  This
file constructs the two Hilbert spaces in which the operator theory takes place.

* `L2Spin N` is `L²((ℝ³ × {±1/2})^N; ℂ)`: one class in `L²(ℝ^{3N}; ℂ)` for every spin configuration.
* `AntisymL2 N` is the closed subspace `L²_a` of the antisymmetric elements.
* `FormSpace N` is `H¹_a`, realized as the graph of the weak gradient, i.e. as the closed subspace
  of the pairs `(u, ∇u)` in `L² × (L²)^{3N}`.  Its norm is `‖u‖² + ‖∇u‖²`.
* `formIncl N` is the inclusion `H¹_a → L²_a`.  It is injective (the weak gradient is unique) with
  dense range (`formIncl_denseRange`).

Every state `Φ` has a class `Φ.toL2 ∈ L²_a` and an element `Φ.toForm ∈ H¹_a`, with
`‖Φ.toL2‖² = ⟨Φ, Φ⟩` and `‖Φ.toForm‖² = ⟨Φ, Φ⟩ + T(Φ)`, and every element of `H¹_a` comes from a
state (`FormSpace.exists_state`).  Antisymmetric wavefunctions with `C_c^∞` components are dense in
`H¹_a` (`dense_testFunctions_formSpace`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

variable {N : ℕ}

/-! ## The space `L²_a` -/

/-- `L²((ℝ³ × {±1/2})^N; ℂ)`. -/
abbrev L2Spin (N : ℕ) : Type := PiLp 2 fun _ : Spin N => Lp ℂ 2 (volume : Measure (Pos N))

/-- The antisymmetric subspace, AL's `L²_a`, AOZ's `Q_N ℋ`: the classes `f` with
`f(x_{π(1)}, s_{π(1)}, …, x_{π(N)}, s_{π(N)}) = (−1)^π f(x₁, s₁, …, x_N, s_N)` for almost every `x`,
for every spin configuration `s` and every permutation `π`. -/
def AntisymL2 (N : ℕ) : Submodule ℂ (L2Spin N) where
  carrier := {f | ∀ (π : Equiv.Perm (Fin N)) (s : Spin N), ∀ᵐ x : Pos N,
    f (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f s x}
  zero_mem' := fun π s => by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Pos N)),
      (measurePreserving_comp_perm π).quasiMeasurePreserving.ae
        (Lp.coeFn_zero ℂ 2 (volume : Measure (Pos N)))] with x h1 h2
    rw [PiLp.zero_apply, PiLp.zero_apply, h1, h2, Pi.zero_apply, Pi.zero_apply, mul_zero]
  add_mem' := fun {f g} hf hg π s => by
    filter_upwards [hf π s, hg π s, Lp.coeFn_add (f s) (g s),
      (measurePreserving_comp_perm π).quasiMeasurePreserving.ae
        (Lp.coeFn_add (f (s ∘ π)) (g (s ∘ π)))] with x h1 h2 h3 h4
    rw [PiLp.add_apply, PiLp.add_apply, h3, h4, Pi.add_apply, Pi.add_apply, h1, h2, mul_add]
  smul_mem' := fun c f hf π s => by
    filter_upwards [hf π s, Lp.coeFn_smul c (f s),
      (measurePreserving_comp_perm π).quasiMeasurePreserving.ae
        (Lp.coeFn_smul c (f (s ∘ π)))] with x h1 h2 h3
    rw [PiLp.smul_apply, PiLp.smul_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

/-- Membership in `L²_a`. -/
theorem mem_antisymL2_iff (f : L2Spin N) :
    f ∈ AntisymL2 N ↔ ∀ (π : Equiv.Perm (Fin N)) (s : Spin N), ∀ᵐ x : Pos N,
      f (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f s x :=
  Iff.rfl

/-- The antisymmetry relation for one permutation and one spin configuration, as an identity in
`L²(ℝ^{3N})`. -/
theorem comp_perm_ae_iff (f : L2Spin N) (π : Equiv.Perm (Fin N)) (s : Spin N) :
    (∀ᵐ x : Pos N, f (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f s x) ↔
      Lp.compMeasurePreserving (fun x : Pos N => x ∘ π) (measurePreserving_comp_perm π) (f (s ∘ π))
        = ((Equiv.Perm.sign π : ℤ) : ℂ) • f s := by
  have h1 := Lp.coeFn_compMeasurePreserving (f (s ∘ π)) (measurePreserving_comp_perm π)
  have h2 := Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) (f s)
  rw [Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [h, h1, h2] with x h h1 h2
    rw [h1, h2, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  · intro h
    filter_upwards [h, h1, h2] with x h h1 h2
    rw [h1, h2, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h

/-- `L²_a` is closed. -/
theorem isClosed_antisymL2 (N : ℕ) : IsClosed (AntisymL2 N : Set (L2Spin N)) := by
  have e : (AntisymL2 N : Set (L2Spin N)) = ⋂ (π : Equiv.Perm (Fin N)) (s : Spin N),
      {f | Lp.compMeasurePreserving (fun x : Pos N => x ∘ π) (measurePreserving_comp_perm π)
        (f (s ∘ π)) = ((Equiv.Perm.sign π : ℤ) : ℂ) • f s} := by
    ext f
    simp only [SetLike.mem_coe, mem_antisymL2_iff, comp_perm_ae_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [e]
  refine isClosed_iInter fun π => isClosed_iInter fun s => isClosed_eq ?_ ?_
  · exact (Lp.isometry_compMeasurePreserving (measurePreserving_comp_perm π)).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Spin N => Lp ℂ 2 (volume : Measure (Pos N))) (s ∘ π))
  · exact (PiLp.continuous_apply 2 (fun _ : Spin N => Lp ℂ 2 (volume : Measure (Pos N)))
      s).const_smul ((Equiv.Perm.sign π : ℤ) : ℂ)

/-- `L²_a` is a Hilbert space. -/
instance instCompleteSpaceAntisymL2 (N : ℕ) : CompleteSpace (AntisymL2 N) :=
  (isClosed_antisymL2 N).completeSpace_coe

/-! ## The space `H¹_a` -/

/-- Pairs (function, gradient). -/
abbrev GraphSpace (N : ℕ) : Type :=
  WithLp 2 (L2Spin N × PiLp 2 fun _ : Fin N × Fin 3 => L2Spin N)

/-- Integration against a fixed function `h ∈ L²` is a continuous linear functional of
`f ∈ L²(ℝ^{3N})`. -/
theorem continuous_integral_mul {h : Pos N → ℂ} (hh : MemLp h 2 volume) :
    Continuous fun f : Lp ℂ 2 (volume : Measure (Pos N)) => ∫ x, f x * h x := by
  have e : (fun f : Lp ℂ 2 (volume : Measure (Pos N)) => ∫ x, f x * h x)
      = fun f => inner ℂ hh.star.toLp f := by
    funext f
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.star.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, Pi.star_apply, RCLike.star_def, RCLike.conj_conj]
  rw [e]
  exact continuous_const.inner continuous_id

/-- `H¹ ∩ L²_a` as the graph of the weak gradient: `u.1 ∈ L²_a` and `u.2 (j, a)` is the weak partial
derivative of `u.1`. -/
def FormSpace (N : ℕ) : Submodule ℂ (GraphSpace N) where
  carrier := {u | u.fst ∈ AntisymL2 N ∧ ∀ (j : Fin N) (a : Fin 3) (s : Spin N),
    HasWeakPartial (u.fst s) (u.snd (j, a) s) j a}
  zero_mem' := ⟨(AntisymL2 N).zero_mem, fun j a s =>
    HasWeakPartial.congr_ae (f := fun _ => 0) (g := fun _ => 0) (fun φ _ => by simp)
      (Lp.coeFn_zero ℂ 2 volume).symm (Lp.coeFn_zero ℂ 2 volume).symm⟩
  add_mem' := fun {u v} hu hv => ⟨(AntisymL2 N).add_mem hu.1 hv.1, fun j a s =>
    (StateOps.hasWeakPartial_add (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
      (hu.2 j a s) (hv.2 j a s)).congr_ae (Lp.coeFn_add _ _).symm (Lp.coeFn_add _ _).symm⟩
  smul_mem' := fun c u hu => ⟨(AntisymL2 N).smul_mem c hu.1, fun j a s =>
    (StateOps.hasWeakPartial_const_mul c (hu.2 j a s)).congr_ae
      (Lp.coeFn_smul c _).symm (Lp.coeFn_smul c _).symm⟩

/-- Membership in `H¹_a`. -/
theorem mem_formSpace_iff (u : GraphSpace N) :
    u ∈ FormSpace N ↔ u.fst ∈ AntisymL2 N ∧ ∀ (j : Fin N) (a : Fin 3) (s : Spin N),
      HasWeakPartial (u.fst s) (u.snd (j, a) s) j a :=
  Iff.rfl

/-- `H¹_a` is closed in the space of pairs: for a fixed test function both sides of the identity
defining the weak derivative are continuous in `L²`. -/
theorem isClosed_formSpace (N : ℕ) : IsClosed (FormSpace N : Set (GraphSpace N)) := by
  have e : (FormSpace N : Set (GraphSpace N)) = (fun u : GraphSpace N => u.fst) ⁻¹' (AntisymL2 N)
      ∩ ⋂ (j : Fin N) (a : Fin 3) (s : Spin N) (φ : Pos N → ℂ) (_ : IsTestFunction φ),
        {u | ∫ x, u.fst s x * partialDeriv φ j a x = -∫ x, u.snd (j, a) s x * φ x} := by
    ext u
    simp only [SetLike.mem_coe, mem_formSpace_iff, HasWeakPartial, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
  have h1 : Continuous fun u : GraphSpace N => u.fst := WithLp.continuous_fst 2 _ _
  have h2 : Continuous fun u : GraphSpace N => u.snd := WithLp.continuous_snd 2 _ _
  rw [e]
  refine ((isClosed_antisymL2 N).preimage h1).inter ?_
  refine isClosed_iInter fun j => isClosed_iInter fun a => isClosed_iInter fun s =>
    isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_eq ?_ ?_
  · exact (continuous_integral_mul (hφ.partialDeriv j a).memLp_two).comp
      ((PiLp.continuous_apply 2 _ s).comp h1)
  · exact ((continuous_integral_mul hφ.memLp_two).comp
      ((PiLp.continuous_apply 2 _ s).comp ((PiLp.continuous_apply 2 _ (j, a)).comp h2))).neg

/-- `H¹_a` is a Hilbert space. -/
instance instCompleteSpaceFormSpace (N : ℕ) : CompleteSpace (FormSpace N) :=
  (isClosed_formSpace N).completeSpace_coe

/-- The inclusion `H¹_a → L²_a`. -/
noncomputable def formIncl (N : ℕ) : FormSpace N →L[ℂ] AntisymL2 N :=
  ((WithLp.fstL 2 ℂ (L2Spin N) (PiLp 2 fun _ : Fin N × Fin 3 => L2Spin N)).comp
    (FormSpace N).subtypeL).codRestrict (AntisymL2 N) fun u => u.2.1

/-- The inclusion forgets the gradient. -/
theorem coe_formIncl (u : FormSpace N) : (formIncl N u : L2Spin N) = (u : GraphSpace N).fst :=
  rfl

/-- The inclusion `H¹_a → L²_a` is injective: the weak gradient is determined by the function. -/
theorem formIncl_injective (N : ℕ) : Function.Injective (formIncl N) := by
  intro u v h
  have h1 : (u : GraphSpace N).fst = (v : GraphSpace N).fst := congrArg Subtype.val h
  have h2 : (u : GraphSpace N).snd = (v : GraphSpace N).snd := by
    refine PiLp.ext fun p => PiLp.ext fun s => Lp.ext ?_
    refine HasWeakPartial.ae_eq (u.2.2 p.1 p.2 s) (h1 ▸ v.2.2 p.1 p.2 s) ?_ ?_
    · exact (Lp.memLp _).locallyIntegrable one_le_two
    · exact (Lp.memLp _).locallyIntegrable one_le_two
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h2))

/-! ## States as elements of `L²_a` and `H¹_a` -/

/-- The class in `L²_a` of a state. -/
noncomputable def H1State.toL2 (Φ : H1State N) : AntisymL2 N :=
  ⟨WithLp.toLp 2 fun s => (Φ.ψ_memLp s).toLp (Φ.ψ s), fun π s => by
    filter_upwards [(Φ.ψ_memLp s).coeFn_toLp,
      (measurePreserving_comp_perm π).quasiMeasurePreserving.ae
        (Φ.ψ_memLp (s ∘ π)).coeFn_toLp] with x h1 h2
    rw [h1, h2, Φ.antisymm π s x]⟩

/-- The components of the class of `Φ` are represented by the functions `Φ(·, s)`. -/
theorem H1State.coeFn_toL2 (Φ : H1State N) (s : Spin N) :
    ((Φ.toL2 : L2Spin N) s : Pos N → ℂ) =ᵐ[volume] Φ.ψ s :=
  (Φ.ψ_memLp s).coeFn_toLp

/-- A state as an element of `H¹_a`: the pair of the classes of `Φ` and of its weak gradient. -/
noncomputable def H1State.toForm (Φ : H1State N) : FormSpace N :=
  ⟨WithLp.toLp 2 (Φ.toL2, WithLp.toLp 2 fun p =>
      WithLp.toLp 2 fun s => (Φ.grad_memLp p.1 p.2 s).toLp (Φ.grad p.1 p.2 s)),
    Φ.toL2.2, fun j a s => (Φ.weak j a s).congr_ae (Φ.coeFn_toL2 s).symm
      (Φ.grad_memLp j a s).coeFn_toLp.symm⟩

/-- The first component of `Φ.toForm` is the class of `Φ`. -/
theorem H1State.formIncl_toForm (Φ : H1State N) : formIncl N Φ.toForm = Φ.toL2 :=
  rfl

/-- The function component of `Φ.toForm` is represented by `Φ(·, s)`. -/
theorem H1State.coeFn_toForm_fst (Φ : H1State N) (s : Spin N) :
    ((Φ.toForm : GraphSpace N).fst s : Pos N → ℂ) =ᵐ[volume] Φ.ψ s :=
  Φ.coeFn_toL2 s

/-- The gradient component of `Φ.toForm` is represented by the weak gradient of `Φ`. -/
theorem H1State.coeFn_toForm_snd (Φ : H1State N) (j : Fin N) (a : Fin 3) (s : Spin N) :
    ((Φ.toForm : GraphSpace N).snd (j, a) s : Pos N → ℂ) =ᵐ[volume] Φ.grad j a s :=
  (Φ.grad_memLp j a s).coeFn_toLp

/-- Two states are the same element of `H¹_a` as soon as the wavefunctions agree almost
everywhere. -/
theorem H1State.toForm_eq_iff (Φ Ψ : H1State N) :
    Φ.toForm = Ψ.toForm ↔ ∀ s, Φ.ψ s =ᵐ[volume] Ψ.ψ s := by
  constructor
  · intro h s
    exact (Φ.coeFn_toForm_fst s).symm.trans (h ▸ Ψ.coeFn_toForm_fst s)
  · intro h
    refine formIncl_injective N (Subtype.ext (PiLp.ext fun s => Lp.ext ?_))
    exact (Φ.coeFn_toL2 s).trans ((h s).trans (Ψ.coeFn_toL2 s).symm)

/-- Every element of `H¹_a` comes from a state: there is a representative which is antisymmetric at
every point, and its Coulomb integrals are finite. -/
theorem FormSpace.exists_state (u : FormSpace N) : ∃ Φ : H1State N, Φ.toForm = u := by
  obtain ⟨Φ, hΦ, -⟩ := exists_h1State_of_ae_antisymm
    (fun s => ((u : GraphSpace N).fst s : Pos N → ℂ))
    (fun j a s => ((u : GraphSpace N).snd (j, a) s : Pos N → ℂ))
    (fun s => Lp.memLp _) (fun j a s => Lp.memLp _) u.2.2 u.2.1
    (fun s => S5_holds N _ (fun j a => ((u : GraphSpace N).snd (j, a) s : Pos N → ℂ))
      (Lp.memLp _) (fun j a => Lp.memLp _) fun j a => u.2.2 j a s)
  refine ⟨Φ, formIncl_injective N (Subtype.ext (PiLp.ext fun s => Lp.ext ?_))⟩
  exact (Φ.coeFn_toL2 s).trans (hΦ s)

/-- The squared norm of the class in `L²(ℝ^{3N})` of a function `f` is `∫ |f|²`. -/
theorem norm_toLp_sq {f : Pos N → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, toReal_eLpNorm_two_sq hf]

/-- `‖Φ‖² = ⟨Φ, Φ⟩` in `L²_a`. -/
theorem H1State.norm_toL2_sq (Φ : H1State N) : ‖Φ.toL2‖ ^ 2 = Φ.normSq := by
  rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => norm_toLp_sq (Φ.ψ_memLp s)

/-- `‖Φ‖² = ⟨Φ, Φ⟩ + T(Φ)` in `H¹_a`, with `T(Φ) = ∑ₛ ∑ⱼ ∑ₐ ∫ |∂Φ(·,s)/∂x_{j,a}|²`. -/
theorem H1State.norm_toForm_sq (Φ : H1State N) : ‖Φ.toForm‖ ^ 2 = Φ.normSq + Φ.kinetic := by
  have h2 : ‖(Φ.toForm : GraphSpace N).snd‖ ^ 2 = Φ.kinetic := by
    rw [PiLp.norm_sq_eq_of_L2, H1State.kinetic_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H1State.kineticOf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun s _ => norm_toLp_sq (Φ.grad_memLp j a s)
  rw [← Submodule.norm_coe, WithLp.prod_norm_sq_eq_of_L2, h2, ← Φ.norm_toL2_sq]
  rfl

/-- The map from states to `H¹_a` respects differences. -/
theorem Core.toForm_sub (Φ Ψ : H1State N) : (Core.sub Φ Ψ).toForm = Φ.toForm - Ψ.toForm := by
  refine formIncl_injective N (Subtype.ext (PiLp.ext fun s => Lp.ext ?_))
  rw [map_sub]
  have h := Lp.coeFn_sub ((Φ.toL2 : L2Spin N) s) ((Ψ.toL2 : L2Spin N) s)
  have h' := (Core.sub Φ Ψ).coeFn_toL2 s
  filter_upwards [h, h', Φ.coeFn_toL2 s, Ψ.coeFn_toL2 s] with x h h' h1 h2
  refine h'.trans (Eq.trans ?_ h.symm)
  rw [Core.sub_ψ, Pi.sub_apply, h1, h2]

/-! ## Density -/

/-- If `Ψ_n → Φ` and `∂_{j,a}Ψ_n → ∂_{j,a}Φ` in `L²` for all spin configurations, electrons and
coordinates, then `Ψ_n → Φ` in `H¹_a`. -/
theorem tendsto_toForm {Ψ : ℕ → H1State N} {Φ : H1State N}
    (h : ∀ s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).ψ s - Φ.ψ s) 2 volume) Filter.atTop
      (nhds 0))
    (hg : ∀ j a s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).grad j a s - Φ.grad j a s) 2 volume)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => (Ψ n).toForm) Filter.atTop (nhds Φ.toForm) := by
  have h1 : Filter.Tendsto (fun n => (Core.sub (Ψ n) Φ).normSq) Filter.atTop (nhds 0) := by
    simp only [H1State.normSq, Core.sub_ψ]
    simpa using tendsto_finsetSum Finset.univ fun s _ =>
      Core.tendsto_integral_norm_sub_sq (fun n => (Ψ n).ψ_memLp s) (Φ.ψ_memLp s) (h s)
  have h2 : Filter.Tendsto (fun n => (Core.sub (Ψ n) Φ).kinetic) Filter.atTop (nhds 0) := by
    simp only [H1State.kinetic, Core.sub_grad]
    simpa using tendsto_finsetSum Finset.univ fun s _ => tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun a _ =>
        Core.tendsto_integral_norm_sub_sq (fun n => (Ψ n).grad_memLp j a s) (Φ.grad_memLp j a s)
          (hg j a s)
  have h3 := (h1.add h2).sqrt
  rw [add_zero, Real.sqrt_zero] at h3
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h3.congr fun n => ?_)
  rw [← Core.toForm_sub, ← H1State.norm_toForm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Antisymmetric `C_c^∞` functions are dense in `H¹_a`. -/
theorem dense_testFunctions_formSpace (N : ℕ) :
    Dense {u : FormSpace N | ∃ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
      (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x),
      (H1State.ofTestFunction ψ hψ hanti).toForm = u} := by
  intro u
  obtain ⟨Φ, rfl⟩ := FormSpace.exists_state u
  obtain ⟨ψ, hψ, hanti, h, hg⟩ := exists_core_approx_eLpNorm Φ
  exact mem_closure_of_tendsto
    (tendsto_toForm (Ψ := fun n => H1State.ofTestFunction (ψ n) (hψ n) (hanti n)) h hg)
    (Filter.Eventually.of_forall fun n => ⟨ψ n, hψ n, hanti n, rfl⟩)

/-- An almost everywhere antisymmetric family of `L²` functions is approximated in `L²` by
antisymmetric wavefunctions with `C_c^∞` components: cut off, then mollify.  Mollification does not
see null sets, so the approximants are antisymmetric at every point. -/
theorem exists_testFunction_approx_L2 (f : Wavefn N) (hf : ∀ s, MemLp (f s) 2 volume)
    (ha : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N), ∀ᵐ x : Pos N,
      f (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f s x) :
    ∃ (ψ : ℕ → Wavefn N) (_ : ∀ n s, IsTestFunction (ψ n s))
      (_ : ∀ n (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ n (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ n s x),
      ∀ s, Filter.Tendsto (fun n => eLpNorm (ψ n s - f s) 2 volume) Filter.atTop (nhds 0) := by
  let F : ℕ → Wavefn N := fun n s x => (cutoff N ((n : ℝ) + 1) x : ℂ) * f s x
  have hF : ∀ n s, MemLp (F n s) 2 volume := fun n s =>
    Core.memLp_testFunction_mul (Core.isTestFunction_cutoff_succ N n) (hf s)
  have hm : ∀ n : ℕ, ∃ m : ℕ, ∀ s,
      eLpNorm (mollify m (F n s) - F n s) 2 volume ≤ ((n : ENNReal) + 1)⁻¹ := fun n =>
    (Filter.eventually_all.2 fun s => (tendsto_eLpNorm_mollify_sub (hF n s)).eventually_le_const
      (by simp : 0 < ((n : ENNReal) + 1)⁻¹)).exists
  choose m hm using hm
  refine ⟨fun n s => mollify (m n) (F n s),
    fun n s => isTestFunction_mollify _ ((hF n s).locallyIntegrable one_le_two)
      (Core.isTestFunction_cutoff_succ N n).2.mul_right, fun n π s x => ?_, fun s =>
      Core.tendsto_mollify_diag (tendsto_eLpNorm_cutoff_mul_sub (hf s)) fun n => hm n s⟩
  have h1 := congrFun (mollify_comp_perm (m n) π (F n (s ∘ π))) x
  have h2 := congrFun (mollify_smul (m n) ((Equiv.Perm.sign π : ℤ) : ℂ) (F n s)) x
  have e : (fun x : Pos N => F n (s ∘ π) (x ∘ π))
      =ᵐ[volume] fun x => ((Equiv.Perm.sign π : ℤ) : ℂ) * F n s x := by
    filter_upwards [ha π s] with x hx
    simp only [F]
    rw [hx, cutoff_comp_perm, mul_left_comm]
  exact h1.symm.trans ((congrFun (mollify_congr_ae (m n) e) x).trans h2)

/-- Antisymmetric `C_c^∞` functions are dense in `L²_a`. -/
theorem dense_testFunctions_antisymL2 (N : ℕ) :
    Dense {f : AntisymL2 N | ∃ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
      (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x),
      (H1State.ofTestFunction ψ hψ hanti).toL2 = f} := by
  intro f
  obtain ⟨ψ, hψ, hanti, h⟩ := exists_testFunction_approx_L2
    (fun s => ((f : L2Spin N) s : Pos N → ℂ)) (fun s => Lp.memLp _) f.2
  refine mem_closure_of_tendsto (b := Filter.atTop)
    (f := fun n => (H1State.ofTestFunction (ψ n) (hψ n) (hanti n)).toL2) ?_
    (Filter.Eventually.of_forall fun n => ⟨ψ n, hψ n, hanti n, rfl⟩)
  refine tendsto_subtype_rng.2 ?_
  refine ((PiLp.continuous_toLp 2 _).tendsto (f : L2Spin N).ofLp).comp
    (tendsto_pi_nhds.2 fun s => ?_)
  have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hψ n s).memLp_two) _
    (Lp.memLp ((f : L2Spin N) s))).2 (h s)
  rwa [Lp.toLp_coeFn] at h'

/-- `H¹_a` is dense in `L²_a`. -/
theorem formIncl_denseRange (N : ℕ) : DenseRange (formIncl N) := by
  refine (dense_testFunctions_antisymL2 N).mono ?_
  rintro _ ⟨ψ, hψ, hanti, rfl⟩
  exact ⟨_, H1State.formIncl_toForm _⟩

end D69N
