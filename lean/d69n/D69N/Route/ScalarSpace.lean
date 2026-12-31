/-
D69N formalization, the route to `WitnessHartree`: node F3, scalar `H¹` as a Hilbert space.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import D69N.Spectrum.EnergyForm

/-!
# Node F3: scalar `H¹((ℝ³)^N; ℂ)` as a Hilbert space

The scalar counterpart of `D69N/Spectrum/FormSpace.lean` and `D69N/Spectrum/EnergyForm.lean`: one
function on `(ℝ³)^N`, no spin and no symmetry.

* `isClosed_scalarSpace`, `instCompleteSpaceScalarSpace`: `H¹` is a Hilbert space.
* `scalarIncl_injective`: the weak gradient is determined by the function.
* `ScalarSpace.exists_h1Fun`: every element comes from an `H1Fun`.
* `dense_testFunctions_scalarSpace`: test functions are dense in `H¹` (cut off, then mollify).
* `ScalarSpace.labForm C R c`: the bounded Hermitian form of `-½Δ + labPot C R c`, with Gårding's
  inequality `ScalarSpace.labForm_garding`.
* `F3_ScalarSpace_holds`: the node.

The form is built as in `EnergyForm.lean`: for a nonnegative weight `w` that is bounded with
respect to the `H¹` norm (`ScalarSpace.IsWeight`), multiplication by `√w` is a bounded operator
`H¹ → L²`, and `∫ w conj(f) g = ⟪√w f, √w g⟫`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {N : ℕ}

/-! ## The Hilbert space -/

/-- `H¹` is closed in the space of pairs: for a fixed test function both sides of the identity
defining the weak derivative are continuous in `L²`. -/
theorem isClosed_scalarSpace (N : ℕ) : IsClosed (ScalarSpace N : Set (ScalarGraph N)) := by
  have e : (ScalarSpace N : Set (ScalarGraph N)) =
      ⋂ (j : Fin N) (a : Fin 3) (φ : Pos N → ℂ) (_ : IsTestFunction φ),
        {u | ∫ x, u.fst x * partialDeriv φ j a x = -∫ x, u.snd (j, a) x * φ x} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact Iff.rfl
  have h1 : Continuous fun u : ScalarGraph N => u.fst := WithLp.continuous_fst 2 _ _
  have h2 : Continuous fun u : ScalarGraph N => u.snd := WithLp.continuous_snd 2 _ _
  rw [e]
  refine isClosed_iInter fun j => isClosed_iInter fun a => isClosed_iInter fun φ =>
    isClosed_iInter fun hφ => isClosed_eq ?_ ?_
  · exact (continuous_integral_mul (hφ.partialDeriv j a).memLp_two).comp h1
  · exact ((continuous_integral_mul hφ.memLp_two).comp
      ((PiLp.continuous_apply 2 _ (j, a)).comp h2)).neg

/-- Scalar `H¹` is a Hilbert space. -/
instance instCompleteSpaceScalarSpace (N : ℕ) : CompleteSpace (ScalarSpace N) :=
  (isClosed_scalarSpace N).completeSpace_coe

/-- The inclusion `H¹ → L²` is injective: the weak gradient is determined by the function. -/
theorem scalarIncl_injective (N : ℕ) : Function.Injective (scalarIncl N) := by
  intro u v h
  have h1 : (u : ScalarGraph N).fst = (v : ScalarGraph N).fst := h
  have h2 : (u : ScalarGraph N).snd = (v : ScalarGraph N).snd := by
    refine PiLp.ext fun p => Lp.ext ?_
    refine HasWeakPartial.ae_eq (u.2 p.1 p.2) (h1 ▸ v.2 p.1 p.2) ?_ ?_
    · exact (Lp.memLp _).locallyIntegrable one_le_two
    · exact (Lp.memLp _).locallyIntegrable one_le_two
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h2))

namespace ScalarSpace

/-- The inclusion of `f.toS` is the class of `f`. -/
theorem incl_toS (f : H1Fun N) : scalarIncl N f.toS = f.ψ_memLp.toLp f.ψ :=
  rfl

/-- The function component of `f.toS` is represented by `f`. -/
theorem coeFn_toS_fst (f : H1Fun N) :
    ((f.toS : ScalarGraph N).fst : Pos N → ℂ) =ᵐ[volume] f.ψ :=
  f.ψ_memLp.coeFn_toLp

/-- Every element of `H¹` comes from a function. -/
theorem exists_h1Fun (u : ScalarSpace N) : ∃ f : H1Fun N, f.toS = u := by
  refine ⟨⟨(u : ScalarGraph N).fst, fun j a => (u : ScalarGraph N).snd (j, a), Lp.memLp _,
    fun j a => Lp.memLp _, u.2⟩, scalarIncl_injective N ?_⟩
  exact Lp.toLp_coeFn (u : ScalarGraph N).fst (Lp.memLp _)

/-- Two functions are the same element of `H¹` as soon as they agree almost everywhere. -/
theorem toS_eq_iff (f g : H1Fun N) : f.toS = g.toS ↔ f.ψ =ᵐ[volume] g.ψ := by
  rw [← (scalarIncl_injective N).eq_iff, incl_toS, incl_toS]
  exact MemLp.toLp_eq_toLp_iff f.ψ_memLp g.ψ_memLp

/-- The inner product of `L²` is `ovl`. -/
theorem inner_incl_toS (f g : H1Fun N) :
    inner ℂ (scalarIncl N f.toS) (scalarIncl N g.toS) = f.ovl g :=
  inner_toLp f.ψ_memLp g.ψ_memLp

/-- `‖f‖² = ∫ |f|²` in `L²`. -/
theorem norm_incl_toS_sq (f : H1Fun N) : ‖scalarIncl N f.toS‖ ^ 2 = f.nSq :=
  norm_toLp_sq f.ψ_memLp

/-- `∑_a ∫ |∂f/∂x_{j,a}|²` for the electron `j`. -/
noncomputable def kinOf (f : H1Fun N) (j : Fin N) : ℝ := ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2

/-- `‖∇f‖² = ∑_j ∑_a ∫ |∂f/∂x_{j,a}|²`. -/
noncomputable def kin (f : H1Fun N) : ℝ := ∑ j, kinOf f j

/-- The kinetic energy of one electron is nonnegative. -/
theorem kinOf_nonneg (f : H1Fun N) (j : Fin N) : 0 ≤ kinOf f j :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The kinetic energy is nonnegative. -/
theorem kin_nonneg (f : H1Fun N) : 0 ≤ kin f := Finset.sum_nonneg fun j _ => kinOf_nonneg f j

/-- `‖f‖² ≥ 0`. -/
theorem nSq_nonneg (f : H1Fun N) : 0 ≤ f.nSq := integral_nonneg fun _ => sq_nonneg _

/-- `‖f‖²_{H¹} = ‖f‖² + ‖∇f‖²`. -/
theorem norm_toS_sq (f : H1Fun N) : ‖f.toS‖ ^ 2 = f.nSq + kin f := by
  have h2 : ‖(f.toS : ScalarGraph N).snd‖ ^ 2 = kin f := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      norm_toLp_sq (f.grad_memLp j a)
  rw [← Submodule.norm_coe, WithLp.prod_norm_sq_eq_of_L2, h2, ← norm_incl_toS_sq]
  rfl

/-! ## Density of test functions -/

/-- If `f_n → f` and `∂_{j,a}f_n → ∂_{j,a}f` in `L²`, then `f_n → f` in `H¹`. -/
theorem tendsto_toS {F : ℕ → H1Fun N} {f : H1Fun N}
    (h : Filter.Tendsto (fun n => eLpNorm ((F n).ψ - f.ψ) 2 volume) Filter.atTop (nhds 0))
    (hg : ∀ j a, Filter.Tendsto (fun n => eLpNorm ((F n).grad j a - f.grad j a) 2 volume)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => (F n).toS) Filter.atTop (nhds f.toS) := by
  refine tendsto_subtype_rng.2 ?_
  refine ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (Filter.Tendsto.prodMk_nhds ?_ ?_)
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (F n).ψ_memLp) _ f.ψ_memLp).2 h
  · refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun p => ?_)
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (F n).grad_memLp p.1 p.2) _
      (f.grad_memLp p.1 p.2)).2 (hg p.1 p.2)

/-- The cutoff function `χ_n f`, with `χ_n = 1` for `|x_j| ≤ n + 1`, as an element of `H¹`. -/
noncomputable def cut (f : H1Fun N) (n : ℕ) : H1Fun N where
  ψ := fun x => (cutoff N ((n : ℝ) + 1) x : ℂ) * f.ψ x
  grad := fun j a x => (cutoff N ((n : ℝ) + 1) x : ℂ) * f.grad j a x
    + partialDeriv (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ)) j a x * f.ψ x
  ψ_memLp := Core.memLp_testFunction_mul (Core.isTestFunction_cutoff_succ N n) f.ψ_memLp
  grad_memLp := fun j a =>
    (Core.memLp_testFunction_mul (Core.isTestFunction_cutoff_succ N n) (f.grad_memLp j a)).add
      (Core.memLp_testFunction_mul ((Core.isTestFunction_cutoff_succ N n).partialDeriv j a)
        f.ψ_memLp)
  weak := fun j a => (f.weak j a).smooth_mul _ (Core.isTestFunction_cutoff_succ N n).1
    (f.ψ_memLp.locallyIntegrable one_le_two) ((f.grad_memLp j a).locallyIntegrable one_le_two)

/-- `χ_n f` has compact support. -/
theorem cut_hasCompactSupport (f : H1Fun N) (n : ℕ) : HasCompactSupport (cut f n).ψ :=
  (Core.isTestFunction_cutoff_succ N n).2.mul_right

/-- The weak gradients of the functions `χ_n f` converge in `L²` to the weak gradient of `f`. -/
theorem tendsto_cut_grad (f : H1Fun N) (j : Fin N) (a : Fin 3) :
    Filter.Tendsto (fun n => eLpNorm ((cut f n).grad j a - f.grad j a) 2 volume) Filter.atTop
      (nhds 0) := by
  have h := (tendsto_eLpNorm_cutoff_mul_sub (f.grad_memLp j a)).add
    (tendsto_eLpNorm_cutoff_deriv_mul f.ψ_memLp j a)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  have e : (cut f n).grad j a - f.grad j a
      = (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ) * f.grad j a x - f.grad j a x)
        + fun x => partialDeriv (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ)) j a x * f.ψ x := by
    funext x
    simp only [cut, Pi.sub_apply, Pi.add_apply]
    ring
  rw [e]
  exact eLpNorm_add_le one_le_two

/-- For every `n` there is `m` such that mollification at scale `m` moves `χ_n f` and its weak
derivatives by at most `1/(n+1)` in `L²`. -/
theorem exists_mollify_close (f : H1Fun N) (n : ℕ) :
    ∃ m : ℕ, eLpNorm (mollify m (cut f n).ψ - (cut f n).ψ) 2 volume ≤ ((n : ENNReal) + 1)⁻¹ ∧
      ∀ j a, eLpNorm (mollify m ((cut f n).grad j a) - (cut f n).grad j a) 2 volume
        ≤ ((n : ENNReal) + 1)⁻¹ := by
  have hpos : 0 < ((n : ENNReal) + 1)⁻¹ := by simp
  exact (((tendsto_eLpNorm_mollify_sub (cut f n).ψ_memLp).eventually_le_const hpos).and
    (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun a =>
      (tendsto_eLpNorm_mollify_sub ((cut f n).grad_memLp j a)).eventually_le_const hpos)).exists

/-- **Density of `C_c^∞` in scalar `H¹`**, as a statement on functions: for `f ∈ H¹` there are test
functions `φ_n` with `φ_n → f` and `∂_{j,a}φ_n → ∂_{j,a}f` in `L²`. -/
theorem exists_testFunction_approx (f : H1Fun N) :
    ∃ (φ : ℕ → Pos N → ℂ) (_ : ∀ n, IsTestFunction (φ n)),
      Filter.Tendsto (fun n => eLpNorm (φ n - f.ψ) 2 volume) Filter.atTop (nhds 0) ∧
      ∀ j a, Filter.Tendsto (fun n => eLpNorm (partialDeriv (φ n) j a - f.grad j a) 2 volume)
        Filter.atTop (nhds 0) := by
  choose m hm1 hm2 using exists_mollify_close f
  have hloc : ∀ n, LocallyIntegrable (cut f n).ψ volume := fun n =>
    (cut f n).ψ_memLp.locallyIntegrable one_le_two
  refine ⟨fun n => mollify (m n) (cut f n).ψ,
    fun n => isTestFunction_mollify _ (hloc n) (cut_hasCompactSupport f n), ?_, fun j a => ?_⟩
  · exact Core.tendsto_mollify_diag (tendsto_eLpNorm_cutoff_mul_sub f.ψ_memLp) hm1
  · simp only [partialDeriv_mollify_of_hasWeakPartial _ (hloc _) ((cut f _).weak j a)]
    exact Core.tendsto_mollify_diag (tendsto_cut_grad f j a) fun n => hm2 n j a

end ScalarSpace

/-- Test functions, with their classical gradients, are dense in scalar `H¹`. -/
theorem dense_testFunctions_scalarSpace (N : ℕ) :
    Dense {u : ScalarSpace N | ∃ f : H1Fun N, IsTestFunction f.ψ ∧
      (∀ j a, f.grad j a = partialDeriv f.ψ j a) ∧ f.toS = u} := by
  intro u
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  obtain ⟨φ, hφ, h, hg⟩ := ScalarSpace.exists_testFunction_approx f
  exact mem_closure_of_tendsto
    (ScalarSpace.tendsto_toS (F := fun n => H1Fun.ofTest (φ n) (hφ n)) h hg)
    (Filter.Eventually.of_forall fun n => ⟨.ofTest (φ n) (hφ n), hφ n, fun _ _ => rfl, rfl⟩)

namespace ScalarSpace

/-! ## Form bounded weights -/

/-- A nonnegative weight `w` on `(ℝ³)^N` that is bounded with respect to the scalar `H¹` norm:
`∫ w |f|² ≤ C (‖f‖² + ‖∇f‖²)` for all `f ∈ H¹`, the integral being finite. -/
structure IsWeight (w : Pos N → ℝ) : Prop where
  /-- `w` is measurable. -/
  measurable : Measurable w
  /-- `w ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ w x
  /-- `∫ w |f|² < ∞` for `f ∈ H¹`. -/
  integrable : ∀ f : H1Fun N, Integrable fun x => w x * ‖f.ψ x‖ ^ 2
  /-- `∫ w |f|² ≤ C (‖f‖² + ‖∇f‖²)`. -/
  bound : ∃ C : ℝ, ∀ f : H1Fun N, ∫ x, w x * ‖f.ψ x‖ ^ 2 ≤ C * (f.nSq + kin f)

/-- The weight `0`. -/
theorem IsWeight.zero : IsWeight fun _ : Pos N => 0 where
  measurable := measurable_const
  nonneg := fun _ => le_rfl
  integrable := fun f => by simp
  bound := ⟨0, fun f => by simp⟩

/-- The sum of two weights is a weight. -/
theorem IsWeight.add {v w : Pos N → ℝ} (hv : IsWeight v) (hw : IsWeight w) :
    IsWeight fun x => v x + w x where
  measurable := hv.measurable.add hw.measurable
  nonneg := fun x => add_nonneg (hv.nonneg x) (hw.nonneg x)
  integrable := fun f => by
    simp only [add_mul]
    exact (hv.integrable f).add (hw.integrable f)
  bound := by
    obtain ⟨C, hC⟩ := hv.bound
    obtain ⟨D, hD⟩ := hw.bound
    refine ⟨C + D, fun f => ?_⟩
    simp only [add_mul, integral_add (hv.integrable f) (hw.integrable f)]
    exact add_le_add (hC f) (hD f)

/-- A finite sum of weights is a weight. -/
theorem IsWeight.sum {ι : Type*} (t : Finset ι) {w : ι → Pos N → ℝ} (hw : ∀ i, IsWeight (w i)) :
    IsWeight fun x => ∑ i ∈ t, w i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsWeight.zero
  | insert i t hi ih => simpa only [Finset.sum_insert hi] using (hw i).add ih

/-- `‖f‖ ‖∇_j f‖ ≤ ‖f‖² + ‖∇f‖²`. -/
theorem sqrt_mul_sqrt_le (f : H1Fun N) (j : Fin N) :
    Real.sqrt f.nSq * Real.sqrt (kinOf f j) ≤ f.nSq + kin f := by
  have h1 : kinOf f j ≤ kin f :=
    Finset.single_le_sum (fun k _ => kinOf_nonneg f k) (Finset.mem_univ j)
  have h2 := two_mul_le_add_sq (Real.sqrt f.nSq) (Real.sqrt (kinOf f j))
  rw [Real.sq_sqrt (nSq_nonneg f), Real.sq_sqrt (kinOf_nonneg f j)] at h2
  linarith [nSq_nonneg f, kin_nonneg f]

/-- Coulomb uncertainty inequality, one centre: `∫ |f|²/|x_j - y| ≤ ‖f‖ ‖∇_j f‖`, the integral
being finite. -/
theorem attraction_le (f : H1Fun N) (j : Fin N) (y : E3) :
    Integrable (fun x : Pos N => 1 / ‖x j - y‖ * ‖f.ψ x‖ ^ 2) ∧
      ∫ x : Pos N, 1 / ‖x j - y‖ * ‖f.ψ x‖ ^ 2
        ≤ Real.sqrt f.nSq * Real.sqrt (kinOf f j) := by
  simp only [one_div_mul_eq_div]
  exact coulomb_le_of_hasWeakPartial f.ψ (f.grad j) j f.ψ_memLp (f.grad_memLp j) (f.weak j) y

/-- `1/|x_j - y|` is a weight. -/
theorem isWeight_attraction (j : Fin N) (y : E3) : IsWeight fun x : Pos N => 1 / ‖x j - y‖ where
  measurable := by fun_prop
  nonneg := fun _ => by positivity
  integrable := fun f => (attraction_le f j y).1
  bound := ⟨1, fun f => by
    rw [one_mul]
    exact (attraction_le f j y).2.trans (sqrt_mul_sqrt_le f j)⟩

/-- `1/|x_j - x_k|` is a weight.  (For `j = k` it is `0`, by Lean's `a / 0 = 0`.) -/
theorem isWeight_repulsion (j k : Fin N) : IsWeight fun x : Pos N => 1 / ‖x j - x k‖ := by
  by_cases hjk : j = k
  · subst hjk
    simpa using IsWeight.zero (N := N)
  · have h := fun f : H1Fun N => coulomb_pair_le_of_hasWeakPartial f.ψ (f.grad j) j k hjk
      f.ψ_memLp (f.grad_memLp j) (f.weak j)
    refine ⟨by fun_prop, fun _ => by positivity, fun f => ?_, 1, fun f => ?_⟩
    · simp only [one_div_mul_eq_div]
      exact (h f).1
    · simp only [one_div_mul_eq_div, one_mul]
      exact (h f).2.trans (sqrt_mul_sqrt_le f j)

/-! ## The bounded form of a weight -/

/-- `√w f` is in `L²` for a weight `w` and `f ∈ H¹`. -/
theorem IsWeight.memLp_fun {w : Pos N → ℝ} (hw : IsWeight w) (f : H1Fun N) :
    MemLp (fun x => (Real.sqrt (w x) : ℂ) * f.ψ x) 2 volume := by
  refine (memLp_two_iff _).2 ⟨?_, ?_⟩
  · exact (Complex.measurable_ofReal.comp hw.measurable.sqrt).aestronglyMeasurable.mul
      f.ψ_memLp.aestronglyMeasurable
  · simp only [norm_sqrt_mul_sq (hw.nonneg _)]
    exact hw.integrable f

/-- `√w u` is in `L²` for a weight `w` and an element `u` of the Hilbert space `H¹`. -/
theorem IsWeight.memLp_space {w : Pos N → ℝ} (hw : IsWeight w) (u : ScalarSpace N) :
    MemLp (fun x => (Real.sqrt (w x) : ℂ) * (u : ScalarGraph N).fst x) 2 volume := by
  obtain ⟨f, rfl⟩ := exists_h1Fun u
  refine (hw.memLp_fun f).ae_eq ?_
  filter_upwards [coeFn_toS_fst f] with x hx
  rw [hx]

/-- Multiplication by `√w` as a linear map `H¹ → L²`. -/
noncomputable def IsWeight.mulₗ {w : Pos N → ℝ} (hw : IsWeight w) :
    ScalarSpace N →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Pos N)) where
  toFun := fun u => (hw.memLp_space u).toLp _
  map_add' := fun u v => Lp.ext <| by
    filter_upwards [(hw.memLp_space (u + v)).coeFn_toLp, (hw.memLp_space u).coeFn_toLp,
      (hw.memLp_space v).coeFn_toLp,
      Lp.coeFn_add ((hw.memLp_space u).toLp _) ((hw.memLp_space v).toLp _),
      Lp.coeFn_add (u : ScalarGraph N).fst (v : ScalarGraph N).fst] with x h h1 h2 h3 h4
    refine h.trans (Eq.trans ?_ h3.symm)
    rw [Pi.add_apply, h1, h2, ← mul_add]
    exact congrArg _ h4
  map_smul' := fun c u => Lp.ext <| by
    filter_upwards [(hw.memLp_space (c • u)).coeFn_toLp, (hw.memLp_space u).coeFn_toLp,
      Lp.coeFn_smul c ((hw.memLp_space u).toLp _),
      Lp.coeFn_smul c (u : ScalarGraph N).fst] with x h h1 h2 h3
    refine h.trans (Eq.trans ?_ h2.symm)
    rw [Pi.smul_apply, h1, smul_eq_mul, mul_left_comm]
    exact congrArg _ h3

/-- `√w f` for a function `f`. -/
theorem IsWeight.mulₗ_toS {w : Pos N → ℝ} (hw : IsWeight w) (f : H1Fun N) :
    hw.mulₗ f.toS = (hw.memLp_fun f).toLp _ := by
  refine MemLp.toLp_congr (hw.memLp_space f.toS) (hw.memLp_fun f) ?_
  filter_upwards [coeFn_toS_fst f] with x hx
  rw [hx]

/-- Multiplication by `√w` is bounded from `H¹` to `L²`. -/
theorem IsWeight.exists_norm_mulₗ_le {w : Pos N → ℝ} (hw : IsWeight w) :
    ∃ C : ℝ, ∀ u : ScalarSpace N, ‖hw.mulₗ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := hw.bound
  refine ⟨Real.sqrt |C|, fun u => ?_⟩
  obtain ⟨f, rfl⟩ := exists_h1Fun u
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hw.mulₗ_toS, norm_toLp_sq, mul_pow, Real.sq_sqrt (abs_nonneg C), norm_toS_sq]
  simp only [norm_sqrt_mul_sq (hw.nonneg _)]
  exact (hC f).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (add_nonneg (nSq_nonneg f) (kin_nonneg f)))

/-- Multiplication by `√w` as a bounded operator `H¹ → L²`, for a weight `w`. -/
noncomputable def mulSqrt {w : Pos N → ℝ} (hw : IsWeight w) :
    ScalarSpace N →L[ℂ] Lp ℂ 2 (volume : Measure (Pos N)) :=
  hw.mulₗ.mkContinuousOfExistsBound hw.exists_norm_mulₗ_le

/-- `w conj(f) g` is integrable for `f, g ∈ H¹` and a weight `w`. -/
theorem IsWeight.integrable_conj_mul {w : Pos N → ℝ} (hw : IsWeight w) (f g : H1Fun N) :
    Integrable fun x => (w x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  simpa only [conj_sqrt_mul_mul (hw.nonneg _)] using
    D69N.integrable_conj_mul (hw.memLp_fun f) (hw.memLp_fun g)

/-- `⟪√w f, √w g⟫ = ∫ w conj(f) g`. -/
theorem inner_mulSqrt_toS {w : Pos N → ℝ} (hw : IsWeight w) (f g : H1Fun N) :
    inner ℂ (mulSqrt hw f.toS) (mulSqrt hw g.toS)
      = ∫ x, (w x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  have h : ∀ f : H1Fun N, mulSqrt hw f.toS = (hw.memLp_fun f).toLp _ := hw.mulₗ_toS
  rw [h, h, inner_toLp]
  simp only [conj_sqrt_mul_mul (hw.nonneg _)]

/-! ## The form of a labelled Coulomb potential -/

/-- The gradient `H¹ → (L²)^{3N}` as a bounded operator. -/
noncomputable def gradL (N : ℕ) :
    ScalarSpace N →L[ℂ] PiLp 2 fun _ : Fin N × Fin 3 => Lp ℂ 2 (volume : Measure (Pos N)) :=
  (WithLp.sndL 2 ℂ (Lp ℂ 2 (volume : Measure (Pos N)))
    (PiLp 2 fun _ : Fin N × Fin 3 => Lp ℂ 2 (volume : Measure (Pos N)))).comp
    (ScalarSpace N).subtypeL

/-- `⟪∇f, ∇g⟫ = ∑_j ∑_a ∫ conj(∂f/∂x_{j,a}) ∂g/∂x_{j,a}`. -/
theorem inner_gradL_toS (f g : H1Fun N) :
    inner ℂ (gradL N f.toS) (gradL N g.toS)
      = ∑ j, ∑ a, ∫ x, conj (f.grad j a x) * g.grad j a x := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    inner_toLp (f.grad_memLp j a) (g.grad_memLp j a)

/-- Minus the attractive part of a labelled Coulomb potential, `∑_j ∑_{a ∈ C_j} 1/|x_j - a|`. -/
noncomputable def attr (C : Fin N → Finset E3) (x : Pos N) : ℝ :=
  ∑ j, ∑ a ∈ C j, 1 / ‖x j - a‖

/-- The repulsive part of a labelled Coulomb potential, `∑_{(j,k) ∈ R} 1/|x_j - x_k|`. -/
noncomputable def repul (R : Finset (Fin N × Fin N)) (x : Pos N) : ℝ :=
  ∑ p ∈ R, 1 / ‖x p.1 - x p.2‖

/-- The attractive part is a weight. -/
theorem isWeight_attr (C : Fin N → Finset E3) : IsWeight (attr C) :=
  IsWeight.sum _ fun j => IsWeight.sum _ fun a => isWeight_attraction j a

/-- The repulsive part is a weight. -/
theorem isWeight_repul (R : Finset (Fin N × Fin N)) : IsWeight (repul R) :=
  IsWeight.sum _ fun p => isWeight_repulsion p.1 p.2

/-- The form of `-½Δ + labPot C R c` on `H¹`, conjugate-linear in the first argument. -/
noncomputable def labForm (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ) :
    ScalarSpace N →L⋆[ℂ] ScalarSpace N →L[ℂ] ℂ :=
  (1 / 2 : ℂ) • gramForm (V := ScalarSpace N) (gradL N)
    + (gramForm (V := ScalarSpace N) (mulSqrt (isWeight_repul R))
      - gramForm (V := ScalarSpace N) (mulSqrt (isWeight_attr C))
      + (c : ℂ) • gramForm (V := ScalarSpace N) (scalarIncl N))

/-- The form in terms of inner products. -/
theorem labForm_apply (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (u v : ScalarSpace N) :
    labForm C R c u v = 1 / 2 * inner ℂ (gradL N u) (gradL N v)
      + (inner ℂ (mulSqrt (isWeight_repul R) u) (mulSqrt (isWeight_repul R) v)
        - inner ℂ (mulSqrt (isWeight_attr C) u) (mulSqrt (isWeight_attr C) v)
        + c * inner ℂ (scalarIncl N u) (scalarIncl N v)) :=
  rfl

/-- The form is Hermitian. -/
theorem labForm_hermitian (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (u v : ScalarSpace N) : labForm C R c u v = conj (labForm C R c v u) := by
  simp only [labForm_apply, map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal, inner_conj_symm]

/-- The form on functions: `a(f,g) = ½ ⟨∇f, ∇g⟩ + ∫ V conj(f) g`. -/
theorem labForm_toS (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (f g : H1Fun N) : labForm C R c f.toS g.toS =
      1 / 2 * (∑ j, ∑ b, ∫ x, conj (f.grad j b x) * g.grad j b x)
        + ∫ x, (labPot C R c x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  have hr := (isWeight_repul R).integrable_conj_mul f g
  have hq := (isWeight_attr C).integrable_conj_mul f g
  have hrq : Integrable fun x => (repul R x : ℂ) * (conj (f.ψ x) * g.ψ x)
      - (attr C x : ℂ) * (conj (f.ψ x) * g.ψ x) := hr.sub hq
  have hc := (integrable_conj_mul f.ψ_memLp g.ψ_memLp).const_mul (c : ℂ)
  have e : ∀ x : Pos N, (labPot C R c x : ℂ) * (conj (f.ψ x) * g.ψ x) =
      (repul R x : ℂ) * (conj (f.ψ x) * g.ψ x) - (attr C x : ℂ) * (conj (f.ψ x) * g.ψ x)
        + (c : ℂ) * (conj (f.ψ x) * g.ψ x) := fun x => by
    have h : labPot C R c x = repul R x - attr C x + c := by
      simp only [labPot, repul, attr]
      ring
    rw [h]
    push_cast
    ring
  simp only [e]
  rw [labForm_apply, inner_gradL_toS, inner_mulSqrt_toS, inner_mulSqrt_toS, inner_incl_toS,
    integral_add hrq hc, integral_sub hr hq, integral_const_mul, H1Fun.ovl]

/-- The diagonal of the form is `sform`. -/
theorem labForm_self (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (f : H1Fun N) : labForm C R c f.toS f.toS = (sform (labPot C R c) f : ℂ) := by
  simp only [labForm_toS, conj_mul_self_eq, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_sum, sform]
  push_cast
  ring

/-! ## Gårding's inequality -/

/-- `∫ (∑_j ∑_{a ∈ C_j} 1/|x_j - a|) |f|² ≤ ¼ ‖∇f‖² + (∑_j |C_j|²) ‖f‖²`. -/
theorem integral_attr_le (C : Fin N → Finset E3) (f : H1Fun N) :
    ∫ x, attr C x * ‖f.ψ x‖ ^ 2 ≤ 1 / 4 * kin f + (∑ j, ((C j).card : ℝ) ^ 2) * f.nSq := by
  have h1 : ∫ x, attr C x * ‖f.ψ x‖ ^ 2
      = ∑ j, ∑ a ∈ C j, ∫ x : Pos N, 1 / ‖x j - a‖ * ‖f.ψ x‖ ^ 2 := by
    simp only [attr, Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => (attraction_le f j a).1]
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun a _ => (attraction_le f j a).1
  rw [h1, kin, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (Finset.sum_le_sum fun a _ => (attraction_le f j a).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h2 := Real.sq_sqrt (nSq_nonneg f)
  have h3 := Real.sq_sqrt (kinOf_nonneg f j)
  nlinarith [sq_nonneg (((C j).card : ℝ) * Real.sqrt f.nSq - 1 / 2 * Real.sqrt (kinOf f j))]

/-- Lower bound of the form: `sform V f ≥ ¼ ‖∇f‖² - (∑_j |C_j|² + |c|) ‖f‖²` for `V = labPot C R c`.
The constant does not depend on the positions of the charges. -/
theorem sform_labPot_ge (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (f : H1Fun N) :
    1 / 4 * kin f - (∑ j, ((C j).card : ℝ) ^ 2 + |c|) * f.nSq ≤ sform (labPot C R c) f := by
  have hr := (isWeight_repul R).integrable f
  have hq := (isWeight_attr C).integrable f
  have hrq : Integrable fun x => repul R x * ‖f.ψ x‖ ^ 2 - attr C x * ‖f.ψ x‖ ^ 2 := hr.sub hq
  have hc := (memLp_two_iff_integrable_sq_norm f.ψ_memLp.aestronglyMeasurable).1 f.ψ_memLp
  have e : ∀ x : Pos N, labPot C R c x * ‖f.ψ x‖ ^ 2 =
      repul R x * ‖f.ψ x‖ ^ 2 - attr C x * ‖f.ψ x‖ ^ 2 + c * ‖f.ψ x‖ ^ 2 := fun x => by
    simp only [labPot, repul, attr]
    ring
  have h0 : 0 ≤ ∫ x, repul R x * ‖f.ψ x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg ((isWeight_repul R).nonneg x) (sq_nonneg _)
  have h1 := integral_attr_le C f
  have h2 : -(|c| * f.nSq) ≤ c * f.nSq := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le c) (nSq_nonneg f)
  have h3 : sform (labPot C R c) f = 1 / 2 * kin f + ((∫ x, repul R x * ‖f.ψ x‖ ^ 2)
      - (∫ x, attr C x * ‖f.ψ x‖ ^ 2) + c * f.nSq) := by
    simp only [sform, e]
    rw [integral_add hrq (hc.const_mul c), integral_sub hr hq, integral_const_mul]
    rfl
  rw [h3]
  linarith

/-- Gårding's inequality: `¼ ‖u‖²_{H¹} ≤ a(u,u) + (¼ + ∑_j |C_j|² + |c|) ‖u‖²`. -/
theorem labForm_garding (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (u : ScalarSpace N) : 1 / 4 * ‖u‖ ^ 2 ≤ (labForm C R c u u).re
      + (1 / 4 + (∑ j, ((C j).card : ℝ) ^ 2 + |c|)) * ‖scalarIncl N u‖ ^ 2 := by
  obtain ⟨f, rfl⟩ := exists_h1Fun u
  rw [labForm_self, Complex.ofReal_re, norm_toS_sq, norm_incl_toS_sq]
  linarith [sform_labPot_ge C R c f]

end ScalarSpace

/-! ## The node -/

/-- **F3, scalar `H¹` as a Hilbert space.**  `H¹((ℝ³)^N; ℂ)` is closed in the graph space, its
inclusion in `L²` is injective, every element comes from a function, test functions are dense, the
inner product of `L²` is `∫ conj(f) g`, and for every labelled Coulomb potential `V` the form
`a(f,g) = ½ ⟨∇f, ∇g⟩ + ∫ V conj(f) g` is continuous, Hermitian, satisfies Gårding's inequality and
is `sform V f` on the diagonal. -/
theorem F3_ScalarSpace_holds : F3_ScalarSpace := fun N =>
  ⟨isClosed_scalarSpace N, scalarIncl_injective N, ScalarSpace.exists_h1Fun,
    dense_testFunctions_scalarSpace N, ScalarSpace.inner_incl_toS, fun C R c =>
      ⟨ScalarSpace.labForm C R c, ScalarSpace.labForm_hermitian C R c,
        ⟨1 / 4, by norm_num, _, ScalarSpace.labForm_garding C R c⟩,
        ScalarSpace.labForm_toS C R c, ScalarSpace.labForm_self C R c⟩⟩

end D69N
