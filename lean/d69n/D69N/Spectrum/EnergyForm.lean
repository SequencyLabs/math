/-
D69N formalization, spectral bridge: the energy as a bounded Hermitian form on `H¹_a`.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Spectrum.FormSpace

/-!
# The energy as a bounded Hermitian form on `H¹_a`

`energyForm κ g N mol` is the sesquilinear form

`a(Φ, Ψ) = κ ∑ₛ ∑ⱼ ∑ₐ ∫ conj(∂Φ/∂x_{j,a}) ∂Ψ/∂x_{j,a} + g ∑ₛ ∫ I_N(Y,Z) conj(Φ) Ψ`

on the Hilbert space `H¹_a = FormSpace N`, conjugate-linear in the first argument
(`energyForm_toForm_eq`).  It is bounded, Hermitian (`energyForm_hermitian`), its diagonal is the
energy of `D69N/Statement.lean` (`energyForm_self`), and for `κ > 0`, `g ≥ 0` it satisfies Gårding's
inequality `c ‖u‖²_{H¹} ≤ a(u, u) + C ‖u‖²_{L²}` with `c > 0` (`energyForm_garding`).

## Method

For a nonnegative weight `w` with `∑ₛ ∫ w |Φ(·,s)|² ≤ C (⟨Φ, Φ⟩ + T(Φ))` for all states
(`IsFormWeight`), multiplication by `√w` is a bounded operator `weightMul : H¹_a → L²`, so
`⟪√w Φ, √w Ψ⟫ = ∑ₛ ∫ w conj(Φ) Ψ` is a bounded form.  By the Coulomb uncertainty inequality the
functions `1/|x_j − y|` and `1/|x_j − x_k|` are such weights, and the Coulomb potential is the
difference `I_N = repulsionWeight − attractionWeight` of two of them.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {N : ℕ}

/-! ## Form bounded weights -/

/-- A nonnegative weight `w` on `(ℝ³)^N` that is bounded with respect to the `H¹` norm:
`∑ₛ ∫ w |Φ(·,s)|² ≤ C (⟨Φ, Φ⟩ + T(Φ))` for all states `Φ`, all the integrals being finite. -/
structure IsFormWeight (w : Pos N → ℝ) : Prop where
  /-- `w` is measurable. -/
  measurable : Measurable w
  /-- `w ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ w x
  /-- `∫ w |Φ(·,s)|² < ∞` for every state. -/
  integrable : ∀ (Φ : H1State N) (s : Spin N), Integrable fun x => w x * ‖Φ.ψ s x‖ ^ 2
  /-- `∑ₛ ∫ w |Φ(·,s)|² ≤ C (⟨Φ, Φ⟩ + T(Φ))`. -/
  bound : ∃ C : ℝ, ∀ Φ : H1State N,
    ∑ s : Spin N, ∫ x, w x * ‖Φ.ψ s x‖ ^ 2 ≤ C * (Φ.normSq + Φ.kinetic)

/-- A nonnegative constant is a form weight. -/
theorem IsFormWeight.const {c : ℝ} (hc : 0 ≤ c) : IsFormWeight fun _ : Pos N => c where
  measurable := measurable_const
  nonneg := fun _ => hc
  integrable := fun Φ s => (Φ.integrable_norm_sq s).const_mul c
  bound := ⟨c, fun Φ => by
    simp only [integral_const_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right Φ.kinetic_nonneg) hc⟩

/-- The sum of two form weights is a form weight. -/
theorem IsFormWeight.add {v w : Pos N → ℝ} (hv : IsFormWeight v) (hw : IsFormWeight w) :
    IsFormWeight fun x => v x + w x where
  measurable := hv.measurable.add hw.measurable
  nonneg := fun x => add_nonneg (hv.nonneg x) (hw.nonneg x)
  integrable := fun Φ s => by
    simp only [add_mul]
    exact (hv.integrable Φ s).add (hw.integrable Φ s)
  bound := by
    obtain ⟨C, hC⟩ := hv.bound
    obtain ⟨D, hD⟩ := hw.bound
    refine ⟨C + D, fun Φ => ?_⟩
    simp only [add_mul, integral_add (hv.integrable Φ _) (hw.integrable Φ _),
      Finset.sum_add_distrib]
    exact add_le_add (hC Φ) (hD Φ)

/-- A nonnegative multiple of a form weight is a form weight. -/
theorem IsFormWeight.const_mul {w : Pos N → ℝ} (hw : IsFormWeight w) {c : ℝ} (hc : 0 ≤ c) :
    IsFormWeight fun x => c * w x where
  measurable := hw.measurable.const_mul c
  nonneg := fun x => mul_nonneg hc (hw.nonneg x)
  integrable := fun Φ s => by
    simp only [mul_assoc]
    exact (hw.integrable Φ s).const_mul c
  bound := by
    obtain ⟨C, hC⟩ := hw.bound
    refine ⟨c * C, fun Φ => ?_⟩
    simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hC Φ) hc

/-- A finite sum of form weights is a form weight. -/
theorem IsFormWeight.sum {ι : Type*} (t : Finset ι) {w : ι → Pos N → ℝ}
    (hw : ∀ i, IsFormWeight (w i)) : IsFormWeight fun x => ∑ i ∈ t, w i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsFormWeight.const le_rfl
  | insert i t hi ih => simpa only [Finset.sum_insert hi] using (hw i).add ih

/-- `√(⟨Φ,Φ⟩) √(T_j(Φ)) ≤ ⟨Φ,Φ⟩ + T(Φ)`. -/
theorem H1State.sqrt_mul_sqrt_kineticOf_le (Φ : H1State N) (j : Fin N) :
    Real.sqrt Φ.normSq * Real.sqrt (Φ.kineticOf j) ≤ Φ.normSq + Φ.kinetic := by
  have h1 : Φ.kineticOf j ≤ Φ.kinetic := by
    rw [Φ.kinetic_eq_sum]
    exact Finset.single_le_sum (fun k _ => Φ.kineticOf_nonneg k) (Finset.mem_univ j)
  have h2 := two_mul_le_add_sq (Real.sqrt Φ.normSq) (Real.sqrt (Φ.kineticOf j))
  rw [Real.sq_sqrt Φ.normSq_nonneg, Real.sq_sqrt (Φ.kineticOf_nonneg j)] at h2
  linarith [Φ.normSq_nonneg, Φ.kinetic_nonneg]

/-- `1/|x_j − y|` is a form weight, by the Coulomb uncertainty inequality. -/
theorem isFormWeight_attraction (j : Fin N) (y : E3) :
    IsFormWeight fun x : Pos N => 1 / ‖x j - y‖ where
  measurable := by fun_prop
  nonneg := fun _ => by positivity
  integrable := fun Φ s => by
    simp only [one_div_mul_eq_div]
    exact (Φ.coulomb_integrable s).1 j y
  bound := ⟨1, fun Φ => by
    simp only [one_div_mul_eq_div, one_mul]
    exact (Φ.attraction_le j y).trans (Φ.sqrt_mul_sqrt_kineticOf_le j)⟩

/-- `1/|x_j − x_k|` is a form weight, by the Coulomb uncertainty inequality.  (For `j = k` it is
`0`, by Lean's `a / 0 = 0`.) -/
theorem isFormWeight_repulsion (j k : Fin N) :
    IsFormWeight fun x : Pos N => 1 / ‖x j - x k‖ where
  measurable := by fun_prop
  nonneg := fun _ => by positivity
  integrable := fun Φ s => by
    simp only [one_div_mul_eq_div]
    exact Φ.integrable_repulsion s j k
  bound := ⟨1, fun Φ => by
    simp only [one_div_mul_eq_div, one_mul]
    by_cases hjk : j = k
    · simpa [hjk] using add_nonneg Φ.normSq_nonneg Φ.kinetic_nonneg
    · exact (Φ.repulsion_le j k hjk).trans (Φ.sqrt_mul_sqrt_kineticOf_le j)⟩

/-- Minus the attractive part of the Coulomb potential, `∑ⱼ ∑ₘ z_m / |x_j − y_m|`. -/
noncomputable def attractionWeight (mol : Molecule) (N : ℕ) (x : Pos N) : ℝ :=
  ∑ j : Fin N, ∑ m : Fin mol.M, (mol.charge m : ℝ) * (1 / ‖x j - mol.pos m‖)

/-- The repulsive part of the Coulomb potential,
`∑_{j<k} 1 / |x_j − x_k| + ∑_{l<m} z_l z_m / |y_l − y_m|`. -/
noncomputable def repulsionWeight (mol : Molecule) (N : ℕ) (x : Pos N) : ℝ :=
  (∑ j : Fin N, ∑ k : Fin N with j < k, 1 / ‖x j - x k‖) + nuclearRepulsion mol

/-- `I_N(Y,Z) = repulsionWeight − attractionWeight`. -/
theorem coulomb_eq_sub (mol : Molecule) (N : ℕ) (x : Pos N) :
    coulomb mol N x = repulsionWeight mol N x - attractionWeight mol N x := by
  simp only [coulomb, repulsionWeight, attractionWeight, mul_one_div]
  ring

/-- The attractive part is a form weight. -/
theorem isFormWeight_attractionWeight (mol : Molecule) (N : ℕ) :
    IsFormWeight (attractionWeight mol N) :=
  IsFormWeight.sum _ fun j => IsFormWeight.sum _ fun m =>
    (isFormWeight_attraction j (mol.pos m)).const_mul (Nat.cast_nonneg _)

/-- The repulsive part is a form weight. -/
theorem isFormWeight_repulsionWeight (mol : Molecule) (N : ℕ) :
    IsFormWeight (repulsionWeight mol N) :=
  (IsFormWeight.sum _ fun j => IsFormWeight.sum _ fun k => isFormWeight_repulsion j k).add
    (IsFormWeight.const (nuclearRepulsion_nonneg mol))

/-! ## The bounded form of a weight -/

/-- `|√w z|² = w |z|²` for `w ≥ 0`. -/
theorem norm_sqrt_mul_sq {w : ℝ} (hw : 0 ≤ w) (z : ℂ) :
    ‖(Real.sqrt w : ℂ) * z‖ ^ 2 = w * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg w),
    Real.sq_sqrt hw]

/-- `√w Φ(·,s)` is in `L²` for a form weight `w`. -/
theorem IsFormWeight.memLp_state {w : Pos N → ℝ} (hw : IsFormWeight w) (Φ : H1State N)
    (s : Spin N) : MemLp (fun x => (Real.sqrt (w x) : ℂ) * Φ.ψ s x) 2 volume := by
  refine (memLp_two_iff _).2 ⟨?_, ?_⟩
  · exact (Complex.measurable_ofReal.comp hw.measurable.sqrt).aestronglyMeasurable.mul
      (Φ.ψ_memLp s).aestronglyMeasurable
  · simp only [norm_sqrt_mul_sq (hw.nonneg _)]
    exact hw.integrable Φ s

/-- `√w u(·,s)` is in `L²` for a form weight `w` and `u ∈ H¹_a`. -/
theorem IsFormWeight.memLp_form {w : Pos N → ℝ} (hw : IsFormWeight w) (u : FormSpace N)
    (s : Spin N) :
    MemLp (fun x => (Real.sqrt (w x) : ℂ) * (u : GraphSpace N).fst s x) 2 volume := by
  obtain ⟨Φ, rfl⟩ := FormSpace.exists_state u
  refine (hw.memLp_state Φ s).ae_eq ?_
  filter_upwards [Φ.coeFn_toForm_fst s] with x hx
  rw [hx]

/-- Multiplication by `√w` as a linear map `H¹_a → L²`. -/
noncomputable def IsFormWeight.mulₗ {w : Pos N → ℝ} (hw : IsFormWeight w) :
    FormSpace N →ₗ[ℂ] L2Spin N where
  toFun := fun u => WithLp.toLp 2 fun s => (hw.memLp_form u s).toLp _
  map_add' := fun u v => PiLp.ext fun s => Lp.ext <| by
    filter_upwards [(hw.memLp_form (u + v) s).coeFn_toLp, (hw.memLp_form u s).coeFn_toLp,
      (hw.memLp_form v s).coeFn_toLp,
      Lp.coeFn_add ((hw.memLp_form u s).toLp _) ((hw.memLp_form v s).toLp _),
      Lp.coeFn_add ((u : GraphSpace N).fst s) ((v : GraphSpace N).fst s)] with x h h1 h2 h3 h4
    refine h.trans (Eq.trans ?_ h3.symm)
    rw [Pi.add_apply, h1, h2, ← mul_add]
    exact congrArg _ h4
  map_smul' := fun c u => PiLp.ext fun s => Lp.ext <| by
    filter_upwards [(hw.memLp_form (c • u) s).coeFn_toLp, (hw.memLp_form u s).coeFn_toLp,
      Lp.coeFn_smul c ((hw.memLp_form u s).toLp _),
      Lp.coeFn_smul c ((u : GraphSpace N).fst s)] with x h h1 h2 h3
    refine h.trans (Eq.trans ?_ h2.symm)
    rw [Pi.smul_apply, h1, smul_eq_mul, mul_left_comm]
    exact congrArg _ h3

/-- The components of `√w Φ`. -/
theorem IsFormWeight.mulₗ_toForm {w : Pos N → ℝ} (hw : IsFormWeight w) (Φ : H1State N)
    (s : Spin N) : hw.mulₗ Φ.toForm s = (hw.memLp_state Φ s).toLp _ := by
  refine MemLp.toLp_congr (hw.memLp_form Φ.toForm s) (hw.memLp_state Φ s) ?_
  filter_upwards [Φ.coeFn_toForm_fst s] with x hx
  rw [hx]

/-- `‖√w Φ‖² = ∑ₛ ∫ w |Φ(·,s)|²`. -/
theorem IsFormWeight.norm_mulₗ_toForm_sq {w : Pos N → ℝ} (hw : IsFormWeight w) (Φ : H1State N) :
    ‖hw.mulₗ Φ.toForm‖ ^ 2 = ∑ s : Spin N, ∫ x, w x * ‖Φ.ψ s x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hw.mulₗ_toForm, norm_toLp_sq]
  simp only [norm_sqrt_mul_sq (hw.nonneg _)]

/-- Multiplication by `√w` is bounded from `H¹_a` to `L²`. -/
theorem IsFormWeight.exists_norm_mulₗ_le {w : Pos N → ℝ} (hw : IsFormWeight w) :
    ∃ C : ℝ, ∀ u : FormSpace N, ‖hw.mulₗ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := hw.bound
  refine ⟨Real.sqrt |C|, fun u => ?_⟩
  obtain ⟨Φ, rfl⟩ := FormSpace.exists_state u
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hw.norm_mulₗ_toForm_sq, mul_pow, Real.sq_sqrt (abs_nonneg C), Φ.norm_toForm_sq]
  exact (hC Φ).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (add_nonneg Φ.normSq_nonneg Φ.kinetic_nonneg))

/-- Multiplication by `√w` as a bounded operator `H¹_a → L²`, for a form weight `w`. -/
noncomputable def weightMul {w : Pos N → ℝ} (hw : IsFormWeight w) : FormSpace N →L[ℂ] L2Spin N :=
  hw.mulₗ.mkContinuousOfExistsBound hw.exists_norm_mulₗ_le

/-- For `f, g ∈ L²(ℝ^{3N})`: `⟪f, g⟫ = ∫ conj(f) g`. -/
theorem inner_toLp {f g : Pos N → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- For `f, g ∈ L²(ℝ^{3N})` the function `conj(f) g` is integrable. -/
theorem integrable_conj_mul {f g : Pos N → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable fun x => starRingEnd ℂ (f x) * g x :=
  hf.star.integrable_mul hg

/-- `conj(√w y) (√w z) = w conj(y) z` for `w ≥ 0`. -/
theorem conj_sqrt_mul_mul {w : ℝ} (hw : 0 ≤ w) (y z : ℂ) :
    starRingEnd ℂ ((Real.sqrt w : ℂ) * y) * ((Real.sqrt w : ℂ) * z)
      = (w : ℂ) * (starRingEnd ℂ y * z) := by
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hw]

/-- `w conj(Φ) Ψ` is integrable for two states and a form weight `w`. -/
theorem IsFormWeight.integrable_conj_mul {w : Pos N → ℝ} (hw : IsFormWeight w) (Φ Ψ : H1State N)
    (s : Spin N) : Integrable fun x => (w x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := by
  simpa only [conj_sqrt_mul_mul (hw.nonneg _)] using
    D69N.integrable_conj_mul (hw.memLp_state Φ s) (hw.memLp_state Ψ s)

/-- `⟪√w Φ, √w Ψ⟫ = ∑ₛ ∫ w conj(Φ) Ψ`. -/
theorem inner_weightMul_toForm {w : Pos N → ℝ} (hw : IsFormWeight w) (Φ Ψ : H1State N) :
    inner ℂ (weightMul hw Φ.toForm) (weightMul hw Ψ.toForm)
      = ∑ s : Spin N, ∫ x, (w x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ Φ : H1State N, weightMul hw Φ.toForm s = (hw.memLp_state Φ s).toLp _ := fun Φ =>
    hw.mulₗ_toForm Φ s
  rw [h, h, inner_toLp]
  simp only [conj_sqrt_mul_mul (hw.nonneg _)]

/-! ## The energy form -/

/-- The gradient `H¹_a → (L²)^{3N}` as a bounded operator. -/
noncomputable def formGrad (N : ℕ) :
    FormSpace N →L[ℂ] PiLp 2 fun _ : Fin N × Fin 3 => L2Spin N :=
  (WithLp.sndL 2 ℂ (L2Spin N) (PiLp 2 fun _ : Fin N × Fin 3 => L2Spin N)).comp
    (FormSpace N).subtypeL

/-- `⟪∇Φ, ∇Ψ⟫ = ∑ₛ ∑ⱼ ∑ₐ ∫ conj(∂Φ/∂x_{j,a}) ∂Ψ/∂x_{j,a}`. -/
theorem inner_formGrad_toForm (Φ Ψ : H1State N) :
    inner ℂ (formGrad N Φ.toForm) (formGrad N Ψ.toForm)
      = ∑ s : Spin N, ∑ j : Fin N, ∑ a : Fin 3,
          ∫ x, starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have h : ∀ (j : Fin N) (a : Fin 3),
      inner ℂ (formGrad N Φ.toForm (j, a)) (formGrad N Ψ.toForm (j, a))
        = ∑ s : Spin N, ∫ x, starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x := fun j a => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun s _ => inner_toLp (Φ.grad_memLp j a s) (Ψ.grad_memLp j a s)
  simp only [h]
  exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm

/-- The bounded form `(u, v) ↦ ⟪T u, T v⟫` of a bounded operator `T`. -/
noncomputable def gramForm {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : V →L[ℂ] H) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp T T

/-- The energy as a bounded Hermitian form on `H¹_a`, conjugate-linear in the first argument. -/
noncomputable def energyForm (κ g : ℝ) (N : ℕ) (mol : Molecule) :
    FormSpace N →L⋆[ℂ] FormSpace N →L[ℂ] ℂ :=
  (κ : ℂ) • gramForm (formGrad N)
    + (g : ℂ) • (gramForm (V := FormSpace N) (weightMul (isFormWeight_repulsionWeight mol N))
      - gramForm (V := FormSpace N) (weightMul (isFormWeight_attractionWeight mol N)))

/-- The energy form in terms of inner products:
`a(u, v) = κ ⟪∇u, ∇v⟫ + g (⟪√r u, √r v⟫ − ⟪√q u, √q v⟫)`, where `r` and `−q` are the repulsive and
the attractive part of the Coulomb potential. -/
theorem energyForm_apply (κ g : ℝ) (N : ℕ) (mol : Molecule) (u v : FormSpace N) :
    energyForm κ g N mol u v = κ * inner ℂ (formGrad N u) (formGrad N v)
      + g * (inner ℂ (weightMul (isFormWeight_repulsionWeight mol N) u)
            (weightMul (isFormWeight_repulsionWeight mol N) v)
          - inner ℂ (weightMul (isFormWeight_attractionWeight mol N) u)
            (weightMul (isFormWeight_attractionWeight mol N) v)) :=
  rfl

/-- The energy form on states:
`a(Φ, Ψ) = κ ∑ₛ ∑ⱼ ∑ₐ ∫ conj(∂Φ/∂x_{j,a}) ∂Ψ/∂x_{j,a} + g ∑ₛ ∫ I_N(Y,Z) conj(Φ) Ψ`.
(The parentheses around the kinetic term are needed: `∫ x, A + B` means `∫ x, (A + B)`.) -/
theorem energyForm_toForm_eq (κ g : ℝ) (mol : Molecule) (Φ Ψ : H1State N) :
    energyForm κ g N mol Φ.toForm Ψ.toForm =
      κ * (∑ s : Spin N, ∑ j : Fin N, ∑ a : Fin 3,
          ∫ x, starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x)
        + g * ∑ s : Spin N, ∫ x, (coulomb mol N x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := by
  rw [energyForm_apply, inner_formGrad_toForm, inner_weightMul_toForm, inner_weightMul_toForm,
    ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_sub ((isFormWeight_repulsionWeight mol N).integrable_conj_mul Φ Ψ s)
    ((isFormWeight_attractionWeight mol N).integrable_conj_mul Φ Ψ s)]
  simp only [coulomb_eq_sub, Complex.ofReal_sub, sub_mul]

/-- `conj(z) z = |z|²`. -/
theorem conj_mul_self_eq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- The diagonal of the energy form is the energy. -/
theorem energyForm_self (κ g : ℝ) (mol : Molecule) (Φ : H1State N) :
    energyForm κ g N mol Φ.toForm Φ.toForm = (energy κ g mol Φ : ℂ) := by
  simp only [energyForm_toForm_eq, conj_mul_self_eq, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_sum, ← Complex.ofReal_add, energy, H1State.kinetic, H1State.potential]

/-- The energy form is Hermitian. -/
theorem energyForm_hermitian (κ g : ℝ) (mol : Molecule) (u v : FormSpace N) :
    energyForm κ g N mol u v = starRingEnd ℂ (energyForm κ g N mol v u) := by
  simp only [energyForm_apply, map_add, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Gårding's inequality: for `κ > 0`, `g ≥ 0` there are `c > 0` and `C` with
`c ‖u‖²_{H¹} ≤ a(u, u) + C ‖u‖²_{L²}` for all `u ∈ H¹_a`. -/
theorem energyForm_garding {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (N : ℕ) (mol : Molecule) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u : FormSpace N,
      c * ‖u‖ ^ 2 ≤ (energyForm κ g N mol u u).re + C * ‖formIncl N u‖ ^ 2 := by
  refine ⟨κ / 2, half_pos hκ,
    κ / 2 + (N : ℝ) * (g * (mol.totalCharge : ℝ)) ^ 2 / (4 * (κ / 2)), fun u => ?_⟩
  obtain ⟨Φ, rfl⟩ := FormSpace.exists_state u
  have h := energy_lower_bound (half_pos hκ) hg mol Φ
  have e : energy κ g mol Φ = κ / 2 * Φ.kinetic + energy (κ / 2) g mol Φ := by
    simp only [energy]
    ring
  rw [energyForm_self, Complex.ofReal_re, Φ.formIncl_toForm, Φ.norm_toL2_sq, Φ.norm_toForm_sq, e]
  linarith

end D69N
