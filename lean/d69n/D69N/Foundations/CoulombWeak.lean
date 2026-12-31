/-
D69N formalization, foundations: the Coulomb uncertainty inequality on the hand-rolled `H¹`, and
the redundancy of the field `coulomb_integrable` of `H1State` (sanity target `S5`).
Everything in this file is proved.
-/
module

public import D69N.Foundations.CoulombSmooth
public import D69N.Foundations.Mollify
public import D69N.StatementTargets

/-!
# The Coulomb uncertainty inequality for weakly differentiable functions

`D69N/Foundations/CoulombSmooth.lean` proves, for `u : (ℝ³)^N → ℂ` of class `C¹` with `u` and
`∇_j u` in `L²`, the inequalities

`∫ |u|² / |x_j − y| ≤ ‖u‖₂ ‖∇_j u‖₂`   and   `∫ |u|² / |x_j − x_k| ≤ ‖u‖₂ ‖∇_j u‖₂` (`j ≠ k`)

with constant `1`.  Here they are extended to functions whose derivatives exist only in
the weak sense of `HasWeakPartial`:

* `coulomb_le_of_hasWeakPartial` (one centre) and `coulomb_pair_le_of_hasWeakPartial`
  (electron–electron).  Only the weak derivatives in the electron `j` are needed.
* `S5_holds : S5`: the field `coulomb_integrable` of `H1State` follows from the fields `ψ_memLp`,
  `grad_memLp` and `weak`.  Hence `H1State` is exactly `H¹ ∩` antisymmetric, as in the papers, and
  `H1State.mk'` builds a state without that field.
* `H1State.integral_norm_sq_div_le` and `H1State.integral_norm_sq_div_pair_le`: the two
  inequalities for the spin components of a state.

## Method

Let `u_n = ρ_n ⋆ ψ` (`mollify n ψ`).  It is smooth, `∂_{j,a} u_n = ρ_n ⋆ ∂_{j,a}ψ`, and
mollification does not increase `L²` norms, so the smooth inequality bounds
`∫ |u_n|² / |x_j − y|` by `‖ψ‖₂ ‖∇_j ψ‖₂` for every `n`.  Along a subsequence `u_n → ψ` almost
everywhere, and Fatou's lemma (`integrable_and_integral_le_of_ae_tendsto`) gives both the
integrability of the limit and the bound.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

/-! ## The passage to the limit -/

/-- The limiting argument, for a general measurable distance function `r ≥ 0` (below
`r x = |x_j − y|` or `r x = |x_j − x_k|`).  Suppose every smooth `u : (ℝ³)^N → ℂ` with `u` and
`∇_j u` in `L²` satisfies `∫ |u|² / r ≤ ‖u‖₂ ‖∇_j u‖₂`, the integrand being integrable.  Then the
same holds for every `ψ ∈ L²` with weak partial derivatives `∂_{j,a}ψ = grad a` in `L²`. -/
theorem integral_norm_sq_div_le_of_forall_contDiff {N : ℕ} (ψ : Pos N → ℂ)
    (grad : Fin 3 → Pos N → ℂ) (j : Fin N) (hψ : MemLp ψ 2 volume)
    (hg : ∀ a, MemLp (grad a) 2 volume) (hw : ∀ a, HasWeakPartial ψ (grad a) j a)
    (r : Pos N → ℝ) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hsmooth : ∀ u : Pos N → ℂ, ContDiff ℝ 1 u → MemLp u 2 volume →
      (∀ a : Fin 3, MemLp (partialDeriv u j a) 2 volume) →
        Integrable (fun x : Pos N => ‖u x‖ ^ 2 / r x) ∧
          ∫ x, ‖u x‖ ^ 2 / r x ≤
            Real.sqrt (∫ x, ‖u x‖ ^ 2) *
              Real.sqrt (∑ a : Fin 3, ∫ x, ‖partialDeriv u j a x‖ ^ 2)) :
    Integrable (fun x : Pos N => ‖ψ x‖ ^ 2 / r x) ∧
      ∫ x, ‖ψ x‖ ^ 2 / r x ≤
        Real.sqrt (∫ x, ‖ψ x‖ ^ 2) * Real.sqrt (∑ a : Fin 3, ∫ x, ‖grad a x‖ ^ 2) := by
  have hloc : LocallyIntegrable ψ volume := hψ.locallyIntegrable one_le_two
  -- the classical derivative of the mollified function is the mollified weak derivative
  have hpd : ∀ (n : ℕ) (a : Fin 3), partialDeriv (mollify n ψ) j a = mollify n (grad a) :=
    fun n a => partialDeriv_mollify n hloc ((hg a).locallyIntegrable one_le_two) (hw a)
  -- the smooth inequality for the mollified function
  have hreg := fun n : ℕ => hsmooth (mollify n ψ) ((mollify_contDiff n hloc).of_le (by simp))
    (mollify_memLp n hψ) fun a => by rw [hpd n a]; exact mollify_memLp n (hg a)
  obtain ⟨φ, -, hφ⟩ := exists_subseq_ae_tendsto_mollify hψ
  refine integrable_and_integral_le_of_ae_tendsto
    (F := fun n x => ‖mollify (φ n) ψ x‖ ^ 2 / r x) (fun n => (hreg (φ n)).1)
    (fun n => Filter.Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (hr0 x))
    (fun n => (hreg (φ n)).2.trans ?_)
    ((hψ.aestronglyMeasurable.norm.pow 2).div₀ hr.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (hr0 x)) ?_
  · -- mollification does not increase the two `L²` norms
    refine mul_le_mul (Real.sqrt_le_sqrt (integral_norm_mollify_sq_le (φ n) hψ))
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    rw [hpd (φ n) a]
    exact integral_norm_mollify_sq_le (φ n) (hg a)
  · filter_upwards [hφ] with x hx
    exact Or.inr ((hx.norm.pow 2).div_const (r x))

/-! ## The two inequalities -/

/-- **Coulomb uncertainty inequality for a weakly differentiable function, one centre.**  Let
`ψ : (ℝ³)^N → ℂ` be in `L²` with weak partial derivatives `∂_{j,a}ψ = grad a` (`a = 1, 2, 3`) of
electron `j` in `L²`.  Then for every `y ∈ ℝ³` the function `|ψ|² / |x_j − y|` is integrable and

`∫ |ψ|² / |x_j − y| dx ≤ (∫ |ψ|² dx)^{1/2} (Σ_a ∫ |∂_{j,a}ψ|² dx)^{1/2}`.

Only the weak partial derivatives in the electron `j` are needed.  The constant `1` cannot be
improved: the hydrogen ground state `e^{−|x|/2}` gives equality (not proved in this file). -/
theorem coulomb_le_of_hasWeakPartial {N : ℕ} (ψ : Pos N → ℂ) (grad : Fin 3 → Pos N → ℂ)
    (j : Fin N) (hψ : MemLp ψ 2 volume) (hg : ∀ a, MemLp (grad a) 2 volume)
    (hw : ∀ a, HasWeakPartial ψ (grad a) j a) (y : E3) :
    Integrable (fun x : Pos N => ‖ψ x‖ ^ 2 / ‖x j - y‖) ∧
      ∫ x, ‖ψ x‖ ^ 2 / ‖x j - y‖ ≤
        Real.sqrt (∫ x, ‖ψ x‖ ^ 2) * Real.sqrt (∑ a : Fin 3, ∫ x, ‖grad a x‖ ^ 2) :=
  integral_norm_sq_div_le_of_forall_contDiff ψ grad j hψ hg hw (fun x => ‖x j - y‖)
    (((measurable_pi_apply j).sub measurable_const).norm) (fun _ => norm_nonneg _)
    fun u hu hu2 hdu => coulomb_le_of_contDiff u hu j hu2 hdu y

/-- **Coulomb uncertainty inequality for a weakly differentiable function, electron–electron.**
Let `ψ : (ℝ³)^N → ℂ` be in `L²` with weak partial derivatives `∂_{j,a}ψ = grad a` (`a = 1, 2, 3`)
of electron `j` in `L²`.  Then for every electron `k ≠ j` the function `|ψ|² / |x_j − x_k|` is
integrable and

`∫ |ψ|² / |x_j − x_k| dx ≤ (∫ |ψ|² dx)^{1/2} (Σ_a ∫ |∂_{j,a}ψ|² dx)^{1/2}`. -/
theorem coulomb_pair_le_of_hasWeakPartial {N : ℕ} (ψ : Pos N → ℂ) (grad : Fin 3 → Pos N → ℂ)
    (j k : Fin N) (hjk : j ≠ k) (hψ : MemLp ψ 2 volume) (hg : ∀ a, MemLp (grad a) 2 volume)
    (hw : ∀ a, HasWeakPartial ψ (grad a) j a) :
    Integrable (fun x : Pos N => ‖ψ x‖ ^ 2 / ‖x j - x k‖) ∧
      ∫ x, ‖ψ x‖ ^ 2 / ‖x j - x k‖ ≤
        Real.sqrt (∫ x, ‖ψ x‖ ^ 2) * Real.sqrt (∑ a : Fin 3, ∫ x, ‖grad a x‖ ^ 2) :=
  integral_norm_sq_div_le_of_forall_contDiff ψ grad j hψ hg hw (fun x => ‖x j - x k‖)
    (((measurable_pi_apply j).sub (measurable_pi_apply k)).norm) (fun _ => norm_nonneg _)
    fun u hu hu2 hdu => coulomb_pair_le_of_contDiff u hu j k hjk hu2 hdu

/-! ## The field `coulomb_integrable` is redundant -/

/-- **Sanity target S5**: the `coulomb_integrable` field of `H1State` is redundant.  If
`ψ : (ℝ³)^N → ℂ` and all its first-order weak partial derivatives are in `L²`, then
`|ψ|² / |x_j − y|` is integrable for every electron `j` and every `y ∈ ℝ³`, and
`|ψ|² / |x_j − x_k|` is integrable for all `j ≠ k`. -/
theorem S5_holds : S5 := fun _ ψ grad hψ hg hw =>
  ⟨fun j y => (coulomb_le_of_hasWeakPartial ψ (grad j) j hψ (hg j) (hw j) y).1,
    fun j k hjk => (coulomb_pair_le_of_hasWeakPartial ψ (grad j) j k hjk hψ (hg j) (hw j)).1⟩

/-- A state from its wavefunction and weak gradient, without the `coulomb_integrable` field: an
antisymmetric `ψ` in `L²` with weak gradient `grad` in `L²` is an element of the form domain. -/
noncomputable def H1State.mk' {N : ℕ} (ψ : Wavefn N) (grad : Fin N → Fin 3 → Wavefn N)
    (h2 : ∀ s, MemLp (ψ s) 2 volume) (hg : ∀ j a s, MemLp (grad j a s) 2 volume)
    (hw : ∀ j a s, HasWeakPartial (ψ s) (grad j a s) j a)
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) : H1State N where
  ψ := ψ
  grad := grad
  ψ_memLp := h2
  grad_memLp := hg
  weak := hw
  antisymm := hanti
  coulomb_integrable s :=
    S5_holds N (ψ s) (fun j a => grad j a s) (h2 s) (fun j a => hg j a s) fun j a => hw j a s

/-- The wavefunction of `H1State.mk' ψ grad …` is `ψ`. -/
theorem H1State.mk'_ψ {N : ℕ} (ψ : Wavefn N) (grad : Fin N → Fin 3 → Wavefn N)
    (h2 : ∀ s, MemLp (ψ s) 2 volume) (hg : ∀ j a s, MemLp (grad j a s) 2 volume)
    (hw : ∀ j a s, HasWeakPartial (ψ s) (grad j a s) j a)
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) :
    (H1State.mk' ψ grad h2 hg hw hanti).ψ = ψ :=
  rfl

/-- The weak gradient of `H1State.mk' ψ grad …` is `grad`. -/
theorem H1State.mk'_grad {N : ℕ} (ψ : Wavefn N) (grad : Fin N → Fin 3 → Wavefn N)
    (h2 : ∀ s, MemLp (ψ s) 2 volume) (hg : ∀ j a s, MemLp (grad j a s) 2 volume)
    (hw : ∀ j a s, HasWeakPartial (ψ s) (grad j a s) j a)
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) :
    (H1State.mk' ψ grad h2 hg hw hanti).grad = grad :=
  rfl

/-! ## The inequalities for the spin components of a state -/

/-- The Coulomb uncertainty inequality for a spin component of a state, one centre:
`∫ |Ψ(·,s)|² / |x_j − y| ≤ ‖Ψ(·,s)‖₂ ‖∇_j Ψ(·,s)‖₂`.  (The integrand on the left is integrable:
`H1State.coulomb_integrable`.) -/
theorem H1State.integral_norm_sq_div_le {N : ℕ} (Φ : H1State N) (s : Spin N) (j : Fin N)
    (y : E3) :
    ∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x j - y‖ ≤
      Real.sqrt (∫ x, ‖Φ.ψ s x‖ ^ 2) * Real.sqrt (∑ a : Fin 3, ∫ x, ‖Φ.grad j a s x‖ ^ 2) :=
  (coulomb_le_of_hasWeakPartial (Φ.ψ s) (fun a => Φ.grad j a s) j (Φ.ψ_memLp s)
    (fun a => Φ.grad_memLp j a s) (fun a => Φ.weak j a s) y).2

/-- The Coulomb uncertainty inequality for a spin component of a state, electron–electron:
`∫ |Ψ(·,s)|² / |x_j − x_k| ≤ ‖Ψ(·,s)‖₂ ‖∇_j Ψ(·,s)‖₂` for `j ≠ k`.  (The integrand on the left is
integrable: `H1State.coulomb_integrable`.) -/
theorem H1State.integral_norm_sq_div_pair_le {N : ℕ} (Φ : H1State N) (s : Spin N)
    (j k : Fin N) (hjk : j ≠ k) :
    ∫ x, ‖Φ.ψ s x‖ ^ 2 / ‖x j - x k‖ ≤
      Real.sqrt (∫ x, ‖Φ.ψ s x‖ ^ 2) * Real.sqrt (∑ a : Fin 3, ∫ x, ‖Φ.grad j a s x‖ ^ 2) :=
  (coulomb_pair_le_of_hasWeakPartial (Φ.ψ s) (fun a => Φ.grad j a s) j k hjk (Φ.ψ_memLp s)
    (fun a => Φ.grad_memLp j a s) (fun a => Φ.weak j a s)).2

end D69N
