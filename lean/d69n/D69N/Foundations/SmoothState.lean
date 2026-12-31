/-
D69N formalization, foundations: classical smooth antisymmetric wavefunctions as states.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.CoulombSmooth

/-!
# Smooth antisymmetric wavefunctions are states of the form domain

`H1State N` (`D69N/Statement.lean`) bundles a wavefunction with a weak gradient, square
integrability, antisymmetry and finiteness of the Coulomb integrals.  This file builds states from
classical data.

* `H1State.ofContDiff`: a `C¹` antisymmetric wavefunction `ψ` with `ψ(·,s)` and all
  `∂ψ(·,s)/∂x_{j,a}` in `L²` is a state.  Its weak gradient is the classical one
  (`hasWeakPartial_of_contDiff`), and its Coulomb integrals are finite by the Coulomb uncertainty
  inequality for `C¹` functions (`coulomb_le_of_contDiff`, `coulomb_pair_le_of_contDiff`).
* `IsTestFunction.memLp_two`, `IsTestFunction.partialDeriv`: test functions are square integrable
  and their partial derivatives are test functions.
* `H1State.ofTestFunction`: an antisymmetric wavefunction all of whose spin components are test
  functions is a state.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

variable {N : ℕ}

/-! ## States from `C¹` wavefunctions -/

/-- A `C¹` antisymmetric wavefunction which is square integrable together with its classical
partial derivatives is a state of the form domain; its weak gradient is the classical one. -/
noncomputable def H1State.ofContDiff (ψ : Wavefn N) (hψ : ∀ s, ContDiff ℝ 1 (ψ s))
    (h2 : ∀ s, MemLp (ψ s) 2 volume)
    (hd : ∀ j a s, MemLp (partialDeriv (ψ s) j a) 2 volume)
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) : H1State N where
  ψ := ψ
  grad := fun j a s => partialDeriv (ψ s) j a
  ψ_memLp := h2
  grad_memLp := hd
  weak := fun j a s => hasWeakPartial_of_contDiff (hψ s) j a
  antisymm := hanti
  coulomb_integrable := fun s =>
    ⟨fun j y => (coulomb_le_of_contDiff (ψ s) (hψ s) j (h2 s) (fun a => hd j a s) y).1,
      fun j k hjk =>
        (coulomb_pair_le_of_contDiff (ψ s) (hψ s) j k hjk (h2 s) (fun a => hd j a s)).1⟩

/-- The wavefunction of `H1State.ofContDiff ψ …` is `ψ`. -/
theorem H1State.ofContDiff_ψ (ψ : Wavefn N) (hψ : ∀ s, ContDiff ℝ 1 (ψ s))
    (h2 : ∀ s, MemLp (ψ s) 2 volume)
    (hd : ∀ j a s, MemLp (partialDeriv (ψ s) j a) 2 volume)
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) :
    (H1State.ofContDiff ψ hψ h2 hd hanti).ψ = ψ := rfl

/-- The weak gradient of `H1State.ofContDiff ψ …` is the classical gradient of `ψ`. -/
theorem H1State.ofContDiff_grad (ψ : Wavefn N) (hψ : ∀ s, ContDiff ℝ 1 (ψ s))
    (h2 : ∀ s, MemLp (ψ s) 2 volume)
    (hd : ∀ j a s, MemLp (partialDeriv (ψ s) j a) 2 volume)
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x)
    (j : Fin N) (a : Fin 3) (s : Spin N) :
    (H1State.ofContDiff ψ hψ h2 hd hanti).grad j a s = partialDeriv (ψ s) j a := rfl

/-! ## States from test functions -/

/-- Test functions are square integrable: `∫ |φ|² < ∞` for `φ ∈ C_c^∞((ℝ³)^N)`. -/
theorem IsTestFunction.memLp_two {φ : Pos N → ℂ} (hφ : IsTestFunction φ) : MemLp φ 2 volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

/-- The partial derivatives `∂φ/∂x_{j,a}` of a test function `φ` are test functions; in particular
they are square integrable (`IsTestFunction.memLp_two`).  The name is `protected` so that
`partialDeriv` keeps meaning `D69N.partialDeriv` in other declarations about `IsTestFunction`. -/
protected theorem IsTestFunction.partialDeriv {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (j : Fin N)
    (a : Fin 3) : IsTestFunction (partialDeriv φ j a) :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hφ.2.fderiv_apply ℝ _⟩

/-- An antisymmetric wavefunction all of whose spin components are test functions, as a state. -/
noncomputable def H1State.ofTestFunction (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) : H1State N :=
  H1State.ofContDiff ψ (fun s => (hψ s).1.of_le (by norm_cast)) (fun s => (hψ s).memLp_two)
    (fun j a s => ((hψ s).partialDeriv j a).memLp_two) hanti

/-- The wavefunction of `H1State.ofTestFunction ψ …` is `ψ`. -/
theorem H1State.ofTestFunction_ψ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) :
    (H1State.ofTestFunction ψ hψ hanti).ψ = ψ := rfl

/-- The weak gradient of `H1State.ofTestFunction ψ …` is the classical gradient of `ψ`. -/
theorem H1State.ofTestFunction_grad (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x)
    (j : Fin N) (a : Fin 3) (s : Spin N) :
    (H1State.ofTestFunction ψ hψ hanti).grad j a s = partialDeriv (ψ s) j a := rfl

end D69N
