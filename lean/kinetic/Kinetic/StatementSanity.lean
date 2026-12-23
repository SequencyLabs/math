/-
Kinetic energy at prescribed density: index of the checks of the statement file.
This file contains no declarations.  Everything in the files it imports is proved.
-/
module

public import Kinetic.Sanity.Constants
public import Kinetic.Sanity.Existence
public import Kinetic.Sanity.Factorization
public import Kinetic.Sanity.Fourier
public import Kinetic.Sanity.Frank
public import Kinetic.Sanity.Infimum
public import Kinetic.Sanity.Operators
public import Kinetic.Sanity.Orbitals
public import Kinetic.Sanity.Scaling
public import Kinetic.Sanity.Trace
public import Kinetic.Sanity.WeakGradient
public import Kinetic.Statement

/-!
# Sanity checks for `Kinetic.Statement`

The theorems of the files `Kinetic/Sanity/*.lean` check that the definitions of
`Kinetic/Statement.lean` are the intended objects.  **They do not prove any of the headlines.**

* `Kinetic/Sanity/WeakGradient.lean`: the weak gradient is unique and is the classical one for test
  functions; `dirichlet` is finite exactly on `H¹`; the indicator of a ball has infinite energy
  (`dirichlet_indicator_ball`).
* `Kinetic/Sanity/Fourier.lean`: `dirichlet f = ∫ (2π|ξ|)² |f̂(ξ)|² dξ` for every `f` in `L²`, with the
  value `∞` exactly outside `H¹` (`dirichlet_eq_fourier`).
* `Kinetic/Sanity/Trace.lean`: the square root and `formTrace` on a general Hilbert space.
* `Kinetic/Sanity/Operators.lean`: every Hilbert basis gives the same trace, mass and energy; the
  formulas in an eigenbasis; an operator has at most one density; one orbital.
* `Kinetic/Sanity/Factorization.lean`: the traces do not depend on the choice of the square root:
  every `A` with `γ = A A*` gives the same value (`kinetic_factor`).  Every admissible operator comes
  from a countable family of orbitals with the same density and energy, and conversely
  (`Admissible.exists_bessel`, `exists_admissible_of_bessel`).
* `Kinetic/Sanity/Orbitals.lean`: a finite or countable orthonormal family `ψ_j` with occupation
  numbers `0 ≤ λ_j ≤ 1` of finite sum gives an admissible operator with density `∑ λ_j |ψ_j|²`
  (`admissible_orbitalOperator`) and energy `∑ λ_j ∫ |∇ψ_j|²` (`kinetic_orbitalOperator`).
* `Kinetic/Sanity/Constants.lean`: the constant for `d = 2` and `d = 3`, its form in LLS (14), and
  the energy of the free Fermi gas (`free_gas`).
* `Kinetic/Sanity/Scaling.lean`: `T`, `B` and `P` depend on `ρ` only up to null sets and are
  multiplied by `s²` under dilations.
* `Kinetic/Sanity/Infimum.lean`: `T ≤ P` for mass at most `q`; the first two headlines imply the
  third, and the third implies the first.
* `Kinetic/Sanity/Frank.lean`: the Hoffmann-Ostenhof inequality `P ≤ Tr (-Δ) γ`, and the question of
  F, p. 7, in its own terms (`FrankBound`), which follows from the first headline
  (`LowerHeadline.frankBound`).
* `Kinetic/Sanity/Existence.lean`: every density of the headlines has an admissible operator of
  finite energy (`exists_admissible`), so `T < ∞` without using the theorem.
-/

set_option autoImplicit false

@[expose] public section
