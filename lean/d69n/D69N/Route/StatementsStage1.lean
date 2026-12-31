/-
D69N formalization, the route to `WitnessHartree`: Lean statements of the nodes H8, Q1, Q3, with the
constants `w_W`, `w_U`, `S_z`, `S_T`, `C_Q`.  Statements only: nothing here is proved or assumed.
-/
module

public import D69N.Foundations.Hydrogen
public import D69N.Route.Statements

/-!
# Statements of the nodes H8, Q1, Q3

* `H8_AllCounts`: lower bound for the energy of `k` electrons at one proton, for all `k ≥ 1`.
* `Q1_Response`: the second-order problem of two labelled hydrogen atoms, in four parts: the gap
  (`Q1a_PairGap`), the solution operator (`Q1b_PairSolve`), the responses `w_W`, `w_U` with their
  symmetries and second moments (`Q1c_DimerResponses`), and the errors of the approximate responses
  of the certificate (`Q1d_CertificateErrors`).
* `Q3_CertPositive`: `C_Q ≥ 300`.

## Notation

`T = h_X + h_Y + 1` is the Hamiltonian of two *labelled* hydrogen atoms, both nuclei at the origin,
shifted so that its lowest value is `0`.  It acts on scalar `H¹((ℝ³)²)`: no spin, no symmetry.  The
position `X` is that of electron `0`, `Y` that of electron `1`.  Its quadratic form is
`sform pairPot`, its weak equation `T w = G` is `WeakEq pairPot w G`.  The ground state is
`p(X,Y) = φ(X) φ(Y)`, in Lean `pairGs`.  For a real function `P(X,Y)`, `timesGs P` is the function
`P p`.

`dd` and `qd` are the first two terms of the expansion of the interaction of two hydrogen atoms at
distance `L` (node K5).  `C_Q` is the limit of `L⁶ q(L)`, `q(L)` the axial quadrupole moment of the
ground state of two protons at distance `L` with two electrons (node C6b, not stated in Lean yet).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {N : ℕ}

/-! ## H8 -/

/-- **H8, one proton and any number of electrons** (inputs A1, A2, H4, H5).
`E(k) ≥ -1/2 - (k - 1)/8` for `k ≥ 1` electrons in the field of one proton at the origin.

Used by H9, for the charge margins of hydrogen; for `k = 1` it is the lower half of `E(1) = -1/2`.
The case `k = 0`, where `E(0) = 0`, is excluded.  The bound is far from sharp for `k ≥ 2`; neither
the instability of `H²⁻` nor any upper bound is claimed. -/
def H8_AllCounts : Prop := ∀ k : ℕ, 1 ≤ k → -(1 / 2) - ((k : ℝ) - 1) / 8 ≤ gsE k {0}

/-! ## Two labelled hydrogen atoms -/

/-- The potential `1 - 1/|X| - 1/|Y|` of `T = h_X + h_Y + 1`. -/
noncomputable def pairPot (x : Pos 2) : ℝ := 1 - 1 / ‖x 0‖ - 1 / ‖x 1‖

/-- The ground state `p(X,Y) = φ(X) φ(Y)` of `T`. -/
noncomputable def pairGs (x : Pos 2) : ℝ := hyd (x 0) * hyd (x 1)

/-- The function `P(X,Y) p(X,Y)`. -/
noncomputable def timesGs (P : E3 → E3 → ℝ) (x : Pos 2) : ℂ := ((P (x 0) (x 1) * pairGs x : ℝ) : ℂ)

/-- The overlap `⟨p, f⟩`. -/
noncomputable def ovlGs (f : Pos 2 → ℂ) : ℂ := ∫ x, (pairGs x : ℂ) * f x

/-- The configuration in which electron `i` is reflected at the origin; for `N = 2` the maps
`(X,Y) ↦ (-X,Y)` (`i = 0`) and `(X,Y) ↦ (X,-Y)` (`i = 1`). -/
def negAt (i : Fin N) (x : Pos N) : Pos N := Function.update x i (-x i)

/-- `w` is the response of `T` to `G`: `w ⟂ p` and `T w = G` weakly. -/
def IsResponse (G : Pos 2 → ℂ) (w : H1Fun 2) : Prop := ovlGs w.ψ = 0 ∧ WeakEq pairPot w G

/-- The response `w_W` to the dipole–dipole term: `w_W ⟂ p`, `T w_W = dd p`.  It is defined by
choice; that such a function exists, and that it is unique almost everywhere, is part of Q1. -/
noncomputable def w_W : H1Fun 2 := Classical.epsilon (IsResponse (timesGs dd))

/-- The response `w_U` to the quadrupole–dipole term: `w_U ⟂ p`, `T w_U = qd p`.  It is defined by
choice; that such a function exists, and that it is unique almost everywhere, is part of Q1. -/
noncomputable def w_U : H1Fun 2 := Classical.epsilon (IsResponse (timesGs qd))

/-- `k_z = (1 + |X|/2) X₃ p`, the solution of `T k_z = X₃ p` (by H6 and F7). -/
noncomputable def k_z (x : Pos 2) : ℝ := (1 + ‖x 0‖ / 2) * x 0 2 * pairGs x

/-- `k_T = (1/2 + |X|/3) 𝒯(X) p`, the solution of `T k_T = 𝒯(X) p` (by H6 and F7). -/
noncomputable def k_T (x : Pos 2) : ℝ := (1 / 2 + ‖x 0‖ / 3) * quad (x 0) * pairGs x

/-- `S_z = 2 ⟨dd k_z, w_U⟩ + 2 ⟨qd k_z, w_W⟩ + 2 ⟨w_W, X₃ w_U⟩`: the coefficient of `L⁻⁷` in the
mean of `X₃`, the displacement of an electron from its nucleus.  All terms are real by Q1; `re` only
makes the definition a real number. -/
noncomputable def S_z : ℝ :=
  (2 * (∫ x, ((dd (x 0) (x 1) * k_z x : ℝ) : ℂ) * w_U.ψ x)
    + 2 * (∫ x, ((qd (x 0) (x 1) * k_z x : ℝ) : ℂ) * w_W.ψ x)
    + 2 * ∫ x, conj (w_W.ψ x) * ((x 0 2 : ℝ) : ℂ) * w_U.ψ x).re

/-- `S_T = 2 ⟨dd k_T, w_W⟩ + ⟨w_W, 𝒯(X) w_W⟩`: the coefficient of `L⁻⁶` in the mean of `𝒯(X)`. -/
noncomputable def S_T : ℝ :=
  (2 * (∫ x, ((dd (x 0) (x 1) * k_T x : ℝ) : ℂ) * w_W.ψ x)
    + ∫ x, conj (w_W.ψ x) * ((quad (x 0) : ℝ) : ℂ) * w_W.ψ x).re

/-- `C_Q = 2 (S_z - S_T)`, the constant in `L⁶ q(L) → C_Q`.  Because the responses are unique almost
everywhere (`Q1c_DimerResponses`), the number does not depend on the choice made in `w_W`, `w_U`. -/
noncomputable def C_Q : ℝ := 2 * (S_z - S_T)

/-! ## Q1 -/

/-- **Q1, part (a): gap of two labelled atoms** (inputs F6, F7, H4, H6).

1. `p` is in `H¹`, `‖p‖ = 1` and `T p = 0` weakly;
2. `T ≥ ⅜ (1 - |p⟩⟨p|)`;
3. `T ≥ ⅜` on functions that are odd (a.e.) in `X`, and on functions that are odd in `Y`;
4. `T ≥ ¾` on functions that are odd in `X` *and* odd in `Y`, each separately.

Used by the other parts of Q1, by C6a (gap in F2) and C6b.  Oddness under the joint inversion
`(X,Y) ↦ (-X,-Y)` alone does not give `¾`. -/
def Q1a_PairGap : Prop :=
  (∃ P : H1Fun 2, (∀ x, P.ψ x = pairGs x) ∧ P.nSq = 1 ∧ WeakEq pairPot P fun _ => 0) ∧
  (∀ f : H1Fun 2, 3 / 8 * (f.nSq - ‖ovlGs f.ψ‖ ^ 2) ≤ sform pairPot f) ∧
  (∀ (f : H1Fun 2) (i : Fin 2), (∀ᵐ x, f.ψ (negAt i x) = -f.ψ x) →
    3 / 8 * f.nSq ≤ sform pairPot f) ∧
  ∀ f : H1Fun 2, (∀ i : Fin 2, ∀ᵐ x, f.ψ (negAt i x) = -f.ψ x) → 3 / 4 * f.nSq ≤ sform pairPot f

/-- **Q1, part (b): the inverse of `T` on `p^⟂`** (inputs F3, part (a)).  For `G ∈ L²` with
`⟨p, G⟩ = 0` there is a response `w` (`w ⟂ p`, `T w = G`); every response satisfies
`‖w‖ ≤ (8/3) ‖G‖` and `T(w,w) ≤ (8/3) ‖G‖²`; and two responses to the same `G` agree almost
everywhere.

Used by part (c), and by C6a for the response to the cut-off interaction and for the remainder of
its multipole expansion.  Nothing is said about decay of `w` for general `G`. -/
def Q1b_PairSolve : Prop := ∀ G : Pos 2 → ℂ, MemLp G 2 volume → ovlGs G = 0 →
  (∃ w, IsResponse G w) ∧
  (∀ w, IsResponse G w → w.nSq ≤ (8 / 3) ^ 2 * ∫ x, ‖G x‖ ^ 2 ∧
    sform pairPot w ≤ 8 / 3 * ∫ x, ‖G x‖ ^ 2) ∧
  ∀ w w', IsResponse G w → IsResponse G w' → w.ψ =ᵐ[volume] w'.ψ

/-- **Q1, part (c): the responses `w_W`, `w_U`** (inputs A6, F3, parts (a), (b)).

1. `w_W` and `w_U` are the responses to `dd p` and `qd p`: orthogonal to `p`, `T w_W = dd p`,
   `T w_U = qd p`; every other response agrees with them almost everywhere;
2. they are real almost everywhere;
3. `w_W` is odd in `X` and odd in `Y`; `w_U` is even in `X` and odd in `Y`;
4. `|X|^m w`, `|Y|^m w ∈ L²` for `m ≤ 2` and `w = w_W, w_U`.

Used by part (d), Q3, C6a, C6b.  The second moments (`m = 2`; repair of 22 Dec) are what C6b needs
for the rate: its error contains `⟨𝒯(X) w, χ + κ w⟩`, and `|𝒯(X)| ≤ |X|²`.  Higher moments and
exponential decay are not claimed. -/
def Q1c_DimerResponses : Prop :=
  (IsResponse (timesGs dd) w_W ∧ ∀ w, IsResponse (timesGs dd) w → w.ψ =ᵐ[volume] w_W.ψ) ∧
  (IsResponse (timesGs qd) w_U ∧ ∀ w, IsResponse (timesGs qd) w → w.ψ =ᵐ[volume] w_U.ψ) ∧
  (∀ᵐ x, (w_W.ψ x).im = 0 ∧ (w_U.ψ x).im = 0) ∧
  (∀ i : Fin 2, ∀ᵐ x, w_W.ψ (negAt i x) = -w_W.ψ x) ∧
  (∀ᵐ x, w_U.ψ (negAt 0 x) = w_U.ψ x) ∧ (∀ᵐ x, w_U.ψ (negAt 1 x) = -w_U.ψ x) ∧
  ∀ (i : Fin 2) (m : ℕ), m ≤ 2 →
    MemLp (fun x => ((‖x i‖ ^ m : ℝ) : ℂ) * w_W.ψ x) 2 volume ∧
    MemLp (fun x => ((‖x i‖ ^ m : ℝ) : ℂ) * w_U.ψ x) 2 volume

/-- **Q1, part (d): errors of the approximate responses** (inputs F7, H6, parts (a), (c)).  The
functions `e_W = w_W - certF dd p` and `e_U = w_U - certG qd p` are in `H¹`, `T e_W = -resF p`,
`T e_U = -resG p` weakly, and

1. `‖e_W‖ ≤ (4/3) ‖resF p‖`, `‖e_U‖ ≤ (8/3) ‖resG p‖` (written for the squares);
2. `¾ ‖|X| e_W‖² ≤ ‖|X| e_W‖ ‖|X| resF p‖ + ½ ‖e_W‖²`.

Used by Q3, where the norms on the right are the numbers of Q2.  (The constant for `e_U` can be
improved to `4/3`, `notes/PROOF-DIPOLE.md` §8, step 2; this is not needed and not claimed.) -/
def Q1d_CertificateErrors : Prop := ∃ e_W e_U : H1Fun 2,
  (∀ x, e_W.ψ x = w_W.ψ x - timesGs (fun X Y => certF X Y * dd X Y) x) ∧
  (∀ x, e_U.ψ x = w_U.ψ x - timesGs (fun X Y => certG X Y * qd X Y) x) ∧
  WeakEq pairPot e_W (fun x => -timesGs resF x) ∧
  WeakEq pairPot e_U (fun x => -timesGs resG x) ∧
  e_W.nSq ≤ (4 / 3) ^ 2 * ∫ x, ‖timesGs resF x‖ ^ 2 ∧
  e_U.nSq ≤ (8 / 3) ^ 2 * ∫ x, ‖timesGs resG x‖ ^ 2 ∧
  3 / 4 * ∫ x, ‖x 0‖ ^ 2 * ‖e_W.ψ x‖ ^ 2 ≤
    Real.sqrt (∫ x, ‖x 0‖ ^ 2 * ‖e_W.ψ x‖ ^ 2)
        * Real.sqrt (∫ x, ‖x 0‖ ^ 2 * ‖timesGs resF x‖ ^ 2)
      + 1 / 2 * e_W.nSq

/-- **Q1, the second-order problem of two labelled hydrogen atoms** (inputs A6, F3, F6, F7, H4, H6):
the parts (a) gap, (b) inverse, (c) responses `w_W`, `w_U`, (d) errors of the certificate.

Used by Q3, C6a, C6b. -/
def Q1_Response : Prop :=
  Q1a_PairGap ∧ Q1b_PairSolve ∧ Q1c_DimerResponses ∧ Q1d_CertificateErrors

/-! ## Q3 -/

/-- **Q3, the certificate** (inputs Q1, Q2): `C_Q ≥ 300`, in particular `C_Q > 0`.

Used by C7.  Written proof: with `w_W = certF dd p + e_W`, `w_U = certG qd p + e_U` `S_z - S_T =
11095/32 + ⟨ℓ_U, e_U⟩ + ⟨ℓ_W, e_W⟩ + 2 ⟨e_W, X₃ e_U⟩ - ⟨e_W, 𝒯(X) e_W⟩`, and the last four terms are
at most `94.8 + 55.9 + 7.5 + 2.2 < 161` in modulus, so that `C_Q ≥ 371`.  The value found
numerically is `684.42`; it is not claimed.  That `C_Q` is the limit of `L⁶ q(L)` is node C6b, not
part of Q3. -/
def Q3_CertPositive : Prop := 300 ≤ C_Q

/-! ## Sanity checks -/

/-- One proton at `y` is the hydrogen atom of `D69N/Statement.lean`. -/
theorem ofFinset_singleton (y : E3) : ofFinset {y} = Molecule.atom y 1 := by
  have h : ∀ i, (({y} : Finset E3).equivFin.symm i : E3) = y := fun i =>
    Finset.mem_singleton.1 (({y} : Finset E3).equivFin.symm i).2
  simp only [ofFinset, h]
  rfl

/-- `E(1) = -1/2` for one proton, so H8 is an equality for `k = 1`. -/
theorem gsE_one_singleton (y : E3) : gsE 1 {y} = -(1 / 2) := by
  rw [gsE, ofFinset_singleton]
  exact E_hartree_hydrogen y

/-- Without electrons the energy of one proton is `0`. -/
theorem gsE_zero_singleton (y : E3) : gsE 0 {y} = 0 := by
  rw [gsE, ofFinset_singleton, groundEnergy_zero, nuclearRepulsion_atom, mul_zero]

/-- The potential of `T` is a labelled Coulomb potential, as F3, F6 and F7 require. -/
theorem pairPot_eq_labPot : pairPot = labPot (fun _ => {0}) ∅ 1 := by
  funext x
  simp only [pairPot, labPot, Fin.sum_univ_two, Finset.sum_singleton, Finset.sum_empty, sub_zero]
  ring

/-- `T` is the sum of the two operators `h + ½`, in the form in which F6 and F7 add potentials. -/
theorem pairPot_eq_add (x : Pos (1 + 1)) :
    pairPot x = (atomPot (fun i => x (Fin.castAdd 1 i)) + 1 / 2)
      + (atomPot (fun i => x (Fin.natAdd 1 i)) + 1 / 2) := by
  change 1 - 1 / ‖x 0‖ - 1 / ‖x 1‖ = (-(1 / ‖x 0‖) + 1 / 2) + (-(1 / ‖x 1‖) + 1 / 2)
  ring

/-- `negAt` for the first electron. -/
theorem negAt_zero (x : Pos 2) : negAt 0 x = ![-x 0, x 1] := by
  funext j
  fin_cases j <;> simp [negAt]

/-- `negAt` for the second electron. -/
theorem negAt_one (x : Pos 2) : negAt 1 x = ![x 0, -x 1] := by
  funext j
  fin_cases j <;> simp [negAt]

/-- `negAt i` is one of the maps of A6: the isometry `z ↦ -z` for electron `i`, the identity for the
others. -/
theorem negAt_eq_pull (i : Fin N) (x : Pos N) :
    negAt i x = pull (Function.update (fun _ => LinearIsometryEquiv.refl ℝ E3) i
      (LinearIsometryEquiv.neg ℝ)) (fun _ => 0) 1 x := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [negAt, pull, Function.update_self, Equiv.Perm.one_apply, sub_zero]
    rfl
  · simp only [negAt, pull, Function.update_of_ne h, Equiv.Perm.one_apply, sub_zero]
    rfl

/-- The choice in `w_W` is harmless: if there is a response to `dd p` at all, `w_W` is one. -/
theorem isResponse_w_W {w : H1Fun 2} (h : IsResponse (timesGs dd) w) :
    IsResponse (timesGs dd) w_W := Classical.epsilon_spec (p := IsResponse (timesGs dd)) ⟨w, h⟩

/-- The choice in `w_U` is harmless: if there is a response to `qd p` at all, `w_U` is one. -/
theorem isResponse_w_U {w : H1Fun 2} (h : IsResponse (timesGs qd) w) :
    IsResponse (timesGs qd) w_U := Classical.epsilon_spec (p := IsResponse (timesGs qd)) ⟨w, h⟩

/-- `dd` is odd in each variable, `qd` is even in the first and odd in the second. -/
theorem dd_qd_neg (X Y : E3) : dd (-X) Y = -dd X Y ∧ dd X (-Y) = -dd X Y ∧
    qd (-X) Y = qd X Y ∧ qd X (-Y) = -qd X Y := by
  simp only [dd, qd, quad, PiLp.neg_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end D69N
