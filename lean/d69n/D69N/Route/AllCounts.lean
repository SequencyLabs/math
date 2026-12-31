/-
D69N formalization, the route to `WitnessHartree`: node H8, one proton and any number of electrons.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.StatementsStage1
public import D69N.Route.AtomProjections
public import D69N.Route.CoreEnergy
public import D69N.Route.HydrogenGap
public import D69N.Route.TensorGapAux

/-!
# Node H8: one proton and any number of electrons

`H8_AllCounts_holds`: `E(k) ≥ -1/2 - (k - 1)/8` for `k ≥ 1` electrons in the field of one proton.

## Proof

Let `φ = hyd` be the hydrogen ground state and `p_i = |φ⟩⟨φ|` in the variable of electron `i`
(`pe i`).  For a scalar test function `f` of `k = n + 1` electrons:

* `one_electron`: `½ ‖∇_i f‖² - ∫ |f|²/|x_i| ≥ -⅛ ‖f‖² - ⅜ ‖p_i f‖²`.  This is the gap H4 on the
  fibres of `f` in the variable `x_i`, integrated over the other variables (`fiber_test`), and
  `‖p_i f‖² = ∫ |⟨φ, f⟩_i|²` (`norm_sq_pe_toLp`).
* `three_eighths_pair`: `∫ |f|²/|x_i - x_j| ≥ ⅜ ‖p_i p_j f‖²`, by H5 and `√6 < 8/3`.
* `scalar_bound`: the sum of these, with `∑_i ‖p_i f‖² ≤ ‖f‖² + ∑_{i<j} ‖p_i p_j f‖²` (H5), is
  `½ ‖∇f‖² + ∫ V |f|² ≥ -(½ + n/8) ‖f‖²`.

The sum over the spin components is the energy form `formOn {0} univ`, and by A1 the ground state
energy is its infimum over normalised antisymmetric functions in `C_c^∞`.  The antisymmetry is not
used.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {n : ℕ}

/-! ## One electron and the rest -/

/-- The division of `n + 1` electrons into electron `i` and the others. -/
def splitOne (i : Fin (n + 1)) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).trans (Equiv.swap 0 i)

theorem splitOne_inl (i : Fin (n + 1)) (j : Fin 1) : splitOne i (Sum.inl j) = i := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))) (Sum.inl 0) = (0 : Fin (n + 1)) :=
    Fin.ext (by simp)
  rw [splitOne, Equiv.trans_apply, h, Equiv.swap_apply_left]

/-- Replacing the first block of `x` by `y` replaces the position of electron `i`. -/
theorem join_splitOne (i : Fin (n + 1)) (y : Pos 1) (x : Pos (n + 1)) :
    join (splitOne i) y (resR (splitOne i) x) = Function.update x i (y 0) := by
  funext l
  obtain ⟨p, rfl⟩ := (splitOne i).surjective l
  rcases p with j | j
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have h : join (splitOne i) y (resR (splitOne i) x) (splitOne i (Sum.inl 0)) = y 0 := by
      simp [join]
    rw [h, splitOne_inl, Function.update_self]
  · have h : splitOne i (Sum.inr j) ≠ i := fun h => by
      have := (splitOne i).injective (h.trans (splitOne_inl i 0).symm)
      simp at this
    simp [join, resR, Function.update_of_ne h]

/-- The projection `p_i` in terms of the partial inner product: `p_i F = φ ⊗ ⟨φ, F⟩_i`. -/
theorem pe_toLp_ae (i : Fin (n + 1)) {f : Pos (n + 1) → ℂ} (hf : MemLp f 2 volume) :
    ⇑(pe i (hf.toLp f)) =ᵐ[volume] tens (splitOne i) HydrogenGap.hydFun.ψ
      (pin (splitOne i) HydrogenGap.hydFun.ψ f) := by
  filter_upwards [pe_apply_ae i (hf.toLp f), kerFun_congr i hf.coeFn_toLp] with x h1 h2
  rw [h1]
  refine h2.trans ?_
  have h3 : resL (splitOne i) x 0 = x i := by rw [resL, splitOne_inl]
  rw [kerFun, tens, HydrogenGap.hydFun_ψ, h3, pin]
  simp only [join_splitOne, HydrogenGap.hydFun_ψ, Complex.conj_ofReal]
  rw [integral_pos_one fun z : E3 => (hyd z : ℂ) * f (Function.update x i z)]

/-- `‖p_i f‖² = ∫ |⟨φ, f⟩_i|²`, the integral over the positions of the other electrons. -/
theorem norm_sq_pe_toLp (i : Fin (n + 1)) {f : Pos (n + 1) → ℂ} (hf : MemLp f 2 volume) :
    ‖pe i (hf.toLp f)‖ ^ 2 = ∫ z, ‖pin (splitOne i) HydrogenGap.hydFun.ψ f z‖ ^ 2 := by
  have h1 : ∫ y, ‖HydrogenGap.hydFun.ψ y‖ ^ 2 = 1 := HydrogenGap.hydFun_nSq
  rw [norm_sq_Lp, integral_congr_ae ((pe_toLp_ae i hf).mono fun x hx => by rw [hx]),
    integral_norm_sq_tens, h1, one_mul]

/-! ## The two estimates for scalar test functions -/

theorem integrable_sq_div {f : Pos n → ℂ} (hf : IsTestFunction f) (i : Fin n) :
    Integrable fun x => ‖f x‖ ^ 2 / ‖x i‖ := by
  have h := (coulomb_le_of_hasWeakPartial f _ i hf.memLp_two
    (fun a => (hf.partialDeriv i a).memLp_two) ((H1Fun.ofTest f hf).weak i) 0).1
  simpa only [sub_zero] using h

theorem integrable_sq_div_pair {f : Pos n → ℂ} (hf : IsTestFunction f) {i j : Fin n}
    (hij : i ≠ j) : Integrable fun x => ‖f x‖ ^ 2 / ‖x i - x j‖ :=
  (coulomb_pair_le_of_hasWeakPartial f _ i j hij hf.memLp_two
    (fun a => (hf.partialDeriv i a).memLp_two) ((H1Fun.ofTest f hf).weak i)).1

/-- **The gap of hydrogen in the variable of one electron**:
`½ ‖∇_i f‖² - ∫ |f|²/|x_i| ≥ -⅛ ‖f‖² - ⅜ ‖p_i f‖²`. -/
theorem one_electron {f : Pos (n + 1) → ℂ} (hf : IsTestFunction f) (i : Fin (n + 1)) :
    -(1 / 8) * (∫ x, ‖f x‖ ^ 2) - 3 / 8 * ‖pe i (hf.memLp_two.toLp f)‖ ^ 2
      ≤ 1 / 2 * (∑ a, ∫ x, ‖partialDeriv f i a x‖ ^ 2) - ∫ x, ‖f x‖ ^ 2 / ‖x i‖ := by
  have hV : ∀ x : Pos (n + 1), atomPot (resL (splitOne i) x) * ‖f x‖ ^ 2
      = -(‖f x‖ ^ 2 / ‖x i‖) := fun x => by
    rw [atomPot, resL, splitOne_inl]
    ring
  have hgap : ∀ g : H1Fun 1, -(1 / 2) * g.nSq
      + 3 / 8 * (g.nSq - ‖HydrogenGap.hydFun.ovl g‖ ^ 2) ≤ sform atomPot g := fun g => by
    have h := H4_HydrogenGap_holds g
    have h1 : HydrogenGap.hydFun.ovl g = ∫ x : Pos 1, (hyd (x 0) : ℂ) * g.ψ x := by
      simp only [H1Fun.ovl, HydrogenGap.hydFun_ψ, Complex.conj_ofReal]
    rw [h1]
    linarith
  have h := fiber_test (splitOne i) HydrogenGap.hydFun_nSq hgap hf
    (by simp only [hV]; exact (integrable_sq_div hf i).neg)
  simp only [hV, integral_neg, Fin.sum_univ_one, splitOne_inl] at h
  rw [norm_sq_pe_toLp]
  linarith

/-- **The repulsion of two electrons**: `∫ |f|²/|x_i - x_j| ≥ ⅜ ‖p_i p_j f‖²` for `i ≠ j`. -/
theorem three_eighths_pair {f : Pos (n + 1) → ℂ} (hf : IsTestFunction f) {i j : Fin (n + 1)}
    (hij : i ≠ j) : 3 / 8 * ‖pe i (pe j (hf.memLp_two.toLp f))‖ ^ 2
      ≤ ∫ x, ‖f x‖ ^ 2 / ‖x i - x j‖ := by
  refine le_trans ?_ (pair_bound hij (H1Fun.ofTest f hf))
  have h1 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 6 ≤ 8 / 3 := Real.sqrt_le_iff.2 (by norm_num)
  rw [le_div_iff₀ h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖pe i (pe j (hf.memLp_two.toLp f))‖)
  change _ ≤ ‖pe i (pe j (hf.memLp_two.toLp f))‖ ^ 2
  linarith

/-! ## Sum over the electrons -/

/-- The integral of `|f|²` times the Coulomb potential of one proton and `n` electrons. -/
theorem integral_coulOn_mul {f : Pos n → ℂ} (hf : IsTestFunction f) :
    ∫ x, coulOn {0} Finset.univ x * ‖f x‖ ^ 2
      = -(∑ i, ∫ x, ‖f x‖ ^ 2 / ‖x i‖) + ∑ i, ∑ j with i < j, ∫ x, ‖f x‖ ^ 2 / ‖x i - x j‖ := by
  have h1 : ∀ x : Pos n, coulOn {0} Finset.univ x * ‖f x‖ ^ 2
      = -(∑ i, ‖f x‖ ^ 2 / ‖x i‖) + ∑ i, ∑ j with i < j, ‖f x‖ ^ 2 / ‖x i - x j‖ := fun x => by
    simp only [coulOn, nucRep, Finset.sum_singleton, sub_zero, Finset.filter_singleton, ne_eq,
      not_true_eq_false, ite_false, Finset.sum_empty, zero_div, add_zero, add_mul, neg_mul,
      Finset.sum_mul, one_div_mul_eq_div]
  have hi := fun i (_ : i ∈ Finset.univ) => integrable_sq_div hf i
  have hj := fun i j (h : j ∈ Finset.univ.filter (i < ·)) =>
    integrable_sq_div_pair hf (Finset.mem_filter.1 h).2.ne
  have hn : Integrable fun x : Pos n => -∑ i, ‖f x‖ ^ 2 / ‖x i‖ :=
    (integrable_finsetSum _ hi).neg
  simp only [h1]
  rw [integral_add hn (integrable_finsetSum _ fun i _ => integrable_finsetSum _ (hj i)),
    integral_neg, integral_finsetSum _ hi,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ (hj i)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => integral_finsetSum _ (hj i))

/-- **The bound for one spin component**: `½ ‖∇f‖² + ∫ V |f|² ≥ -(½ + n/8) ‖f‖²` for a scalar test
function `f` of `n + 1` electrons, `V` the Coulomb potential with one proton at the origin. -/
theorem scalar_bound {f : Pos (n + 1) → ℂ} (hf : IsTestFunction f) :
    (-(1 / 2) - (n : ℝ) / 8) * ∫ x, ‖f x‖ ^ 2
      ≤ 1 / 2 * (∑ i, ∑ a, ∫ x, ‖partialDeriv f i a x‖ ^ 2)
        + ∫ x, coulOn {0} Finset.univ x * ‖f x‖ ^ 2 := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one_electron hf i
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (h : j ∈ Finset.univ.filter (i < ·)) =>
      three_eighths_pair hf (Finset.mem_filter.1 h).2.ne
  have h3 := sum_proj_le (p := pe (n := n)) pe_isStarProjection pe_commute Finset.univ
    (hf.memLp_two.toLp f)
  rw [norm_toLp_sq] at h3
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h1 h2
  push_cast at h1
  rw [integral_coulOn_mul hf]
  linarith

/-! ## The theorem -/

/-- `form(Ψ) ≥ -(½ + n/8) ‖Ψ‖²` for `n + 1` electrons at one proton and every `Ψ ∈ C_c^∞`, with
spin and without any symmetry. -/
theorem formOn_one_proton_ge {Ψ : Wavefn (n + 1)} (hΨ : Smooth Ψ) :
    (-(1 / 2) - (n : ℝ) / 8) * nSq Ψ ≤ formOn {0} Finset.univ Ψ := by
  rw [formOn, nSq, kinOn, mean, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => scalar_bound (hΨ s)

/-- **H8, one proton and any number of electrons.**  The ground state energy of `k ≥ 1` electrons in
the field of one proton, with their mutual repulsion, is at least `-1/2 - (k - 1)/8`. -/
theorem H8_AllCounts_holds : H8_AllCounts := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, hf, -, h1, h2⟩ := exists_formOn_le_gsE_add (n + 1) {0} hε
  have h3 := formOn_one_proton_ge hf
  rw [h1, mul_one] at h3
  push_cast
  linarith

end D69N
