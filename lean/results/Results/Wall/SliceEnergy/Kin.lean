import Results.Wall.SliceEnergy.Cut
import Results.Wall.Slices.Cons

/-! Package A27, part 3: by antisymmetry the form with `Σ_i χ(x_i)²` is `n + 1` times the form
with `χ(x_0)²`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State)

noncomputable section

namespace Results.Wall.SliceE

variable {n : ℕ}

/-- The potential term. -/
theorem sum_potential (Φ : H1State (n + 1)) {V : Pos (n + 1) → ℝ}
    (hV : ∀ (π : Equiv.Perm (Fin (n + 1))) x, V (x ∘ π) = V x) {χ : E3 → ℝ}
    (hi : ∀ (i : Fin (n + 1)) (s : Spin (n + 1)),
      Integrable fun x => V x * (χ (x i) ^ 2 * ‖Φ.ψ s x‖ ^ 2)) :
    ∑ s, ∫ x, V x * (msum χ x * ‖Φ.ψ s x‖ ^ 2)
      = ((n : ℝ) + 1) * ∑ s, ∫ x, V x * (χ (x 0) ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
  have h1 : ∀ i : Fin (n + 1), ∑ s, ∫ x, V x * (χ (x i) ^ 2 * ‖Φ.ψ s x‖ ^ 2)
      = ∑ s, ∫ x, V x * (χ (x 0) ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
    intro i
    set π : Equiv.Perm (Fin (n + 1)) := Equiv.swap i 0 with hπ
    have h := sum_int_perm π (fun x => V x * χ (x i) ^ 2)
      (H₁ := fun s x => ‖Φ.ψ s x‖ ^ 2) (H₂ := fun s x => ‖Φ.ψ s x‖ ^ 2)
      (fun s => .of_forall fun x => by
        rw [Φ.antisymm π s x, norm_mul, norm_sign, one_mul])
    simp only [mul_assoc] at h
    rw [h]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => ?_)
    have e : (x ∘ π) i = x 0 := by simp [hπ]
    simp only [hV, e]
  have h2 : ∀ s, ∫ x, V x * (msum χ x * ‖Φ.ψ s x‖ ^ 2)
      = ∑ i, ∫ x, V x * (χ (x i) ^ 2 * ‖Φ.ψ s x‖ ^ 2) := by
    intro s
    rw [← integral_finsetSum _ fun i _ => hi i s]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [msum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add_one]

/-- The kinetic term. -/
theorem sum_kinetic (Φ : H1State (n + 1)) {α : E3 → ℝ} (hα : Measurable α)
    (h0 : ∀ x, 1 / 2 ≤ α x) (h1 : ∀ x, α x ≤ 1) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ x, |χ x| ≤ C ∧ ‖fderiv ℝ χ x‖ ≤ C) {g' : Fin (n + 1) → Fin 3 → Wavefn (n + 1)}
    (hg : ∀ j a s x, g' j a s x
      = (msum χ x : ℂ) * Φ.grad j a s x + (dsq χ a (x j) : ℂ) * Φ.ψ s x) :
    (∑ s, ∑ j, ∑ a, ∫ x, ((α (x j) / 2 : ℝ) : ℂ) * (conj (g' j a s x) * Φ.grad j a s x)).re
      = ((n : ℝ) + 1) * (∑ s, ∑ a, ∫ x, α (x 0) / 2 * (χ (x 0) ^ 2 * ‖Φ.grad 0 a s x‖ ^ 2
          + 2 * χ (x 0) * fderiv ℝ χ (x 0) (EuclideanSpace.single a 1)
            * (conj (Φ.ψ s x) * Φ.grad 0 a s x).re))
        + ((n : ℝ) + 1) * ∑ s, ∑ j : Fin n, ∑ a, ∫ x,
            α (x j.succ) * χ (x 0) ^ 2 / 2 * ‖Φ.grad j.succ a s x‖ ^ 2 := by
  have hαm : ∀ j : Fin (n + 1), Measurable fun x : Pos (n + 1) => α (x j) / 2 := fun j =>
    (hα.comp (measurable_pi_apply j)).div_const 2
  have hαb : ∀ (x : E3), |α x / 2| ≤ 1 := fun x => by
    rw [abs_of_nonneg (by linarith [h0 x])]
    linarith [h1 x]
  have hsq : ∀ j a s, Integrable fun x => ‖Φ.grad j a s x‖ ^ 2 := fun j a s =>
    Φ.integrable_grad_norm_sq j a s
  have hre : ∀ j a s, Integrable fun x => (conj (Φ.ψ s x) * Φ.grad j a s x).re := fun j a s =>
    ((Φ.ψ_memLp s).star.integrable_mul (Φ.grad_memLp j a s) (p := 2) (q := 2)).re
  have hχm : ∀ i : Fin (n + 1), Measurable fun x : Pos (n + 1) => χ (x i) ^ 2 := fun i =>
    (hχ.continuous.measurable.comp (measurable_pi_apply i)).pow_const 2
  have hχb : ∀ y : E3, |χ y ^ 2| ≤ C ^ 2 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_of hC y
  have hdm : ∀ (j : Fin (n + 1)) a, Measurable fun x : Pos (n + 1) => dsq χ a (x j) :=
    fun j a => (continuous_dsq hχ a).measurable.comp (measurable_pi_apply j)
  have hik : ∀ (i j : Fin (n + 1)) a s,
      Integrable fun x => α (x j) / 2 * (χ (x i) ^ 2 * ‖Φ.grad j a s x‖ ^ 2) := fun i j a s =>
    integrable_mul_bdd (integrable_mul_bdd (hsq j a s) (hχm i) fun x => hχb (x i)) (hαm j)
      fun x => hαb (x j)
  have hid : ∀ (j : Fin (n + 1)) a s, Integrable fun x =>
      α (x j) / 2 * (dsq χ a (x j) * (conj (Φ.ψ s x) * Φ.grad j a s x).re) := fun j a s =>
    integrable_mul_bdd (integrable_mul_bdd (hre j a s) (hdm j a) fun x => abs_dsq_le hC a (x j))
      (hαm j) fun x => hαb (x j)
  -- the real part of one term
  have hterm : ∀ j a s,
      (∫ x, ((α (x j) / 2 : ℝ) : ℂ) * (conj (g' j a s x) * Φ.grad j a s x)).re
        = (∑ i, ∫ x, α (x j) / 2 * (χ (x i) ^ 2 * ‖Φ.grad j a s x‖ ^ 2))
          + ∫ x, α (x j) / 2 * (dsq χ a (x j) * (conj (Φ.ψ s x) * Φ.grad j a s x).re) := by
    intro j a s
    have hm : Continuous fun x : Pos (n + 1) => (msum χ x : ℂ) :=
      Complex.continuous_ofReal.comp (msum_smooth hχ).continuous
    have hg'm : MemLp (g' j a s) 2 volume := by
      have e : g' j a s = fun x => ((msum χ x : ℝ) : ℂ) * Φ.grad j a s x
          + (dsq χ a (x j) : ℂ) * Φ.ψ s x := funext (hg j a s)
      have hb : ∀ x : Pos (n + 1), |msum χ x| ≤ (n + 1 : ℕ) * C ^ 2 := fun x => by
        rw [abs_of_nonneg (show 0 ≤ msum χ x from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine (Finset.sum_le_sum fun i _ => sq_le_of hC (x i)).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [e]
      exact (Hole.memLp_real_mul (msum_smooth hχ).continuous.measurable hb
          (Φ.grad_memLp j a s)).add
        (Hole.memLp_real_mul (hdm j a) (fun x => abs_dsq_le hC a (x j)) (Φ.ψ_memLp s))
    have hi : Integrable fun x => ((α (x j) / 2 : ℝ) : ℂ)
        * (conj (g' j a s x) * Φ.grad j a s x) := by
      refine (hg'm.star.integrable_mul (Φ.grad_memLp j a s) (p := 2) (q := 2)).bdd_mul (c := 1)
        (Complex.measurable_ofReal.comp (hαm j)).aestronglyMeasurable
        (.of_forall fun x => ?_)
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact hαb (x j)
    rw [← RCLike.re_to_complex, ← integral_re hi,
      ← integral_finsetSum _ fun i _ => hik i j a s,
      ← integral_add (integrable_finsetSum _ fun i _ => hik i j a s) (hid j a s)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [RCLike.re_to_complex]
    have e : ∑ i, α (x j) / 2 * (χ (x i) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
        = α (x j) / 2 * (msum χ x * ‖Φ.grad j a s x‖ ^ 2) := by
      simp only [msum, Finset.sum_mul, Finset.mul_sum]
    rw [e, hg, Complex.re_ofReal_mul, ← mul_add]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  -- exchange of the electrons `i` and `0`
  have hK : ∀ (i : Fin (n + 1)) (a : Fin 3),
      ∑ s, ∑ j, ∫ x, α (x j) / 2 * (χ (x i) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
        = ∑ s, ∑ j, ∫ x, α (x j) / 2 * (χ (x 0) ^ 2 * ‖Φ.grad j a s x‖ ^ 2) := by
    intro i a
    set π : Equiv.Perm (Fin (n + 1)) := Equiv.swap i 0 with hπ
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := sum_int_perm π (fun x => α (x j) / 2 * χ (x i) ^ 2)
      (H₁ := fun s x => ‖Φ.grad j a s x‖ ^ 2) (H₂ := fun s x => ‖Φ.grad (π j) a s x‖ ^ 2)
      (fun s => (SlicesAux.grad_perm Φ π j a s).mono fun x hx => by
        rw [hx, norm_mul, norm_sign, one_mul])
    simp only [mul_assoc] at h
    rw [h]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => ?_)
    have e : (x ∘ π) i = x 0 := by simp [hπ]
    simp only [e, Function.comp_apply]
  have hD : ∀ (j : Fin (n + 1)) (a : Fin 3),
      ∑ s, ∫ x, α (x j) / 2 * (dsq χ a (x j) * (conj (Φ.ψ s x) * Φ.grad j a s x).re)
        = ∑ s, ∫ x, α (x 0) / 2 * (dsq χ a (x 0) * (conj (Φ.ψ s x) * Φ.grad 0 a s x).re) := by
    intro j a
    set π : Equiv.Perm (Fin (n + 1)) := Equiv.swap j 0 with hπ
    have hj : π j = 0 := by simp [hπ]
    have h := sum_int_perm π (fun x => α (x j) / 2 * dsq χ a (x j))
      (H₁ := fun s x => (conj (Φ.ψ s x) * Φ.grad j a s x).re)
      (H₂ := fun s x => (conj (Φ.ψ s x) * Φ.grad 0 a s x).re)
      (fun s => (SlicesAux.grad_perm Φ π j a s).mono fun x hx => by
        rw [hx, Φ.antisymm π s x, hj, map_mul, mul_mul_mul_comm]
        have e : conj ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
          rw [Complex.conj_mul', norm_sign]
          simp
        rw [e, one_mul])
    simp only [mul_assoc] at h
    rw [h]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => ?_)
    have e : (x ∘ π) j = x 0 := by simp [hπ]
    simp only [e]
  -- assembly
  set K : Spin (n + 1) → Fin (n + 1) → Fin 3 → ℝ := fun s j a =>
    ∫ x, α (x j) / 2 * (χ (x 0) ^ 2 * ‖Φ.grad j a s x‖ ^ 2) with hKd
  set D : Spin (n + 1) → Fin 3 → ℝ := fun s a =>
    ∫ x, α (x 0) / 2 * (dsq χ a (x 0) * (conj (Φ.ψ s x) * Φ.grad 0 a s x).re) with hDd
  have hL : (∑ s, ∑ j, ∑ a, ∫ x, ((α (x j) / 2 : ℝ) : ℂ)
        * (conj (g' j a s x) * Φ.grad j a s x)).re
      = ((n : ℝ) + 1) * (∑ s, ∑ j, ∑ a, K s j a) + ((n : ℝ) + 1) * ∑ s, ∑ a, D s a := by
    simp only [Complex.re_sum, hterm, Finset.sum_add_distrib]
    congr 1
    · have e : ∑ s, ∑ j, ∑ a, ∑ i, ∫ x, α (x j) / 2 * (χ (x i) ^ 2 * ‖Φ.grad j a s x‖ ^ 2)
          = ∑ a, ∑ i, ∑ s, ∑ j, ∫ x, α (x j) / 2 * (χ (x i) ^ 2 * ‖Φ.grad j a s x‖ ^ 2) := by
        rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
      have e' : ∑ s, ∑ j, ∑ a, K s j a = ∑ a, ∑ s, ∑ j, K s j a := by
        rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
      rw [e, e', Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_congr rfl fun i _ => hK i a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    · have e : ∑ s, ∑ j : Fin (n + 1), ∑ a, ∫ x,
              α (x j) / 2 * (dsq χ a (x j) * (conj (Φ.ψ s x) * Φ.grad j a s x).re)
          = ∑ j : Fin (n + 1), ∑ a, ∑ s, ∫ x,
              α (x j) / 2 * (dsq χ a (x j) * (conj (Φ.ψ s x) * Φ.grad j a s x).re) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      rw [e, Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => hD j a,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
        Finset.sum_comm]
  have hR : (∑ s, ∑ a, ∫ x, α (x 0) / 2 * (χ (x 0) ^ 2 * ‖Φ.grad 0 a s x‖ ^ 2
        + 2 * χ (x 0) * fderiv ℝ χ (x 0) (EuclideanSpace.single a 1)
          * (conj (Φ.ψ s x) * Φ.grad 0 a s x).re))
      = (∑ s, ∑ a, K s 0 a) + ∑ s, ∑ a, D s a := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hKd, hDd]
    simp only
    rw [← integral_add (hik 0 0 a s) (hid 0 a s)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [dsq]
    ring
  have hS : (∑ s, ∑ j : Fin n, ∑ a, ∫ x,
        α (x j.succ) * χ (x 0) ^ 2 / 2 * ‖Φ.grad j.succ a s x‖ ^ 2)
      = ∑ s, ∑ j : Fin n, ∑ a, K s j.succ a := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    ring
  have hsplit : ∑ s, ∑ j, ∑ a, K s j a
      = (∑ s, ∑ a, K s 0 a) + ∑ s, ∑ j : Fin n, ∑ a, K s j.succ a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => Fin.sum_univ_succ _
  rw [hL, hR, hS, hsplit]
  ring

end Results.Wall.SliceE
