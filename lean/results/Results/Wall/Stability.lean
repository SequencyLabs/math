import D69N.Route.CoreEnergy
import Results.Wall.UpperEnergy
import Results.Wall.Stability.Hardy

/-! Package A10: stability of matter in the form (1.3). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace Stab

/-- A symmetric double sum is the diagonal plus twice the sum over the pairs `i < j`. -/
theorem sum_sum_symm {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + 2 * ∑ i, ∑ j with i < j, f i j := by
  have h1 : ∀ i, ∑ j, f i j = f i i + (∑ j with i < j, f i j) + ∑ j with j < i, f i j := by
    intro i
    have e : ∀ j, f i j = (if j = i then f i j else 0) + (if i < j then f i j else 0)
        + (if j < i then f i j else 0) := by
      intro j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne', not_lt_of_gt h]
      · subst h; simp
      · simp [h, h.ne, not_lt_of_gt h]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), ← Finset.sum_filter,
      ← Finset.sum_filter]
  have h2 : ∑ i, ∑ j with j < i, f i j = ∑ i, ∑ j with i < j, f i j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter fun i => j < i)
      (by simp)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hf i j
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_add_distrib, h2]
  ring

/-- `𝔻` is bounded at fixed `n`. -/
theorem abs_dd_le (σ : Smear) (mol : Molecule) (n : ℕ) :
    ∃ C : ℝ, ∀ x : Pos n, |dd σ mol x| ≤ C := by
  have hg : ∀ y, |σ.g y| ≤ σ.g 0 := fun y => by
    rw [abs_of_nonneg (σ.g_bounds y).1]; exact (σ.g_bounds y).2
  set P : ℝ := ∑ m : Fin mol.M, |(mol.charge m : ℝ)| * σ.g 0 with hP
  have hn : ∀ y, |npot σ.g mol y| ≤ P := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
  refine ⟨(∑ _i : Fin n, ∑ _j : Fin n, σ.g 0) + 2 * (∑ _i : Fin n, P)
    + ∑ l : Fin mol.M, |(mol.charge l : ℝ)| * P, fun x => ?_⟩
  unfold dd
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hg _)
  · rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hn _)) zero_le_two
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hn _) (abs_nonneg _)

/-- `𝔻` is continuous. -/
theorem continuous_dd (σ : Smear) (mol : Molecule) (n : ℕ) :
    Continuous fun x : Pos n => dd σ mol x := by
  have hg : Continuous σ.g := σ.g_smooth.continuous
  unfold dd npot
  fun_prop

/-- `𝔻 |ψ|²` is integrable. -/
theorem integrable_dd (σ : Smear) (mol : Molecule) {n : ℕ} (Φ : H1State n) (s : Spin n) :
    Integrable fun x => dd σ mol x * ‖Φ.ψ s x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := abs_dd_le σ mol n
  exact (Φ.integrable_norm_sq s).bdd_mul (c := C) (continuous_dd σ mol n).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC x))

end Stab

/-- (1.2). -/
theorem coulomb_eq (σ : Smear) (mol : Molecule)
    (h : ∀ l m, l ≠ m → σ.η ≤ ‖mol.pos l - mol.pos m‖) {n : ℕ} (x : Pos n) :
    coulomb mol n x = vshort σ x - (∑ i, npot σ.g0 mol (x i)) + dd σ mol x / 2
      - σ.g 0 / 2 * (n + ∑ m, (mol.charge m : ℝ) ^ 2) := by
  have hsymm : ∀ y z : E3, σ.g (y - z) = σ.g (z - y) := fun y z => by
    rw [← σ.g_neg, neg_sub]
  -- the electrons
  have he : ∑ i : Fin n, ∑ j : Fin n, σ.g (x i - x j)
      = n * σ.g 0 + 2 * ∑ i, ∑ j with i < j, σ.g (x i - x j) := by
    rw [Stab.sum_sum_symm _ fun i j => hsymm _ _]
    simp
  have hv : vshort σ x = (∑ i, ∑ j with i < j, 1 / ‖x i - x j‖)
      - ∑ i, ∑ j with i < j, σ.g (x i - x j) := by
    simp only [vshort, Smear.g0, Finset.sum_sub_distrib]
  -- the nuclei
  have hn : ∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l)
      = σ.g 0 * (∑ m, (mol.charge m : ℝ) ^ 2) + 2 * nuclearRepulsion mol := by
    have e : ∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l)
        = ∑ l : Fin mol.M, ∑ m : Fin mol.M,
          (mol.charge l : ℝ) * ((mol.charge m : ℝ) * σ.g (mol.pos l - mol.pos m)) := by
      exact Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
    rw [e, Stab.sum_sum_symm _ fun l m => by rw [hsymm (mol.pos l)]; ring]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sub_self]; ring
    · unfold nuclearRepulsion
      congr 1
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m hm => ?_
      have hlm : l ≠ m := (Finset.mem_filter.1 hm).2.ne
      rw [σ.g_eq (h l m hlm), cou]
      ring
  have ha : ∑ i, npot σ.g0 mol (x i)
      = (∑ j : Fin n, ∑ m : Fin mol.M, (mol.charge m : ℝ) / ‖x j - mol.pos m‖)
        - ∑ i, npot σ.g mol (x i) := by
    simp only [npot, Smear.g0, mul_sub, Finset.sum_sub_distrib, mul_one_div]
  unfold coulomb dd
  rw [hv, ha, hn, he]
  ring

/-- `𝔻` is nonnegative. -/
theorem dd_nonneg (σ : Smear) (mol : Molecule) {n : ℕ} (x : Pos n) : 0 ≤ dd σ mol x := by
  have h := σ.g_posDef (m := n + mol.M)
    (Fin.append (fun _ => (1 : ℝ)) fun l => -(mol.charge l : ℝ)) (Fin.append x mol.pos)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_add_distrib] at h
  have hsymm : ∀ y z : E3, σ.g (y - z) = σ.g (z - y) := fun y z => by
    rw [← σ.g_neg, neg_sub]
  have h1 : ∑ i : Fin n, ∑ l : Fin mol.M, 1 * -(mol.charge l : ℝ) * σ.g (x i - mol.pos l)
      = -∑ i, npot σ.g mol (x i) := by
    simp only [npot, one_mul, neg_mul, Finset.sum_neg_distrib]
  have h2 : ∑ l : Fin mol.M, ∑ i : Fin n, -(mol.charge l : ℝ) * 1 * σ.g (mol.pos l - x i)
      = -∑ i, npot σ.g mol (x i) := by
    rw [Finset.sum_comm]
    simp only [npot, mul_one, neg_mul, Finset.sum_neg_distrib, hsymm (mol.pos _)]
  have h3 : ∑ l : Fin mol.M, ∑ m : Fin mol.M,
        -(mol.charge l : ℝ) * -(mol.charge m : ℝ) * σ.g (mol.pos l - mol.pos m)
      = ∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [npot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, h2, h3] at h
  simp only [one_mul] at h
  unfold dd
  linarith

/-- The short repulsion is integrable against `|ψ|²`. -/
theorem integrable_vshort (σ : Smear) {n : ℕ} (Φ : H1State n) (s : Spin n) :
    Integrable fun x => vshort σ x * ‖Φ.ψ s x‖ ^ 2 := by
  have h : (fun x : Pos n => vshort σ x * ‖Φ.ψ s x‖ ^ 2)
      = fun x => ∑ i, ∑ j with i < j, σ.g0 (x i - x j) * ‖Φ.ψ s x‖ ^ 2 := by
    funext x
    rw [vshort, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  rw [h]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_filter.1 hj).2.ne
  have hm : Measurable fun x : Pos n => x i - x j :=
    (show Measurable fun x : Pos n => x i from measurable_pi_apply i).sub
      (measurable_pi_apply j)
  refine (((Φ.coulomb_integrable s).2 i j hij).add
    ((Φ.integrable_norm_sq s).const_mul (σ.g 0))).mono'
    (((Stab.measurable_g0 σ).comp hm).aestronglyMeasurable.mul
      (Φ.integrable_norm_sq s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply,
    div_eq_mul_one_div, mul_comm (‖Φ.ψ s x‖ ^ 2), ← add_mul]
  exact mul_le_mul_of_nonneg_right (Stab.abs_g0_le σ _) (sq_nonneg _)

/-- Classes with weaker parameters are larger. -/
theorem InClass.mono {z : ℕ} {Q Q' δ δ' L L' : ℝ} {N : ℕ} {mol : Molecule}
    (h : InClass z Q δ L N mol) (hQ : Q ≤ Q') (hδ : δ' ≤ δ) (hL : L ≤ L') :
    InClass z Q' δ' L' N mol where
  one_le_charge := h.one_le_charge
  charge_le := h.charge_le
  separated l m hlm := hδ.trans (h.separated l m hlm)
  net_charge := h.net_charge.trans hQ
  connected := by
    obtain ⟨G, hG, hlen⟩ := h.connected
    exact ⟨G, hG, hlen.trans (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg N))⟩

namespace Stab

/-- In a class the sum of the squared charges is at most a constant times `N`. -/
theorem sum_charge_sq_le (c : Cls) {N : ℕ} {mol : Molecule} (hN : 1 ≤ N) (h : c.Mem N mol) :
    ∑ m, (mol.charge m : ℝ) ^ 2 ≤ c.z * (1 + c.Q) * N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∑ m, (mol.charge m : ℝ) ^ 2 ≤ c.z * (mol.totalCharge : ℝ) := by
    rw [Molecule.totalCharge, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.charge_le m) (Nat.cast_nonneg _)
  have h2 : (mol.totalCharge : ℝ) ≤ (1 + c.Q) * N := by
    have := (abs_le.1 h.net_charge).2
    nlinarith [c.Q0]
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- (1.2) in a state: the energy splits into five parts, with `0 ≤ A ≤ 𝕋/4 + C N ‖Φ‖²`. -/
theorem energy_split (σ : Smear) (z : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (mol : Molecule),
    (∀ m, mol.charge m ≤ z) → (∀ l m, l ≠ m → 16 * σ.η ≤ ‖mol.pos l - mol.pos m‖) →
    ∀ Φ : H1State N, ∃ A : ℝ, 0 ≤ A ∧ A ≤ Φ.kinetic / 4 + C * N * Φ.normSq ∧
      energy (1 / 2) 1 mol Φ = Φ.kinetic / 2 + avg (vshort σ) Φ.ψ - A + avg (dd σ mol) Φ.ψ / 2
        - σ.g 0 / 2 * (N + ∑ m, (mol.charge m : ℝ) ^ 2) * Φ.normSq := by
  obtain ⟨C, hC0, hC⟩ := attr_one σ z
  refine ⟨C, hC0, fun N mol hz hsep Φ => ?_⟩
  set K : ℝ := σ.g 0 / 2 * (N + ∑ m, (mol.charge m : ℝ) ^ 2) with hK
  have hfar : ∀ l m, l ≠ m → σ.η ≤ ‖mol.pos l - mol.pos m‖ := fun l m h =>
    le_trans (by linarith [σ.η0]) (hsep l m h)
  have iA : ∀ s, Integrable fun x : Pos N =>
      ∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2 := fun s =>
    integrable_finsetSum _ fun j _ => integrable_npot σ mol Φ s j
  refine ⟨∑ s, ∫ x, ∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2, ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun s _ => integral_nonneg_of_ae ?_
    filter_upwards [D69N.ae_coulomb_denominators_ne_zero mol N] with x hx
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
    refine Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (g0_nonneg σ ?_)
    exact fun h => hx.1 j m (by rw [h, norm_zero])
  · have h1 : ∀ s, ∫ x, ∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2
        ≤ (1 / 4) * (∑ j, ∑ a : Fin 3, ∫ x, ‖Φ.grad j a s x‖ ^ 2)
          + C * N * ∫ x, ‖Φ.ψ s x‖ ^ 2 := by
      intro s
      rw [integral_finsetSum _ fun j _ => integrable_npot σ mol Φ s j]
      refine (Finset.sum_le_sum fun j _ => hC mol hz hsep N Φ s j).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    refine (Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, H1State.kinetic,
      H1State.normSq]
    ring
  · have hpot : Φ.potential mol = avg (vshort σ) Φ.ψ
        - (∑ s, ∫ x, ∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2)
        + avg (dd σ mol) Φ.ψ / 2 - K * Φ.normSq := by
      have hs : ∀ s, ∫ x, coulomb mol N x * ‖Φ.ψ s x‖ ^ 2
          = (∫ x, vshort σ x * ‖Φ.ψ s x‖ ^ 2)
            - (∫ x, ∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2)
            + (∫ x, dd σ mol x * ‖Φ.ψ s x‖ ^ 2) / 2 - K * ∫ x, ‖Φ.ψ s x‖ ^ 2 := by
        intro s
        have i1 := integrable_vshort σ Φ s
        have i2 := iA s
        have i3 : Integrable fun x => dd σ mol x * ‖Φ.ψ s x‖ ^ 2 / 2 :=
          (integrable_dd σ mol Φ s).div_const 2
        have i4 : Integrable fun x => K * ‖Φ.ψ s x‖ ^ 2 := (Φ.integrable_norm_sq s).const_mul K
        have i12 : Integrable fun x => vshort σ x * ‖Φ.ψ s x‖ ^ 2
            - ∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2 := i1.sub i2
        have i123 : Integrable fun x => vshort σ x * ‖Φ.ψ s x‖ ^ 2
            - (∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2)
            + dd σ mol x * ‖Φ.ψ s x‖ ^ 2 / 2 := i12.add i3
        rw [← integral_div, ← integral_const_mul, ← integral_sub i1 i2, ← integral_add i12 i3,
          ← integral_sub i123 i4]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show coulomb mol N x * ‖Φ.ψ s x‖ ^ 2 = vshort σ x * ‖Φ.ψ s x‖ ^ 2
          - (∑ j, npot σ.g0 mol (x j) * ‖Φ.ψ s x‖ ^ 2)
          + dd σ mol x * ‖Φ.ψ s x‖ ^ 2 / 2 - K * ‖Φ.ψ s x‖ ^ 2
        rw [coulomb_eq σ mol hfar x, ← Finset.sum_mul, hK]
        ring
      unfold H1State.potential avg H1State.normSq
      rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    unfold energy
    rw [hpot]
    ring

end Stab

/-- (1.3). -/
theorem stability (c : Cls) (σ : Smear) (hσ : σ.η ≤ c.δ / 16) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (mol : Molecule), 1 ≤ N → c.Mem N mol → |E_hartree N mol| ≤ C * N ∧
      ∀ Φ : H1State N,
        Φ.kinetic + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ
            ≤ C * (energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq + N * Φ.normSq) ∧
        energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq
            ≤ C * (Φ.kinetic + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ + N * Φ.normSq) := by
  obtain ⟨C₀, hC₀, hup⟩ := energy_upper c
  obtain ⟨CA, hCA, hsplit⟩ := Stab.energy_split σ c.z
  have hg0 : 0 ≤ σ.g 0 := (σ.g_bounds 0).1
  have hQ := c.Q0
  set C₁ : ℝ := CA + σ.g 0 / 2 * (1 + c.z * (1 + c.Q)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨4 * (1 + C₀ + C₁), by positivity, fun N mol hN hmem => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsep : ∀ l m, l ≠ m → 16 * σ.η ≤ ‖mol.pos l - mol.pos m‖ := fun l m h =>
    le_trans (by linarith) (hmem.separated l m h)
  -- the parts of the energy of a state
  have key : ∀ Φ : H1State N, 0 ≤ Φ.kinetic ∧ 0 ≤ avg (vshort σ) Φ.ψ ∧
      0 ≤ avg (dd σ mol) Φ.ψ ∧ 0 ≤ Φ.normSq ∧
      Φ.kinetic / 4 + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ / 2 - C₁ * N * Φ.normSq
        ≤ energy (1 / 2) 1 mol Φ ∧
      energy (1 / 2) 1 mol Φ
        ≤ Φ.kinetic / 2 + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ / 2 := by
    intro Φ
    obtain ⟨A, hA0, hA, hE⟩ := hsplit N mol hmem.charge_le hsep Φ
    have hT : 0 ≤ Φ.kinetic := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
    have hn : 0 ≤ Φ.normSq := Φ.normSq_nonneg
    have hV : 0 ≤ avg (vshort σ) Φ.ψ := by
      refine Finset.sum_nonneg fun s _ => integral_nonneg_of_ae ?_
      filter_upwards [D69N.ae_coulomb_denominators_ne_zero mol N] with x hx
      refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_)
        (sq_nonneg _)
      have hij : i ≠ j := (Finset.mem_filter.1 hj).2.ne
      exact Stab.g0_nonneg σ fun h => hx.2 i j hij (by rw [h, norm_zero])
    have hD : 0 ≤ avg (dd σ mol) Φ.ψ := Finset.sum_nonneg fun s _ =>
      integral_nonneg fun x => mul_nonneg (dd_nonneg σ mol x) (sq_nonneg _)
    set K : ℝ := σ.g 0 / 2 * (N + ∑ m, (mol.charge m : ℝ) ^ 2) with hK
    have hK0 : 0 ≤ K := by positivity
    have hKN : K ≤ σ.g 0 / 2 * (1 + c.z * (1 + c.Q)) * N := by
      rw [hK, mul_assoc (σ.g 0 / 2), add_mul (1 : ℝ), one_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Stab.sum_charge_sq_le c hN hmem)) (by positivity)
    have hKn := mul_le_mul_of_nonneg_right hKN hn
    have hKn0 := mul_nonneg hK0 hn
    have e : C₁ * N * Φ.normSq
        = CA * N * Φ.normSq + σ.g 0 / 2 * (1 + c.z * (1 + c.Q)) * N * Φ.normSq := by
      rw [hC₁]; ring
    refine ⟨hT, hV, hD, hn, ?_, ?_⟩
    · rw [hE, e]; linarith
    · rw [hE]; linarith
  -- the ground state energy
  have hEup : E_hartree N mol ≤ C₀ * N := hup N mol hN hmem
  have hElow : -(C₁ * N) ≤ E_hartree N mol := by
    obtain ⟨Φ₀, h₀⟩ := D69N.S1_holds N
    refine le_csInf ⟨_, Φ₀, h₀, rfl⟩ ?_
    rintro e ⟨Φ, hΦ, rfl⟩
    obtain ⟨hT, hV, hD, -, hlow, -⟩ := key Φ
    rw [hΦ, mul_one] at hlow
    linarith
  have hC₀N : C₀ * N ≤ 4 * (1 + C₀ + C₁) * N := mul_le_mul_of_nonneg_right (by linarith) hN0
  have hC₁N : C₁ * N ≤ 4 * (1 + C₀ + C₁) * N := mul_le_mul_of_nonneg_right (by linarith) hN0
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun Φ => ?_⟩
  obtain ⟨hT, hV, hD, hn, hlow, hhigh⟩ := key Φ
  have hvar : E_hartree N mol * Φ.normSq ≤ energy (1 / 2) 1 mol Φ :=
    D69N.groundEnergy_mul_normSq_le_energy one_half_pos zero_le_one mol Φ
  have h1 : E_hartree N mol * Φ.normSq ≤ C₀ * N * Φ.normSq :=
    mul_le_mul_of_nonneg_right hEup hn
  have h2 : -(C₁ * N) * Φ.normSq ≤ E_hartree N mol * Φ.normSq :=
    mul_le_mul_of_nonneg_right hElow hn
  have hNn : 0 ≤ (N : ℝ) * Φ.normSq := mul_nonneg hN0 hn
  constructor
  · set X : ℝ := energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq with hX
    have hX0 : 0 ≤ X := sub_nonneg.2 hvar
    have h3 : Φ.kinetic + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ
        ≤ 4 * X + 4 * (C₀ + C₁) * (N * Φ.normSq) := by
      rw [hX]; linarith
    refine h3.trans ?_
    rw [mul_add (4 * (1 + C₀ + C₁))]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hX0)
      (mul_le_mul_of_nonneg_right (by linarith) hNn)
  · have h3 : energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq
        ≤ Φ.kinetic + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ + C₁ * (N * Φ.normSq) := by
      linarith
    refine h3.trans ?_
    have h4 : C₁ * (N * Φ.normSq) ≤ 4 * (1 + C₀ + C₁) * (N * Φ.normSq) :=
      mul_le_mul_of_nonneg_right (by linarith) hNn
    have h5 : Φ.kinetic + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ
        ≤ 4 * (1 + C₀ + C₁) * (Φ.kinetic + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
    rw [mul_add (4 * (1 + C₀ + C₁))]
    exact add_le_add h5 h4

end Results.Wall
