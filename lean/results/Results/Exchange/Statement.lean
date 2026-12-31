/-
Exchange splitting of hydrogen atoms at large distance: proved checks of the definitions.
-/
module

public import Results.Exchange.Definitions
public import D69N.Foundations.BoundedBelow
public import D69N.Foundations.Slater
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The definitions and the claims are in `Definitions.lean`; the proof is in `Main.lean`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

/-! ## Sanity: the spin operator -/

/-- The Pauli matrices `σ_x`, `σ_y`, `σ_z`. -/
noncomputable def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The component `S_α = ½ Σ_j σ_α^{(j)}` of the total spin. -/
noncomputable def spinComp {N : ℕ} (α : Fin 3) (χ : Spin N → ℂ) (s : Spin N) : ℂ :=
  1 / 2 * ∑ j : Fin N, ∑ t : Fin 2, pauli α (s j) t * χ (Function.update s j t)

theorem pauli_completeness (p t q u : Fin 2) :
    ∑ α, pauli α p t * pauli α q u
      = 2 * (if t = q then (if u = p then 1 else 0) else 0)
        - (if t = p then (if u = q then 1 else 0) else 0) := by
  fin_cases p <;> fin_cases t <;> fin_cases q <;> fin_cases u <;>
    norm_num [pauli, Fin.sum_univ_three]

/-- `S² = S_x² + S_y² + S_z²`: Dirac's identity, for every number of electrons. -/
theorem sum_spinComp_sq {N : ℕ} (χ : Spin N → ℂ) (s : Spin N) :
    ∑ α, spinComp α (spinComp α χ) s = spinSq χ s := by
  classical
  have pair : ∀ j k : Fin N,
      ∑ α, ∑ t, ∑ u, pauli α (s j) t *
          (pauli α (Function.update s j t k) u *
            χ (Function.update (Function.update s j t) k u))
        = if j = k then 3 * χ s else 2 * χ (s ∘ Equiv.swap j k) - χ s := by
    intro j k
    split_ifs with h
    · subst h
      simp only [Function.update_self, Function.update_idem]
      have hs : Function.update s j (s j) = s := Function.update_eq_self j s
      generalize hp : s j = p at hs ⊢
      fin_cases p <;>
        simp [pauli, Fin.sum_univ_three, Fin.sum_univ_two] at hs ⊢ <;> rw [hs] <;> ring_nf <;>
        simp <;> ring
    · have hk : ∀ t, Function.update s j t k = s k := fun t =>
        Function.update_of_ne (Ne.symm h) t s
      simp only [hk]
      have h1 : Function.update (Function.update s j (s k)) k (s j) = s ∘ Equiv.swap j k := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · by_cases hij : i = j
          · subst hij; simp [hik]
          · simp [hik, hij, Equiv.swap_apply_of_ne_of_ne hij hik]
      have h2 : Function.update (Function.update s j (s j)) k (s k) = s := by simp
      rw [Finset.sum_comm]
      have : ∀ t : Fin 2, ∑ α, ∑ u, pauli α (s j) t *
            (pauli α (s k) u * χ (Function.update (Function.update s j t) k u))
          = ∑ u, (2 * (if t = s k then (if u = s j then 1 else 0) else 0)
              - (if t = s j then (if u = s k then 1 else 0) else 0))
              * χ (Function.update (Function.update s j t) k u) := by
        intro t
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← pauli_completeness, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp only [this, sub_mul, Finset.sum_sub_distrib]
      simp [ite_mul, h1]
  have expand : ∑ α, spinComp α (spinComp α χ) s
      = 1 / 4 * ∑ j : Fin N, ∑ k : Fin N,
          (if j = k then 3 * χ s else 2 * χ (s ∘ Equiv.swap j k) - χ s) := by
    simp only [← pair, spinComp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun u _ => ?_
    ring
  have split : ∀ j k : Fin N,
      (if j = k then 3 * χ s else 2 * χ (s ∘ Equiv.swap j k) - χ s)
        = (if j = k then 4 * χ s else 0) - χ s
          + 2 * (if j < k then χ (s ∘ Equiv.swap j k) else 0)
          + 2 * (if k < j then χ (s ∘ Equiv.swap k j) else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, h.not_gt]; ring
    · subst h; simp; ring
    · simp [h, h.ne', h.not_gt, Equiv.swap_comm j k]; ring
  have flip : ∑ j : Fin N, ∑ k : Fin N, (if k < j then χ (s ∘ Equiv.swap k j) else 0)
      = ∑ j : Fin N, ∑ k : Fin N, (if j < k then χ (s ∘ Equiv.swap j k) else 0) :=
    Finset.sum_comm
  rw [expand]
  simp only [split, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, flip,
    spinSq, Finset.sum_filter]
  simp
  ring

/-- For two electrons, `S = 0` means that the state is odd under the exchange of the spins. -/
theorem hasSpin_zero_iff (Φ : H1State 2) :
    HasSpin 0 Φ ↔ ∀ s x, Φ.ψ (s ∘ Equiv.swap 0 1) x = -Φ.ψ s x := by
  refine forall₂_congr fun s x => ?_
  simp only [spinSq, Finset.sum_filter, Fin.sum_univ_two]
  norm_num
  rw [add_comm, add_eq_zero_iff_eq_neg]

/-- For two electrons, `S = 1` means that the state is even under the exchange of the spins. -/
theorem hasSpin_one_iff (Φ : H1State 2) :
    HasSpin 1 Φ ↔ ∀ s x, Φ.ψ (s ∘ Equiv.swap 0 1) x = Φ.ψ s x := by
  refine forall₂_congr fun s x => ?_
  simp only [spinSq, Finset.sum_filter, Fin.sum_univ_two]
  norm_num
  constructor <;> intro h <;> linear_combination h

/-- Singlet states are symmetric in the positions of the two electrons. -/
theorem HasSpin.position_symm {Φ : H1State 2} (h : HasSpin 0 Φ) (s : Spin 2) (x : Pos 2) :
    Φ.ψ s (x ∘ Equiv.swap 0 1) = Φ.ψ s x := by
  have h1 := Φ.antisymm (Equiv.swap 0 1) s x
  rw [(hasSpin_zero_iff Φ).1 h, Equiv.Perm.sign_swap (by decide)] at h1
  simpa using h1

/-- Triplet states are antisymmetric in the positions of the two electrons. -/
theorem HasSpin.position_antisymm {Φ : H1State 2} (h : HasSpin 1 Φ) (s : Spin 2) (x : Pos 2) :
    Φ.ψ s (x ∘ Equiv.swap 0 1) = -Φ.ψ s x := by
  have h1 := Φ.antisymm (Equiv.swap 0 1) s x
  rw [(hasSpin_one_iff Φ).1 h, Equiv.Perm.sign_swap (by decide)] at h1
  simpa using h1

/-! ## Sanity: the infima are over nonempty sets that are bounded below -/

/-- The energies of the states of spin `S` are bounded below. -/
theorem bddBelow_spinEnergySet (S : ℝ) (N : ℕ) (mol : Molecule) :
    BddBelow (spinEnergySet S N mol) :=
  (S2_holds (1 / 2) 1 (by norm_num) (by norm_num) N mol).mono (by
    rintro _ ⟨Φ, _, h1, h2⟩
    exact ⟨Φ, h1, h2⟩)

/-- The determinant `det (φ_i(x_j) δ(σ_i, s_j))` of the spin orbitals `φ_i` with spin `σ_i`. -/
noncomputable def spinSlater {N : ℕ} (φ : Fin N → E3 → ℝ) (σ : Fin N → Fin 2) : Wavefn N :=
  fun s x => ((Matrix.det (Matrix.of fun i j => if σ i = s j then φ i (x j) else 0) : ℝ) : ℂ)

theorem spinSlater_antisymm {N : ℕ} (φ : Fin N → E3 → ℝ) (σ : Fin N → Fin 2)
    (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N) :
    spinSlater φ σ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * spinSlater φ σ s x := by
  have h := Matrix.det_permute' π (Matrix.of fun i j => if σ i = s j then φ i (x j) else 0)
  simp only [spinSlater]
  have h' : (Matrix.of fun i j => if σ i = (s ∘ π) j then φ i ((x ∘ π) j) else 0)
      = (Matrix.of fun i j => if σ i = s j then φ i (x j) else 0).submatrix id π := rfl
  rw [h', h]
  push_cast
  rfl

theorem spinSlater_isTest {N : ℕ} (φ : Fin N → E3 → ℝ) (σ : Fin N → Fin 2)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) (s : Spin N) :
    IsTestFunction (spinSlater φ σ s) := by
  refine isTestFunction_ofReal ?_ ?_
  · simp only [Matrix.det_apply', Matrix.of_apply]
    refine ContDiff.sum fun τ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
    split_ifs
    · exact (hφ (τ i)).comp (contDiff_apply ℝ (fun _ => E3) i)
    · exact contDiff_const
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin N => isCompact_iUnion fun i => hφc i) fun x hx j _ => ?_
    by_contra hj
    refine hx (Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_)
    have : φ i (x j) = 0 := by
      by_contra hne
      exact hj (Set.mem_iUnion.2 ⟨i, subset_tsupport _ hne⟩)
    simp [this]

/-- A determinant of smooth spin orbitals of total spin `S` that is not identically zero gives a
normalized state of spin `S`. -/
theorem spinEnergySet_nonempty {N : ℕ} (S : ℝ) (mol : Molecule) (φ : Fin N → E3 → ℝ)
    (σ : Fin N → Fin 2) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (hS : ∀ s x, spinSq (fun t => spinSlater φ σ t x) s
      = ((S * (S + 1) : ℝ) : ℂ) * spinSlater φ σ s x)
    (s₀ : Spin N) (x₀ : Pos N) (h₀ : spinSlater φ σ s₀ x₀ ≠ 0) :
    (spinEnergySet S N mol).Nonempty := by
  have ht := spinSlater_isTest φ σ hφ hφc
  set Φ := H1State.ofTestFunction (spinSlater φ σ) ht (spinSlater_antisymm φ σ) with hΦ
  have hψ : ∀ s x, Φ.ψ s x = spinSlater φ σ s x := fun s x => by
    rw [hΦ, H1State.ofTestFunction_ψ]
  have hpos : 0 < Φ.normSq := by
    refine Finset.sum_pos' (fun s _ => integral_nonneg fun x => sq_nonneg _)
      ⟨s₀, Finset.mem_univ _, ?_⟩
    simp only [hψ]
    have hc : Continuous fun x => ‖spinSlater φ σ s₀ x‖ ^ 2 := (ht s₀).1.continuous.norm.pow 2
    have hs : HasCompactSupport fun x => ‖spinSlater φ σ s₀ x‖ ^ 2 :=
      (ht s₀).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    exact integral_pos_of_integrable_nonneg_ne_zero hc (hc.integrable_of_hasCompactSupport hs)
      (fun x => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.2 h₀))
  obtain ⟨c, hc⟩ := Φ.exists_smul_normSq_eq_one hpos
  refine ⟨_, Φ.smul c, fun s x => ?_, hc.1, rfl⟩
  have h := hS s x
  simp only [spinSq, H1State.smul_ψ, hψ, ← Finset.mul_sum] at h ⊢
  linear_combination c * h

/-- There are singlet states of two electrons: both electrons in one orbital. -/
theorem singlet_nonempty (mol : Molecule) : (spinEnergySet 0 2 mol).Nonempty := by
  let b : E3 → ℝ := latticeBump (0 : Fin 2)
  refine spinEnergySet_nonempty 0 mol (fun _ => b) ![0, 1]
    (fun _ => (latticeBump (0 : Fin 2)).contDiff)
    (fun _ => (latticeBump (0 : Fin 2)).hasCompactSupport) (fun s x => ?_) ![0, 1]
    (fun _ => latticePoint (0 : Fin 2)) ?_
  · obtain ⟨p, q, rfl⟩ : ∃ p q, s = ![p, q] := ⟨s 0, s 1, by ext i; fin_cases i <;> rfl⟩
    fin_cases p <;> fin_cases q <;>
      simp [spinSq, spinSlater, Matrix.det_fin_two, Finset.sum_filter, Fin.sum_univ_two] <;> ring
  · have : b (latticePoint (0 : Fin 2)) = 1 := by simp [b, latticeBump_latticePoint]
    simp [spinSlater, Matrix.det_fin_two, this]

/-- There are triplet states of two electrons: two orbitals with parallel spins. -/
theorem triplet_nonempty (mol : Molecule) : (spinEnergySet 1 2 mol).Nonempty := by
  refine spinEnergySet_nonempty 1 mol (fun i => latticeBump (i : Fin 2)) (fun _ => 0)
    (fun i => (latticeBump i).contDiff) (fun i => (latticeBump i).hasCompactSupport)
    (fun s x => ?_) (fun _ => 0) latticePoint ?_
  · obtain ⟨p, q, rfl⟩ : ∃ p q, s = ![p, q] := ⟨s 0, s 1, by ext i; fin_cases i <;> rfl⟩
    fin_cases p <;> fin_cases q <;>
      simp [spinSq, spinSlater, Matrix.det_fin_two, Finset.sum_filter, Fin.sum_univ_two]
    ring
  · simp [spinSlater, Matrix.det_fin_two, latticeBump_latticePoint]

/-- There are doublet states of three electrons: one orbital filled twice and one filled once. -/
theorem doublet_nonempty (mol : Molecule) : (spinEnergySet (1 / 2) 3 mol).Nonempty := by
  refine spinEnergySet_nonempty (1 / 2) mol (fun i => latticeBump ((![0, 0, 1] : Fin 3 → Fin 3) i))
    ![0, 1, 0] (fun i => (latticeBump _).contDiff) (fun i => (latticeBump _).hasCompactSupport)
    (fun s x => ?_) ![0, 1, 0] (fun i => latticePoint ((![0, 0, 1] : Fin 3 → Fin 3) i)) ?_
  · obtain ⟨p, q, r, rfl⟩ : ∃ p q r, s = ![p, q, r] :=
      ⟨s 0, s 1, s 2, by ext i; fin_cases i <;> rfl⟩
    fin_cases p <;> fin_cases q <;> fin_cases r <;>
      simp [spinSq, spinSlater, Matrix.det_fin_three, Finset.sum_filter, Fin.sum_univ_three,
        Equiv.swap_apply_def] <;> ring
  · simp [spinSlater, Matrix.det_fin_three, latticeBump_latticePoint]

/-- There are quartet states of three electrons: three orbitals with parallel spins. -/
theorem quartet_nonempty (mol : Molecule) : (spinEnergySet (3 / 2) 3 mol).Nonempty := by
  refine spinEnergySet_nonempty (3 / 2) mol (fun i => latticeBump (i : Fin 3)) (fun _ => 0)
    (fun i => (latticeBump i).contDiff) (fun i => (latticeBump i).hasCompactSupport)
    (fun s x => ?_) (fun _ => 0) latticePoint ?_
  · obtain ⟨p, q, r, rfl⟩ : ∃ p q r, s = ![p, q, r] :=
      ⟨s 0, s 1, s 2, by ext i; fin_cases i <;> rfl⟩
    fin_cases p <;> fin_cases q <;> fin_cases r <;>
      simp [spinSq, spinSlater, Matrix.det_fin_three, Finset.sum_filter, Fin.sum_univ_three,
        Equiv.swap_apply_def]
    ring
  · simp [spinSlater, Matrix.det_fin_three, latticeBump_latticePoint]

/-! ## Sanity: the geometry and the constant -/

/-- The two protons have distance `a`. -/
theorem norm_protonPair {a : ℝ} (ha : 0 ≤ a) :
    ‖(protonPair a).pos (0 : Fin 2) - (protonPair a).pos (1 : Fin 2)‖ = a := by
  simp [protonPair, abs_of_nonneg ha]

/-- Any two of the three protons have distance `a`. -/
theorem norm_protonTriangle {a : ℝ} (ha : 0 ≤ a) {l m : Fin 3} (h : l ≠ m) :
    ‖(protonTriangle a).pos l - (protonTriangle a).pos m‖ = a := by
  have h2 : (a / √2) ^ 2 = a ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have : √(a ^ 2 / 2 + a ^ 2 / 2) = a := by rw [add_halves, Real.sqrt_sq ha]
  fin_cases l <;> fin_cases m <;> first | exact absurd rfl h |
    simpa [protonTriangle, EuclideanSpace.norm_eq, Fin.sum_univ_three, h2, sq_abs] using this

/-- The integrand of `exchangeConst` is continuous, so the integral is a genuine one. -/
theorem continuous_exchange_integrand :
    Continuous fun x : ℝ => Real.exp (-x) * x ^ (3 / 2 : ℝ) * √(2 - x) :=
  ((Real.continuous_exp.comp continuous_neg).mul
    (Real.continuous_rpow_const (by norm_num))).mul (by fun_prop)

/-- `γ > 0`: the claim gives the exact order `a^(5/2) e^(-2a)` and the sign of the splittings. -/
theorem exchangeConst_pos : 0 < exchangeConst := by
  refine mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos)) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_exchange_integrand.intervalIntegrable _ _) (fun x hx => ?_) one_pos
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx.1 _))
    (Real.sqrt_pos.2 (by linarith [hx.2]))

/-- The scale is positive for `a > 0`, so the quotients in the target are genuine. -/
theorem exchangeScale_pos {a : ℝ} (ha : 0 < a) : 0 < exchangeScale a :=
  mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _)

end Results.Exchange
