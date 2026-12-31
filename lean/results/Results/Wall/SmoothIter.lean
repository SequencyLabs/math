import Results.Wall.SmoothIter.Tools
import Results.Wall.SmoothStep

/-! Package A59: iteration of the smooth step (Section 13.5, first half).  The smooth step is
applied for `i = 0, …, I - 1` at the radii `2^i h`; the last mass is bounded by `K₀`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- Near the pair, the mass in `|x| < h` is at most `C (h^I + κ² h⁻⁶ + ε² h⁻ᵏ)`. -/
theorem smooth_iter {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) (hC : 0 ≤ C₁) (hR : 6 * ρ ≤ R)
    (I m : ℕ) : ∃ (C h₀ : ℝ) (k : ℕ), 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ), PairSys ρ R C₁ K₀ ε u → |ε| ≤ 1 →
        ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ κ : ℝ, 0 ≤ κ → (∀ i < I, PolyApprox ρ u m (2 ^ i * h) κ) →
          mass u {z | 0 < ell ρ z ∧ ‖z 0‖ < h}
            ≤ C * (h ^ I + κ ^ 2 / h ^ 6 + ε ^ 2 / h ^ k) := by
  obtain ⟨C₀, h₁, k, hC₀, hh₁, hh₁1, hstep⟩ := smooth_step (R := R) (C₁ := C₁) hρ hK hC hR I m
  have h2I : (1 : ℝ) ≤ 2 ^ I := one_le_pow₀ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₀ * 2 ^ I := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB1 : (1 : ℝ) ≤ A + 1 := by linarith
  have hBI : 0 ≤ (A + 1) ^ I := by positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (A + 1) ^ I * (K₀ + (I : ℝ) * C₀) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  refine ⟨C, min h₁ (min ρ 1) / 2 ^ I, k, hC0,
    div_pos (lt_min hh₁ (lt_min hρ one_pos)) (by positivity), ?_,
    fun ε r n u S hε h h0 hh κ hκ hp => ?_⟩
  · rw [div_le_one (by positivity)]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans h2I
  have htop : 2 ^ I * h ≤ min h₁ (min ρ 1) := by
    rw [le_div_iff₀ (by positivity)] at hh
    linarith
  have htop₁ : 2 ^ I * h ≤ h₁ := htop.trans (min_le_left _ _)
  have htopρ : 2 ^ I * h ≤ ρ := htop.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htop1 : 2 ^ I * h ≤ 1 := htop.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hle : ∀ i ≤ I, (2 : ℝ) ^ i * h ≤ 2 ^ I * h := fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) h0.le
  have hge : ∀ i : ℕ, h ≤ 2 ^ i * h := fun i =>
    le_mul_of_one_le_left h0.le (one_le_pow₀ (by norm_num))
  have h1 : h ≤ 1 := (hge I).trans htop1
  have um : ∀ l, MemLp (u l) 2 volume := fun l => by
    have h2 := (S.h2 l).u_memLp
    rwa [S.h2u l] at h2
  have zp : ∀ i ≤ I, Measurable (zet ρ I i : Pos (n + 2) → ℝ) ∧
      ∀ z : Pos (n + 2), 0 ≤ zet ρ I i z ∧ zet ρ I i z ≤ 1 ∧ (0 < ell ρ z → zet ρ I i z = 1) ∧
        (zet ρ I i z ≠ 0 → zet ρ I (i + 1) z = 1 ∧ ‖z 1‖ < 5 / 2 * ρ ∧
          ∀ a, 4 * ρ < ‖spec z a‖) := fun i hi => by
    obtain ⟨sZ, _, pZ⟩ := zet_props hρ hi n
    exact ⟨sZ.1.continuous.measurable, pZ⟩
  have zu : ∀ i ≤ I, ∀ l, MemLp (fun z => (zet ρ I i z : ℂ) * u l z) 2 volume := fun i hi =>
    SI.memLp_cut um (zp i hi).1 (fun z => ((zp i hi).2 z).1) (fun z => ((zp i hi).2 z).2.1)
  have mx : ∀ t : ℝ, MeasurableSet {z : Pos (n + 2) | ‖z 0‖ < t} := fun t =>
    measurableSet_lt (measurable_pi_apply 0).norm measurable_const
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun i =>
      mass (fun l z => (zet ρ I i z : ℂ) * u l z) {z | ‖z 0‖ < 2 ^ i * h} := ⟨_, rfl⟩
  have hM0 : ∀ i, 0 ≤ M i := fun i => by
    simp only [hM]
    exact Finset.sum_nonneg fun l _ => integral_nonneg fun z => sq_nonneg _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C₀ * (κ ^ 2 / h ^ 6 + ε ^ 2 / h ^ k) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  -- one step of the recursion
  have step : ∀ i < I, M i ≤ A * h * M (i + 1) + E := by
    intro i hi
    have hs := hstep ε r n u S hε i hi (2 ^ i * h) (by positivity) ((hle i hi.le).trans htop₁)
      κ hκ (hp i hi)
    have e2 : 2 * (2 ^ i * h) = 2 ^ (i + 1) * h := by ring
    rw [e2] at hs
    have eM : ∀ j, mass (fun l z => (zet ρ I j z : ℂ) * u l z) {z | ‖z 0‖ < 2 ^ j * h} = M j :=
      fun j => by simp only [hM]
    rw [eM i, eM (i + 1)] at hs
    refine hs.trans ?_
    have a1 : (2 : ℝ) ^ i * h * M (i + 1) ≤ 2 ^ I * h * M (i + 1) :=
      mul_le_mul_of_nonneg_right (hle i hi.le) (hM0 _)
    have a2 : κ ^ 2 / (2 ^ i * h) ^ 6 ≤ κ ^ 2 / h ^ 6 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ h0.le (hge i) _)
    have a3 : ε ^ 2 / (2 ^ i * h) ^ k ≤ ε ^ 2 / h ^ k :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ h0.le (hge i) _)
    calc C₀ * (2 ^ i * h * M (i + 1) + κ ^ 2 / (2 ^ i * h) ^ 6 + ε ^ 2 / (2 ^ i * h) ^ k)
        ≤ C₀ * (2 ^ I * h * M (i + 1) + κ ^ 2 / h ^ 6 + ε ^ 2 / h ^ k) := by gcongr
      _ = A * h * M (i + 1) + E := by rw [hA, hE]; ring
  -- the last mass lives near the pair
  have last : M I ≤ K₀ := by
    simp only [hM]
    refine le_trans ?_ S.mass_u
    have key : ∀ z : Pos (n + 2), ‖z 0‖ < 2 ^ I * h → zet ρ I I z ≠ 0 → z ∈ pairJ ρ n := by
      intro z hz hz0
      have hc := (((zp I le_rfl).2 z).2.2.2 hz0).2.1
      have hx : ‖(1 / 2 : ℝ) • z 0‖ ≤ ρ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      refine ⟨?_, ?_⟩
      · have h3 := norm_add_le (z 1) ((1 / 2 : ℝ) • z 0)
        linarith
      · have h3 := norm_sub_le (z 1) ((1 / 2 : ℝ) • z 0)
        linarith
    -- restrict first to the part of the set inside `pairJ`
    have mJ : MeasurableSet (pairJ ρ n) := by
      have c1 : Continuous fun z : Pos (n + 2) => ‖z 1 + (1 / 2 : ℝ) • z 0‖ := by fun_prop
      have c2 : Continuous fun z : Pos (n + 2) => ‖z 1 - (1 / 2 : ℝ) • z 0‖ := by fun_prop
      exact (measurableSet_lt c1.measurable measurable_const).inter
        (measurableSet_lt c2.measurable measurable_const)
    have e1 : mass (fun l z => (zet ρ I I z : ℂ) * u l z) {z | ‖z 0‖ < 2 ^ I * h}
        = mass (fun l z => (zet ρ I I z : ℂ) * u l z)
            ({z | ‖z 0‖ < 2 ^ I * h} ∩ pairJ ρ n) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (mx _)
        Set.inter_subset_left fun z hz => ?_).symm.symm
      have h4 : zet ρ I I z = 0 := by
        by_contra h5
        exact hz.2 ⟨hz.1, key z hz.1 h5⟩
      simp [h4]
    rw [e1]
    refine SI.mass_le um ((mx _).inter mJ) Set.inter_subset_right fun l z _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((zp I le_rfl).2 z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((zp I le_rfl).2 z).2.1
  -- the first mass dominates the wanted one
  have first : mass u {z | 0 < ell ρ z ∧ ‖z 0‖ < h} ≤ M 0 := by
    have mS : MeasurableSet {z : Pos (n + 2) | 0 < ell ρ z ∧ ‖z 0‖ < h} :=
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (SI.meas_ell ρ n)).inter (mx h)
    simp only [hM]
    refine SI.mass_le (zu 0 (Nat.zero_le _)) mS (fun z hz => ?_) fun l z hz => ?_
    · show ‖z 0‖ < 2 ^ 0 * h
      rw [pow_zero, one_mul]
      exact hz.2
    · have h6 := ((zp 0 (Nat.zero_le _)).2 z).2.2.1 hz.1
      simp [h6]
  have hq0 : 0 ≤ A * h := mul_nonneg hA0 h0.le
  have hqB : A * h ≤ A + 1 := (mul_le_of_le_one_right hA0 h1).trans (by linarith)
  have it := SI.iterate (M := M) hq0 step I le_rfl
  have p1 : (A * h) ^ I * M I ≤ (A + 1) ^ I * K₀ * h ^ I := by
    have h7 : A ^ I ≤ (A + 1) ^ I := pow_le_pow_left₀ hA0 (by linarith) _
    calc (A * h) ^ I * M I ≤ (A * h) ^ I * K₀ := mul_le_mul_of_nonneg_left last (pow_nonneg hq0 _)
      _ = A ^ I * K₀ * h ^ I := by rw [mul_pow]; ring
      _ ≤ (A + 1) ^ I * K₀ * h ^ I := by gcongr
  have p2 : ∑ l ∈ Finset.range I, (A * h) ^ l ≤ (I : ℝ) * (A + 1) ^ I := by
    have h8 : ∀ l ∈ Finset.range I, (A * h) ^ l ≤ (A + 1) ^ I := fun l hl =>
      (pow_le_pow_left₀ hq0 hqB l).trans
        (pow_le_pow_right₀ hB1 (Finset.mem_range.1 hl).le)
    simpa using Finset.sum_le_sum h8
  have X0 : 0 ≤ h ^ I := by positivity
  have Y0 : 0 ≤ κ ^ 2 / h ^ 6 := by positivity
  have Z0 : 0 ≤ ε ^ 2 / h ^ k := by positivity
  have t1 : (A + 1) ^ I * K₀ ≤ C := by
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hBI
  have t2 : (A + 1) ^ I * ((I : ℝ) * C₀) ≤ C := by
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hK.le) hBI
  calc mass u {z | 0 < ell ρ z ∧ ‖z 0‖ < h} ≤ M 0 := first
    _ ≤ (A * h) ^ I * M I + E * ∑ l ∈ Finset.range I, (A * h) ^ l := it
    _ ≤ (A + 1) ^ I * K₀ * h ^ I + E * ((I : ℝ) * (A + 1) ^ I) :=
        add_le_add p1 (mul_le_mul_of_nonneg_left p2 hE0)
    _ = (A + 1) ^ I * K₀ * h ^ I
          + (A + 1) ^ I * ((I : ℝ) * C₀) * (κ ^ 2 / h ^ 6 + ε ^ 2 / h ^ k) := by
        rw [hE]; ring
    _ ≤ C * h ^ I + C * (κ ^ 2 / h ^ 6 + ε ^ 2 / h ^ k) :=
        add_le_add (mul_le_mul_of_nonneg_right t1 X0)
          (mul_le_mul_of_nonneg_right t2 (add_nonneg Y0 Z0))
    _ = C * (h ^ I + κ ^ 2 / h ^ 6 + ε ^ 2 / h ^ k) := by ring

end Results.Wall
