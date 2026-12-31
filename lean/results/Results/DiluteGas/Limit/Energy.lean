import Results.DiluteGas.Background

/-! Package C17, first helper: bounds for the ground state energy `gse` (PROOF-2, 6.1, 6.2). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas.Limit

/-- Stability of Jellium in balls (the statement of package C14). -/
def Stable : Prop :=
  ∃ C : ℝ, ∀ {N : ℕ} (x : Pos N), Function.Injective x → -(C * N) ≤ jell (droplet N 1) x

/-- The droplet is bounded. -/
theorem isBounded_droplet (N : ℕ) : Bornology.IsBounded (droplet N 1) :=
  Metric.isBounded_ball

/-- The droplet is measurable. -/
theorem measurableSet_droplet (N : ℕ) : MeasurableSet (droplet N 1) :=
  Metric.isOpen_ball.measurableSet

/-- Almost every configuration has distinct particles. -/
theorem ae_inj (N : ℕ) : ∀ᵐ x : Pos N, Function.Injective x := by
  have h : ∀ j l : Fin N, ∀ᵐ x : Pos N, x j = x l → j = l := fun j l => by
    by_cases hjl : j = l
    · exact Filter.Eventually.of_forall fun _ _ => hjl
    · filter_upwards [compl_mem_ae_iff.2 (D69N.volume_electrons_coincide N hjl)] with x hx h
      exact absurd h hx
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (h j)] with x hx j l using hx j l

/-- The kinetic energy is nonnegative. -/
theorem kinS_nonneg {N : ℕ} (B : Finset (Fin N)) (ψ : Pos N → ℂ) : 0 ≤ kinS B ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- A test function is square integrable. -/
theorem integrable_sq {N : ℕ} {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ) :
    Integrable fun x => ‖ψ x‖ ^ 2 := by
  refine (hψ.1.continuous.norm.pow 2).integrable_of_hasCompactSupport ?_
  exact hψ.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

/-- The energy of a state is at least the stability bound. -/
theorem le_enS {q N : ℕ} {h C : ℝ}
    (hC : ∀ x : Pos N, Function.Injective x → -(C * N) ≤ jell (droplet N 1) x)
    {Ψ : (Fin N → Fin q) → Pos N → ℂ} (hΨ : QState Ψ) :
    -(C * N) ≤ enS h (jell (droplet N 1)) Ψ := by
  have h1 : ∀ s, -(C * N) * (∫ x, ‖Ψ s x‖ ^ 2) ≤ en h (jell (droplet N 1)) Finset.univ (Ψ s) := by
    intro s
    have hm : ∫ x, -(C * N) * ‖Ψ s x‖ ^ 2 ≤ ∫ x, jell (droplet N 1) x * ‖Ψ s x‖ ^ 2 := by
      refine integral_mono_ae ((integrable_sq (hΨ.smooth s)).const_mul _)
        (integrable_jell (measurableSet_droplet N) (isBounded_droplet N) (hΨ.smooth s)) ?_
      filter_upwards [ae_inj N] with x hx
      exact mul_le_mul_of_nonneg_right (hC x hx) (sq_nonneg _)
    rw [integral_const_mul] at hm
    have hk := mul_nonneg (sq_nonneg h) (kinS_nonneg Finset.univ (Ψ s))
    unfold en
    linarith
  have h2 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
  rw [← Finset.mul_sum, hΨ.mass, mul_one] at h2
  exact h2

/-- The wavefunction of a trial state is a state. -/
theorem qstate_of_trial {q N : ℕ} (Φ : Trial q N 1) : QState Φ.ψ :=
  ⟨Φ.smooth, Φ.antisymm, Φ.normalized⟩

/-- The energy of a trial state in the two notations. -/
theorem enS_trial {q N : ℕ} (h : ℝ) (Φ : Trial q N 1) :
    enS h (potential N 1) Φ.ψ = enS h (jell (droplet N 1)) Φ.ψ := by
  have e : potential N 1 = jell (droplet N 1) := funext (potential_eq_jell N)
  rw [e]

/-- A state supported in a compact part of the droplet is a trial state. -/
theorem exists_trial {q N : ℕ} {Ψ : (Fin N → Fin q) → Pos N → ℂ} (hΨ : QState Ψ) {T : Set E3}
    (hT : IsCompact T) (hT' : T ⊆ droplet N 1) (hs : InSet T Ψ) :
    ∃ Φ : Trial q N 1, Φ.ψ = Ψ := by
  refine ⟨⟨Ψ, hΨ.smooth, fun s => ?_, hΨ.antisymm, hΨ.mass⟩, rfl⟩
  have hc : IsClosed {x : Pos N | ∀ j, x j ∈ T} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => hT.isClosed.preimage (continuous_apply j)
  refine (closure_minimal (fun x hx => ?_) hc).trans fun x hx j => hT' (hx j)
  exact hs s x hx

/-- With stability the energies are bounded below. -/
theorem bddBelow_energies (hst : Stable) (q N : ℕ) (h : ℝ) :
    BddBelow (Set.range fun Φ : Trial q N 1 => enS h (potential N 1) Φ.ψ) := by
  obtain ⟨C, hC⟩ := hst
  refine ⟨-(C * N), ?_⟩
  rintro _ ⟨Φ, rfl⟩
  dsimp only
  rw [enS_trial]
  exact le_enS (fun x hx => hC x hx) (qstate_of_trial Φ)

/-- `E_{N,q}(h)` is bounded below by a multiple of `N`. -/
theorem le_gse (hst : Stable) : ∃ C : ℝ, ∀ (q N : ℕ) (h : ℝ), -(C * N) ≤ gse q N h := by
  obtain ⟨C, hC⟩ := hst
  refine ⟨max C 0, fun q N h => ?_⟩
  have h0 : 0 ≤ max C 0 * N := mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  refine Real.le_sInf ?_ (by linarith)
  rintro _ ⟨Φ, rfl⟩
  dsimp only
  rw [enS_trial]
  refine le_enS (fun x hx => le_trans ?_ (hC x hx)) (qstate_of_trial Φ)
  exact neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))

/-- A state supported inside the droplet bounds the ground state energy from above. -/
theorem gse_le (hst : Stable) {q N : ℕ} {h : ℝ} {Ψ : (Fin N → Fin q) → Pos N → ℂ}
    (hΨ : QState Ψ) {T : Set E3} (hT : IsCompact T) (hT' : T ⊆ droplet N 1) (hs : InSet T Ψ) :
    gse q N h ≤ enS h (jell (droplet N 1)) Ψ := by
  obtain ⟨Φ, rfl⟩ := exists_trial hΨ hT hT' hs
  rw [← enS_trial]
  exact csInf_le (bddBelow_energies hst q N h) ⟨Φ, rfl⟩

/-- A trial state lives in a smaller closed ball. -/
theorem exists_radius {q n : ℕ} (hn : 1 ≤ n) (Φ : Trial q n 1) :
    ∃ r < radius n 1, InSet (Metric.closedBall 0 r) Φ.ψ := by
  have hK : IsCompact (⋃ s, tsupport (Φ.ψ s)) := isCompact_iUnion fun s => (Φ.smooth s).2
  have hR : 0 < radius n 1 := radius_pos hn one_pos
  rcases (⋃ s, tsupport (Φ.ψ s)).eq_empty_or_nonempty with he | hne
  · refine ⟨0, hR, fun s x hx => ?_⟩
    have : x ∈ ⋃ s, tsupport (Φ.ψ s) := Set.mem_iUnion.2 ⟨s, subset_tsupport _ hx⟩
    rw [he] at this
    exact absurd this (Set.notMem_empty _)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hf : Continuous fun x : Pos n => Finset.univ.sup' Finset.univ_nonempty fun j => ‖x j‖ :=
      Continuous.finset_sup'_apply _ fun j _ => (continuous_apply j).norm
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
    refine ⟨Finset.univ.sup' Finset.univ_nonempty fun j => ‖y j‖, ?_, fun s x hx j => ?_⟩
    · obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hy
      refine (Finset.sup'_lt_iff _).2 fun j _ => ?_
      exact mem_ball_zero_iff.1 (Φ.support s hs j)
    · rw [mem_closedBall_zero_iff]
      refine le_trans ?_ (hmax (Set.mem_iUnion.2 ⟨s, subset_tsupport _ hx⟩))
      exact Finset.le_sup' (fun j => ‖x j‖) (Finset.mem_univ j)

/-- Near the ground state energy there is a state in a smaller closed ball. -/
theorem exists_near {q n : ℕ} (hn : 1 ≤ n) (h : ℝ)
    (hne : Nonempty (Trial q n 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ψ : (Fin n → Fin q) → Pos n → ℂ) (r : ℝ), QState Ψ ∧ r < radius n 1 ∧
      InSet (Metric.closedBall 0 r) Ψ ∧ enS h (jell (droplet n 1)) Ψ ≤ gse q n h + δ := by
  obtain ⟨_, ⟨Φ, rfl⟩, hΦ⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty fun Φ : Trial q n 1 => enS h (potential n 1) Φ.ψ)
    (show gse q n h < gse q n h + δ by linarith)
  obtain ⟨r, hr, hs⟩ := exists_radius hn Φ
  refine ⟨Φ.ψ, r, qstate_of_trial Φ, hr, hs, ?_⟩
  rw [← enS_trial]
  exact hΦ.le

end Results.DiluteGas.Limit
