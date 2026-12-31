import Results.DiluteGas.Points.Prelim
import Results.DiluteGas.Lower
import Results.DiluteGas.Regions
import Results.DiluteGas.Replace
import Results.DiluteGas.Spins

/-! Package C12 "Points": states built from classical configurations of points
(`notes/C/PROOF-2.md`, Section 4). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- A configuration of distinct points gives a state. -/
theorem exists_state_of_points : ∃ C₂ > 0, ∀ {q M : ℕ} {S : Set E3} {x : Pos M} {s h δ : ℝ},
    1 ≤ q → Region S M → Roomy S → Function.Injective x → 0 < s → s ≤ 1 / 2000 → 0 ≤ h → 0 < δ →
    ∃ Ψ : (Fin M → Fin q) → Pos M → ℂ, QState Ψ ∧
      (∃ T, IsCompact T ∧ T ⊆ interior S ∧ InSet T Ψ) ∧
      enS h (jell S) Ψ ≤ jell S x + C₂ * (s ^ 2 + h ^ 2 / s ^ 2) * M + δ := by
  obtain ⟨C₂, hC, H⟩ := exists_replace
  refine ⟨C₂, hC, ?_⟩
  intro q M S x s h δ hq hR hS hx hs hs' hh hδ
  obtain ⟨Q, ψ, hP, he⟩ := exists_bumps hR.meas hR.bdd hx (b := 2 * s) (by positivity) hδ h
  obtain ⟨Q', ψ', hP', -, hF, he'⟩ := H (w := 0) (γ := 0) (F := Finset.univ) hR hS
    (fun _ => continuous_const) (fun _ _ => le_rfl) (by linarith) hs (by linarith) hh hP
    (by simp) (fun i _ t _ => .inl le_rfl)
  rw [Finset.empty_union] at hP' he'
  have hK : ∀ i, IsCompact (Q' i) := hP'.compact
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_qstate hq hP'.unit1 (fun i => (hK i).isClosed)
    (fun i j hij => Set.disjoint_left.2 fun u hu hv => by
      have := hP'.sep i (Finset.mem_univ _) j (Finset.mem_univ _) hij u hu u hv
      norm_num at this) hP'.supp
  refine ⟨Ψ, h1, ⟨⋃ i, Q' i, isCompact_iUnion hK, Set.iUnion_subset fun i => ?_, h2⟩, ?_⟩
  · obtain ⟨c, hc, hc'⟩ := hF i (Finset.mem_univ _)
    rwa [hc]
  · have e : extW S (0 : Fin M → E3 → ℝ) Finset.univ = jell S := by
      funext y; simp [extW]
    rw [e] at he'
    rw [h3 h (jell S) (jell_comp_perm S) (integrable_jell hR.meas hR.bdd hP'.unit1.test)]
    simp only [Pi.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at he'
    linarith

/-- `N` points of the ball of volume `N` can be taken `1/25` apart. -/
theorem sepConf_nonempty {a : ℝ} (ha : a ≤ 1 / 25) {N : ℕ} (hN : 1 ≤ N) :
    (sepConf a N).Nonempty := by
  obtain ⟨x, hx, hs⟩ := exists_separated hN N le_rfl
  refine ⟨x, ⟨fun i j hij => ?_, fun i => (mem_ball_zero_iff.1 (hx i)).le⟩,
    fun i j hij => ha.trans (hs i j hij)⟩
  by_contra hne
  have := hs i j hne
  rw [hij, sub_self, norm_zero] at this
  norm_num at this

/-- A state inside the ball bounds the ground state energy from above. -/
theorem gse_le_of_state {q N : ℕ} {h : ℝ} (hN : 1 ≤ N) {Ψ : (Fin N → Fin q) → Pos N → ℂ}
    (hΨ : QState Ψ) {T : Set E3} (hT : IsCompact T) (hT' : T ⊆ droplet N 1) (hs : InSet T Ψ) :
    gse q N h ≤ enS h (jell (droplet N 1)) Ψ := by
  have hsub : ∀ s, tsupport (Ψ s) ⊆ {x | ∀ j, x j ∈ droplet N 1} := fun s => by
    have hc : IsClosed {x : Pos N | ∀ j, x j ∈ T} := by
      have e : {x : Pos N | ∀ j, x j ∈ T} = Set.univ.pi fun _ => T := by
        ext x; simp
      rw [e]
      exact isClosed_set_pi fun _ _ => hT.isClosed
    exact (closure_minimal (fun x hx => hs s x hx) hc).trans fun x hx j => hT' (hx j)
  let Φ : Trial q N 1 := ⟨Ψ, hΨ.smooth, hsub, hΨ.antisymm, hΨ.mass⟩
  have e : (jell (droplet N 1) : Pos N → ℝ) = potential N 1 :=
    funext fun x => (potential_eq_jell N x).symm
  rw [e]
  exact csInf_le (bddBelow_enS_potential q N h) ⟨Φ, rfl⟩

/-- The ground state energy is at most the classical energy plus `C N h`. -/
theorem gse_le_classical : ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ q N : ℕ, 1 ≤ q → 1 ≤ N → ∀ h, 0 < h → h ≤ h₀ →
    gse q N h ≤ classicalEnergy N + C * N * h := by
  obtain ⟨C₂, hC, H⟩ := exists_state_of_points
  refine ⟨2 * C₂, (1 / 2000) ^ 2, by norm_num, fun q N hq hN h hh hle => ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, -, hx'⟩ :=
    (isGLB_classicalEnergy N).exists_between (b := classicalEnergy N + δ / 2) (by linarith)
  obtain ⟨Ψ, h1, ⟨T, hT, hT', hs⟩, h3⟩ := H (δ := δ / 2) (s := √h) hq (region_droplet N)
    (roomy_droplet hN) hx.1 (Real.sqrt_pos.2 hh) (Real.sqrt_le_iff.2 ⟨by norm_num, hle⟩) hh.le
    (by positivity)
  have h4 := gse_le_of_state (h := h) hN h1 hT (hT'.trans interior_subset) hs
  rw [← potential_eq_jell, Real.sq_sqrt hh.le,
    show h ^ 2 / h = h by rw [sq, mul_div_assoc, div_self hh.ne', mul_one]] at h3
  linarith [show C₂ * (h + h) * (N : ℝ) = 2 * C₂ * N * h by ring]

/-- The envelope is at most the classical energy plus `C N h`. -/
theorem envelope_le_classical : ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ a, 0 < a → a ≤ 1 / 25 → ∀ N : ℕ, 1 ≤ N →
    ∀ h, 0 < h → h ≤ h₀ → envelope a N h ≤ classicalEnergy N + C * N * h := by
  obtain ⟨C, h₀, h0, H⟩ := lower_bound
  obtain ⟨C', h₀', h0', H'⟩ := gse_le_classical
  refine ⟨max C 0 + C', min 1 (min h₀ h₀'), by positivity, fun a ha ha' N hN h hh hle => ?_⟩
  have h1 := H a ha ha' 1 N le_rfl hN h hh (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 := H' 1 N le_rfl hN h hh (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h3 : h ^ (6 / 5 : ℝ) ≤ h := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh (hle.trans (min_le_left _ _))
      (show (1 : ℝ) ≤ 6 / 5 by norm_num)
  have h4 : 0 ≤ h ^ (6 / 5 : ℝ) := by positivity
  have hN' : (0 : ℝ) ≤ N := N.cast_nonneg
  have h5 : C * N * h ^ (6 / 5 : ℝ) ≤ max C 0 * N * h :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hN') h4).trans
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_max_right C 0) hN'))
  linarith [show (max C 0 + C') * N * h = max C 0 * N * h + C' * N * h by ring]

end Results.DiluteGas
