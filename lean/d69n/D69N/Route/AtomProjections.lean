/-
D69N formalization, the route to `WitnessHartree`: node H5, atomic projections.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.AtomProjectionsPair

/-!
# Node H5: atomic projections

For `k = n + 1` electrons, `p_e F (x) = φ(x_e) ∫ φ(z) F(x with e ↦ z) dz` is the orthogonal
projection onto the hydrogenic orbital `φ = hyd` in the coordinate `e`
(`AtomProjectionsAux.lean`); the projections commute (`AtomProjectionsComm.lean`); the two
inequalities of the statement are `sum_proj_le` (abstract, `AtomProjectionsHilbert.lean`) and
`pair_bound` (here), the latter from `∫ |x_e - x_{e'}|² |p_e p_{e'} F|² = 6 ‖p_e p_{e'} F‖²`
(`AtomProjectionsPair.lean`) and the Coulomb uncertainty inequality of
`D69N/Foundations/CoulombWeak.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace D69N

variable {n : ℕ}

theorem amgm_pair (a b D s : ℝ) (hD : 0 < D) (hs : 0 < s) (hs2 : s * s = 6) :
    a * b ≤ s / 2 * (a ^ 2 / D) + D ^ 2 * b ^ 2 / 24 + b ^ 2 / 4 := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = a ^ 2 / D := ⟨_, rfl⟩
  rw [← hqdef]
  have hq : q * D = a ^ 2 := by rw [hqdef]; field_simp
  have hX : 0 ≤ (s * a - D * b) ^ 2 + s * D * b ^ 2 / 12 * (D - s) ^ 2 := by positivity
  have e : 2 * s * (D * (s / 2 * q + D ^ 2 * b ^ 2 / 24 + b ^ 2 / 4) - D * (a * b))
      = (s * a - D * b) ^ 2 + s * D * b ^ 2 / 12 * (D - s) ^ 2 := by
    linear_combination s ^ 2 * hq + (-s * D * b ^ 2 / 12 + D ^ 2 * b ^ 2 / 6) * hs2
  have h2 : 0 ≤ D * (s / 2 * q + D ^ 2 * b ^ 2 / 24 + b ^ 2 / 4) - D * (a * b) := by
    by_contra hneg
    nlinarith [mul_pos (mul_pos two_pos hs) (neg_pos.2 (not_le.1 hneg))]
  exact le_of_mul_le_mul_left (by linarith) hD

/-- Two distinct electrons are almost never at the same point. -/
theorem ae_ne_pair {e e' : Fin (n+1)} (hne : e ≠ e') : ∀ᵐ x : Pos (n+1), x e ≠ x e' := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := e') (y := e) hne.symm
  have h1 : ∀ᵐ q : Pos n × E3 ∂(volume.prod volume), q.2 ≠ q.1 j := by
    rw [Measure.ae_prod_iff_ae_ae]
    · exact Filter.Eventually.of_forall fun z =>
        (Set.countable_singleton (z j)).ae_notMem volume
    · exact (measurableSet_eq_fun measurable_snd
        ((measurable_pi_apply j).comp measurable_fst)).compl
  have h2 : ∀ᵐ p : E3 × Pos n ∂(volume.prod volume), p.1 ≠ p.2 j :=
    (Measure.measurePreserving_swap (μ := (volume : Measure E3))
      (ν := (volume : Measure (Pos n)))).quasiMeasurePreserving.ae h1
  have h3 := (hsplit e).quasiMeasurePreserving.ae h2
  filter_upwards [h3] with x hx
  rw [← hj]
  have : (msplit e x).1 = x e := by simp [msplit]
  simpa [this, msplit_snd, Fin.removeNth] using hx

/-- The Coulomb bound for the pair projection:
`‖p_e p_{e'} f‖² / √6 ≤ ∫ |f|² / |x_e - x_{e'}|`. -/
theorem pair_bound {e e' : Fin (n+1)} (hne : e ≠ e') (f : H1Fun (n+1)) :
    ‖pe e (pe e' (f.ψ_memLp.toLp f.ψ))‖ ^ 2 / Real.sqrt 6
      ≤ ∫ x, ‖f.ψ x‖ ^ 2 / ‖x e - x e'‖ := by
  set F := f.ψ_memLp.toLp f.ψ with hFdef
  have hF : ⇑F =ᵐ[volume] f.ψ := MemLp.coeFn_toLp _
  set u := pe e (pe e' F) with hu
  set N := ‖u‖ ^ 2 with hN
  set s := Real.sqrt 6 with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s * s = 6 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hI, -⟩ := coulomb_pair_le_of_hasWeakPartial f.ψ (f.grad e) e e' hne f.ψ_memLp
    (f.grad_memLp e) (f.weak e)
  obtain ⟨hWi, hW⟩ := weighted_pair hne F
  rw [← hu] at hWi hW
  have hu2 : Integrable (fun x => ‖u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hNint : ∫ x, ‖u x‖ ^ 2 = N := (norm_sq_Lp u).symm
  have hp := fun i : Fin (n+1) => pe_isStarProjection i
  have hinner := inner_proj_mul hp pe_commute e e' F
  rw [← hu, ← hN] at hinner
  have hRe : N = ∫ x, RCLike.re (inner ℂ (F x) (u x)) := by
    rw [integral_re (L2.integrable_inner F u)]
    have h := L2.inner_def (𝕜 := ℂ) F u
    rw [hinner] at h
    rw [← h]
    simp
  set R : Pos (n+1) → ℝ := fun x => s / 2 * (‖f.ψ x‖ ^ 2 / ‖x e - x e'‖)
    + ‖x e - x e'‖ ^ 2 * ‖u x‖ ^ 2 / 24 + ‖u x‖ ^ 2 / 4 with hR
  have hAi : Integrable (fun x : Pos (n+1) => s / 2 * (‖f.ψ x‖ ^ 2 / ‖x e - x e'‖)) volume :=
    hI.const_mul (s / 2)
  have hBi : Integrable (fun x : Pos (n+1) => ‖x e - x e'‖ ^ 2 * ‖u x‖ ^ 2 / 24) volume :=
    hWi.div_const 24
  have hCi : Integrable (fun x : Pos (n+1) => ‖u x‖ ^ 2 / 4) volume := hu2.div_const 4
  have hABi : Integrable (fun x : Pos (n+1) => s / 2 * (‖f.ψ x‖ ^ 2 / ‖x e - x e'‖)
      + ‖x e - x e'‖ ^ 2 * ‖u x‖ ^ 2 / 24) volume := hAi.add hBi
  have hRi : Integrable R volume := hABi.add hCi
  have hRint : ∫ x, R x = s / 2 * (∫ x, ‖f.ψ x‖ ^ 2 / ‖x e - x e'‖) + N / 2 := by
    have e1 := integral_add hABi hCi
    have e2 := integral_add hAi hBi
    have e3 : ∫ x : Pos (n+1), s / 2 * (‖f.ψ x‖ ^ 2 / ‖x e - x e'‖)
        = s / 2 * ∫ x, ‖f.ψ x‖ ^ 2 / ‖x e - x e'‖ := integral_const_mul _ _
    have e4 : ∫ x : Pos (n+1), ‖x e - x e'‖ ^ 2 * ‖u x‖ ^ 2 / 24 = 6 * N / 24 := by
      rw [integral_div, hW]
    have e5 : ∫ x : Pos (n+1), ‖u x‖ ^ 2 / 4 = N / 4 := by rw [integral_div, hNint]
    rw [hR]
    simp only []
    rw [e1, e2, e3, e4, e5]
    ring
  have hmono : N ≤ ∫ x, R x := by
    rw [hRe]
    refine integral_mono_ae (L2.integrable_inner F u).re hRi ?_
    filter_upwards [hF, ae_ne_pair hne] with x hx hne'
    have hD : 0 < ‖x e - x e'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    have h1 : RCLike.re (inner ℂ (F x) (u x)) ≤ ‖f.ψ x‖ * ‖u x‖ := by
      rw [← hx]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    exact h1.trans (amgm_pair _ _ _ s hD hs hs2)
  rw [hRint] at hmono
  rw [div_le_iff₀ hs]
  nlinarith

/-- **H5, atomic projections.**  On `L²((ℝ³)^k)` the operators `p_e = |φ⟩⟨φ|` in electron `e`
(`p_e F (x) = φ(x_e) ∫ φ(z) F(x with e ↦ z) dz`) are commuting orthogonal projections;
`⟨F, p_e p_{e'} F⟩ ≥ 0`; `∑_e ‖p_e F‖² ≤ ‖F‖² + ∑_{e<e'} ‖p_e p_{e'} F‖²`; and
`∫ |f|²/|x_e - x_{e'}| ≥ 6^{-1/2} ‖p_e p_{e'} f‖²` for `f ∈ H¹`, `e ≠ e'`. -/
theorem H5_AtomProjections_holds : H5_AtomProjections := by
  intro k
  cases k with
  | zero =>
    refine ⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun e => e.elim0,
      fun e => e.elim0, fun F => by simp, fun f e => e.elim0⟩
  | succ n =>
    have hp : ∀ i : Fin (n+1), IsStarProjection (pe i) := fun i => pe_isStarProjection i
    refine ⟨pe, hp, pe_commute, pe_apply_ae, ?_, ?_, ?_⟩
    · intro e e' F
      rw [inner_proj_mul hp pe_commute e e' F, Complex.ofReal_re]
      positivity
    · intro F
      exact sum_proj_le hp pe_commute Finset.univ F
    · intro f e e' hne
      exact pair_bound hne f

end D69N
