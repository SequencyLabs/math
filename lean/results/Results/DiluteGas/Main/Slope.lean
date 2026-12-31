import Results.DiluteGas.Main.Envelope

/-! The slope of the harmonic envelope per particle at `h = 0` (package C20). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- `liminf` of the envelope per particle. -/
def envLim (a h : ℝ) : ℝ := liminf (fun N : ℕ => envelope a N h / N) atTop

/-- The hypotheses on the envelope used below. -/
structure EnvData (a h₀ C eCl : ℝ) : Prop where
  pos : 0 < h₀
  ne : ∀ N, 1 ≤ N → (sepConf a N).Nonempty
  upper : ∀ N : ℕ, 1 ≤ N → ∀ h, 0 < h → h ≤ h₀ → envelope a N h ≤ classicalEnergy N + C * N * h
  lim : Tendsto (fun N : ℕ => classicalEnergy N / N) atTop (𝓝 eCl)

variable {a h₀ C eCl h : ℝ}

/-- Eventually the envelope per particle lies above the classical energy per particle. -/
theorem EnvData.eventually_ge (D : EnvData a h₀ C eCl) (hh : 0 ≤ h) :
    ∀ᶠ N : ℕ in atTop, classicalEnergy N / N ≤ envelope a N h / N := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  have := classicalEnergy_le_envelope hh (D.ne N hN)
  gcongr

/-- Eventually the envelope per particle is at most the classical value plus `C h`. -/
theorem EnvData.eventually_le (D : EnvData a h₀ C eCl) (hh : 0 < h) (hle : h ≤ h₀) :
    ∀ᶠ N : ℕ in atTop, envelope a N h / N ≤ classicalEnergy N / N + C * h := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h1 := D.upper N hN h hh hle
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_add' _ _ _ hN'.ne', div_le_div_iff_of_pos_right hN']
  linarith [show C * h * N = C * N * h by ring]

theorem EnvData.bdd_ge (D : EnvData a h₀ C eCl) (hh : 0 ≤ h) :
    IsBoundedUnder (· ≥ ·) atTop fun N : ℕ => envelope a N h / N := by
  refine isBoundedUnder_of_eventually_ge (a := eCl - 1) ?_
  filter_upwards [D.eventually_ge hh, D.lim.eventually_const_le (sub_one_lt eCl)] with N h1 h2
  exact h2.trans h1

theorem EnvData.bdd_le (D : EnvData a h₀ C eCl) (hh : 0 < h) (hle : h ≤ h₀) :
    IsBoundedUnder (· ≤ ·) atTop fun N : ℕ => envelope a N h / N := by
  refine isBoundedUnder_of_eventually_le (a := eCl + 1 + C * h) ?_
  filter_upwards [D.eventually_le hh hle, D.lim.eventually_le_const (lt_add_one eCl)] with N h1 h2
  linarith

/-- Eventually the envelope per particle is above `envLim - δ`. -/
theorem EnvData.eventually_gt (D : EnvData a h₀ C eCl) (hh : 0 ≤ h) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, envLim a h - δ < envelope a N h / N :=
  eventually_lt_of_lt_liminf (sub_lt_self _ hδ) (D.bdd_ge hh)

/-- Infinitely often the envelope per particle is below `envLim + δ`. -/
theorem EnvData.frequently_lt (D : EnvData a h₀ C eCl) (hh : 0 < h) (hle : h ≤ h₀) {δ : ℝ}
    (hδ : 0 < δ) : ∃ᶠ N : ℕ in atTop, envelope a N h / N < envLim a h + δ :=
  frequently_lt_of_liminf_lt (D.bdd_le hh hle).isCoboundedUnder_ge (lt_add_of_pos_right _ hδ)

/-- `envLim` is at most `eCl + C h`. -/
theorem EnvData.envLim_le (D : EnvData a h₀ C eCl) (hh : 0 < h) (hle : h ≤ h₀) :
    envLim a h ≤ eCl + C * h := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := D.eventually_gt hh.le (half_pos hδ)
  have h2 := D.lim.eventually_le_const (lt_add_of_pos_right eCl (half_pos hδ))
  obtain ⟨N, p1, p2, p3⟩ := (h1.and (h2.and (D.eventually_le hh hle))).exists
  linarith

/-- Concavity passes to the limit: the slope `(envLim h - eCl)/h` does not increase in `h`. -/
theorem EnvData.slope_antitone (D : EnvData a h₀ C eCl) {h' : ℝ} (h'0 : 0 < h') (hh : h' ≤ h)
    (hle : h ≤ h₀) : (envLim a h - eCl) / h ≤ (envLim a h' - eCl) / h' := by
  have h0 : 0 < h := h'0.trans_le hh
  have l0 : 0 ≤ h' / h := by positivity
  have l1 : 0 ≤ 1 - h' / h := sub_nonneg.2 ((div_le_one h0).2 hh)
  have key : (1 - h' / h) * eCl + h' / h * envLim a h ≤ envLim a h' := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have p1 := D.frequently_lt h'0 (hh.trans hle) (half_pos hδ)
    have p2 := D.eventually_gt h0.le (half_pos hδ)
    have p3 := D.lim.eventually_const_le (sub_lt_self eCl (half_pos hδ))
    obtain ⟨N, q1, q2, q3, q4⟩ :=
      (p1.and_eventually (p2.and (p3.and (eventually_ge_atTop 1)))).exists
    have c := envelope_concave h'0 hh (D.ne N q4)
    have c' : (1 - h' / h) * (classicalEnergy N / N) + h' / h * (envelope a N h / N)
        ≤ envelope a N h' / N := by
      have := div_le_div_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) N)
      rwa [add_div, mul_div_assoc, mul_div_assoc] at this
    have e1 := mul_le_mul_of_nonneg_left q3 l1
    have e2 := mul_le_mul_of_nonneg_left q2.le l0
    linarith [show (1 - h' / h) * (eCl - δ / 2) + h' / h * (envLim a h - δ / 2)
      = (1 - h' / h) * eCl + h' / h * envLim a h - δ / 2 by ring]
  have e : (envLim a h - eCl) / h = (h' / h * (envLim a h - eCl)) / h' := by
    field_simp
  rw [e, div_le_div_iff_of_pos_right h'0]
  linarith [show (1 - h' / h) * eCl + h' / h * envLim a h
    = eCl + h' / h * (envLim a h - eCl) by ring]

/-- The slope `σ` of `envLim` at `0`: an upper bound at every `h`, and nearly attained for
small `h`. -/
theorem EnvData.exists_slope (D : EnvData a h₀ C eCl) :
    ∃ σ : ℝ, (∀ h, 0 < h → h ≤ h₀ → envLim a h ≤ eCl + σ * h) ∧
      ∀ ε > 0, ∃ h₁, 0 < h₁ ∧ h₁ ≤ h₀ ∧ ∀ h, 0 < h → h ≤ h₁ → eCl + (σ - ε) * h ≤ envLim a h := by
  set S : Set ℝ := (fun h => (envLim a h - eCl) / h) '' Set.Ioc 0 h₀ with hS
  have hne : S.Nonempty := (Set.nonempty_Ioc.2 D.pos).image _
  have hbdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have := D.envLim_le hh.1 hh.2
    rw [div_le_iff₀ hh.1]
    linarith
  refine ⟨sSup S, fun h hh hle => ?_, fun ε hε => ?_⟩
  · have := le_csSup hbdd (Set.mem_image_of_mem (fun h => (envLim a h - eCl) / h)
      (show h ∈ Set.Ioc 0 h₀ from ⟨hh, hle⟩))
    rw [div_le_iff₀ hh] at this
    linarith
  · obtain ⟨_, ⟨h₁, hh₁, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
    refine ⟨h₁, hh₁.1, hh₁.2, fun h hh hle => ?_⟩
    have := hlt.le.trans (D.slope_antitone hh hle hh₁.2)
    rw [le_div_iff₀ hh] at this
    linarith

end Results.DiluteGas
