/-
Kinetic energy at prescribed density: finite families of patches.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Sanity.Constants
public import Kinetic.Upper.Response

/-!
# Families of patches (`notes/proof/UPPER.md`, (E1), Lemma U6, Definition U7, Lemma U8)

**The Fermi sea.**  `seaN d s = |{h < s}|` and `seaE d s = ∫_{h < s} |ξ|²` are `𝗇(s)`, `𝖾(s)`;
`constR0 d = 𝗇(0)`, `nu d = 𝗇'(0)`, `kinK d = K₀`, `volBall d = v_d`.  (E1) is `seaN_eq`, `seaE_eq`,
`kinK_mul_seaN_rpow`; the link with the frozen statement is `tfConst_eq_kinK`.  Both functions are
monotone on `ℝ` (`monotone_seaN`, `monotone_seaE`), hence measurable.

**The family of thickness `ϑ`.**  `dirs d` is the finite set `𝒞` of directions; `famJ ϑ`, `famB n`,
`famDen ϑ`, `famPhi ϑ n`, `famT ϑ`, `famOm ϑ` are `J`, `b_n`, `𝖡`, `φ_n^ϑ`, `𝖳_ϑ`, `ω_ϑ`.  The
hypothesis on `ϑ` is `IsThick d ϑ`: `0 < ϑ ≤ 1/8` and `ϑ ≤ b`.  `famSym ϑ n` and `famSymL ϑ n l` are
the Schwartz functions `φ_n^ϑ` and `ξ_l φ_n^ϑ`.

**Density and energy density**: `famD ϑ u x`, `famE ϑ u x` with its parts `famEl ϑ u l x` in the
directions `l` (`sum_famEl`), the kernel `famL ϑ z`, the nonlinear rest `famN ϑ u x` (U7, (E5)),
and the constants `famM d ϑ`, `famG d ϑ`, `famC d ϑ`, `famCD d ϑ` of U8, given by formulas.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal ContDiff InnerProductSpace ComplexConjugate SchwartzMap

namespace Kinetic

/-! ## The Fermi sea: (E1) -/

section Sea

/-- `v_d`, the volume of the unit ball. -/
def volBall (d : ℕ) : ℝ := volume.real (Metric.ball (0 : Pos d) 1)

/-- `K₀ = d/(d+2) v_d^{-2/d}`; so `tfConst d = 4π² K₀`. -/
def kinK (d : ℕ) : ℝ := (d : ℝ) / (d + 2) * volBall d ^ (-(2 / (d : ℝ)))

/-- `𝗇(s) = |{h < s}|`. -/
def seaN (d : ℕ) (s : ℝ) : ℝ := volume.real {ξ : Pos d | levelH d ξ < s}

/-- `𝖾(s) = ∫_{h < s} |ξ|² dξ`. -/
def seaE (d : ℕ) (s : ℝ) : ℝ := ∫ ξ in {ξ : Pos d | levelH d ξ < s}, ‖ξ‖ ^ 2

/-- `R₀ = 𝗇(0) = v_d Λ^d`. -/
def constR0 (d : ℕ) : ℝ := volBall d * fermiLam d ^ d

/-- `ν = 𝗇'(0) = (d/2) v_d Λ^{d-1}`. -/
def nu (d : ℕ) : ℝ := (d : ℝ) / 2 * volBall d * fermiLam d ^ (d - 1)

variable {d : ℕ}

theorem volBall_pos (d : ℕ) : 0 < volBall d := ball_pos d

theorem constR0_pos (d : ℕ) : 0 < constR0 d :=
  mul_pos (volBall_pos d) (pow_pos (fermiLam_pos d) _)

theorem nu_pos (hd : 1 ≤ d) : 0 < nu d := by
  have h1 := volBall_pos d
  have h2 := fermiLam_pos d
  have h3 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold nu
  positivity

theorem kinK_nonneg (d : ℕ) : 0 ≤ kinK d := by
  have h1 := volBall_pos d
  unfold kinK
  positivity

theorem tfConst_eq_kinK (d : ℕ) : tfConst d = (2 * π) ^ 2 * kinK d := by
  simp only [tfConst, kinK, volBall]
  ring

/-- `Λ² + Λ s > 0` for `|s| ≤ b`. -/
theorem fermi_level_pos {s : ℝ} (hs : |s| ≤ potB d) : 0 < fermiLam d ^ 2 + fermiLam d * s := by
  have h1 := one_le_fermiLam d
  have h2 := potB_le_half d
  have h3 := (abs_le.1 hs).1
  nlinarith

/-- `{h < s}` has finite volume, for every real `s`. -/
theorem volume_levelH_lt_ne_top (d : ℕ) (s : ℝ) : volume {ξ : Pos d | levelH d ξ < s} ≠ ⊤ := by
  have h0 := fermiLam_pos d
  refine ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : Pos d))
    (r := fermiLam d ^ 2 + fermiLam d * |s| + 1)).ne (measure_mono fun ξ hξ => ?_)
  rw [mem_ofPred_eq, levelH, div_lt_iff₀ h0] at hξ
  rw [mem_ball_zero_iff]
  nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ, mul_le_mul_of_nonneg_left (le_abs_self s) h0.le]

/-- `|ξ|²` is integrable on `{h < s}`, for every real `s`. -/
theorem integrableOn_levelH_lt (d : ℕ) (s : ℝ) :
    IntegrableOn (fun ξ : Pos d => ‖ξ‖ ^ 2) {ξ | levelH d ξ < s} := by
  have h0 := fermiLam_pos d
  refine Measure.integrableOn_of_bounded (M := fermiLam d ^ 2 + fermiLam d * |s|)
    (volume_levelH_lt_ne_top d s) (by fun_prop) ?_
  refine (ae_restrict_iff' (measurable_levelH measurableSet_Iio)).2 (.of_forall fun ξ hξ => ?_)
  change levelH d ξ < s at hξ
  rw [levelH, div_lt_iff₀ h0] at hξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self s) h0.le]

/-- `𝗇` is monotone on `ℝ`. -/
theorem monotone_seaN (d : ℕ) : Monotone (seaN d) := fun s s' h =>
  measureReal_mono (fun ξ (hξ : levelH d ξ < s) => hξ.trans_le h) (volume_levelH_lt_ne_top d s')

/-- `𝖾` is monotone on `ℝ`. -/
theorem monotone_seaE (d : ℕ) : Monotone (seaE d) := fun _ s' h =>
  setIntegral_mono_set (integrableOn_levelH_lt d s') (.of_forall fun _ => sq_nonneg _)
    (ae_of_all _ fun ξ (hξ : levelH d ξ < _) => hξ.trans_le h)

theorem measurable_seaN (d : ℕ) : Measurable (seaN d) := (monotone_seaN d).measurable

theorem measurable_seaE (d : ℕ) : Measurable (seaE d) := (monotone_seaE d).measurable

theorem seaN_nonneg (d : ℕ) (s : ℝ) : 0 ≤ seaN d s := measureReal_nonneg

theorem seaE_nonneg (d : ℕ) (s : ℝ) : 0 ≤ seaE d s := integral_nonneg fun _ => sq_nonneg _

/-- `{h < s}` is the ball of radius `(Λ² + Λ s)^{1/2}`. -/
theorem setOf_levelH_lt {s : ℝ} (hs : |s| ≤ potB d) : {ξ : Pos d | levelH d ξ < s} =
    Metric.ball 0 (√(fermiLam d ^ 2 + fermiLam d * s)) := by
  have h0 := fermiLam_pos d
  have h1 := fermi_level_pos hs
  ext ξ
  rw [mem_ofPred_eq, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), levelH, div_lt_iff₀ h0]
  constructor <;> intro h <;> linarith

/-- **(E1)**: `𝗇(s) = v_d (Λ² + Λ s)^{d/2}` for `|s| ≤ b`. -/
theorem seaN_eq {s : ℝ} (hs : |s| ≤ potB d) :
    seaN d s = volBall d * (fermiLam d ^ 2 + fermiLam d * s) ^ ((d : ℝ) / 2) := by
  have h1 := fermi_level_pos hs
  rw [seaN, setOf_levelH_lt hs, measureReal_def,
    Measure.addHaar_ball_of_pos _ _ (Real.sqrt_pos.2 h1), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def, volBall, mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul h1.le, one_div_mul_eq_div]

theorem seaN_pos {s : ℝ} (hs : |s| ≤ potB d) : 0 < seaN d s := by
  rw [seaN_eq hs]
  exact mul_pos (volBall_pos d) (Real.rpow_pos_of_pos (fermi_level_pos hs) _)

/-- **(E1)**: `𝖾(s) = K₀ 𝗇(s)^{1+2/d}` for `|s| ≤ b`.  Proof: `fermi_ball`. -/
theorem seaE_eq (hd : 1 ≤ d) {s : ℝ} (hs : |s| ≤ potB d) :
    seaE d s = kinK d * seaN d s ^ (1 + 2 / (d : ℝ)) := by
  have h1 := Real.sqrt_pos.2 (fermi_level_pos hs)
  have h := fermi_ball hd h1
  rw [← setOf_levelH_lt hs, tfConst_eq_kinK, mul_assoc] at h
  simp only [mul_pow] at h
  rw [integral_const_mul] at h
  exact mul_left_cancel₀ (by positivity) h

/-- **(E1)**: `K₀ (1 + 2/d) 𝗇(s)^{2/d} = Λ² + Λ s` for `|s| ≤ b`. -/
theorem kinK_mul_seaN_rpow (hd : 1 ≤ d) {s : ℝ} (hs : |s| ≤ potB d) :
    kinK d * ((1 + 2 / (d : ℝ)) * seaN d s ^ (2 / (d : ℝ))) =
      fermiLam d ^ 2 + fermiLam d * s := by
  have h1 := fermi_level_pos hs
  have h2 := volBall_pos d
  have h3 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [seaN_eq hs, Real.mul_rpow h2.le (Real.rpow_nonneg h1.le _), ← Real.rpow_mul h1.le,
    div_mul_div_cancel₀ two_ne_zero, div_self h3.ne', Real.rpow_one, kinK, Real.rpow_neg h2.le]
  have h4 := Real.rpow_pos_of_pos h2 (2 / (d : ℝ))
  field_simp

theorem abs_zero_le_potB' (d : ℕ) : |(0 : ℝ)| ≤ potB d := by simpa using (potB_pos d).le

theorem seaN_zero (d : ℕ) : seaN d 0 = constR0 d := by
  rw [seaN_eq (abs_zero_le_potB' d), mul_zero, add_zero, constR0, ← Real.rpow_natCast,
    ← Real.rpow_mul (fermiLam_pos d).le, ← Real.rpow_natCast]
  congr 2
  push_cast
  ring

/-- `ν` is the derivative of `𝗇` at `0`. -/
theorem hasDerivAt_seaN (hd : 1 ≤ d) : HasDerivAt (seaN d) (nu d) 0 := by
  have h0 := fermiLam_pos d
  have hb := potB_pos d
  have h1 : HasDerivAt (fun s : ℝ => fermiLam d ^ 2 + fermiLam d * s) (fermiLam d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (fermiLam d)).const_add (fermiLam d ^ 2)
  have h2 := (h1.rpow_const (p := (d : ℝ) / 2) (.inl (by positivity))).const_mul (volBall d)
  have h3 : nu d = volBall d * (fermiLam d * ((d : ℝ) / 2) *
      (fermiLam d ^ 2 + fermiLam d * 0) ^ ((d : ℝ) / 2 - 1)) := by
    have h4 : (fermiLam d ^ 2 + fermiLam d * 0) ^ ((d : ℝ) / 2 - 1) * fermiLam d =
        fermiLam d ^ (d - 1) := by
      rw [mul_zero, add_zero, ← Real.rpow_natCast, ← Real.rpow_mul h0.le,
        ← Real.rpow_add_one h0.ne', ← Real.rpow_natCast, Nat.cast_sub hd]
      congr 1
      push_cast
      ring
    rw [nu, ← h4]
    ring
  rw [h3]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hb) hb] with s hs
  exact seaN_eq (abs_le.2 hs)

end Sea

/-! ## The directions and the cutoffs -/

section Family

variable {d : ℕ}

/-- The unit sphere is covered by finitely many small caps. -/
theorem exists_dirs (d : ℕ) : ∃ s : Finset (Pos d), (∀ n ∈ s, ‖n‖ = 1) ∧
    ∀ e : Pos d, ‖e‖ = 1 → ∃ n ∈ s, ‖e - n‖ < 1 / (4 * fermiLam d) := by
  have h0 : 0 < 1 / (4 * fermiLam d) := by
    have := fermiLam_pos d
    positivity
  obtain ⟨t, ht, hf, hc⟩ :=
    (isCompact_sphere (0 : Pos d) 1).finite_cover_balls h0
  refine ⟨hf.toFinset, fun n hn => ?_, fun e he => ?_⟩
  · simpa using ht (hf.mem_toFinset.1 hn)
  · have h1 := hc (by simpa using he : e ∈ Metric.sphere (0 : Pos d) 1)
    simp only [mem_iUnion, exists_prop] at h1
    obtain ⟨n, hn, h2⟩ := h1
    exact ⟨n, hf.mem_toFinset.2 hn, by rwa [mem_ball_iff_norm] at h2⟩

/-- The finite set `𝒞` of directions. -/
def dirs (d : ℕ) : Finset (Pos d) := (exists_dirs d).choose

theorem norm_eq_one_of_mem_dirs {n : Pos d} (h : n ∈ dirs d) : ‖n‖ = 1 :=
  (exists_dirs d).choose_spec.1 n h

theorem exists_mem_dirs {e : Pos d} (h : ‖e‖ = 1) :
    ∃ n ∈ dirs d, ‖e - n‖ < 1 / (4 * fermiLam d) :=
  (exists_dirs d).choose_spec.2 e h

/-- `ϑ` is an admissible thickness: `0 < ϑ ≤ 1/8` and `ϑ ≤ b`. -/
structure IsThick (d : ℕ) (ϑ : ℝ) : Prop where
  pos : 0 < ϑ
  le_eighth : ϑ ≤ 1 / 8
  le_potB : ϑ ≤ potB d

/-- `b_n(ξ)`: smooth, `1` for `|ξ - Λ n| ≤ 1/2`, `0` for `|ξ - Λ n| ≥ 1`. -/
def famB (n ξ : Pos d) : ℝ := cutS ((2 : ℝ) • (ξ - fermiLam d • n))

/-- `J(ξ)`: smooth, `1` for `|h| ≤ ϑ`, `0` for `|h| ≥ 2ϑ`. -/
def famJ (ϑ : ℝ) (ξ : Pos d) : ℝ := cutS (levelH d ξ / ϑ)

/-- `𝖡 = ∑ b_n² + (1 - J)²`. -/
def famDen (ϑ : ℝ) (ξ : Pos d) : ℝ := ∑ n ∈ dirs d, famB n ξ ^ 2 + (1 - famJ ϑ ξ) ^ 2

/-- `φ_n^ϑ = J b_n 𝖡^{-1/2}`. -/
def famPhi (ϑ : ℝ) (n ξ : Pos d) : ℝ := famJ ϑ ξ * famB n ξ / √(famDen ϑ ξ)

/-- `𝖳_ϑ = ∑ (φ_n^ϑ)²`. -/
def famT (ϑ : ℝ) (ξ : Pos d) : ℝ := ∑ n ∈ dirs d, famPhi ϑ n ξ ^ 2

/-- `ω_ϑ = 1_{h < 0} (1 - 𝖳_ϑ)`. -/
def famOm (ϑ : ℝ) (ξ : Pos d) : ℝ := (if levelH d ξ < 0 then 1 else 0) * (1 - famT ϑ ξ)

/-- `φ_n^ϑ` as a Schwartz function. -/
def famSym (ϑ : ℝ) (n : Pos d) : 𝓢(Pos d, ℂ) := toTest (famPhi ϑ n)

/-- `ξ_l φ_n^ϑ` as a Schwartz function. -/
def famSymL (ϑ : ℝ) (n : Pos d) (l : Fin d) : 𝓢(Pos d, ℂ) :=
  toTest fun ξ => ξ l * famPhi ϑ n ξ

theorem famB_nonneg (n ξ : Pos d) : 0 ≤ famB n ξ := cutS_nonneg _

theorem famB_le_one (n ξ : Pos d) : famB n ξ ≤ 1 := cutS_le_one _

theorem famB_eq_one {n ξ : Pos d} (h : ‖ξ - fermiLam d • n‖ ≤ 1 / 2) : famB n ξ = 1 := by
  refine cutS_eq_one ?_
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith

theorem famB_eq_zero {n ξ : Pos d} (h : 1 ≤ ‖ξ - fermiLam d • n‖) : famB n ξ = 0 := by
  refine cutS_eq_zero ?_
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith

theorem famJ_nonneg (ϑ : ℝ) (ξ : Pos d) : 0 ≤ famJ ϑ ξ := cutS_nonneg _

theorem famJ_le_one (ϑ : ℝ) (ξ : Pos d) : famJ ϑ ξ ≤ 1 := cutS_le_one _

theorem famJ_eq_one {ϑ : ℝ} (hϑ : 0 < ϑ) {ξ : Pos d} (h : |levelH d ξ| ≤ ϑ) : famJ ϑ ξ = 1 := by
  refine cutS_eq_one ?_
  rwa [Real.norm_eq_abs, abs_div, abs_of_pos hϑ, div_le_one hϑ]

theorem famJ_eq_zero {ϑ : ℝ} (hϑ : 0 < ϑ) {ξ : Pos d} (h : 2 * ϑ ≤ |levelH d ξ|) :
    famJ ϑ ξ = 0 := by
  refine cutS_eq_zero ?_
  rwa [Real.norm_eq_abs, abs_div, abs_of_pos hϑ, le_div_iff₀ hϑ]

/-! ## Lemma U6 -/

/-- The algebra of one family at one point: `B2 = ∑ b_n²`, `J` the energy cutoff, `h` the level,
`T = J² B2/(B2 + (1-J)²)`, `w = 1_{h<0} (1 - T)`. -/
theorem family_algebra {B2 J h ϑ s : ℝ} (hB : 0 ≤ B2) (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    (h1 : |h| ≤ ϑ → J = 1) (h2 : 2 * ϑ ≤ |h| → J = 0) (h3 : |h| < 2 * ϑ → 1 ≤ B2)
    (hϑ : 0 < ϑ) (hs : |s| ≤ ϑ) :
    let T := J ^ 2 * B2 / (B2 + (1 - J) ^ 2)
    let w := (if h < 0 then 1 else 0) * (1 - T)
    1 ≤ B2 + (1 - J) ^ 2 ∧ 0 ≤ T ∧ T ≤ 1 ∧ 0 ≤ w ∧ w + T ≤ 1 ∧ (2 * ϑ ≤ h → w = 0 ∧ T = 0) ∧
      (h ≤ -(2 * ϑ) → w = 1 ∧ T = 0) ∧
        w + T * (if h < s then 1 else 0) = if h < s then 1 else 0 := by
  intro T w
  have hD : 1 ≤ B2 + (1 - J) ^ 2 := by
    rcases lt_or_ge |h| (2 * ϑ) with h4 | h4
    · nlinarith [h3 h4, sq_nonneg (1 - J)]
    · rw [h2 h4]; nlinarith
  have hD0 : 0 < B2 + (1 - J) ^ 2 := by linarith
  have hT0 : 0 ≤ T := by positivity
  have hT1 : T ≤ 1 := by
    rw [div_le_one hD0]
    have : J ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - J)]
  have hw0 : 0 ≤ w := by
    refine mul_nonneg ?_ (by linarith); split_ifs <;> norm_num
  have hs' := abs_le.1 hs
  have hTJ : J = 1 → T = 1 := by
    intro hJ
    have : B2 ≠ 0 := by rw [hJ] at hD0; simp at hD0; exact hD0.ne'
    simp [T, hJ, this]
  have hT00 : J = 0 → T = 0 := fun hJ => by simp [T, hJ]
  refine ⟨hD, hT0, hT1, hw0, ?_, ?_, ?_, ?_⟩
  · simp only [w]; split_ifs <;> linarith
  · intro h4
    have h5 : T = 0 := hT00 (h2 (h4.trans (le_abs_self h)))
    have h6 : ¬ h < 0 := by linarith
    simp [w, h5, h6]
  · intro h4
    have h5 : T = 0 := hT00 (h2 (by rw [abs_of_nonpos (by linarith)]; linarith))
    have h6 : h < 0 := by linarith
    simp [w, h5, h6]
  · rcases le_or_gt |h| ϑ with h4 | h4
    · have h5 := hTJ (h1 h4)
      simp [w, h5]
    · rcases lt_abs.1 h4 with h5 | h5
      · have h6 : ¬ h < 0 := by linarith
        have h7 : ¬ h < s := by linarith
        simp [w, h6, h7]
      · have h6 : h < 0 := by linarith
        have h7 : h < s := by linarith
        simp [w, h6, h7]

/-- **The covering**: where `|h| < 1/4`, `∑ b_n² ≥ 1`, because some `b_n` is `1`. -/
theorem one_le_sum_famB {ξ : Pos d} (h : |levelH d ξ| < 1 / 4) :
    1 ≤ ∑ n ∈ dirs d, famB n ξ ^ 2 := by
  have h0 := fermiLam_pos d
  have h0' := one_le_fermiLam d
  have h1 : |‖ξ‖ - fermiLam d| ≤ |levelH d ξ| := by
    have e : levelH d ξ = (‖ξ‖ - fermiLam d) * ((‖ξ‖ + fermiLam d) / fermiLam d) := by
      rw [levelH]; ring
    rw [e, abs_mul]
    refine le_mul_of_one_le_right (abs_nonneg _) (le_trans ?_ (le_abs_self _))
    rw [one_le_div h0]
    linarith [norm_nonneg ξ]
  have h2 : 0 < ‖ξ‖ := by
    have := (abs_le.1 h1).1
    have := h1.trans_lt h
    have := (abs_lt.1 this).1
    linarith
  obtain ⟨n, hn, hn2⟩ := exists_mem_dirs (d := d) (e := ‖ξ‖⁻¹ • ξ)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne'])
  have h3 : ‖ξ - fermiLam d • n‖ ≤ 1 / 2 := by
    have e : ξ - fermiLam d • n =
        (‖ξ‖ - fermiLam d) • (‖ξ‖⁻¹ • ξ) + fermiLam d • (‖ξ‖⁻¹ • ξ - n) := by
      rw [sub_smul, smul_sub, smul_smul ‖ξ‖, mul_inv_cancel₀ h2.ne', one_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne', mul_one,
      Real.norm_eq_abs, Real.norm_of_nonneg h0.le]
    have h4 : fermiLam d * ‖‖ξ‖⁻¹ • ξ - n‖ ≤ 1 / 4 := by
      calc _ ≤ fermiLam d * (1 / (4 * fermiLam d)) := by gcongr
        _ = 1 / 4 := by field_simp
    linarith
  calc (1 : ℝ) = famB n ξ ^ 2 := by rw [famB_eq_one h3, one_pow]
    _ ≤ _ := Finset.single_le_sum (f := fun n => famB n ξ ^ 2) (fun i _ => sq_nonneg _) hn

/-- `𝖳_ϑ = J² ∑ b_n² / 𝖡`. -/
theorem famT_eq (ϑ : ℝ) (ξ : Pos d) : famT ϑ ξ =
    famJ ϑ ξ ^ 2 * (∑ n ∈ dirs d, famB n ξ ^ 2) /
      (∑ n ∈ dirs d, famB n ξ ^ 2 + (1 - famJ ϑ ξ) ^ 2) := by
  have h : 0 ≤ famDen ϑ ξ :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  simp only [famT, famPhi, div_pow, mul_pow, Real.sq_sqrt h]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  rfl

variable {ϑ : ℝ}

/-- `family_algebra` for the family. -/
theorem famOm_famT_props (h : IsThick d ϑ) {s : ℝ} (hs : |s| ≤ ϑ) (ξ : Pos d) :
    1 ≤ famDen ϑ ξ ∧ 0 ≤ famT ϑ ξ ∧ famT ϑ ξ ≤ 1 ∧ 0 ≤ famOm ϑ ξ ∧ famOm ϑ ξ + famT ϑ ξ ≤ 1 ∧
      (2 * ϑ ≤ levelH d ξ → famOm ϑ ξ = 0 ∧ famT ϑ ξ = 0) ∧
      (levelH d ξ ≤ -(2 * ϑ) → famOm ϑ ξ = 1 ∧ famT ϑ ξ = 0) ∧
      famOm ϑ ξ + famT ϑ ξ * (if levelH d ξ < s then 1 else 0) =
        if levelH d ξ < s then 1 else 0 := by
  have h1 := family_algebra (B2 := ∑ n ∈ dirs d, famB n ξ ^ 2) (J := famJ ϑ ξ)
    (h := levelH d ξ) (ϑ := ϑ) (s := s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (famJ_nonneg _ _) (famJ_le_one _ _) (famJ_eq_one h.pos) (famJ_eq_zero h.pos)
    (fun h2 => one_le_sum_famB (h2.trans_le (by linarith [h.le_eighth]))) h.pos hs
  simp only [← famT_eq] at h1
  exact h1

theorem one_le_famDen (h : IsThick d ϑ) (ξ : Pos d) : 1 ≤ famDen ϑ ξ :=
  (famOm_famT_props h (abs_zero.trans_le h.pos.le) ξ).1

theorem famT_nonneg (ϑ : ℝ) (ξ : Pos d) : 0 ≤ famT ϑ ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem famOm_nonneg (h : IsThick d ϑ) (ξ : Pos d) : 0 ≤ famOm ϑ ξ :=
  (famOm_famT_props h (abs_zero.trans_le h.pos.le) ξ).2.2.2.1

theorem famOm_add_famT_le_one (h : IsThick d ϑ) (ξ : Pos d) : famOm ϑ ξ + famT ϑ ξ ≤ 1 :=
  (famOm_famT_props h (abs_zero.trans_le h.pos.le) ξ).2.2.2.2.1

theorem famOm_le_one (h : IsThick d ϑ) (ξ : Pos d) : famOm ϑ ξ ≤ 1 := by
  linarith [famOm_add_famT_le_one h ξ, famT_nonneg ϑ ξ]

/-- **U6 (b)**: the family lives on `h < 2ϑ`. -/
theorem famOm_famT_eq_zero (h : IsThick d ϑ) {ξ : Pos d} (hξ : 2 * ϑ ≤ levelH d ξ) :
    famOm ϑ ξ = 0 ∧ famT ϑ ξ = 0 :=
  (famOm_famT_props h (abs_zero.trans_le h.pos.le) ξ).2.2.2.2.2.1 hξ

/-- **U6 (c)**: deep inside the sea only `ω` counts. -/
theorem famOm_famT_inside (h : IsThick d ϑ) {ξ : Pos d} (hξ : levelH d ξ ≤ -(2 * ϑ)) :
    famOm ϑ ξ = 1 ∧ famT ϑ ξ = 0 :=
  (famOm_famT_props h (abs_zero.trans_le h.pos.le) ξ).2.2.2.2.2.2.1 hξ

/-- **U6 (d)**: `ω + 𝖳 1_{h < s} = 1_{h < s}` for `|s| ≤ ϑ`. -/
theorem famOm_add_famT_mul (h : IsThick d ϑ) {s : ℝ} (hs : |s| ≤ ϑ) (ξ : Pos d) :
    famOm ϑ ξ + famT ϑ ξ * (if levelH d ξ < s then 1 else 0) =
      if levelH d ξ < s then 1 else 0 := (famOm_famT_props h hs ξ).2.2.2.2.2.2.2

theorem famPhi_nonneg (ϑ : ℝ) (n ξ : Pos d) : 0 ≤ famPhi ϑ n ξ :=
  div_nonneg (mul_nonneg (famJ_nonneg _ _) (famB_nonneg _ _)) (Real.sqrt_nonneg _)

theorem famPhi_eq_zero (ϑ : ℝ) {n ξ : Pos d} (h : 1 ≤ ‖ξ - fermiLam d • n‖) :
    famPhi ϑ n ξ = 0 := by
  rw [famPhi, famB_eq_zero h, mul_zero, zero_div]

/-- **U6 (a)**: `φ_n^ϑ` is smooth. -/
theorem contDiff_famPhi (h : IsThick d ϑ) (n : Pos d) : ContDiff ℝ ∞ (famPhi ϑ n) := by
  have h1 : ContDiff ℝ ∞ (famJ ϑ : Pos d → ℝ) := by
    refine contDiff_cutS.comp ?_
    unfold levelH
    exact (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _).div_const _
  have h2 : ∀ m : Pos d, ContDiff ℝ ∞ (famB m) := fun m =>
    contDiff_cutS.comp ((contDiff_id.sub contDiff_const).const_smul (2 : ℝ))
  have h3 : ContDiff ℝ ∞ (famDen ϑ : Pos d → ℝ) :=
    (ContDiff.sum fun m _ => (h2 m).pow 2).add ((contDiff_const.sub h1).pow 2)
  have h4 : ∀ ξ : Pos d, famDen ϑ ξ ≠ 0 := fun ξ =>
    (zero_lt_one.trans_le (one_le_famDen h ξ)).ne'
  exact (h1.mul (h2 n)).div (h3.sqrt h4) fun ξ =>
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_famDen h ξ))).ne'

theorem hasCompactSupport_famPhi (ϑ : ℝ) (n : Pos d) : HasCompactSupport (famPhi ϑ n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (fermiLam d • n) 1) fun ξ hξ => ?_
  rw [mem_closedBall_iff_norm]
  by_contra h
  exact hξ (famPhi_eq_zero ϑ (not_le.1 h).le)

theorem famSym_apply (h : IsThick d ϑ) (n ξ : Pos d) : famSym ϑ n ξ = (famPhi ϑ n ξ : ℂ) :=
  toTest_apply (contDiff_famPhi h n) (hasCompactSupport_famPhi ϑ n) ξ

theorem famSymL_apply (h : IsThick d ϑ) (n : Pos d) (l : Fin d) (ξ : Pos d) :
    famSymL ϑ n l ξ = ((ξ l * famPhi ϑ n ξ : ℝ) : ℂ) := by
  refine toTest_apply (ContDiff.mul ?_ (contDiff_famPhi h n))
    (hasCompactSupport_famPhi ϑ n).mul_left ξ
  exact (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff

/-- `φ_n^ϑ` is a symbol of the patch `n`. -/
theorem isPatchSymbol_famSym (h : IsThick d ϑ) (n : Pos d) :
    IsPatchSymbol (fermiLam d) n (famSym ϑ n) where
  conj_eq ξ := conj_toTest _ ξ
  eq_zero ξ hξ := by rw [famSym_apply h, famPhi_eq_zero ϑ hξ, Complex.ofReal_zero]

/-- `ξ_l φ_n^ϑ` is a symbol of the patch `n`. -/
theorem isPatchSymbol_famSymL (h : IsThick d ϑ) (n : Pos d) (l : Fin d) :
    IsPatchSymbol (fermiLam d) n (famSymL ϑ n l) where
  conj_eq ξ := conj_toTest _ ξ
  eq_zero ξ hξ := by rw [famSymL_apply h, famPhi_eq_zero ϑ hξ, mul_zero, Complex.ofReal_zero]

/-- `∑_l |ξ_l φ_n^ϑ|² = |ξ|² |φ_n^ϑ|²`. -/
theorem sum_norm_famSymL_sq (h : IsThick d ϑ) (n ξ : Pos d) :
    ∑ l, ‖famSymL ϑ n l ξ‖ ^ 2 = ‖ξ‖ ^ 2 * famPhi ϑ n ξ ^ 2 := by
  simp only [famSymL_apply h, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]

theorem measurable_famT (h : IsThick d ϑ) : Measurable (famT ϑ : Pos d → ℝ) :=
  Finset.measurable_fun_sum _ fun n _ => (contDiff_famPhi h n).continuous.measurable.pow_const 2

theorem measurable_famOm (h : IsThick d ϑ) : Measurable (famOm ϑ : Pos d → ℝ) :=
  (Measurable.ite (measurable_levelH measurableSet_Iio) measurable_const measurable_const).mul
    (measurable_const.sub (measurable_famT h))

/-- `ω` has a bounded support. -/
theorem famOm_eq_zero_of_norm (ϑ : ℝ) {ξ : Pos d} (hξ : fermiLam d ≤ ‖ξ‖) :
    famOm ϑ ξ = 0 := by
  have h0 := fermiLam_pos d
  have h1 : ¬ levelH d ξ < 0 := by
    rw [levelH, not_lt]
    refine div_nonneg (sub_nonneg.2 ?_) h0.le
    gcongr
  rw [famOm, ite_eq_right h1, zero_mul]

/-- `|ξ|^k ω(ξ)` is integrable. -/
theorem integrable_norm_pow_mul_famOm (h : IsThick d ϑ) (k : ℕ) :
    Integrable fun ξ : Pos d => ‖ξ‖ ^ k * famOm ϑ ξ := by
  have h1 : IntegrableOn (fun ξ : Pos d => ‖ξ‖ ^ k * famOm ϑ ξ)
      (Metric.ball 0 (fermiLam d)) := by
    refine Measure.integrableOn_of_bounded (M := fermiLam d ^ k) measure_ball_lt_top.ne
      ((measurable_norm.pow_const k).mul (measurable_famOm h)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun ξ hξ => ?_)
    rw [mem_ball_zero_iff] at hξ
    have h2 := famOm_nonneg h ξ
    have h3 := famOm_le_one h ξ
    have h4 := (fermiLam_pos d).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖ξ‖ ^ k * famOm ϑ ξ ≤ fermiLam d ^ k * 1 := by gcongr
      _ = _ := mul_one _
  refine (integrableOn_iff_integrable_of_support_subset fun ξ hξ => ?_).1 h1
  rw [mem_ball_zero_iff]
  by_contra h2
  exact hξ (by simp only [famOm_eq_zero_of_norm ϑ (not_lt.1 h2), mul_zero])

theorem integrable_famOm (h : IsThick d ϑ) : Integrable (famOm ϑ : Pos d → ℝ) := by
  simpa using integrable_norm_pow_mul_famOm h 0

/-- `ω(ξ) ξ_l²` is integrable: the hypothesis of `norm_sub_symLp_shift_sq_le` for `m = ω`. -/
theorem integrable_famOm_mul_sq (h : IsThick d ϑ) (l : Fin d) :
    Integrable fun ξ : Pos d => famOm ϑ ξ * ξ l ^ 2 := by
  refine (integrable_norm_pow_mul_famOm h 2).mono' ?_ (.of_forall fun ξ => ?_)
  · exact ((measurable_famOm h).mul (by fun_prop)).aestronglyMeasurable
  · have h1 := famOm_nonneg h ξ
    have h2 : ξ l ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i => ξ i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right h2 h1

/-! ## Definition U7 -/

/-- `D^ϑ(u)(x) = ∫ ω_ϑ + ∑_n F_{φ_n^ϑ}(u)(x)`. -/
def famD (ϑ : ℝ) (u : Pos d → ℝ) (x : Pos d) : ℝ :=
  (∫ ξ : Pos d, famOm ϑ ξ) + ∑ n ∈ dirs d, respF n (famSym ϑ n) u x

/-- `E^ϑ(u)(x) = ∫ |ξ|² ω_ϑ + ∑_n ∑_l F_{φ_{n,l}^ϑ}(u)(x)`. -/
def famE (ϑ : ℝ) (u : Pos d → ℝ) (x : Pos d) : ℝ :=
  (∫ ξ : Pos d, ‖ξ‖ ^ 2 * famOm ϑ ξ) + ∑ n ∈ dirs d, ∑ l, respF n (famSymL ϑ n l) u x

/-- The part of `E^ϑ(u)(x)` in the direction `l`: `∫ ω_ϑ ξ_l² + ∑_n F_{φ_{n,l}^ϑ}(u)(x)`.  The
difference quotients in the direction `l` give this function; the sum over `l` is `famE`
(`sum_famEl`). -/
def famEl (ϑ : ℝ) (u : Pos d → ℝ) (l : Fin d) (x : Pos d) : ℝ :=
  (∫ ξ : Pos d, famOm ϑ ξ * ξ l ^ 2) + ∑ n ∈ dirs d, respF n (famSymL ϑ n l) u x

/-- `∑_l E_l^ϑ(u)(x) = E^ϑ(u)(x)`. -/
theorem sum_famEl (h : IsThick d ϑ) (u : Pos d → ℝ) (x : Pos d) :
    ∑ l, famEl ϑ u l x = famE ϑ u x := by
  simp only [famEl, famE, Finset.sum_add_distrib]
  rw [← integral_finsetSum _ fun l _ => integrable_famOm_mul_sq h l, Finset.sum_comm]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, mul_comm]

theorem famEl_nonneg (h : IsThick d ϑ) (u : Pos d → ℝ) (l : Fin d) (x : Pos d) :
    0 ≤ famEl ϑ u l x :=
  add_nonneg (integral_nonneg fun _ => mul_nonneg (famOm_nonneg h _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => respF_nonneg _ _ _ _)

theorem famEl_le_famE (h : IsThick d ϑ) (u : Pos d → ℝ) (l : Fin d) (x : Pos d) :
    famEl ϑ u l x ≤ famE ϑ u x := by
  rw [← sum_famEl h]
  exact Finset.single_le_sum (f := fun l => famEl ϑ u l x) (fun l _ => famEl_nonneg h u l x)
    (Finset.mem_univ l)

theorem continuous_famEl (ϑ : ℝ) (u : Pos d → ℝ) (l : Fin d) : Continuous (famEl ϑ u l) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ => continuous_respF _ _ _)

/-- `ℓ^ϑ = ∑_n ℓ_{φ_n^ϑ}`. -/
def famL (ϑ : ℝ) (z : Pos d) : ℝ := ∑ n ∈ dirs d, kerL n (famSym ϑ n) z

/-- The nonlinear part of the density of a family, defined by (E5):
`D^ϑ(u)(x) = R₀ + ν u(x) + ∫ ℓ^ϑ(z) (u(x+z) - u(x)) dz + N^ϑ(u)(x)`. -/
def famN (ϑ : ℝ) (u : Pos d → ℝ) (x : Pos d) : ℝ :=
  famD ϑ u x - constR0 d - nu d * u x - ∫ z, famL ϑ z * (u (x + z) - u x)

/-! ## The constants of Lemma U8 -/

/-- `M_ϑ = ∫ |z| |ℓ^ϑ(z)| dz`. -/
def famM (d : ℕ) (ϑ : ℝ) : ℝ := ∫ z : Pos d, ‖z‖ * |famL ϑ z|

/-- `Γ_ϑ = C₉/(2π) ∑_n Q(φ_n^ϑ)²`. -/
def famG (d : ℕ) (ϑ : ℝ) : ℝ :=
  constC9 d / (2 * π) * ∑ n ∈ dirs d, wNorm (checkLp (famSym ϑ n)) ^ 2

/-- `C_ϑ = C_{U5} ∑_n (Q(φ_n^ϑ)² + ∑_l Q(φ_{n,l}^ϑ)²)`, the constant of U8 (d). -/
def famC (d : ℕ) (ϑ : ℝ) : ℝ := constU5 d * ∑ n ∈ dirs d,
  (wNorm (checkLp (famSym ϑ n)) ^ 2 + ∑ l, wNorm (checkLp (famSymL ϑ n l)) ^ 2)

/-- An upper bound of `D^ϑ(u)` and `E^ϑ(u)`, the constant of U8 (e). -/
def famCD (d : ℕ) (ϑ : ℝ) : ℝ :=
  (∫ ξ : Pos d, famOm ϑ ξ) + (∫ ξ : Pos d, ‖ξ‖ ^ 2 * famOm ϑ ξ) + ∑ n ∈ dirs d,
    (‖checkLp (famSym ϑ n)‖ ^ 2 + ∑ l, ‖checkLp (famSymL ϑ n l)‖ ^ 2)

theorem famM_nonneg (d : ℕ) (ϑ : ℝ) : 0 ≤ famM d ϑ :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)

theorem famG_nonneg (d : ℕ) (ϑ : ℝ) : 0 ≤ famG d ϑ := by
  have := constC9_nonneg d
  unfold famG
  positivity

theorem famC_nonneg (d : ℕ) (ϑ : ℝ) : 0 ≤ famC d ϑ := by
  have := constU5_nonneg d
  unfold famC
  positivity

/-! ## Lemma U8 -/

theorem measurableSet_levelH_lt (d : ℕ) (s : ℝ) : MeasurableSet {ξ : Pos d | levelH d ξ < s} :=
  measurable_levelH measurableSet_Iio

/-- `w (ω + ∑ φ_n² 1_{h < s})` integrated: the common part of the two halves of U8 (a). -/
theorem integral_family (h : IsThick d ϑ) {s : ℝ} (hs : |s| ≤ ϑ) {w : Pos d → ℝ}
    (hw : Integrable fun ξ => w ξ * famOm ϑ ξ)
    (hw' : ∀ n, Integrable fun ξ => w ξ * famPhi ϑ n ξ ^ 2) :
    (∫ ξ, w ξ * famOm ϑ ξ) + ∑ n ∈ dirs d, ∫ ξ in {ξ | levelH d ξ < s}, w ξ * famPhi ϑ n ξ ^ 2 =
      ∫ ξ in {ξ | levelH d ξ < s}, w ξ := by
  have hm := measurableSet_levelH_lt d s
  simp only [← integral_indicator hm]
  rw [← integral_finsetSum _ fun n _ => (hw' n).indicator hm,
    ← integral_add hw (integrable_finsetSum _ fun n _ => (hw' n).indicator hm)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have h1 := famOm_add_famT_mul h hs ξ
  by_cases h2 : levelH d ξ < s
  · have h3 : ξ ∈ {ξ : Pos d | levelH d ξ < s} := h2
    simp only [indicator_of_mem h3, ← Finset.mul_sum]
    rw [ite_eq_left h2, mul_one] at h1
    rw [← mul_add]
    exact (congrArg (w ξ * ·) h1).trans (mul_one _)
  · have h3 : ξ ∉ {ξ : Pos d | levelH d ξ < s} := h2
    simp only [indicator_of_notMem h3, Finset.sum_const_zero, add_zero]
    rw [ite_eq_right h2, mul_zero, add_zero] at h1
    rw [h1, mul_zero]

theorem integrable_famPhi_sq (h : IsThick d ϑ) (n : Pos d) :
    Integrable fun ξ => famPhi ϑ n ξ ^ 2 := by
  simpa only [famSym_apply h, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    integrable_norm_sq_schwartz (famSym ϑ n)

theorem integrable_norm_sq_mul_famPhi_sq (h : IsThick d ϑ) (n : Pos d) :
    Integrable fun ξ => ‖ξ‖ ^ 2 * famPhi ϑ n ξ ^ 2 := by
  simpa only [sum_norm_famSymL_sq h] using
    integrable_finsetSum Finset.univ fun l _ => integrable_norm_sq_schwartz (famSymL ϑ n l)

/-- `𝗇(s) = ∫ ω + ∑_n ∫ φ_n² 1_{h < s}` for `|s| ≤ ϑ`. -/
theorem seaN_eq_sum (h : IsThick d ϑ) {s : ℝ} (hs : |s| ≤ ϑ) :
    seaN d s = (∫ ξ : Pos d, famOm ϑ ξ) +
      ∑ n ∈ dirs d, ∫ ξ in {ξ | levelH d ξ < s}, ‖famSym ϑ n ξ‖ ^ 2 := by
  have h1 := integral_family h hs (w := fun _ => 1) (by simpa using integrable_famOm h)
    (by simpa using integrable_famPhi_sq h)
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h1
  simp only [famSym_apply h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact h1.symm

/-- `𝖾(s) = ∫ |ξ|² ω + ∑_n ∑_l ∫ ξ_l² φ_n² 1_{h < s}` for `|s| ≤ ϑ`. -/
theorem seaE_eq_sum (h : IsThick d ϑ) {s : ℝ} (hs : |s| ≤ ϑ) :
    seaE d s = (∫ ξ : Pos d, ‖ξ‖ ^ 2 * famOm ϑ ξ) +
      ∑ n ∈ dirs d, ∑ l, ∫ ξ in {ξ | levelH d ξ < s}, ‖famSymL ϑ n l ξ‖ ^ 2 := by
  rw [seaE, ← integral_family h hs (integrable_norm_pow_mul_famOm h 2)
    (integrable_norm_sq_mul_famPhi_sq h)]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← integral_finsetSum _ fun l _ => (integrable_norm_sq_schwartz (famSymL ϑ n l)).integrableOn]
  simp only [sum_norm_famSymL_sq h]

/-- **U8 (a)**: for constants `|s| ≤ ϑ` the density of the family is that of the Fermi ball.
Proof: `respF_const`, `famSym_apply`, linearity of the integral, and `famOm_add_famT_mul`. -/
theorem famD_const (h : IsThick d ϑ) {s : ℝ} (hs : |s| ≤ ϑ) (x : Pos d) :
    famD ϑ (fun _ => s) x = seaN d s := by
  rw [seaN_eq_sum h hs]
  simp only [famD]
  congr 1
  exact Finset.sum_congr rfl fun n hn =>
    respF_const (norm_eq_one_of_mem_dirs hn) (isPatchSymbol_famSym h n) s x

/-- **U8 (a)** for the energy density, with `sum_norm_famSymL_sq`. -/
theorem famE_const (h : IsThick d ϑ) {s : ℝ} (hs : |s| ≤ ϑ) (x : Pos d) :
    famE ϑ (fun _ => s) x = seaE d s := by
  rw [seaE_eq_sum h hs]
  simp only [famE]
  congr 1
  exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun l _ =>
    respF_const (norm_eq_one_of_mem_dirs hn) (isPatchSymbol_famSymL h n l) s x

theorem famL_neg (ϑ : ℝ) (z : Pos d) : famL ϑ (-z) = famL ϑ z := by
  simp only [famL, kerL_neg]

theorem measurable_famL (ϑ : ℝ) : Measurable (famL ϑ : Pos d → ℝ) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_kerL _ _

theorem integrable_famL (h : IsThick d ϑ) : Integrable (famL ϑ : Pos d → ℝ) :=
  integrable_finsetSum _ fun _ hn =>
    integrable_kerL (norm_eq_one_of_mem_dirs hn) (isPatchSymbol_famSym h _)

/-- **U8 (b)**: the first moment of `|ℓ^ϑ|` is finite. -/
theorem integrable_norm_mul_famL (h : IsThick d ϑ) :
    Integrable fun z : Pos d => ‖z‖ * |famL ϑ z| := by
  have h1 : Integrable fun z : Pos d => ∑ n ∈ dirs d, ‖z‖ * |kerL n (famSym ϑ n) z| :=
    integrable_finsetSum _ fun _ hn =>
      integrable_norm_mul_kerL (norm_eq_one_of_mem_dirs hn) (isPatchSymbol_famSym h _)
  refine h1.mono' (measurable_norm.mul
    (continuous_abs.measurable.comp (measurable_famL ϑ))).aestronglyMeasurable
      (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (norm_nonneg _)

/-- `M_ϑ` as an integral in `[0,∞]`. -/
theorem lintegral_norm_mul_famL (h : IsThick d ϑ) :
    ∫⁻ z : Pos d, ‖z‖ₑ * ‖famL ϑ z‖ₑ = ENNReal.ofReal (famM d ϑ) := by
  rw [famM, ofReal_integral_eq_lintegral_ofReal (integrable_norm_mul_famL h)
    (.of_forall fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _))]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← Real.norm_eq_abs, ofReal_norm]

/-- **Linear response of the density of a family**: `abs_respF_sub_le` summed over `n`. -/
theorem abs_famD_sub_le (h : IsThick d ϑ) {u u' : Pos d → ℝ} (hu : Measurable u)
    (hu' : Measurable u') (hub : ∀ x, |u x| ≤ ϑ) (hub' : ∀ x, |u' x| ≤ ϑ) (x : Pos d) :
    |famD ϑ u x - famD ϑ u' x - ∫ z, famL ϑ z * (u (x + z) - u' (x + z))| ≤
      famG d ϑ * ((avgW u x + avgW u' x) * avgW (fun y => u y - u' y) x) := by
  have h1 : ∀ n ∈ dirs d, Integrable fun z =>
      kerL n (famSym ϑ n) z * (u (x + z) - u' (x + z)) := fun n hn => by
    refine (integrable_kerL (norm_eq_one_of_mem_dirs hn) (isPatchSymbol_famSym h n)).mul_bdd
      (c := ϑ + ϑ) ((hu.comp (measurable_const_add x)).sub
        (hu'.comp (measurable_const_add x))).aestronglyMeasurable (.of_forall fun z => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (hub _) (hub' _))
  have h2 : famD ϑ u x - famD ϑ u' x - ∫ z, famL ϑ z * (u (x + z) - u' (x + z)) =
      ∑ n ∈ dirs d, (respF n (famSym ϑ n) u x - respF n (famSym ϑ n) u' x -
        ∫ z, kerL n (famSym ϑ n) z * (u (x + z) - u' (x + z))) := by
    simp only [famL, Finset.sum_mul]
    rw [integral_finsetSum _ h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, famD, famD]
    ring
  rw [h2, famG, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  exact abs_respF_sub_le (norm_eq_one_of_mem_dirs hn) (isPatchSymbol_famSym h n) hu hu'
    (fun y => (hub y).trans h.le_potB) (fun y => (hub' y).trans h.le_potB) x

/-- **U8 (b)**: `∫ ℓ^ϑ = ν`.  Proof: `abs_respF_sub_le` for the constants `s` and `0`, summed over
`n`, gives `𝗇(s) - 𝗇(0) = s ∫ ℓ^ϑ + O(s²)` by `famD_const`; compare with `hasDerivAt_seaN`. -/
theorem integral_famL (hd : 1 ≤ d) (h : IsThick d ϑ) : ∫ z : Pos d, famL ϑ z = nu d := by
  have h1 : HasDerivAt (seaN d) (∫ z : Pos d, famL ϑ z) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have h2 : (fun s : ℝ => seaN d s - seaN d 0 - (s - 0) • ∫ z : Pos d, famL ϑ z) =O[𝓝 0]
        fun s : ℝ => s ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (famG d ϑ * constW0 d ^ 2) ?_
      filter_upwards [Icc_mem_nhds (neg_lt_zero.2 h.pos) h.pos] with s hs
      have h3 : |s| ≤ ϑ := abs_le.2 hs
      have h4 : |(0 : ℝ)| ≤ ϑ := abs_zero.trans_le h.pos.le
      have h5 := abs_famD_sub_le h (u := fun _ => s) (u' := fun _ => 0) measurable_const
        measurable_const (fun _ => h3) (fun _ => h4) (0 : Pos d)
      rw [famD_const h h3, famD_const h h4, integral_mul_const] at h5
      simp only [sub_zero, avgW, integral_mul_const, abs_zero, mul_zero, integral_zero,
        add_zero] at h5
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg s), sub_zero, smul_eq_mul, mul_comm s]
      refine h5.trans_eq ?_
      rw [← sq_abs s, constW0]
      ring
    simp only [sub_zero] at h2 ⊢
    exact h2.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  exact h1.unique (hasDerivAt_seaN hd)

variable {u u' : Pos d → ℝ}

theorem famN_zero (h : IsThick d ϑ) (x : Pos d) : famN ϑ (fun _ => 0) x = 0 := by
  rw [famN, famD_const h (abs_zero.trans_le h.pos.le), seaN_zero]
  simp

/-- **U8 (c), the nonlinear part is Lipschitz with a small constant.**  For measurable `u`, `u'`
with values in `[-ϑ, ϑ]` and every `x`.  Proof: `abs_respF_sub_le`, summed over `n`, and
`integral_famL`. -/
theorem abs_famN_sub_le (hd : 1 ≤ d) (h : IsThick d ϑ) (hu : Measurable u) (hu' : Measurable u')
    (hub : ∀ x, |u x| ≤ ϑ) (hub' : ∀ x, |u' x| ≤ ϑ) (x : Pos d) :
    |famN ϑ u x - famN ϑ u' x| ≤
      famG d ϑ * ((avgW u x + avgW u' x) * avgW (fun y => u y - u' y) x) := by
  have h1 : ∀ {v : Pos d → ℝ}, Measurable v → (∀ x, |v x| ≤ ϑ) →
      Integrable fun z => famL ϑ z * v (x + z) := fun hv hvb =>
    (integrable_famL h).mul_bdd (c := ϑ) (hv.comp (measurable_const_add x)).aestronglyMeasurable
      (.of_forall fun z => hvb _)
  have h2 : ∀ {v : Pos d → ℝ}, Measurable v → (∀ x, |v x| ≤ ϑ) →
      famN ϑ v x = famD ϑ v x - constR0 d - ∫ z, famL ϑ z * v (x + z) := fun {v} hv hvb => by
    simp only [famN, mul_sub]
    rw [integral_sub (h1 hv hvb) ((integrable_famL h).mul_const _), integral_mul_const,
      integral_famL hd h]
    ring
  have h3 := abs_famD_sub_le h hu hu' hub hub' x
  simp only [mul_sub] at h3
  rw [integral_sub (h1 hu hub) (h1 hu' hub')] at h3
  rw [h2 hu hub, h2 hu' hub']
  refine (le_of_eq ?_).trans h3
  congr 1
  ring

/-- **U8 (d)** for the density. -/
theorem enorm_integral_famD_sub_le (h : IsThick d ϑ) (hu : Measurable u) (hub : ∀ x, |u x| ≤ ϑ)
    {f : Pos d → ℝ} (hfm : Measurable f) (hf : Integrable f) {B₀ : ℝ} (hfb : ∀ x, |f x| ≤ B₀)
    {Af Au : ℝ≥0∞} (hAf : IsGradConst f Af) (hAu : IsGradConst u Au) :
    ‖∫ x, f x * (famD ϑ u x - seaN d (u x))‖ₑ ≤
      ENNReal.ofReal (famC d ϑ * (1 + B₀)) * (Af + Au) := by
  have hB : 0 ≤ B₀ := (abs_nonneg _).trans (hfb 0)
  have hub' : ∀ x, |u x| ≤ potB d := fun x => (hub x).trans h.le_potB
  have h1 : ∀ x, f x * (famD ϑ u x - seaN d (u x)) = ∑ n ∈ dirs d,
      f x * (respF n (famSym ϑ n) u x - ∫ ξ in {ξ | levelH d ξ < u x}, ‖famSym ϑ n ξ‖ ^ 2) := by
    intro x
    rw [seaN_eq_sum h (hub x), ← Finset.mul_sum, Finset.sum_sub_distrib, famD,
      add_sub_add_left_eq_sub]
  simp only [h1]
  rw [integral_finsetSum _ fun n _ => integrable_mul_freeze _ n hu hf]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => enorm_integral_freeze_le
    (norm_eq_one_of_mem_dirs hn) (isPatchSymbol_famSym h n) hu hub' hfm hf hfb hAf hAu).trans ?_)
  have h2 := constU5_nonneg d
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
  gcongr
  rw [← Finset.sum_mul, ← Finset.mul_sum, famC]
  gcongr
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **U8 (d)** for the energy density. -/
theorem enorm_integral_famE_sub_le (h : IsThick d ϑ) (hu : Measurable u) (hub : ∀ x, |u x| ≤ ϑ)
    {f : Pos d → ℝ} (hfm : Measurable f) (hf : Integrable f) {B₀ : ℝ} (hfb : ∀ x, |f x| ≤ B₀)
    {Af Au : ℝ≥0∞} (hAf : IsGradConst f Af) (hAu : IsGradConst u Au) :
    ‖∫ x, f x * (famE ϑ u x - seaE d (u x))‖ₑ ≤
      ENNReal.ofReal (famC d ϑ * (1 + B₀)) * (Af + Au) := by
  have hB : 0 ≤ B₀ := (abs_nonneg _).trans (hfb 0)
  have hub' : ∀ x, |u x| ≤ potB d := fun x => (hub x).trans h.le_potB
  have h1 : ∀ x, f x * (famE ϑ u x - seaE d (u x)) = ∑ n ∈ dirs d, ∑ l,
      f x * (respF n (famSymL ϑ n l) u x -
        ∫ ξ in {ξ | levelH d ξ < u x}, ‖famSymL ϑ n l ξ‖ ^ 2) := by
    intro x
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [seaE_eq_sum h (hub x), famE, add_sub_add_left_eq_sub]
  simp only [h1]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun l _ =>
    integrable_mul_freeze _ n hu hf]
  simp only [integral_finsetSum _ fun l _ => integrable_mul_freeze (famSymL ϑ _ l) _ hu hf]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => (eNorm_sum_le _ _).trans
    (Finset.sum_le_sum fun l _ => enorm_integral_freeze_le (norm_eq_one_of_mem_dirs hn)
      (isPatchSymbol_famSymL h n l) hu hub' hfm hf hfb hAf hAu)).trans ?_)
  have h2 := constU5_nonneg d
  have h3 : ∀ n : Pos d, ∑ l, ENNReal.ofReal (constU5 d * wNorm (checkLp (famSymL ϑ n l)) ^ 2 *
      (1 + B₀)) = ENNReal.ofReal (constU5 d * (∑ l, wNorm (checkLp (famSymL ϑ n l)) ^ 2) *
        (1 + B₀)) := fun n => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity, ← Finset.sum_mul, Finset.mul_sum]
  simp only [← Finset.sum_mul, h3]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
  gcongr
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [famC]
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **U8 (e)**: translations. -/
theorem famD_shift (ϑ : ℝ) (hu : Measurable u) {b : ℝ} (hub : ∀ x, |u x| ≤ b) (a x : Pos d) :
    famD ϑ u (x + a) = famD ϑ (fun y => u (y + a)) x := by
  simp only [famD, respF_shift _ _ hu hub]

theorem famN_shift (ϑ : ℝ) (hu : Measurable u) {b : ℝ} (hub : ∀ x, |u x| ≤ b) (a x : Pos d) :
    famN ϑ u (x + a) = famN ϑ (fun y => u (y + a)) x := by
  simp only [famN, famD_shift ϑ hu hub, add_right_comm x a]

theorem continuous_famD (ϑ : ℝ) (u : Pos d → ℝ) : Continuous (famD ϑ u) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ => continuous_respF _ _ _)

theorem continuous_famE (ϑ : ℝ) (u : Pos d → ℝ) : Continuous (famE ϑ u) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => continuous_respF _ _ _)

theorem famD_nonneg (h : IsThick d ϑ) (u : Pos d → ℝ) (x : Pos d) : 0 ≤ famD ϑ u x :=
  add_nonneg (integral_nonneg fun _ => famOm_nonneg h _)
    (Finset.sum_nonneg fun _ _ => respF_nonneg _ _ _ _)

theorem famE_nonneg (h : IsThick d ϑ) (u : Pos d → ℝ) (x : Pos d) : 0 ≤ famE ϑ u x :=
  add_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (famOm_nonneg h _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => respF_nonneg _ _ _ _)

/-- **U8 (e)**: `D^ϑ(u) ≤ C`. -/
theorem famD_le (h : IsThick d ϑ) (u : Pos d → ℝ) (x : Pos d) : famD ϑ u x ≤ famCD d ϑ := by
  have h1 : 0 ≤ ∫ ξ : Pos d, ‖ξ‖ ^ 2 * famOm ϑ ξ :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (famOm_nonneg h _)
  have h2 : ∑ n ∈ dirs d, respF n (famSym ϑ n) u x ≤ ∑ n ∈ dirs d,
      (‖checkLp (famSym ϑ n)‖ ^ 2 + ∑ l, ‖checkLp (famSymL ϑ n l)‖ ^ 2) :=
    Finset.sum_le_sum fun n _ => (respF_le _ _ _ _).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  unfold famD famCD
  linarith

/-- **U8 (e)**: `E^ϑ(u) ≤ C`. -/
theorem famE_le (h : IsThick d ϑ) (u : Pos d → ℝ) (x : Pos d) : famE ϑ u x ≤ famCD d ϑ := by
  have h1 : 0 ≤ ∫ ξ : Pos d, famOm ϑ ξ := integral_nonneg fun _ => famOm_nonneg h _
  have h2 : ∑ n ∈ dirs d, ∑ l, respF n (famSymL ϑ n l) u x ≤ ∑ n ∈ dirs d,
      (‖checkLp (famSym ϑ n)‖ ^ 2 + ∑ l, ‖checkLp (famSymL ϑ n l)‖ ^ 2) :=
    Finset.sum_le_sum fun n _ => (Finset.sum_le_sum fun l _ => respF_le _ _ _ _).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  unfold famE famCD
  linarith

end Family

end Kinetic
