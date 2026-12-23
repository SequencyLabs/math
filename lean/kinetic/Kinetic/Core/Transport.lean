/-
Kinetic energy at prescribed density: transport of weighted norms by the patch operator.
Nothing here is used by `Kinetic/Statement.lean`.
-/
module

public import Kinetic.Core.Commutator

/-!
# Transport (`notes/proof/LOWER.md`, Lemma 5)

`gOp κ e s` and `wOp κ e s` are the multiplications by `G(e·x + s)` and `ϖ(e·x + s)`.  For a unit
vector `n`, `|e| ≤ 1`, `ν ≤ 2 e·n - 1`, a measurable `u` with `|u| ≤ b` and `f` in the range of
`E_n`, the integral `∫ G(e·x + ϱ - ν t) |U_u(t) f|²` does not increase in `t`: `transport`.

The parts are:
* Step 1, `hasDerivAt_gOp`: the derivative of `t ↦ gOp κ e (s + c t)` in norm is `-c wOp`;
* Step 3, `four_pi_im_gOp_patchMom`: `4π Im ⟨g, G P_n g⟩ = -(e·n) ⟨g, W g⟩`;
* Step 4, `four_pi_abs_im_gOp_patchV`: `4π |Im ⟨g, G V g⟩| ≤ ⟨g, W g⟩`, from Lemma 4 with the
  dominating function `patchDom d` and (2.1);
* Steps 2 and 5 are the proof of `transport`, with `patchD_eq` and `antitone_re_inner_evol`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace SchwartzMap ComplexConjugate

namespace Kinetic

/-! ## The weights as operators -/

section Weights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Multiplication by `G(e·x + s)`. -/
def gOp (κ : ℕ) (e : E) (s : ℝ) : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  mulFn fun x => (slowG κ (inner ℝ e x + s) : ℂ)

/-- Multiplication by `ϖ(e·x + s)`. -/
def wOp (κ : ℕ) (e : E) (s : ℝ) : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  mulFn fun x => (slowW κ (inner ℝ e x + s) : ℂ)

variable {κ : ℕ} (hκ : 1 ≤ κ) (e : E) (s : ℝ)

include hκ in
theorem memLp_slowG : MemLp (fun x : E => (slowG κ (inner ℝ e x + s) : ℂ)) ∞ volume :=
  memLp_top_ofReal ((continuous_slowG hκ).comp (by fun_prop)).measurable
    fun x => abs_slowG_le hκ _

variable (κ) in
theorem memLp_slowW : MemLp (fun x : E => (slowW κ (inner ℝ e x + s) : ℂ)) ∞ volume :=
  memLp_top_ofReal ((continuous_slowW κ).comp (by fun_prop)).measurable
    fun x => abs_slowW_le κ _

theorem isSelfAdjoint_gOp (κ : ℕ) (e : E) (s : ℝ) : IsSelfAdjoint (gOp κ e s) :=
  isSelfAdjoint_mulFn _

include hκ in
/-- `⟨f, G f⟩ = ∫ G(e·x + s) |f|²`; the integrand is integrable. -/
theorem inner_gOp_self (f : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun x => slowG κ (inner ℝ e x + s) * ‖f x‖ ^ 2) ∧
      ⟪f, gOp κ e s f⟫_ℂ = ((∫ x, slowG κ (inner ℝ e x + s) * ‖f x‖ ^ 2 : ℝ) : ℂ) :=
  inner_mulFn_self (memLp_slowG hκ e s) f

/-- `⟨f, W f⟩ = ∫ ϖ(e·x + s) |f|²`; the integrand is integrable. -/
theorem inner_wOp_self (f : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun x => slowW κ (inner ℝ e x + s) * ‖f x‖ ^ 2) ∧
      ⟪f, wOp κ e s f⟫_ℂ = ((∫ x, slowW κ (inner ℝ e x + s) * ‖f x‖ ^ 2 : ℝ) : ℂ) :=
  inner_mulFn_self (memLp_slowW κ e s) f

theorem integral_slowW_nonneg (f : Lp ℂ 2 (volume : Measure E)) :
    0 ≤ ∫ x, slowW κ (inner ℝ e x + s) * ‖f x‖ ^ 2 :=
  integral_nonneg fun _ => mul_nonneg (slowW_pos κ _).le (sq_nonneg _)

include hκ in
/-- **Step 1.**  The derivative of `t ↦ G(e·x + s + c t)` as an operator in norm. -/
theorem hasDerivAt_gOp (c t : ℝ) : HasDerivAt (fun t : ℝ => gOp κ e (s + c * t))
    (((-c : ℝ) : ℂ) • wOp κ e (s + c * t)) t := by
  -- By `abs_slowG_add_sub_le` the norm of the difference quotient's error is at most `κ c² h²`.
  have hb : ∀ h : ℝ, ‖gOp κ e (s + c * (t + h)) - gOp κ e (s + c * t) -
      h • (((-c : ℝ) : ℂ) • wOp κ e (s + c * t))‖ ≤ κ * c ^ 2 * h ^ 2 := by
    intro h
    have h1 : gOp κ e (s + c * (t + h)) - gOp κ e (s + c * t) -
        h • (((-c : ℝ) : ℂ) • wOp κ e (s + c * t)) =
          mulFn fun x : E => ((slowG κ (inner ℝ e x + (s + c * (t + h))) -
            slowG κ (inner ℝ e x + (s + c * t)) -
              h * -c * slowW κ (inner ℝ e x + (s + c * t)) : ℝ) : ℂ) := by
      have hG := memLp_slowG hκ e (s + c * (t + h))
      have hG' := memLp_slowG hκ e (s + c * t)
      have hW := memLp_slowW κ e (s + c * t)
      have h2 : h • (((-c : ℝ) : ℂ) • wOp κ e (s + c * t)) =
          mulFn fun x : E => ((h * -c : ℝ) : ℂ) * (slowW κ (inner ℝ e x + (s + c * t)) : ℂ) := by
        rw [mulFn_const_mul, wOp, Complex.ofReal_mul, mul_smul]
        rfl
      rw [h2, gOp, gOp, ← mulFn_sub hG hG', ← mulFn_sub (memLp_top_sub hG hG') (hW.const_mul _)]
      refine mulFn_congr (.of_forall fun x => ?_)
      push_cast
      ring
    rw [h1]
    refine norm_mulFn_le (by positivity) (.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h3 := abs_slowG_add_sub_le hκ (inner ℝ e x + (s + c * t)) (c * h)
    have h4 : inner ℝ e x + (s + c * (t + h)) = inner ℝ e x + (s + c * t) + c * h := by ring
    rw [h4]
    calc _ = |slowG κ (inner ℝ e x + (s + c * t) + c * h) - slowG κ (inner ℝ e x + (s + c * t)) +
          c * h * slowW κ (inner ℝ e x + (s + c * t))| := by congr 1; ring
      _ ≤ κ * (c * h) ^ 2 := h3
      _ = _ := by ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (κ * c ^ 2) (.of_forall fun h => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_id (n := 2) one_lt_two)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  exact hb h

end Weights

/-! ## The generator of translations -/

section Momentum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {κ : ℕ} {Λ : ℝ} {n : E}

/-- A translation moves the argument of the weight. -/
theorem inner_shift_gOp (hκ : 1 ≤ κ) (e a : E) (s : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
    ⟪shift a g, gOp κ e s (shift a g)⟫_ℂ = ⟪g, gOp κ e (s + inner ℝ e a) g⟫_ℂ := by
  rw [(inner_gOp_self hκ e s _).2, (inner_gOp_self hκ e _ g).2]
  congr 1
  rw [← integral_sub_right_eq_self
    (fun x => slowG κ (inner ℝ e x + (s + inner ℝ e a)) * ‖g x‖ ^ 2) a]
  refine integral_congr_ae ((shift_ae a g).mono fun x hx => ?_)
  simp only
  rw [hx, inner_sub_right]
  congr 2
  ring

/-- **Step 3.**  `4π Im ⟨g, G P_n g⟩ = -(e·n) ∫ ω |g|²` for `g` in the range of `E_n`. -/
theorem four_pi_im_gOp_patchMom (hκ : 1 ≤ κ) (e : E) (s : ℝ) {g : Lp ℂ 2 (volume : Measure E)}
    (hg : patchProj Λ n g = g) : 4 * Real.pi * (⟪g, gOp κ e s (patchMom Λ n g)⟫_ℂ).im =
      -(inner ℝ e n) * ∫ x, slowW κ (inner ℝ e x + s) * ‖g x‖ ^ 2 := by
  -- Two formulas for the derivative at `h = 0` of `J(h) = ⟨g(· - hn), G g(· - hn)⟩`.
  have h1 := hasDerivAt_re_inner_evol (patchMom Λ n)
    (hasDerivAt_const (0 : ℝ) (gOp κ e s)) (isSelfAdjoint_gOp κ e s) g
  rw [evol_zero, one_apply_eq_self, _root_.zero_apply, inner_zero_right, Complex.zero_re,
    zero_add] at h1
  have h2 : (fun h : ℝ => (⟪evol (patchMom Λ n) h g, gOp κ e s (evol (patchMom Λ n) h g)⟫_ℂ).re) =
      fun h : ℝ => (⟪g, gOp κ e (s + inner ℝ e n * h) g⟫_ℂ).re := by
    funext h
    rw [← shift_eq_evol_patchMom hg, inner_shift_gOp hκ, inner_smul_right]
    simp only [mul_comm]
  have h3 : HasDerivAt (fun h : ℝ => (⟪g, gOp κ e (s + inner ℝ e n * h) g⟫_ℂ).re)
      (⟪g, (((-(inner ℝ e n) : ℝ) : ℂ) • wOp κ e (s + inner ℝ e n * 0)) g⟫_ℂ).re 0 := by
    have h4 := hasDerivAt_gOp hκ e s (inner ℝ e n) 0
    have h5 := (hasDerivAt_clm_apply h4 (hasDerivAt_const (0 : ℝ) g))
    simp only [map_zero, add_zero] at h5
    have h6 := (hasDerivAt_const (0 : ℝ) g).inner ℂ h5
    simp only [inner_zero_left, add_zero] at h6
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h6
  rw [h2] at h1
  rw [h1.unique h3, mul_zero, add_zero, _root_.smul_apply, inner_smul_right,
    (inner_wOp_self e s g).2, ← Complex.ofReal_mul, Complex.ofReal_re]

end Momentum

/-! ## The small part -/

section SmallPart

variable {d : ℕ}

/-- `k = b |Š| ⋆ |Š| + Λ⁻¹ |(|ζ|² S)ˇ|`, which dominates the kernel of `V` for every `n`. -/
def patchDom (d : ℕ) (z : Pos d) : ℝ :=
  potB d * (∫ w, ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) (z - w)‖ *
      ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) w‖) +
    (fermiLam d)⁻¹ * ‖(𝓕⁻ (patchQC (0 : ℝ) (0 : Pos d))) z‖

theorem patchDom_nonneg (z : Pos d) : 0 ≤ patchDom d z :=
  add_nonneg (mul_nonneg (potB_pos d).le (integral_nonneg fun _ => by positivity))
    (mul_nonneg (inv_nonneg.2 (fermiLam_pos d).le) (norm_nonneg _))

theorem measurable_patchDom : Measurable (patchDom d) := by
  have h1 : Continuous fun p : Pos d × Pos d =>
      ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) (p.1 - p.2)‖ *
        ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) p.2‖ := by
    have := (𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))).continuous
    fun_prop
  have h2 : Measurable fun z : Pos d => ∫ w, ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) (z - w)‖ *
      ‖(𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d))) w‖ :=
    h1.stronglyMeasurable.integral_prod_right.measurable
  exact (h2.const_mul _).add
    ((𝓕⁻ (patchQC (0 : ℝ) (0 : Pos d))).continuous.measurable.norm.const_mul _)

/-- `∫ k T₁ ≤ b C₂ + C₁/Λ`. -/
theorem lintegral_patchDom_le (d : ℕ) :
    ∫⁻ z, ENNReal.ofReal (patchDom d z * polyT (expK d + 1) z) ≤
      ENNReal.ofReal ((fermiLam d)⁻¹ * constC1 d + potB d * constC2 d) := by
  -- `polyT_add_le` gives `T₁(z) ≤ T₁(z-w) T₁(w)`, then Tonelli and translation in `z`;
  -- integrability is `integrable_norm_mul_polyT`.
  set S : 𝓢(Pos d, ℂ) := 𝓕⁻ (patchSC (0 : ℝ) (0 : Pos d)) with hS
  set Q : 𝓢(Pos d, ℂ) := 𝓕⁻ (patchQC (0 : ℝ) (0 : Pos d)) with hQ
  set κ := expK d + 1 with hκ
  have hT0 : ∀ z : Pos d, 0 ≤ polyT κ z := fun z => (polyT_pos κ z).le
  set g : Pos d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖S z‖ * polyT κ z) with hg
  have hgm : Measurable g :=
    (S.continuous.norm.mul (continuous_polyT κ)).measurable.ennreal_ofReal
  have hC1 : ∫⁻ z, ENNReal.ofReal (‖Q z‖ * polyT κ z) = ENNReal.ofReal (constC1 d) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_norm_mul_polyT κ Q)
      (.of_forall fun z => mul_nonneg (norm_nonneg _) (hT0 z))).symm
  have hC2 : (∫⁻ z, g z) * ∫⁻ z, g z = ENNReal.ofReal (constC2 d) := by
    rw [hg, ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_mul_polyT κ S)
      (.of_forall fun z => mul_nonneg (norm_nonneg _) (hT0 z)), constC2, sq,
      ENNReal.ofReal_mul (integral_nonneg fun z => mul_nonneg (norm_nonneg _) (hT0 z))]
  have h1 : ∀ z, ENNReal.ofReal ((∫ w, ‖S (z - w)‖ * ‖S w‖) * polyT κ z) ≤
      ∫⁻ w, g (z - w) * g w := fun z => by
    rw [ENNReal.ofReal_mul (integral_nonneg fun _ => by positivity)]
    calc _ ≤ (∫⁻ w, ENNReal.ofReal (‖S (z - w)‖ * ‖S w‖)) * ENNReal.ofReal (polyT κ z) := by
          gcongr
          refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
          rw [← Real.norm_eq_abs, ofReal_norm]
          refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
          refine lintegral_congr fun w => ?_
          rw [Real.eNorm_eq_ofReal (by positivity)]
      _ = ∫⁻ w, ENNReal.ofReal (‖S (z - w)‖ * ‖S w‖) * ENNReal.ofReal (polyT κ z) :=
          (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := lintegral_mono fun w => by
          simp only [hg]
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (hT0 _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : polyT κ z ≤ polyT κ (z - w) * polyT κ w := by
            simpa using polyT_add_le κ (z - w) w
          calc _ ≤ ‖S (z - w)‖ * ‖S w‖ * (polyT κ (z - w) * polyT κ w) := by gcongr
            _ = _ := by ring
  have h2 : ∀ z, ENNReal.ofReal (patchDom d z * polyT κ z) =
      ENNReal.ofReal (potB d) * ENNReal.ofReal ((∫ w, ‖S (z - w)‖ * ‖S w‖) * polyT κ z) +
        ENNReal.ofReal (fermiLam d)⁻¹ * ENNReal.ofReal (‖Q z‖ * polyT κ z) := fun z => by
    have hi : 0 ≤ ∫ w, ‖S (z - w)‖ * ‖S w‖ := integral_nonneg fun _ => by positivity
    have hb := (potB_pos d).le
    have hΛ := inv_nonneg.2 (fermiLam_pos d).le
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hΛ,
      ← ENNReal.ofReal_add (mul_nonneg hb (mul_nonneg hi (hT0 z)))
        (mul_nonneg hΛ (mul_nonneg (norm_nonneg _) (hT0 z)))]
    congr 1
    rw [patchDom]
    ring
  have hm : Measurable fun p : Pos d × Pos d => g (p.1 - p.2) * g p.2 :=
    (hgm.comp (measurable_fst.sub measurable_snd)).mul (hgm.comp measurable_snd)
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal (potB d) * (∫⁻ w, g (z - w) * g w) +
        ENNReal.ofReal (fermiLam d)⁻¹ * ENNReal.ofReal (‖Q z‖ * polyT κ z)) :=
        lintegral_mono fun z => by
          simp only
          rw [h2 z]
          gcongr
          exact h1 z
    _ = ENNReal.ofReal (potB d) * ENNReal.ofReal (constC2 d) +
        ENNReal.ofReal (fermiLam d)⁻¹ * ENNReal.ofReal (constC1 d) := by
          rw [lintegral_add_left (hm.lintegral_prod_right'.const_mul _),
            lintegral_const_mul _ hm.lintegral_prod_right', lintegral_const_mul'
              _ _ ENNReal.ofReal_ne_top, hC1, ← hC2, ← lintegral_sub_mul_snd hgm hgm,
            lintegral_prod _ hm.aemeasurable]
    _ = _ := by
          have hb := (potB_pos d).le
          have hΛ := inv_nonneg.2 (fermiLam_pos d).le
          rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hΛ, add_comm,
            ENNReal.ofReal_add (mul_nonneg hΛ (constC1_nonneg d))
              (mul_nonneg hb (constC2_nonneg d))]

variable {n : Pos d} {u : Pos d → ℝ}

/-- **Step 4.**  `4π |Im ⟨g, G V g⟩| ≤ ∫ ω |g|²`. -/
theorem four_pi_abs_im_gOp_patchV (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) {e : Pos d}
    (he : ‖e‖ ≤ 1) (s : ℝ) (g : Lp ℂ 2 (volume : Measure (Pos d))) :
    4 * Real.pi * |(⟪g, gOp (expK d) e s (patchV (fermiLam d) n u g)⟫_ℂ).im| ≤
      ∫ x, slowW (expK d) (inner ℝ e x + s) * ‖g x‖ ^ 2 := by
  -- Lemma 4 for the kernel `patchKer`, with `patchV_ae_eq_integral`, and (2.1).
  have hM : 0 ≤ (fermiLam d)⁻¹ * constC1 d + potB d * constC2 d :=
    add_nonneg (mul_nonneg (inv_nonneg.2 (fermiLam_pos d).le) (constC1_nonneg d))
      (mul_nonneg (potB_pos d).le (constC2_nonneg d))
  have h1 := two_mul_abs_im_commutator_le (one_le_expK d) measurable_patchDom patchDom_nonneg hM
    (lintegral_patchDom_le d) (measurable_patchKer (fermiLam d) n hu)
    (fun x y => norm_patchKer_le (fermiLam_pos d).le n hub x y)
    (fun x y => patchKer_conj (fermiLam d) n u x y) he s g
  have h2 : ⟪g, gOp (expK d) e s (patchV (fermiLam d) n u g)⟫_ℂ =
      ∫ x, (slowG (expK d) (inner ℝ e x + s) : ℂ) * conj (g x) *
        ∫ y, patchKer (fermiLam d) n u x y * g y := by
    rw [gOp, inner_mulFn (memLp_slowG (one_le_expK d) e s)]
    refine integral_congr_ae ((patchV_ae_eq_integral (fermiLam d) n hu hub g).mono fun x hx => ?_)
    simp only
    rw [hx, RCLike.inner_apply]
    ring
  rw [h2]
  have hω := integral_slowW_nonneg (κ := expK d) e s g
  calc _ = 2 * Real.pi * (2 * |(∫ x, (slowG (expK d) (inner ℝ e x + s) : ℂ) * conj (g x) *
        ∫ y, patchKer (fermiLam d) n u x y * g y).im|) := by ring
    _ ≤ 2 * Real.pi * (((fermiLam d)⁻¹ * constC1 d + potB d * constC2 d) *
        ∫ x, slowW (expK d) (inner ℝ e x + s) * ‖g x‖ ^ 2) := by gcongr
    _ = 2 * Real.pi * ((fermiLam d)⁻¹ * constC1 d + potB d * constC2 d) *
        ∫ x, slowW (expK d) (inner ℝ e x + s) * ‖g x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_of_le_one_left hω (two_pi_mul_le_one d)

/-- **Lemma 5 (transport).**  For `ν ≤ 2 e·n - 1` and `f` in the range of `E_n` the integral
`∫ G(e·x + ϱ - ν t) |U_u(t) f|²` is at most its value at `t = 0`, for `t ≥ 0`.  The integrands are
integrable by `inner_gOp_self`. -/
theorem transport (hn : ‖n‖ = 1) (hu : Measurable u) (hub : ∀ x, |u x| ≤ potB d) {e : Pos d}
    (he : ‖e‖ ≤ 1) {ν : ℝ} (hν : ν ≤ 2 * inner ℝ e n - 1) (ϱ : ℝ)
    {f : Lp ℂ 2 (volume : Measure (Pos d))} (hf : patchProj (fermiLam d) n f = f) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x, slowG (expK d) (inner ℝ e x + (ϱ - ν * t)) *
        ‖evol (patchD (fermiLam d) n u) t f x‖ ^ 2 ≤
      ∫ x, slowG (expK d) (inner ℝ e x + ϱ) * ‖f x‖ ^ 2 := by
  have hκ := one_le_expK d
  have key : Antitone fun t : ℝ => (⟪evol (patchD (fermiLam d) n u) t f,
      gOp (expK d) e (ϱ + -ν * t) (evol (patchD (fermiLam d) n u) t f)⟫_ℂ).re := by
    refine antitone_re_inner_evol (patchD (fermiLam d) n u)
      (G := fun t => gOp (expK d) e (ϱ + -ν * t))
      (fun t => hasDerivAt_gOp hκ e ϱ (-ν) t) (fun t => isSelfAdjoint_gOp _ _ _) f fun t => ?_
    set ψ := evol (patchD (fermiLam d) n u) t f with hψ
    set s := ϱ + -ν * t with hs
    have hψE : patchProj (fermiLam d) n ψ = ψ := patchProj_evol hf u t
    set ω := ∫ x, slowW (expK d) (inner ℝ e x + s) * ‖ψ x‖ ^ 2 with hω
    have hω0 : 0 ≤ ω := integral_slowW_nonneg e s ψ
    have h1 : (⟪ψ, (((- -ν : ℝ) : ℂ) • wOp (expK d) e s) ψ⟫_ℂ).re = ν * ω := by
      rw [_root_.smul_apply, inner_smul_right, (inner_wOp_self e s ψ).2,
        ← Complex.ofReal_mul, Complex.ofReal_re, neg_neg]
    have h2 : patchD (fermiLam d) n u ψ = (2 : ℂ) • patchMom (fermiLam d) n ψ -
        (2 * fermiLam d : ℂ) • ψ - patchV (fermiLam d) n u ψ := by
      rw [patchD_eq hn]
      simp only [_root_.sub_apply, _root_.smul_apply, hψE]
    have h3 : (⟪ψ, gOp (expK d) e s (patchD (fermiLam d) n u ψ)⟫_ℂ).im =
        2 * (⟪ψ, gOp (expK d) e s (patchMom (fermiLam d) n ψ)⟫_ℂ).im -
          (⟪ψ, gOp (expK d) e s (patchV (fermiLam d) n u ψ)⟫_ℂ).im := by
      rw [h2, map_sub, map_sub, map_smul, map_smul, inner_sub_right, inner_sub_right,
        inner_smul_right, inner_smul_right, (inner_gOp_self hκ e s ψ).2]
      simp [Complex.mul_im]
    have h4 := four_pi_im_gOp_patchMom hκ e s hψE
    have h5 := four_pi_abs_im_gOp_patchV (n := n) hu hub he s ψ
    have h6 := neg_abs_le (⟪ψ, gOp (expK d) e s (patchV (fermiLam d) n u ψ)⟫_ℂ).im
    have h7 : (ν - (2 * inner ℝ e n - 1)) * ω ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hω0
    have h8 : 0 ≤ 4 * Real.pi * ((⟪ψ, gOp (expK d) e s (patchV (fermiLam d) n u ψ)⟫_ℂ).im +
        |(⟪ψ, gOp (expK d) e s (patchV (fermiLam d) n u ψ)⟫_ℂ).im|) := by
      have := Real.pi_pos
      refine mul_nonneg (by linarith) (by linarith)
    rw [h1, h3]
    rw [← hω] at h4 h5
    linear_combination h5 + h7 + h8 + 2 * h4
  have h := key ht
  simp only [mul_zero, add_zero, evol_zero, one_apply_eq_self] at h
  rw [(inner_gOp_self hκ e _ _).2, (inner_gOp_self hκ e _ _).2, Complex.ofReal_re,
    Complex.ofReal_re] at h
  simpa only [neg_mul, ← sub_eq_add_neg] using h

end SmallPart

end Kinetic
