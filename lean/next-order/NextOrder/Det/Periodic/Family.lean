module

public import NextOrder.Det.Periodic.Coisometry

/-!
# The family `W_0, W_1, …` (Step 3)

Let `Λ > 0`, `M ≥ 1`, `ε = 1/(ΛM)` and `q_l = 2^{-(l+1)}`.  `W_l` is the coisometry of
`Coisometry.lean` for `q = q_l`: on the Fourier side it is `f̂ ↦ q_l^{1/2} f̂ ∘ σ_l`.

* `IsSpread.lintegral`: `∑_l ∫ w(σ_l(ζ)) |(W_l f)^(ζ)|² dζ = ∫ w |f̂|²`, because the slabs
  `σ_l(ℝ^d)` cover `ℝ^d`.  For `w = 1` this is `∑_l ‖W_l f‖² = ‖f‖²` (`IsSpread.parseval`).
* `IsSpread.shift`: `W_l T_c = n(D) W_l` with `n(ζ) = e^{-2πi c·σ_l(ζ)}`.  If `c ∈ Λℤ^d`, then `n`
  has the period `1/Λ`.  So `‖Y W_l T_c f‖ = ‖Y W_l f‖` for every `Y` that commutes with the lattice
  (`IsSpread.enorm_shift`).
* `IsSpread.mulFn_chr`: `W_l` commutes with the multiplications by `e^{2πi k·x/Λ}`, `k ∈ ℤ^d`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace NextOrder.PerDet

open Loc (L2 latt)

variable {d : ℕ}

/-! ## The definition -/

/-- The numbers `q_l = 2^{-(l+1)}`. -/
def ql (l : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (l + 1)

theorem ql_pos (l : ℕ) : 0 < ql l := by unfold ql; positivity

theorem ql_le (l : ℕ) : ql l ≤ 1 / 2 := by
  have : (2 : ℝ)⁻¹ ^ (l + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  simpa [ql] using this

theorem ql_eq (l : ℕ) : ql l = 1 / ((2 ^ (l + 1) : ℕ) : ℝ) := by
  rw [ql]; push_cast; rw [inv_pow, one_div]

/-- `W_0, W_1, …` are the coisometries for `q_l = 2^{-(l+1)}`, on the scale `1/(ΛM)`. -/
structure IsSpread (i₀ : Fin d) (Λ : ℝ) (M : ℕ) (W : ℕ → L2 d →L[ℂ] L2 d) : Prop where
  /-- `Λ > 0`. -/
  lam_pos : 0 < Λ
  /-- `M ≥ 1`. -/
  parts_pos : 0 < M
  /-- `W_l` is the coisometry for `q_l`. -/
  coisometry : ∀ l, IsCoisometry i₀ (1 / (Λ * M)) (ql l) (W l)

theorem exists_spread (i₀ : Fin d) {Λ : ℝ} (hΛ : 0 < Λ) {M : ℕ} (hM : 0 < M) :
    ∃ W, IsSpread i₀ Λ M W := by
  have hε : (0 : ℝ) < 1 / (Λ * M) := by positivity
  choose W h using fun l => exists_coisometry (d := d) i₀ hε (ql_pos l) (ql_le l)
  exact ⟨W, hΛ, hM, h⟩

namespace IsSpread

variable {i₀ : Fin d} {Λ : ℝ} {M : ℕ} {W : ℕ → L2 d →L[ℂ] L2 d}

theorem eps_pos (h : IsSpread i₀ Λ M W) : 0 < 1 / (Λ * M) := by
  have h1 := h.lam_pos
  have h2 : (0 : ℝ) < M := by exact_mod_cast h.parts_pos
  positivity

/-! ## Norms -/

/-- `∑_l ∫ w(σ_l(ζ)) |(W_l f)^(ζ)|² dζ = ∫ w |f̂|²`. -/
theorem lintegral (h : IsSpread i₀ Λ M W) (f : L2 d) {w : Pos d → ℝ≥0∞} (hw : Measurable w) :
    ∑' l, ∫⁻ ζ, w (sig i₀ (1 / (Λ * M)) (ql l) ζ) * ‖(𝓕 (W l f) : L2 d) ζ‖ₑ ^ 2 =
      ∫⁻ ζ, w ζ * ‖(𝓕 f : L2 d) ζ‖ₑ ^ 2 := by
  have hε := h.eps_pos
  set F : Pos d → ℝ≥0∞ := fun ζ => w ζ * ‖(𝓕 f : L2 d) ζ‖ₑ ^ 2 with hF
  have mF : Measurable F := hw.mul ((Lp.stronglyMeasurable _).measurable.eNorm.pow_const 2)
  rw [← tsum_slab i₀ hε F]
  refine tsum_congr fun l => ?_
  change _ = ∫⁻ ζ in slab i₀ (1 / (Λ * M)) (ql l), F ζ
  have m2 : Measurable fun ζ => F (sig i₀ (1 / (Λ * M)) (ql l) ζ) := mF.comp (measurable_sig _ _ _)
  rw [← lintegral_sig i₀ hε (ql_pos l) (ql_le l) mF, ← lintegral_const_mul _ m2]
  refine lintegral_congr_ae ?_
  filter_upwards [(h.coisometry l).fourier_ae f] with ζ h1
  rw [h1, eNorm_mul, mul_pow, enorm_sqrt_sq (ql_pos l).le, hF]
  ring

/-- `∑_l ‖W_l f‖² = ‖f‖²`. -/
theorem parseval (h : IsSpread i₀ Λ M W) (f : L2 d) : ∑' l, ‖W l f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  have h1 := h.lintegral f (w := fun _ => 1) measurable_const
  have h2 : ∀ g : L2 d, ∫⁻ ζ, 1 * ‖(𝓕 g : L2 d) ζ‖ₑ ^ 2 = ‖g‖ₑ ^ 2 := fun g => by
    simp_rw [one_mul]
    rw [← lp_enorm_sq, ← ofReal_norm_sq, ← ofReal_norm_sq, Lp.norm_fourier_eq]
  simpa only [h2] using h1

end IsSpread

/-! ## Translations -/

theorem norm_fourierMul_unimodular {n : Pos d → ℂ} (hn : Measurable n) (h1 : ∀ x, ‖n x‖ = 1)
    (f : L2 d) : ‖fourierMul n f‖ₑ = ‖f‖ₑ := by
  have hm : MemLp n ∞ (volume : Measure (Pos d)) :=
    memLp_top_of_bound hn.aestronglyMeasurable 1 (.of_forall fun x => (h1 x).le)
  have e : ‖fourierMul n f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
    rw [← ofReal_norm_sq, ← ofReal_norm_sq, ← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq f,
      ofReal_norm_sq, ofReal_norm_sq, lp_enorm_sq, lp_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [fourier_fourierMul_ae hm f] with ξ h
    have h2 : ‖n ξ‖ₑ = 1 := by rw [← ofReal_norm, h1]; simp
    rw [h, eNorm_smul, h2, one_mul]
  rw [← ofReal_norm_sq, ← ofReal_norm_sq,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at e
  rw [← ofReal_norm, ← ofReal_norm]
  exact congrArg _ ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e)

/-- The function `n(ζ) = e^{-2πi c·σ(ζ)}` of the momentum. -/
def wChar (i₀ : Fin d) (ε q : ℝ) (c ζ : Pos d) : ℂ :=
  (Real.fourierChar (-inner ℝ c (sig i₀ ε q ζ)) : ℂ)

theorem measurable_wChar (i₀ : Fin d) (ε q : ℝ) (c : Pos d) : Measurable (wChar i₀ ε q c) := by
  have := Real.continuous_fourierChar
  have h : Continuous fun ζ : Pos d => (Real.fourierChar (-inner ℝ c ζ) : ℂ) := by fun_prop
  exact h.measurable.comp (measurable_sig i₀ ε q)

theorem norm_wChar (i₀ : Fin d) (ε q : ℝ) (c ζ : Pos d) : ‖wChar i₀ ε q c ζ‖ = 1 := by simp [wChar]

theorem fourierChar_int (n : ℤ) : (Real.fourierChar (n : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

/-- `Λa · k/Λ` is the integer `a·k`. -/
theorem inner_latt (Λ : ℝ) (a k : Fin d → ℤ) (hΛ : Λ ≠ 0) :
    inner ℝ (latt Λ a) (latt (1 / Λ) k) = ((∑ i, a i * k i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RCLike.inner_apply, conj_trivial]
  field_simp

/-- For a lattice vector `c` the function `n` has the period `1/Λ`. -/
theorem wChar_periodic (i₀ : Fin d) {Λ : ℝ} (hΛ : 0 < Λ) {M : ℕ} (hM : 0 < M) (q : ℝ)
    (a k : Fin d → ℤ) (ζ : Pos d) :
    wChar i₀ (1 / (Λ * M)) q (latt Λ a) (ζ + latt (1 / Λ) k) =
      wChar i₀ (1 / (Λ * M)) q (latt Λ a) ζ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : (latt (1 / Λ) k : Pos d) i₀ = 1 / (Λ * M) * ((M * k i₀ : ℤ) : ℝ) := by
    simp only [latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    push_cast; field_simp
  rw [wChar, sig_add i₀ (by positivity) q hb, inner_add_right, neg_add, AddChar.map_add_eq_mul,
    Circle.coe_mul, inner_latt Λ a k hΛ.ne', ← Int.cast_neg, fourierChar_int, mul_one, wChar]

namespace IsSpread

variable {i₀ : Fin d} {Λ : ℝ} {M : ℕ} {W : ℕ → L2 d →L[ℂ] L2 d}

/-- `W_l T_c = n(D) W_l` with `n(ζ) = e^{-2πi c·σ_l(ζ)}`. -/
theorem shift (h : IsSpread i₀ Λ M W) (l : ℕ) (c : Pos d) (f : L2 d) :
    W l (Kinetic.shift c f) = fourierMul (wChar i₀ (1 / (Λ * M)) (ql l) c) (W l f) := by
  have hW := (h.coisometry l).fourier_ae
  set ε : ℝ := 1 / (Λ * M)
  have hm : MemLp (wChar i₀ ε (ql l) c) ∞ (volume : Measure (Pos d)) :=
    memLp_top_of_bound (measurable_wChar i₀ ε _ c).aestronglyMeasurable 1
      (.of_forall fun x => (norm_wChar i₀ ε _ c x).le)
  refine fourier_injective (Lp.ext ?_)
  filter_upwards [hW (Kinetic.shift c f), hW f, fourier_fourierMul_ae hm (W l f),
    (qmp_sig i₀ h.eps_pos (ql_pos l) (ql_le l)).ae_eq_comp (fourier_shift_ae c f)]
    with ζ h1 h2 h3 h4
  have h4' : (𝓕 (Kinetic.shift c f) : L2 d) (sig i₀ ε (ql l) ζ) =
      (Real.fourierChar (-inner ℝ c (sig i₀ ε (ql l) ζ)) : ℂ) •
        (𝓕 f : L2 d) (sig i₀ ε (ql l) ζ) := h4
  rw [h1, h3, h2, h4', wChar, smul_eq_mul, smul_eq_mul]; ring

/-- If `Y` commutes with the lattice, then `‖Y W_l T_a f‖ = ‖Y W_l f‖` for the lattice vectors. -/
theorem enorm_shift (h : IsSpread i₀ Λ M W) (l : ℕ) {Y : L2 d →L[ℂ] L2 d} (hY : CommLatt Λ Y)
    (a : Fin d → ℤ) (f : L2 d) :
    ‖(Y ∘L W l) (Kinetic.shift (latt Λ a) f)‖ₑ = ‖(Y ∘L W l) f‖ₑ := by
  rw [ContinuousLinearMap.comp_apply, h.shift, fourierMul_comm_of_shift h.lam_pos hY
    (measurable_wChar i₀ _ _ _) (fun x => (norm_wChar i₀ _ _ _ x).le)
    (wChar_periodic i₀ h.lam_pos h.parts_pos _ a)]
  exact norm_fourierMul_unimodular (measurable_wChar i₀ _ _ _) (norm_wChar i₀ _ _ _) _

/-- `W_l` commutes with the multiplications by the characters of period `Λ`. -/
theorem mulFn_chr (h : IsSpread i₀ Λ M W) (l : ℕ) (k : Fin d → ℤ) (f : L2 d) :
    W l (mulFn (chr Λ k) f) = mulFn (chr Λ k) (W l f) := by
  have hW := (h.coisometry l).fourier_ae
  have hΛ := h.lam_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.parts_pos
  set c : Pos d := latt (1 / Λ) k with hc
  have hb : (-c) i₀ = 1 / (Λ * M) * ((-(M * k i₀) : ℤ) : ℝ) := by
    simp only [hc, latt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.neg_apply]
    push_cast; field_simp
  refine fourier_injective (Lp.ext ?_)
  rw [fourier_chr_mul]
  filter_upwards [hW (mulFn (chr Λ k) f), shift_ae c (𝓕 (W l f) : L2 d),
    (measurePreserving_sub_right volume c).quasiMeasurePreserving.ae_eq_comp (hW f),
    (qmp_sig i₀ h.eps_pos (ql_pos l) (ql_le l)).ae_eq_comp (shift_ae c (𝓕 f : L2 d))]
    with ζ h1 h2 h3 h4
  have h3' : (𝓕 (W l f) : L2 d) (ζ - c) = ((√(ql l) : ℝ) : ℂ) *
      (𝓕 f : L2 d) (sig i₀ (1 / (Λ * M)) (ql l) (ζ - c)) := h3
  have h4' : (Kinetic.shift c (𝓕 f : L2 d) : L2 d) (sig i₀ (1 / (Λ * M)) (ql l) ζ) =
      (𝓕 f : L2 d) (sig i₀ (1 / (Λ * M)) (ql l) ζ - c) := h4
  rw [h1, h2, h3', fourier_chr_mul, h4', sub_eq_add_neg ζ c, sig_add i₀ h.eps_pos _ hb,
    ← sub_eq_add_neg]

end IsSpread

end NextOrder.PerDet
