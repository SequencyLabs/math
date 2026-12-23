module

public import NextOrder.Short.ExplicitInner

/-!
# The explicit part of the expansion for short times

Node P20 of `notes/plan/PACKETS.md`: `𝓛[u]` and `𝓛[-iu']` for `u = uAns`, up to `O(h²)` and `O(h³)`.

* `ord_TL_zero`, `ord_TD_zero`: the term of order `1`, with the constant `½ v h² n(u)`.
* `uAns_eq`, `map_uComb`: `uAns` is a finite combination of the terms `wvL`, with coefficients made
  of `∇U(x)`, `D²U(x)` and `h`.
* `isBigO_comb`, `comb_sub`: the orders, and the sum of the main terms,
  `(-(1/3)+(1/4)) |∇U|² n'(u) + (-(1/2)+(1/3)) ΔU n(u) = -(1/12)|∇U|² n'(u) - (1/6) ΔU n(u)`.
* `explicit`: the result.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology Asymptotics
open Kinetic (Pos toTest)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op

variable {d : ℕ} {t₀ : ℝ} {k : ℝ → ℝ}

namespace Expl

/-! ### The term of order `1` -/

section Leading
variable {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {φ : ℝ → ℝ}
  (hk : IsSmoother t₀ k) (hv : 0 < v₀) (hK : 0 < K) (hφ : IsEnergyCut K v₀ φ)
  (hm : IsSymbol B K m) (hχ : IsCut K χ) (hd : 1 ≤ d)

include hk hv hφ hK hm hχ hd in
/-- `∫ χ² E(a) g(a/h) dp`, split into the region `a < 0`, the integral over the energy near the
surface, and a rest that is `O(h^N)`. -/
theorem leading_split {E : ℝ → ℝ} (hE : Continuous E) (hE1 : ∀ y, |E y| ≤ 1 + |y|) (N : ℕ) :
    (fun q : Par K v₀ => (∫ p, (E (m p - q.u) : ℂ) * (χ p * χ p) *
        (gSm k ((m p - q.u) / q.h) : ℝ)) -
      (((∫ p : Pos d, (Iio q.u).indicator (fun y => E (y - q.u)) (‖p‖ ^ 2)) +
        ∫ y, nW d φ 0 y * (E (y - q.u) * gRem k ((y - q.u) / q.h)) : ℝ) : ℂ)) =O[⊤]
      fun q => q.h ^ N := by
  obtain ⟨A, hA, h1⟩ := gRem_far hk (c := min (v₀ / 2) (1 / 2)) (by positivity) N
  obtain ⟨G, hG, h2⟩ := gRem_bdd hk
  have i0 := integrable_mul_schwartz χ χ
  have iφ : Integrable fun p : Pos d => (φ (‖p‖ ^ 2) : ℂ) := by
    have := (radS φ fun _ : Pos d => (1 : ℝ)).integrable (μ := volume)
    refine this.congr (.of_forall fun p => ?_)
    rw [radS_apply hK hφ contDiff_const]; simp
  have hmc := hm.cb.smooth.continuous
  have hEa : ∀ (q : Par K v₀) p, |E (m p - q.u)| ≤ 1 + (B 0 + K ^ 2) := fun q p => by
    refine (hE1 _).trans (by
      have := abs_symbol_sub_le hm.cb q.u p
      rw [abs_of_pos (hv.trans_le q.lo)] at this
      linarith [q.hi])
  have hB0 : 0 ≤ B 0 := hm.cb.nonneg zero_le_one 0
  refine isBigO_of_le ((∫ p, ‖χ p * χ p - φ (‖p‖ ^ 2)‖) * ((1 + (B 0 + K ^ 2)) * A)) fun q => ?_
  have hu : 0 < q.u := hv.trans_le q.lo
  have hmE : AEStronglyMeasurable (fun p => (E (m p - q.u) : ℂ)) :=
    (continuous_ofReal.comp (hE.comp (hmc.sub continuous_const))).aestronglyMeasurable
  have hmR : AEStronglyMeasurable (fun p => (gRem k ((m p - q.u) / q.h) : ℂ)) :=
    (measurable_ofReal.comp ((measurable_gRem hk).comp
      ((hmc.sub continuous_const).div_const _).measurable)).aestronglyMeasurable
  -- the weight `E(a) (g-1_{a<0})(a/h)` is bounded and measurable
  have iw : ∀ {f : Pos d → ℂ}, Integrable f → Integrable fun p =>
      f p * ((E (m p - q.u) : ℂ) * (gRem k ((m p - q.u) / q.h) : ℂ)) := fun hf =>
    hf.mul_bdd (c := (1 + (B 0 + K ^ 2)) * G) (hmE.mul hmR) (.of_forall fun p => by
      rw [norm_mul, Complex.norm_real, Complex.norm_real]
      have := hEa q p
      gcongr
      · exact this
      · exact h2 _)
  -- the part `a < 0`
  have e1 : ∀ p, (E (m p - q.u) : ℂ) * (χ p * χ p) *
      ((Iio (0 : ℝ)).indicator 1 ((m p - q.u) / q.h) : ℝ) =
        (((Iio q.u).indicator (fun y => E (y - q.u)) (‖p‖ ^ 2) : ℝ) : ℂ) := fun p => by
    have hq := q.pos
    rcases le_or_gt K ‖p‖ with h | h
    · have h3 := one_le_of_outside hm q h
      have h4 : ¬ (m p - q.u) / q.h < 0 := not_lt.2 (div_nonneg (by linarith) hq.le)
      have h5 : ¬ ‖p‖ ^ 2 < q.u := not_lt.2 (by nlinarith [q.hi, sq_le_sq' (by linarith) h])
      rw [indicator_of_notMem (by exact h4), indicator_of_notMem (by exact h5)]
      simp
    · rw [hm.eq_sq p h.le, hχ.one p h.le]
      by_cases h3 : ‖p‖ ^ 2 < q.u
      · have h4 : (‖p‖ ^ 2 - q.u) / q.h < 0 := div_neg_of_neg_of_pos (by linarith) hq
        rw [indicator_of_mem (by exact h4), indicator_of_mem (by exact h3)]
        simp
      · have h4 : ¬ (‖p‖ ^ 2 - q.u) / q.h < 0 := not_lt.2 (div_nonneg (by linarith) hq.le)
        rw [indicator_of_notMem (by exact h4), indicator_of_notMem (by exact h3)]
        simp
  have i1 : Integrable fun p => (E (m p - q.u) : ℂ) * (χ p * χ p) *
      ((Iio (0 : ℝ)).indicator 1 ((m p - q.u) / q.h) : ℝ) := by
    have h3 : Integrable fun p => (E (m p - q.u) : ℂ) * (χ p * χ p) :=
      i0.bdd_mul (c := 1 + (B 0 + K ^ 2)) hmE (.of_forall fun p => by
        rw [Complex.norm_real]; exact hEa q p)
    have h4 : Measurable fun p => (((Iio (0 : ℝ)).indicator 1 ((m p - q.u) / q.h) : ℝ) : ℂ) :=
      measurable_ofReal.comp ((measurable_one.indicator measurableSet_Iio).comp
        ((hmc.sub continuous_const).div_const _).measurable)
    refine h3.mul_bdd (c := 1) h4.aestronglyMeasurable (.of_forall fun p => ?_)
    by_cases h : (m p - q.u) / q.h ∈ Iio (0 : ℝ) <;> simp [h]
  -- the part near the energy surface
  have e2 : ∫ p, (φ (‖p‖ ^ 2) : ℂ) * ((E (m p - q.u) : ℂ) * (gRem k ((m p - q.u) / q.h) : ℂ)) =
      ((∫ y, nW d φ 0 y * (E (y - q.u) * gRem k ((y - q.u) / q.h)) : ℝ) : ℂ) := by
    have h3 := integral_radial_weight (d := d) hφ hd 0
      fun y => ((E (y - q.u) * gRem k ((y - q.u) / q.h) : ℝ) : ℂ)
    simp only [pow_zero, one_mul] at h3
    rw [← integral_complex_ofReal]
    refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_))
      (h3.trans (integral_congr_ae (.of_forall fun y => by push_cast; ring)))
    dsimp only
    by_cases h : φ (‖p‖ ^ 2) = 0
    · simp [h]
    · rw [hm.eq_sq p (norm_lt_of_cut hK hφ h).le]; push_cast; ring
  have e3 : (∫ p, (E (m p - q.u) : ℂ) * (χ p * χ p) * (gSm k ((m p - q.u) / q.h) : ℝ)) -
      (((∫ p : Pos d, (Iio q.u).indicator (fun y => E (y - q.u)) (‖p‖ ^ 2)) +
        ∫ y, nW d φ 0 y * (E (y - q.u) * gRem k ((y - q.u) / q.h)) : ℝ) : ℂ) =
      ∫ p, (χ p * χ p - φ (‖p‖ ^ 2)) *
        ((E (m p - q.u) : ℂ) * (gRem k ((m p - q.u) / q.h) : ℂ)) := by
    have i3 : Integrable fun p => (E (m p - q.u) : ℂ) * (χ p * χ p) *
        ((Iio (0 : ℝ)).indicator 1 ((m p - q.u) / q.h) : ℝ) + (φ (‖p‖ ^ 2) : ℂ) *
          ((E (m p - q.u) : ℂ) * (gRem k ((m p - q.u) / q.h) : ℂ)) := i1.add (iw iφ)
    rw [ofReal_add, ← integral_complex_ofReal, ← e2, ← integral_congr_ae (.of_forall e1),
      ← integral_add i1 (iw iφ), ← integral_sub ?_ i3]
    · refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [gRem]
      push_cast; ring
    · refine (i1.add (iw i0)).congr (.of_forall fun p => ?_)
      simp only [Pi.add_apply, gRem]
      push_cast; ring
  rw [e3, mul_assoc]
  have i2 : Integrable fun p => χ p * χ p - (φ (‖p‖ ^ 2) : ℂ) := i0.sub iφ
  refine integral_far_le i2 fun p hp => ?_
  have h3 : φ (‖p‖ ^ 2) ≠ 1 := fun h => hp (by
    have h4 := (norm_lt_of_cut hK hφ (p := p) (by rw [h]; exact one_ne_zero)).le
    rw [h, hχ.one p h4]; simp)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, mul_assoc]
  have := hEa q p
  gcongr
  · exact this
  · exact h1 q.h q.pos _ (far_of_cut_ne hφ hm q h3)

include hφ in
theorem exists_lipschitz_nW (d r : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y w, |nW d φ r y - nW d φ r w| ≤ L * |y - w| := by
  obtain ⟨L, hL⟩ := (contDiff_nW d hφ.smooth hφ.supp r).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_nW d hφ.compact r) (by simp)
  exact ⟨L, L.2, fun y w => hL.norm_sub_le y w⟩

variable (χ)

include hk hv hφ hK hm hχ hd in
/-- `𝓛[u₀] = c u^{d/2} + O(h²)`. -/
theorem ord_TL_zero : (fun q : Par K v₀ => TL hk hm.cb χ q 0 χ -
    (volB d * q.u ^ (d / 2 : ℝ) : ℝ)) =O[⊤] fun q => q.h ^ 2 := by
  have h1 := leading_split (χ := χ) hk hv hK hφ hm hχ hd (E := fun _ => 1) continuous_const
    (fun y => by rw [abs_one]; linarith [abs_nonneg y]) 2
  obtain ⟨A, hA, h2⟩ := integral_gRem_zero hk
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_nW hφ d 0
  have h3 : (fun q : Par K v₀ => ((∫ y, nW d φ 0 y * gRem k ((y - q.u) / q.h) : ℝ) : ℂ)) =O[⊤]
      fun q => q.h ^ 2 := isBigO_of_le (A * L) fun q => by
    rw [Complex.norm_real]
    exact h2 _ L q.u q.h (contDiff_nW d hφ.smooth hφ.supp 0).continuous (fun y => hL y _) q.pos
  refine (h1.add h3).congr_left fun q => ?_
  rw [integral_ball_one hd (hv.trans_le q.lo), TL_zero]
  simp only [ofReal_one, one_mul]
  push_cast; ring

include hk hv hφ hK hm hχ hd in
/-- `𝓛[-i u₀'] = -(2/(d+2)) c u^{1+d/2} + ½ v h² n(u) + O(h³)`. -/
theorem ord_TD_zero : (fun q : Par K v₀ => TD hk hm.cb χ q 0 χ -
    (-(2 / (d + 2)) * volB d * q.u ^ (1 + d / 2 : ℝ) + q.h ^ 2 * (vSm k / 2 * dos d q.u) : ℝ))
      =O[⊤] fun q => q.h ^ 3 := by
  have h1 := leading_split (χ := χ) hk hv hK hφ hm hχ hd (E := fun y => y) continuous_id
    (fun y => by linarith [abs_nonneg y]) 3
  obtain ⟨A, hA, h2⟩ := integral_gRem_one hk
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_nW hφ d 0
  have h3 : (fun q : Par K v₀ => (((∫ y, nW d φ 0 y * ((y - q.u) * gRem k ((y - q.u) / q.h))) -
      q.h ^ 2 * (vSm k / 2 * dos d q.u) : ℝ) : ℂ)) =O[⊤]
      fun q => q.h ^ 3 := isBigO_of_le (A * L) fun q => by
    rw [Complex.norm_real, ← (nW_zero_eq (d := d) (cut_eventually_one hv hφ q)).eq_of_nhds]
    exact h2 _ L q.u q.h (contDiff_nW d hφ.smooth hφ.supp 0).continuous (fun y => hL y _) q.pos
  refine (h1.add h3).congr_left fun q => ?_
  rw [integral_ball_sub hd (hv.trans_le q.lo), TD_zero]
  push_cast; ring

end Leading


/-! ## The ansatz as a combination of the terms -/

section Assembly
variable {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ}

/-- `uAns` in terms of `wvL`; `g = ∇U(x)`, `G = D²U(x)`. -/
def uComb (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) (u h : ℝ) (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ) :
    C2fun :=
  wvL hm χ u 0 χ +
    (h : ℂ) • ∑ j, (g j : ℂ) • (wvL hm χ u 1 (Dj j χ) + (I / 2) • wvL hm χ u 2 (Mj m j χ)) +
    (h ^ 2 : ℂ) • (∑ j, ∑ l, ((g j * g l : ℝ) : ℂ) •
        ((1 / 2 : ℂ) • wvL hm χ u 2 (Dj j (Dj l χ)) + (I / 6) • wvL hm χ u 3 (Dj j (Mj m l χ)) +
          (I / 3) • wvL hm χ u 3 (Mj m j (Dj l χ)) -
          (1 / 8 : ℂ) • wvL hm χ u 4 (Mj m j (Mj m l χ))) +
      ∑ j, ∑ l, ((G j l / 2 : ℝ) : ℂ) •
        (I • wvL hm χ u 1 (Dj j (Dj l χ)) - (1 / 2 : ℂ) • (wvL hm χ u 2 (Dj j (Mj m l χ)) +
          wvL hm χ u 2 (Mj m j (Dj l χ))) - (I / 3) • wvL hm χ u 3 (Mj m j (Mj m l χ))))

/-- `f ↦ ∫ χ f e^{is(m-u)}` for fixed `s`. -/
def Jl (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) (u s : ℝ) : 𝓢(Pos d, ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj s).comp (C2fun.subtype.comp (wvL hm χ u 0))

theorem wvL_apply (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) (u s : ℝ) (n : ℕ) (f : 𝓢(Pos d, ℂ)) :
    (wvL hm χ u n f : ℝ → ℂ) s = (s : ℂ) ^ n * Jl hm χ u s f := by
  change wv m χ u n f s = (s : ℂ) ^ n * wv m χ u 0 f s
  simp [wv]

theorem uAns_eq (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) :
    uAns m χ U h x =
      (uComb hm χ (U x) h (fun j => pd j U x) (fun j l => pd j (pd l U) x) : ℝ → ℂ) := by
  funext s
  have h1 : uAns m χ U h x s = Jl hm χ (U x) s (wAns m χ U h x s) := by
    change _ = wv m χ (U x) 0 _ s
    simp [wv, uAns]
  rw [h1]
  simp only [wAns, v1, v2, uComb, map_add, map_smul, map_sum, map_sub, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, wvL_apply, smul_eq_mul]
  congr 1
  · congr 1
    · ring
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
  · congr 1
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- Weaker powers of `h`. -/
theorem isBigO_weaken {ι : Type*} {η : ι → ℝ} (h0 : ∀ q, 0 < η q) (h1 : ∀ q, η q ≤ 1) {F : ι → ℂ}
    {N M : ℕ} (hF : F =O[⊤] fun q => η q ^ N) (hMN : M ≤ N) : F =O[⊤] fun q => η q ^ M :=
  hF.trans (isBigO_top.2 ⟨1, fun q => by
    rw [one_mul, norm_pow, norm_pow, Real.norm_of_nonneg (h0 q).le]
    exact pow_le_pow_of_le_one (h0 q).le (h1 q) hMN⟩)

/-- Products of powers of `h`. -/
theorem isBigO_mul_pow {ι : Type*} {η : ι → ℝ} {F G : ι → ℂ} {N M : ℕ}
    (hF : F =O[⊤] fun q => η q ^ N) (hG : G =O[⊤] fun q => η q ^ M) :
    (fun q => F q * G q) =O[⊤] fun q => η q ^ (N + M) := by
  simpa only [pow_add] using hF.mul hG

theorem isBigO_h {ι : Type*} (η : ι → ℝ) (N : ℕ) : (fun q => (η q : ℂ) ^ N) =O[⊤]
    fun q => η q ^ N :=
  isBigO_top.2 ⟨1, fun q => by simp⟩

/-- The parameters of the theorem: `U`, `x`, `h`. -/
structure PU (d : ℕ) (B : ℕ → ℝ) (K v₀ : ℝ) where
  U : Pos d → ℝ
  x : Pos d
  h : ℝ
  pot : IsPot B K v₀ U
  pos : 0 < h
  le : h ≤ 1

/-- The energy parameters. -/
def PU.par (q : PU d B K v₀) : Par K v₀ := ⟨q.U q.x, q.h, q.pot.lower _, q.pot.upper _, q.pos, q.le⟩

theorem isBigO_pull {F : Par K v₀ → ℂ} {N : ℕ} (hF : F =O[⊤] fun q => q.h ^ N) :
    (fun q : PU d B K v₀ => F q.par) =O[⊤] fun q => q.h ^ N :=
  hF.comp_tendsto (k := PU.par) tendsto_top

theorem isBigO_grad (j : Fin d) :
    (fun q : PU d B K v₀ => (pd j q.U q.x : ℂ)) =O[⊤] fun q => q.h ^ 0 :=
  isBigO_of_le (B 1) fun q => by
    rw [Complex.norm_real, pow_zero, mul_one]
    exact (q.pot.cb.pd_one j).abs_le q.x

theorem isBigO_hess (j l : Fin d) :
    (fun q : PU d B K v₀ => (pd j (pd l q.U) q.x : ℂ)) =O[⊤] fun q => q.h ^ 0 :=
  isBigO_of_le (B 2) fun q => by
    rw [Complex.norm_real, pow_zero, mul_one]
    exact (q.pot.cb.pd_pd j l).abs_le q.x

/-- The combination `Σ` of numbers that comes from `uComb`. -/
def comb (h : ℂ) (g : Fin d → ℂ) (G : Fin d → Fin d → ℂ) (t₀ : ℂ) (t₁ t₂ : Fin d → ℂ)
    (a₁ a₂ b₂ b₃ c₂ c₃ e₃ e₄ : Fin d → Fin d → ℂ) : ℂ :=
  t₀ + h * ∑ j, g j * (t₁ j + I / 2 * t₂ j) +
    h ^ 2 * (∑ j, ∑ l, g j * g l * (1 / 2 * a₂ j l + I / 6 * b₃ j l + I / 3 * c₃ j l -
        1 / 8 * e₄ j l) +
      ∑ j, ∑ l, G j l / 2 * (I * a₁ j l - 1 / 2 * (b₂ j l + c₂ j l) - I / 3 * e₃ j l))

theorem map_uComb (L : C2fun →ₗ[ℂ] ℂ) (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) (u h : ℝ) (g : Fin d → ℝ)
    (G : Fin d → Fin d → ℝ) : L (uComb hm χ u h g G) =
      comb h (fun j => g j) (fun j l => G j l) (L (wvL hm χ u 0 χ))
        (fun j => L (wvL hm χ u 1 (Dj j χ))) (fun j => L (wvL hm χ u 2 (Mj m j χ)))
        (fun j l => L (wvL hm χ u 1 (Dj j (Dj l χ)))) (fun j l => L (wvL hm χ u 2 (Dj j (Dj l χ))))
        (fun j l => L (wvL hm χ u 2 (Dj j (Mj m l χ))))
        (fun j l => L (wvL hm χ u 3 (Dj j (Mj m l χ))))
        (fun j l => L (wvL hm χ u 2 (Mj m j (Dj l χ))))
        (fun j l => L (wvL hm χ u 3 (Mj m j (Dj l χ))))
        (fun j l => L (wvL hm χ u 3 (Mj m j (Mj m l χ))))
        (fun j l => L (wvL hm χ u 4 (Mj m j (Mj m l χ)))) := by
  simp only [uComb, comb, map_add, map_smul, map_sum, map_sub, smul_eq_mul, ofReal_mul, ofReal_div,
    ofReal_ofNat]

/-- Orders of the combination. -/
theorem isBigO_comb {ι : Type*} {η : ι → ℝ} {N : ℕ}
    {g : ι → Fin d → ℂ} {G : ι → Fin d → Fin d → ℂ} {t₀ : ι → ℂ} {t₁ t₂ : ι → Fin d → ℂ}
    {a₁ a₂ b₂ b₃ c₂ c₃ e₃ e₄ : ι → Fin d → Fin d → ℂ}
    (hg : ∀ j, (fun q => g q j) =O[⊤] fun q => η q ^ 0)
    (hG : ∀ j l, (fun q => G q j l) =O[⊤] fun q => η q ^ 0)
    (ht₀ : t₀ =O[⊤] fun q => η q ^ (N + 2))
    (ht₁ : ∀ j, (fun q => t₁ q j) =O[⊤] fun q => η q ^ (N + 1))
    (ht₂ : ∀ j, (fun q => t₂ q j) =O[⊤] fun q => η q ^ (N + 1))
    (ha₁ : ∀ j l, (fun q => a₁ q j l) =O[⊤] fun q => η q ^ N)
    (ha₂ : ∀ j l, (fun q => a₂ q j l) =O[⊤] fun q => η q ^ N)
    (hb₂ : ∀ j l, (fun q => b₂ q j l) =O[⊤] fun q => η q ^ N)
    (hb₃ : ∀ j l, (fun q => b₃ q j l) =O[⊤] fun q => η q ^ N)
    (hc₂ : ∀ j l, (fun q => c₂ q j l) =O[⊤] fun q => η q ^ N)
    (hc₃ : ∀ j l, (fun q => c₃ q j l) =O[⊤] fun q => η q ^ N)
    (he₃ : ∀ j l, (fun q => e₃ q j l) =O[⊤] fun q => η q ^ N)
    (he₄ : ∀ j l, (fun q => e₄ q j l) =O[⊤] fun q => η q ^ N) :
    (fun q => comb (η q) (g q) (G q) (t₀ q) (t₁ q) (t₂ q) (a₁ q) (a₂ q) (b₂ q) (b₃ q) (c₂ q) (c₃ q)
      (e₃ q) (e₄ q)) =O[⊤] fun q => η q ^ (N + 2) := by
  have s1 : (fun q => ∑ j, g q j * (t₁ q j + I / 2 * t₂ q j)) =O[⊤] fun q => η q ^ (N + 1) :=
    IsBigO.fun_sum fun j _ => by
      simpa only [zero_add] using
        isBigO_mul_pow (hg j) ((ht₁ j).add ((ht₂ j).const_mul_left (I / 2)))
  have s2 : (fun q => ∑ j, ∑ l, g q j * g q l * (1 / 2 * a₂ q j l + I / 6 * b₃ q j l +
      I / 3 * c₃ q j l - 1 / 8 * e₄ q j l)) =O[⊤] fun q => η q ^ N :=
    IsBigO.fun_sum fun j _ => IsBigO.fun_sum fun l _ => by
      simpa only [zero_add] using isBigO_mul_pow (isBigO_mul_pow (hg j) (hg l))
        ((((ha₂ j l).const_mul_left (1 / 2)).add ((hb₃ j l).const_mul_left (I / 6))).add
          ((hc₃ j l).const_mul_left (I / 3)) |>.sub ((he₄ j l).const_mul_left (1 / 8)))
  have s3 : (fun q => ∑ j, ∑ l, G q j l / 2 * (I * a₁ q j l - 1 / 2 * (b₂ q j l + c₂ q j l) -
      I / 3 * e₃ q j l)) =O[⊤] fun q => η q ^ N :=
    IsBigO.fun_sum fun j _ => IsBigO.fun_sum fun l _ => by
      have h2 : (fun q => G q j l / 2) =O[⊤] fun q => η q ^ 0 := by
        simpa only [div_eq_inv_mul] using (hG j l).const_mul_left (2 : ℂ)⁻¹
      simpa only [zero_add] using isBigO_mul_pow h2
        ((((ha₁ j l).const_mul_left I).sub (((hb₂ j l).add (hc₂ j l)).const_mul_left (1 / 2))).sub
          ((he₃ j l).const_mul_left (I / 3)))
  have e1 := isBigO_mul_pow (isBigO_h η 1) s1
  have e2 := isBigO_mul_pow (isBigO_h η 2) (s2.add s3)
  rw [show 1 + (N + 1) = N + 2 by ring] at e1
  rw [show 2 + N = N + 2 by ring] at e2
  refine ((ht₀.add e1).add e2).congr_left fun q => ?_
  simp only [comb, pow_one]

theorem comb_sub_zero (h : ℂ) (g : Fin d → ℂ) (G : Fin d → Fin d → ℂ) (t₀ : ℂ) (t₁ t₂ : Fin d → ℂ)
    (a₁ a₂ b₂ b₃ c₂ c₃ e₃ e₄ : Fin d → Fin d → ℂ) (l₀ : ℂ) :
    comb h g G t₀ t₁ t₂ a₁ a₂ b₂ b₃ c₂ c₃ e₃ e₄ - l₀ =
      comb h g G (t₀ - l₀) t₁ t₂ a₁ a₂ b₂ b₃ c₂ c₃ e₃ e₄ := by
  simp only [comb]; ring

/-- The main terms: `ΣΣ` with the limits of Section `Orders`. -/
theorem comb_sub (h : ℂ) (g : Fin d → ℂ) (G : Fin d → Fin d → ℂ) (t₀ : ℂ) (t₁ t₂ : Fin d → ℂ)
    (a₁ a₂ b₂ b₃ c₂ c₃ e₃ e₄ : Fin d → Fin d → ℂ) (l₀ n n' : ℂ) :
    comb h g G t₀ t₁ t₂ a₁ a₂ b₂ b₃ c₂ c₃ e₃ e₄ -
        (l₀ + h ^ 2 * (-(∑ j, G j j) / 6 * n - (∑ j, g j ^ 2) / 12 * n')) =
      comb h g G (t₀ - l₀) t₁ t₂ a₁ a₂ (fun j l => b₂ j l - if j = l then 2 * n else 0)
        (fun j l => b₃ j l - if j = l then 2 * I * n' else 0) c₂ c₃
        (fun j l => e₃ j l - if j = l then 2 * I * n else 0)
        (fun j l => e₄ j l - if j = l then -2 * n' else 0) := by
  have h1 : ∑ j, ∑ l, g j * g l * (1 / 2 * a₂ j l + I / 6 * b₃ j l + I / 3 * c₃ j l -
        1 / 8 * e₄ j l) = (∑ j, ∑ l, g j * g l * (1 / 2 * a₂ j l +
          I / 6 * (b₃ j l - if j = l then 2 * I * n' else 0) + I / 3 * c₃ j l -
          1 / 8 * (e₄ j l - if j = l then -2 * n' else 0))) - (∑ j, g j ^ 2) / 12 * n' := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [ite_true]
      linear_combination (g j * g j * n' / 3) * I_sq
    · intro l _ hl
      simp only [ite_eq_right (Ne.symm hl)]; ring
    · simp
  have h2 : ∑ j, ∑ l, G j l / 2 * (I * a₁ j l - 1 / 2 * (b₂ j l + c₂ j l) - I / 3 * e₃ j l) =
      (∑ j, ∑ l, G j l / 2 * (I * a₁ j l -
        1 / 2 * ((b₂ j l - if j = l then 2 * n else 0) + c₂ j l) -
        I / 3 * (e₃ j l - if j = l then 2 * I * n else 0))) - (∑ j, G j j) / 6 * n := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [ite_true]
      linear_combination (-(G j j) * n / 3) * I_sq
    · intro l _ hl
      simp only [ite_eq_right (Ne.symm hl)]; ring
    · simp
  simp only [comb]
  rw [h1, h2]
  ring

end Assembly


end Expl

open Expl

variable {B : ℕ → ℝ} {K v₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)}

/-- P20.  The functional `Lam` of the explicit part. -/
theorem explicit (hF : IsFrame B K v₀ t₀ m χ k) (hd : 1 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      ‖Lam k h (uAns m χ U h x) - (volB d * U x ^ (d / 2 : ℝ) : ℝ)‖ ≤ A * h ^ 2 ∧
      ‖Lam k h (fun s => -I * deriv (uAns m χ U h x) s) -
        (-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) + h ^ 2 * (vSm k / 2 * dos d (U x)
          - lapl U x / 6 * dos d (U x) - ‖gradient U x‖ ^ 2 / 12 * dos' d (U x)) : ℝ)‖ ≤
        A * h ^ 3 := by
  by_cases hvK : v₀ ≤ K ^ 2 - 1
  swap
  · exact ⟨0, le_rfl, fun U hU => absurd ((hU.lower 0).trans (hU.upper 0)) hvK⟩
  obtain ⟨φ, hφ⟩ := exists_energyCut hF.hv hvK
  obtain ⟨hk, hv, hK, hm, hχ⟩ := (⟨hF.hk, hF.hv, hF.hK, hF.hm, hF.hχ⟩ :
    IsSmoother t₀ k ∧ 0 < v₀ ∧ 0 < K ∧ IsSymbol B K m ∧ IsCut K χ)
  let ι := PU d B K v₀
  have p0 : ∀ q : ι, 0 < q.h := PU.pos
  have p1 : ∀ q : ι, q.h ≤ 1 := PU.le
  have zD : ∀ j p, ‖p‖ < K → Dj j χ p = 0 := fun j p hp =>
    Dj_eq_zero χ (fun p hp => hχ.one p hp.le) j hp
  have zDD : ∀ j l p, ‖p‖ < K → Dj j (Dj l χ) p = 0 := fun j l p hp =>
    Dj_eq_zero _ (zD l) j hp
  have zMD : ∀ j l p, ‖p‖ < K → Mj m j (Dj l χ) p = 0 := fun j l p hp => by
    rw [Mj_apply hm.cb, zD l p hp, mul_zero]
  have oD := fun j => ord_zero (χ := χ) (v₀ := v₀) hk hv hm (zD j)
  have oDD := fun j l => ord_zero (χ := χ) (v₀ := v₀) hk hv hm (zDD j l)
  have oMD := fun j l => ord_zero (χ := χ) (v₀ := v₀) hk hv hm (zMD j l)
  have oM := ord_M χ hk hv hK hφ hm hχ
  have oDM := ord_DM χ hk hv hK hφ hm hχ hd
  have oMM := ord_MM χ hk hv hK hφ hm hχ hd
  have w1 : ∀ {F : ι → ℂ}, F =O[⊤] (fun q => q.h ^ 2) → F =O[⊤] fun q => q.h ^ 1 := fun hF =>
    isBigO_weaken p0 p1 hF (by norm_num)
  have c1 := isBigO_comb (N := 0) isBigO_grad isBigO_hess
    (isBigO_pull (d := d) (B := B) (ord_TL_zero χ hk hv hK hφ hm hχ hd))
    (fun j => isBigO_pull (d := d) (B := B) (oD j 0 1).1)
    (fun j => isBigO_pull (d := d) (B := B) (oM j 1 1).1)
    (fun j l => isBigO_pull (d := d) (B := B) (oDD j l 0 0).1)
    (fun j l => isBigO_pull (d := d) (B := B) (oDD j l 1 0).1)
    (fun j l => isBigO_pull (d := d) (B := B) (oDM j l).1)
    (fun j l => isBigO_pull (d := d) (B := B) (oDM j l).2.1)
    (fun j l => isBigO_pull (d := d) (B := B) (oMD j l 1 0).1)
    (fun j l => isBigO_pull (d := d) (B := B) (oMD j l 2 0).1)
    (fun j l => isBigO_pull (d := d) (B := B) (oMM j l).1)
    (fun j l => isBigO_pull (d := d) (B := B) (oMM j l).2.1)
  have c2 := isBigO_comb (N := 1) isBigO_grad isBigO_hess
    (isBigO_pull (d := d) (B := B) (ord_TD_zero χ hk hv hK hφ hm hχ hd))
    (fun j => isBigO_pull (d := d) (B := B) (oD j 0 2).2)
    (fun j => isBigO_pull (d := d) (B := B) (oM j 0 2).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oDD j l 0 1).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oDD j l 1 1).2)
    (fun j l => w1 (isBigO_pull (d := d) (B := B) (oDM j l).2.2.1))
    (fun j l => w1 (isBigO_pull (d := d) (B := B) (oDM j l).2.2.2))
    (fun j l => isBigO_pull (d := d) (B := B) (oMD j l 1 1).2)
    (fun j l => isBigO_pull (d := d) (B := B) (oMD j l 2 1).2)
    (fun j l => w1 (isBigO_pull (d := d) (B := B) (oMM j l).2.2.1))
    (fun j l => w1 (isBigO_pull (d := d) (B := B) (oMM j l).2.2.2))
  obtain ⟨A₁, h1⟩ := isBigO_top.1 c1
  obtain ⟨A₂, h2⟩ := isBigO_top.1 c2
  refine ⟨|A₁| + |A₂|, by positivity, fun U hU h hh hh1 x => ?_⟩
  let q : ι := ⟨U, x, h, hU, hh, hh1⟩
  have h1' := h1 q
  have h2' := h2 q
  rw [Real.norm_of_nonneg (pow_pos (p0 q) _).le] at h1' h2'
  refine ⟨?_, ?_⟩
  · have e1 : Lam k h (uAns m χ U h x) = LamL hk hh
        (uComb hm.cb χ (U x) h (fun j => pd j U x) (fun j l => pd j (pd l U) x)) := by
      rw [uAns_eq hm.cb]; rfl
    rw [e1, map_uComb, comb_sub_zero]
    exact h1'.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simp)) (by positivity))
  · have e1 : Lam k h (fun s => -I * deriv (uAns m χ U h x) s) = LamD hk hh
        (uComb hm.cb χ (U x) h (fun j => pd j U x) (fun j l => pd j (pd l U) x)) := by
      rw [uAns_eq hm.cb]; rfl
    have e2 : ((-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) + h ^ 2 * (vSm k / 2 * dos d (U x)
          - lapl U x / 6 * dos d (U x) - ‖gradient U x‖ ^ 2 / 12 * dos' d (U x)) : ℝ) : ℂ) =
        ((-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) +
          h ^ 2 * (vSm k / 2 * dos d (U x)) : ℝ) : ℂ) + (h : ℂ) ^ 2 *
          (-(∑ j, ((pd j (pd j U) x : ℝ) : ℂ)) / 6 * (dos d (U x) : ℂ) -
            (∑ j, ((pd j U x : ℝ) : ℂ) ^ 2) / 12 * (dos' d (U x) : ℂ)) := by
      have e3 : ‖gradient U x‖ ^ 2 = ∑ j, pd j U x ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by rw [gradient_coord, Real.norm_eq_abs, sq_abs]
      rw [e3, lapl]
      push_cast; ring
    rw [e1, map_uComb, e2, comb_sub]
    exact h2'.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simp)) (by positivity))

end NextOrder.Op
