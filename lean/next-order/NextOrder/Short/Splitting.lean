module

public import NextOrder.Short.SplittingTools
public import NextOrder.Stub.O6
public import NextOrder.Stub.T1

/-!
# The densities are `𝓛` of the explicit part

Node P18 of `notes/plan/PACKETS.md`.  With `Γ = (2πh)^d` and `H = ham h m U`, let
`u(s) = Γ⟨χ(hD)δ_x, e^{isH} χ(hD)δ_x⟩`.  Then `rhoSm = 𝓛[u]` and `eneSm = 𝓛[-iu']`.  The explicit
part `uAns` of `u` differs from `u` by `O(h³|s|(1+|s|)⁵)`, and the parts of the times `|s| ≥ S` in
`𝓛[u]` and in `𝓛[uAns]` are `O(S^{-N})`.  With `S = h^{-1/14}` and `N = 35` one gets the theorem
`splitting`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Op

variable {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {k : ℝ → ℝ}

namespace Split

/-! ### Facts about `IsFrame`, `IsPot` and the Hamiltonian -/

theorem isPot_const {U : Pos d → ℝ} (hU : IsPot B K v₀ U) (x : Pos d) :
    IsPot B K v₀ (fun _ : Pos d => U x) where
  cb := ⟨contDiff_const, fun n y => by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hU.cb.abs_le x
    · rw [iteratedFDeriv_const_of_ne hn]; simpa using hU.cb.nonneg zero_le_one n⟩
  lower _ := hU.lower x
  upper _ := hU.upper x

theorem norm_ham_apply_le (hm : CbB 1 B m) {U : Pos d → ℝ} (hU : CbB 1 B U) (h : ℝ) (u : L2 d) :
    ‖ham h m U u‖ ≤ 2 * B 0 * ‖u‖ := by
  have hB := hm.nonneg zero_le_one 0
  have h1 := norm_opP_le hB hm.abs_le h u
  have h2 := norm_opX_le hB hU.abs_le u
  rw [ham, _root_.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith)

theorem norm_prop_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (u : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖prop A s u - prop A (-s) u‖ ≤ 2 * ‖A u‖ * s := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => prop A s u) (f' := fun s => I • A (prop A s u)) (C := ‖A u‖) (x := -s) (y := s)
    (fun r _ => (hasDerivAt_prop_apply A u r).hasDerivWithinAt) (fun r _ => by
      rw [norm_smul, Complex.norm_I, one_mul, apply_prop_apply, norm_prop_apply hA])
    (mem_univ _) (mem_univ _)
  refine h1.trans_eq ?_
  rw [Real.norm_of_nonneg (by linarith)]; ring

theorem abs_symb_le (hm : CbB 1 B m) {U : Pos d → ℝ} (hU : CbB 1 B U) (x p : Pos d) :
    |m p - U x| ≤ 2 * B 0 :=
  (abs_sub _ _).trans (by linarith [hm.abs_le p, hU.abs_le x])

/-! ### Longer times -/

/-- The matrix elements that occur, with a power of `s`. -/
def mel (m : Pos d → ℝ) (χ β : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (r : ℕ)
    (s : ℝ) : ℂ :=
  ((2 * Real.pi * h) ^ d : ℝ) *
    ⟪pt h x χ, prop (ham h m U) s ((ham h m U ^ r) (pt h x β))⟫_ℂ

theorem hasDerivAt_mel (χ β : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (r : ℕ) (s : ℝ) :
    HasDerivAt (mel m χ β U h x r) (I * mel m χ β U h x (r + 1) s) s := by
  have h1 := (((innerSL ℂ (pt h x χ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
    (hasDerivAt_prop_apply (ham h m U) ((ham h m U ^ r) (pt h x β)) s)).const_mul
      (((2 * Real.pi * h) ^ d : ℝ) : ℂ)
  refine h1.congr_deriv ?_
  rw [mel, pow_succ', mul_apply_eq_comp, ← apply_prop_apply]
  change _ * ⟪pt h x χ, I • _⟫_ℂ = _
  rw [inner_smul_right]; ring

theorem continuous_mel (χ β : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (r : ℕ) :
    Continuous (mel m χ β U h x r) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_mel χ β U h x r s).continuousAt

theorem lamInt_mel (hk : IsSmoother t₀ k) {h : ℝ} (hh : 0 < h) (χ β : 𝓢(Pos d, ℂ))
    (U : Pos d → ℝ) (x : Pos d) (r : ℕ) : LamInt k h (mel m χ β U h x r) :=
  lamInt_of_hasDerivAt hk hh (hasDerivAt_mel χ β U h x r)
    ((continuous_mel χ β U h x (r + 1)).const_mul I)

theorem norm_med_mel (hF : IsFrame B K v₀ t₀ m χ k) {wc : ℝ → ℝ} (hwc : IsWin wc)
    (β : 𝓢(Pos d, ℂ)) (l r N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ U, IsPot B K v₀ U → ∀ (x : Pos d) (h S : ℝ),
      0 < h → h ≤ 1 → 1 ≤ S →
      ‖med k wc h S fun s => (s : ℂ) ^ l * mel m χ β U h x r s‖ ≤ A * (S ^ N)⁻¹ := by
  obtain ⟨A, hA, h1⟩ := medium_sum hF.hv hF.hK hF.ht₀ hF.ht₀' hF.small hF.hm hF.hk hwc.smooth
    hwc.one hwc.zero χ β l r N
  refine ⟨(2 * Real.pi) ^ d * A, by positivity, fun U hU x h S hh hh1 hS => ?_⟩
  have h2 := h1 U hU x h S hh hh1 hS
  have h3 : med k wc h S (fun s => (s : ℂ) ^ l * mel m χ β U h x r s) =
      ((2 * Real.pi * h) ^ d : ℝ) *
        ∫ s : ℝ, ((k (h * s) * (1 - wc (s / S)) * s ^ (l - 1 : ℤ) : ℝ) : ℂ) *
          ⟪pt h x χ, prop (ham h m U) s ((ham h m U ^ r) (pt h x β))⟫_ℂ := by
    rw [med, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [mel]
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hwc.one 0 (by simp)]
    · have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
      rw [zpow_sub_one₀ hs, zpow_natCast]
      push_cast
      ring
  rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (2 * Real.pi * h) ^ d * (A * (h ^ d)⁻¹ * (S ^ N)⁻¹) := by gcongr
    _ = _ := by rw [mul_pow (2 * Real.pi) h d]; field_simp

/-! ### The explicit integrals as matrix elements -/

/-- The function `χ β`. -/
def pf (χ β : 𝓢(Pos d, ℂ)) (p : Pos d) : ℂ := χ p * β p

theorem integrable_pf (χ β : 𝓢(Pos d, ℂ)) : Integrable (pf χ β) := by
  obtain ⟨C, -, hC⟩ := χ.decay 0 0
  refine (β.integrable (μ := volume)).bdd_mul (c := C) χ.continuous.aestronglyMeasurable
    (.of_forall fun p => ?_)
  simpa using hC p

theorem osc_eq_mel (hF : IsFrame B K v₀ t₀ m χ k) (β : 𝓢(Pos d, ℂ)) (c : ℝ) {h : ℝ} (hh : 0 < h)
    (x : Pos d) (s : ℝ) : osc m c (pf χ β) s = mel m χ β (fun _ => c) h x 0 s := by
  rw [mel, pow_zero, one_apply_eq_self, inner_pt_prop_const hF.hm.cb hh]
  simp only [osc, pf, hF.hχ.real]

theorem osc_mul_eq_mel (hF : IsFrame B K v₀ t₀ m χ k) (β : 𝓢(Pos d, ℂ)) {U : Pos d → ℝ}
    (hU : CbB 1 B U) {h : ℝ} (hh : 0 < h) (x : Pos d) (s : ℝ) :
    osc m (U x) (fun p => ((m p - U x : ℝ) : ℂ) * pf χ β p) s =
      mel m χ β (fun _ => U x) h x 1 s := by
  have h1 := hasDerivAt_osc hF.hm.cb.smooth.continuous (abs_symb_le hF.hm.cb hU x)
    (integrable_pf χ β) s
  have h2 : osc m (U x) (pf χ β) = mel m χ β (fun _ => U x) h x 0 :=
    funext fun s => osc_eq_mel hF β (U x) hh x s
  rw [h2] at h1
  exact mul_left_cancel₀ I_ne_zero (h1.unique (hasDerivAt_mel χ β _ h x 0 s))

/-- The energy version `-iu'` of the explicit part. -/
def eAns (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (s : ℝ) : ℂ :=
  -I * deriv (uAns m χ U h x) s

/-- What is needed about the explicit part. -/
theorem explicit_part (hF : IsFrame B K v₀ t₀ m χ k) {wc : ℝ → ℝ} (hwc : IsWin wc) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      (Continuous (uAns m χ U h x) ∧ LamInt k h (uAns m χ U h x) ∧
        ∀ S, 1 ≤ S → ‖med k wc h S (uAns m χ U h x)‖ ≤ A * (S ^ N)⁻¹) ∧
      Continuous (eAns m χ U h x) ∧ LamInt k h (eAns m χ U h x) ∧
        (∀ S, 1 ≤ S → ‖med k wc h S (eAns m χ U h x)‖ ≤ A * (S ^ N)⁻¹) ∧
        ∀ s, 0 < s → s ≤ 1 → ‖eAns m χ U h x s - eAns m χ U h x (-s)‖ ≤ A * s := by
  have hB := hF.hm.cb.nonneg zero_le_one 0
  have hmc := hF.hm.cb.smooth.continuous
  obtain ⟨ι, _, F, n, c, C, hC, hc, hw⟩ := polyFam_wAns (B := B) (K := K) (v₀ := v₀) m χ
  choose A₀ hA₀ h0 using fun i => norm_med_mel hF hwc (F i) (n i) 0 N
  choose A₁ hA₁ h1 using fun i => norm_med_mel hF hwc (F i) (n i - 1) 0 N
  choose A₂ hA₂ h2 using fun i => norm_med_mel hF hwc (F i) (n i) 1 N
  let J : ι → ℝ := fun i => ∫ p, ‖pf χ (F i) p‖
  have hJ : ∀ i, 0 ≤ J i := fun i => integral_nonneg fun p => norm_nonneg _
  let L : ι → ℝ := fun i => n i * (2 * (2 * B 0 + 1) * J i) +
    2 * (2 * B 0 + 1) * (2 * B 0 * J i)
  have hL : ∀ i, 0 ≤ L i := fun i => by have := hJ i; positivity
  refine ⟨C * ∑ i, (A₀ i + (n i * A₁ i + A₂ i) + L i),
    mul_nonneg hC (Finset.sum_nonneg fun i _ => by
      have := hA₀ i; have := hA₁ i; have := hA₂ i; have := hL i; positivity),
    fun U hU h hh hh1 x => ?_⟩
  have hq : (U, h, x) ∈ Par d B K v₀ := ⟨hU, hh, hh1⟩
  have hR := abs_symb_le hF.hm.cb hU.cb x
  let c' : ι → ℂ := c (U, h, x)
  have hc' : ∀ i, ‖c' i‖ ≤ C := hc _ hq
  let f : ι → Pos d → ℂ := fun i => pf χ (F i)
  let f' : ι → Pos d → ℂ := fun i p => ((m p - U x : ℝ) : ℂ) * pf χ (F i) p
  have hf : ∀ i, Integrable (f i) := fun i => integrable_pf _ _
  have hf' : ∀ i, Integrable (f' i) := fun i => integrable_a_mul hmc hR (hf i)
  have hu : ∀ s, uAns m χ U h x s = ∑ i, c' i * ((s : ℂ) ^ n i * osc m (U x) (f i) s) := by
    intro s
    have e1 : ∀ p, χ p * wAns m χ U h x s p * cexp (I * ((s * (m p - U x) : ℝ) : ℂ)) =
        ∑ i, c' i * ((s : ℂ) ^ n i *
          (pf χ (F i) p * cexp (I * ((s * (m p - U x) : ℝ) : ℂ)))) := fun p => by
      have := hw _ hq s
      simp only at this
      rw [this, _root_.sum_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [_root_.smul_apply, smul_eq_mul, pf, c']
      ring
    rw [uAns]
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => ((integrable_osc hmc (hf i) s).const_mul _).const_mul _]
    simp only [integral_const_mul]
    rfl
  have hu' : uAns m χ U h x = fun s : ℝ => ∑ i, c' i * ((s : ℂ) ^ n i * osc m (U x) (f i) s) :=
    funext hu
  have hd : ∀ i (s : ℝ), HasDerivAt (fun s : ℝ => (s : ℂ) ^ n i * osc m (U x) (f i) s)
      (n i * (s : ℂ) ^ (n i - 1) * osc m (U x) (f i) s +
        (s : ℂ) ^ n i * (I * osc m (U x) (f' i) s)) s := fun i s => by
    have e1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ n i) (n i * (s : ℂ) ^ (n i - 1)) s := by
      simpa using (hasDerivAt_pow (n i) (s : ℂ)).comp_ofReal
    exact e1.mul (hasDerivAt_osc hmc hR (hf i) s)
  have he : ∀ s, eAns m χ U h x s = ∑ i, c' i * (-I * n i *
      ((s : ℂ) ^ (n i - 1) * osc m (U x) (f i) s) + (s : ℂ) ^ n i * osc m (U x) (f' i) s) := by
    intro s
    rw [eAns, hu', (HasDerivAt.fun_sum fun i _ => (hd i s).const_mul (c' i)).deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-c' i * (s : ℂ) ^ n i * osc m (U x) (f' i) s) * I_mul_I
  have he' : eAns m χ U h x = _ := funext he
  have hco : ∀ i, Continuous (osc m (U x) (f i)) := fun i => continuous_osc hmc hR (hf i)
  have hco' : ∀ i, Continuous (osc m (U x) (f' i)) := fun i => continuous_osc hmc hR (hf' i)
  have ham : AEMeasurable (fun p => m p - U x) := (hmc.sub continuous_const).measurable.aemeasurable
  have hli : ∀ i j, LamInt k h fun s => (s : ℂ) ^ j * osc m (U x) (f i) s := fun i j =>
    lamInt_pow_integral hF.hk hh ham (hf i) (hf' i) j
  have hli' : ∀ i j, LamInt k h fun s => (s : ℂ) ^ j * osc m (U x) (f' i) s := fun i j =>
    lamInt_pow_integral hF.hk hh ham (hf' i) (integrable_a_mul hmc hR (hf' i)) j
  have hUc := isPot_const hU x
  have hb0 : ∀ i S, 1 ≤ S →
      ‖med k wc h S fun s => (s : ℂ) ^ n i * osc m (U x) (f i) s‖ ≤ A₀ i * (S ^ N)⁻¹ :=
    fun i S hS => by
      simp only [f, osc_eq_mel hF (F i) (U x) hh x]; exact h0 i _ hUc x h S hh hh1 hS
  have hb1 : ∀ i S, 1 ≤ S →
      ‖med k wc h S fun s => (s : ℂ) ^ (n i - 1) * osc m (U x) (f i) s‖ ≤ A₁ i * (S ^ N)⁻¹ :=
    fun i S hS => by
      simp only [f, osc_eq_mel hF (F i) (U x) hh x]; exact h1 i _ hUc x h S hh hh1 hS
  have hb2 : ∀ i S, 1 ≤ S →
      ‖med k wc h S fun s => (s : ℂ) ^ n i * osc m (U x) (f' i) s‖ ≤ A₂ i * (S ^ N)⁻¹ :=
    fun i S hS => by
      simp only [f', osc_mul_eq_mel hF (F i) hU.cb hh x]; exact h2 i _ hUc x h S hh hh1 hS
  have hsum : ∀ (a : ι → ℂ) (b : ι → ℝ) (t : ℝ), 0 ≤ t → (∀ i, ‖a i‖ ≤ b i * t) →
      (∀ i, b i ≤ A₀ i + (n i * A₁ i + A₂ i) + L i) →
      ‖∑ i, c' i * a i‖ ≤ (C * ∑ i, (A₀ i + (n i * A₁ i + A₂ i) + L i)) * t :=
    fun a b t ht ha hb => by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hc' i) ((ha i).trans (by gcongr; exact hb i)) (norm_nonneg _) hC
  have hS0 : ∀ S : ℝ, 1 ≤ S → 0 < S := fun S hS => by linarith
  have hn : ∀ i, 0 ≤ (n i : ℝ) * A₁ i := fun i => mul_nonneg (by positivity) (hA₁ i)
  refine ⟨⟨?_, ?_, fun S hS => ?_⟩, ?_, ?_, fun S hS => ?_, fun s hs hs1 => ?_⟩
  · rw [hu']; fun_prop
  · rw [hu']; exact LamInt.sum _ fun i _ => (hli i _).const_mul _
  · rw [hu', med_sum hF.hk hwc hh (hS0 S hS) fun i => by fun_prop]
    simp only [med_const_mul]
    refine hsum _ A₀ _ (by have := hS0 S hS; positivity) (fun i => hb0 i S hS) fun i => ?_
    linarith [hn i, hA₂ i, hL i]
  · rw [he']; fun_prop
  · rw [he']
    exact LamInt.sum _ fun i _ => (((hli i _).const_mul _).add (hli' i _)).const_mul _
  · rw [he', med_sum hF.hk hwc hh (hS0 S hS) fun i => by fun_prop]
    simp only [med_const_mul]
    refine hsum _ (fun i => n i * A₁ i + A₂ i) _ (by have := hS0 S hS; positivity) (fun i => ?_)
      fun i => by linarith [hA₀ i, hL i]
    rw [med_add hF.hk hwc hh (hS0 S hS) (by fun_prop) (by fun_prop), med_const_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast, add_mul,
      mul_assoc]
    gcongr
    · exact hb1 i S hS
    · exact hb2 i S hS
  · rw [he, he, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine hsum _ L s hs.le (fun i => ?_) fun i => by linarith [hA₀ i, hn i, hA₂ i]
    have hR0 : 0 ≤ 2 * B 0 := by positivity
    have e1 := norm_pow_osc_sub_le hmc hR (hf i) hR0 (n i - 1) hs hs1
    have e2 := norm_pow_osc_sub_le hmc hR (hf' i) hR0 (n i) hs hs1
    have e3 : ∫ p, ‖f' i p‖ ≤ 2 * B 0 * J i := integral_a_mul_le hmc hR (hf i)
    rw [add_sub_add_comm, ← mul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
    simp only [L, add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]; gcongr
    · exact e2.trans (by gcongr)

end Split

open Split in
/-- **P18, (5.2).**  The densities are `Lam` of the explicit part up to `O(h^{5/2})`. -/
theorem splitting (hF : IsFrame B K v₀ t₀ m χ k) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      ‖(rhoSm k m χ U h x : ℂ) - Lam k h (uAns m χ U h x)‖ ≤ A * h ^ (5 / 2 : ℝ) ∧
      ‖(eneSm k m χ U h x : ℂ) - Lam k h (fun s => -I * deriv (uAns m χ U h x) s)‖ ≤
        A * h ^ (5 / 2 : ℝ) := by
  have hB := hF.hm.cb.nonneg zero_le_one 0
  obtain ⟨wc, hwc⟩ := exists_isWin
  obtain ⟨A₀, hA₀, hsmall⟩ := norm_Lam_small hF.hk hwc
  obtain ⟨A₁, hA₁, hex⟩ := explicit_part hF hwc 35
  obtain ⟨A₂, hA₂, hm0⟩ := norm_med_mel hF hwc χ 0 0 35
  obtain ⟨A₃, hA₃, hm1⟩ := norm_med_mel hF hwc χ 0 1 35
  obtain ⟨A₄, hA₄, hans⟩ := ansatz_hasDerivAt hF.hm.cb χ
  obtain ⟨A₅, hA₅, herr⟩ := ansatz_error hF.hm.cb χ
  set c := √((∫ p, ‖χ p‖ ^ 2) / (2 * Real.pi) ^ d)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  set Γ₀ : ℝ := (2 * Real.pi) ^ d
  have hΓ₀ : 0 ≤ Γ₀ := by positivity
  let Q : ℝ := 64 * Γ₀ * c * A₅ + Γ₀ * c * (2 * B 0 * A₅ + A₄) + (A₂ + A₃ + A₁) +
    8 * Γ₀ * c ^ 2 * B 0 ^ 2
  have hQ : 0 ≤ Q := by positivity
  refine ⟨A₀ * Q, by positivity, fun U hU h hh hh1 x => ?_⟩
  obtain ⟨⟨hu1, hu2, hu3⟩, he1, he2, he3, he4⟩ := hex U hU h hh hh1 x
  set H := ham h m U
  have hH : IsSelfAdjoint H := isSelfAdjoint_ham h m U
  set e := pt h x χ
  set Γ : ℝ := (2 * Real.pi * h) ^ d
  have hΓ : 0 ≤ Γ := by positivity
  set η := h ^ (-(d / 2 : ℝ))
  have hη : 0 ≤ η := by positivity
  have hne : ‖e‖ = c * η := norm_pt_eq hh x χ
  have hΓη : Γ * (η * η) = Γ₀ := gamma_mul hh
  have hS1 : 1 ≤ h ^ (-(1 / 14) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by norm_num)
  have hS0 : 0 < h ^ (-(1 / 14) : ℝ) := by positivity
  -- the exact functions
  have hcu : ∀ r, Continuous (mel m χ χ U h x r) := fun r => continuous_mel χ χ U h x r
  have hrho : (rhoSm k m χ U h x : ℂ) = Lam k h (mel m χ χ U h x 0) := by
    rw [rhoSm, Complex.ofReal_mul, dens_gSm hF.hk hh hH, ← Lam_const_mul]
    rfl
  have hene : (eneSm k m χ U h x : ℂ) = Lam k h (mel m χ χ U h x 1) := by
    rw [eneSm, Complex.ofReal_mul, dens_mul_gSm hF.hk hh hH, ← Lam_const_mul]
    exact congrArg (Lam k h) (funext fun s => by rw [mel, pow_one, ← apply_prop_apply])
  -- the remainder
  obtain ⟨r, hr, hrb⟩ := hans U hU.cb x h hh hh1
  have hψ : ∀ s, uAns m χ U h x s = Γ * ⟪e, psiAns m χ U h x s⟫_ℂ := fun s => by
    rw [psiAns, inner_pt_prop_const hF.hm.cb hh, uAns]
    simp only [hF.hχ.real]
  have hψ' : ∀ s, eAns m χ U h x s = Γ * ⟪e, H (psiAns m χ U h x s) - I • r s⟫_ℂ := fun s => by
    have h1 := (((innerSL ℂ e).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hr s)).const_mul
      (Γ : ℂ)
    have h2 : HasDerivAt (uAns m χ U h x) (Γ * ⟪e, I • H (psiAns m χ U h x s) + r s⟫_ℂ) s := by
      rw [funext hψ]; exact h1
    rw [eAns, h2.deriv, inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right]
    linear_combination (-(Γ : ℂ) * ⟪e, H (psiAns m χ U h x s)⟫_ℂ) * I_mul_I
  have herr' : ∀ s, ‖prop H s e - psiAns m χ U h x s‖ ≤
      A₅ * h ^ 3 * |s| * (1 + |s|) ^ 5 * η := fun s => herr U hU.cb x h s hh hh1
  have hΓe : ∀ y : ℝ, Γ * (‖e‖ * (y * η)) = Γ₀ * c * y := fun y => by
    rw [hne, ← hΓη]; ring
  have hin : ∀ (u : L2 d) (y : ℝ), ‖u‖ ≤ y * η → ‖(Γ : ℂ) * ⟪e, u⟫_ℂ‖ ≤ Γ₀ * c * y :=
    fun u y hy => by
      rw [← hΓe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΓ]
      gcongr
      exact (norm_inner_le_norm _ _).trans (by gcongr)
  have hρ : ∀ s, ‖mel m χ χ U h x 0 s - uAns m χ U h x s‖ ≤
      Γ₀ * c * (A₅ * h ^ 3 * |s| * (1 + |s|) ^ 5) := fun s => by
    rw [hψ, mel, pow_zero, one_apply_eq_self, ← mul_sub, ← inner_sub_right]
    exact hin _ _ (herr' s)
  have hρE : ∀ s, ‖mel m χ χ U h x 1 s - eAns m χ U h x s‖ ≤
      Γ₀ * c * ((2 * B 0 * A₅ + A₄) * h ^ 3 * (1 + |s|) ^ 6) := fun s => by
    rw [hψ', mel, pow_one, ← apply_prop_apply, ← mul_sub, ← inner_sub_right]
    refine hin _ _ ?_
    have e1 : H (prop H s e) - (H (psiAns m χ U h x s) - I • r s) =
        H (prop H s e - psiAns m χ U h x s) + I • r s := by rw [map_sub]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have a1 : ‖H (prop H s e - psiAns m χ U h x s)‖ ≤
        2 * B 0 * (A₅ * h ^ 3 * |s| * (1 + |s|) ^ 5 * η) :=
      (norm_ham_apply_le hF.hm.cb hU.cb h _).trans (by gcongr; exact herr' s)
    have hs0 := abs_nonneg s
    have a2 : |s| * (1 + |s|) ^ 5 ≤ (1 + |s|) ^ 6 := by
      rw [pow_succ' _ 5]; gcongr; linarith
    have a3 : (1 + |s|) ^ 5 ≤ (1 + |s|) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc _ ≤ 2 * B 0 * A₅ * h ^ 3 * (|s| * (1 + |s|) ^ 5) * η +
          A₄ * h ^ 3 * (1 + |s|) ^ 5 * η := add_le_add (a1.trans_eq (by ring)) (hrb s)
      _ ≤ 2 * B 0 * A₅ * h ^ 3 * (1 + |s|) ^ 6 * η + A₄ * h ^ 3 * (1 + |s|) ^ 6 * η := by gcongr
      _ = _ := by ring
  have hh3 : h ^ 3 ≤ 1 := pow_le_one₀ hh.le hh1
  constructor
  · rw [hrho, ← Lam_sub (lamInt_mel hF.hk hh χ χ U x 0) hu2]
    refine hsmall h hh hh1 (fun s => mel m χ χ U h x 0 s - uAns m χ U h x s) ((hcu 0).sub hu1)
      ((lamInt_mel hF.hk hh χ χ U x 0).sub hu2) Q hQ
      (fun s => ?_) (fun s hs hs1 => ?_) ?_
    · have hs0 := abs_nonneg s
      refine (hρ s).trans ?_
      calc _ = Γ₀ * c * A₅ * h ^ 3 * (|s| * (1 + |s|) ^ 5) := by ring
        _ ≤ Q * h ^ 3 * (1 + |s|) ^ 6 := by
            gcongr
            · have : 0 ≤ Γ₀ * c * A₅ := by positivity
              have : 0 ≤ Γ₀ * c * (2 * B 0 * A₅ + A₄) + (A₂ + A₃ + A₁) +
                8 * Γ₀ * c ^ 2 * B 0 ^ 2 := by positivity
              simp only [Q]; linarith
            · rw [pow_succ' _ 5]; gcongr; linarith
    · refine (norm_sub_le _ _).trans ?_
      have b1 := hρ s
      have b2 := hρ (-s)
      rw [abs_neg] at b2
      rw [abs_of_pos hs] at b1 b2
      have b3 : Γ₀ * c * (A₅ * h ^ 3 * s * (1 + s) ^ 5) ≤ 32 * (Γ₀ * c * A₅) * s := by
        calc _ ≤ Γ₀ * c * (A₅ * 1 * s * (1 + 1) ^ 5) := by gcongr
          _ = _ := by ring
      have : 0 ≤ (Γ₀ * c * (2 * B 0 * A₅ + A₄) + (A₂ + A₃ + A₁) +
                8 * Γ₀ * c ^ 2 * B 0 ^ 2) * s := by positivity
      simp only [Q]; linarith
    · rw [med_sub hF.hk hwc hh hS0 (hcu 0) hu1]
      refine (norm_sub_le _ _).trans ?_
      have b1 := hm0 U hU x h _ hh hh1 hS1
      simp only [pow_zero, one_mul] at b1
      refine (add_le_add b1 (hu3 _ hS1)).trans ?_
      rw [← add_mul]
      gcongr
      have : 0 ≤ 64 * Γ₀ * c * A₅ + Γ₀ * c * (2 * B 0 * A₅ + A₄) + 8 * Γ₀ * c ^ 2 * B 0 ^ 2 := by
        positivity
      simp only [Q]; linarith
  · rw [hene]
    change ‖_ - Lam k h (eAns m χ U h x)‖ ≤ _
    rw [← Lam_sub (lamInt_mel hF.hk hh χ χ U x 1) he2]
    refine hsmall h hh hh1 (fun s => mel m χ χ U h x 1 s - eAns m χ U h x s) ((hcu 1).sub he1)
      ((lamInt_mel hF.hk hh χ χ U x 1).sub he2) Q hQ
      (fun s => ?_) (fun s hs hs1 => ?_) ?_
    · refine (hρE s).trans ?_
      calc _ = Γ₀ * c * (2 * B 0 * A₅ + A₄) * h ^ 3 * (1 + |s|) ^ 6 := by ring
        _ ≤ Q * h ^ 3 * (1 + |s|) ^ 6 := by
            gcongr
            have : 0 ≤ 64 * Γ₀ * c * A₅ + (A₂ + A₃ + A₁) + 8 * Γ₀ * c ^ 2 * B 0 ^ 2 := by
              positivity
            simp only [Q]; linarith
    · have b1 : ‖mel m χ χ U h x 1 s - mel m χ χ U h x 1 (-s)‖ ≤ 8 * Γ₀ * c ^ 2 * B 0 ^ 2 * s := by
        have a1 : ‖H (prop H s e - prop H (-s) e)‖ ≤ (8 * B 0 ^ 2 * s * c) * η := by
          refine (norm_ham_apply_le hF.hm.cb hU.cb h _).trans ?_
          have a2 := norm_prop_sub_le hH e hs.le
          have a3 := norm_ham_apply_le hF.hm.cb hU.cb h e
          calc _ ≤ 2 * B 0 * (2 * (2 * B 0 * ‖e‖) * s) := by
                gcongr; exact a2.trans (by gcongr)
            _ = _ := by rw [hne]; ring
        simp only [mel, pow_one, ← apply_prop_apply]
        rw [← mul_sub, ← inner_sub_right, ← map_sub]
        exact (hin _ _ a1).trans_eq (by ring)
      have b2 := he4 s hs hs1
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
      rw [← add_mul]
      gcongr
      have : 0 ≤ 64 * Γ₀ * c * A₅ + Γ₀ * c * (2 * B 0 * A₅ + A₄) + (A₂ + A₃) := by positivity
      simp only [Q]; linarith
    · rw [med_sub hF.hk hwc hh hS0 (hcu 1) he1]
      refine (norm_sub_le _ _).trans ?_
      have b1 := hm1 U hU x h _ hh hh1 hS1
      simp only [pow_zero, one_mul] at b1
      refine (add_le_add b1 (he3 _ hS1)).trans ?_
      rw [← add_mul]
      gcongr
      have : 0 ≤ 64 * Γ₀ * c * A₅ + Γ₀ * c * (2 * B 0 * A₅ + A₄) + 8 * Γ₀ * c ^ 2 * B 0 ^ 2 := by
        positivity
      simp only [Q]; linarith

end Op

end NextOrder
