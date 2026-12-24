module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.Short.DensityFormula
public import NextOrder.Short.ShortInput
public import NextOrder.Assembly.Hamiltonian
public import NextOrder.Profile.Functions

/-!
# Windows on `ℝ^d` (package B4)

`win κ s = g(s-1) - g(s)`, `g = gSm κ`, is the integral of the kernel `κ^ ≥ 0` over `[s-1,s]`.  So
it is `≥ 0`, bounded from below on `[0,1]`, band-limited with the band of `κ`, and decreases
rapidly.

**The shift trick.**  `H_{U+ch}/h = H_U/h - c`.  Hence the density of `win(H_U/h - n)` is the
difference of the densities of `g(H/h)` for the potentials `U+(n+1)h` and `U+nh`.  By
`Op.density_formula` it is, times `(2πh)^d`, at most `C h + A(B) h²`, where `C` is a Lipschitz
constant of `w ↦ |B₁| w^{d/2}` on `[v₀,K²]`; it does not depend on the bounds `B`.

A window `lam` is at most `c⁻¹ ∑_n a_n win(·-n)` plus its values far out, which are `O(h^∞)`.

Main results: `window_whole`, `LFrame.step`, `Rapid.exists_window`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

namespace B4

/-! ## 1. Rapidly decreasing functions -/

theorem rapid_nonneg_const {lam : ℝ → ℝ} (h : Rapid lam) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s, (1 + |s|) ^ n * |lam s| ≤ C := by
  obtain ⟨C, hC⟩ := h n
  exact ⟨C, le_trans (by positivity) (hC 0), hC⟩

theorem rapid_shift {F : ℝ → ℝ} (h : Rapid F) (c : ℝ) : Rapid fun s => F (s - c) := by
  intro n
  obtain ⟨C, hC, H⟩ := rapid_nonneg_const h n
  refine ⟨(1 + |c|) ^ n * C, fun s => ?_⟩
  have h1 : 1 + |s| ≤ (1 + |c|) * (1 + |s - c|) := by
    have := abs_add_le (s - c) c
    rw [sub_add_cancel] at this
    nlinarith [abs_nonneg c, abs_nonneg (s - c)]
  calc (1 + |s|) ^ n * |F (s - c)| ≤ ((1 + |c|) * (1 + |s - c|)) ^ n * |F (s - c)| := by gcongr
    _ = (1 + |c|) ^ n * ((1 + |s - c|) ^ n * |F (s - c)|) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact H _

/-- Band-limited functions with all moments decrease rapidly. -/
theorem rapid_of_band {F : ℝ → ℝ} (h : Band F) : Rapid F := by
  intro n
  obtain ⟨S, hS⟩ := h.exists_schwartz
  refine ⟨2 ^ n * (Finset.Iic (n, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) S,
    fun y => ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) (k := n) (n := 0)
    le_rfl le_rfl S y
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hS, Complex.norm_real, Real.norm_eq_abs] at h1

/-! ## 2. The basic window -/

/-- `win κ s = g(s-1) - g(s) = ∫_{s-1}^s κ^`, `g = gSm κ`. -/
def win (κ : ℝ → ℝ) (s : ℝ) : ℝ := gSm κ (s - 1) - gSm κ s

theorem continuous_win (hk : IsSmoother t₀ κ) : Continuous (win κ) :=
  ((Op.continuous_gSm hk).comp (continuous_id.sub continuous_const)).sub (Op.continuous_gSm hk)

theorem gSm_antitone (hk : IsSmoother t₀ κ) (h0 : ∀ e, 0 ≤ Op.kapOf κ e) : Antitone (gSm κ) :=
  antitone_of_deriv_nonpos (fun e => (Op.hasDerivAt_gSm hk e).differentiableAt) fun e => by
    rw [(Op.hasDerivAt_gSm hk e).deriv]; linarith [h0 e]

theorem win_nonneg (hk : IsSmoother t₀ κ) (h0 : ∀ e, 0 ≤ Op.kapOf κ e) (s : ℝ) : 0 ≤ win κ s :=
  sub_nonneg.2 (gSm_antitone hk h0 (by linarith))

theorem win_ge (hk : IsSmoother t₀ κ) {c : ℝ} (hc : ∀ e, |e| ≤ 1 → c ≤ Op.kapOf κ e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : c ≤ win κ s := by
  have h1 := (convex_Icc (s - 1) s).image_sub_le_mul_sub_of_deriv_le (f := gSm κ) (C := -c)
    (Op.continuous_gSm hk).continuousOn
    (fun e _ => (Op.hasDerivAt_gSm hk e).differentiableAt.differentiableWithinAt)
    (fun e he => by
      rw [interior_Icc] at he
      rw [(Op.hasDerivAt_gSm hk e).deriv]
      have := hc e (abs_le.2 ⟨by linarith [he.1, hs.1], by linarith [he.2, hs.2]⟩)
      linarith) (s - 1) ⟨le_rfl, by linarith⟩ s ⟨by linarith, le_rfl⟩ (by linarith)
  rw [win]
  linarith

/-- The window is band-limited, with the band of `κ`. -/
theorem band_win (hk : IsSmoother t₀ κ) :
    Band (win κ) ∧ ∀ t, t₀ ≤ |t| → hatR (win κ) t = 0 := by
  have hb := Op.band_kapOf hk
  have hi := Op.integrable_kapOf hk
  have e1 : ∀ t, hatR (fun e => Op.kapOf κ (e - 1)) t = cexp (-(I * t)) * hatR (Op.kapOf κ) t := by
    intro t
    have := integral_sub_right_eq_self (μ := volume)
      (fun e : ℝ => (Op.kapOf κ e : ℂ) * cexp (-(I * t * (e + 1 : ℝ)))) 1
    simp only [sub_add_cancel] at this
    rw [hatR, this, hatR, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun e => ?_)
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hb1 : Band fun e => Op.kapOf κ (e - 1) := by
    refine ⟨hb.cont.comp (continuous_id.sub continuous_const), fun n => ?_, ?_⟩
    · obtain ⟨C, hC, H⟩ := rapid_nonneg_const (rapid_shift (rapid_of_band hb) 1) (n + 2)
      have hc : Continuous fun e => Op.kapOf κ (e - 1) :=
        hb.cont.comp (continuous_id.sub continuous_const)
      refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop) (.of_forall fun e => ?_)
      rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (H e)
      have h1 : 1 + e ^ 2 ≤ (1 + |e|) ^ 2 := by nlinarith [abs_nonneg e, sq_abs e]
      have h2 : |e| ^ n ≤ (1 + |e|) ^ n := by gcongr; linarith
      calc _ = |e| ^ n * (1 + e ^ 2) * |Op.kapOf κ (e - 1)| := by ring
        _ ≤ (1 + |e|) ^ n * (1 + |e|) ^ 2 * |Op.kapOf κ (e - 1)| := by gcongr
        _ = _ := by rw [pow_add]
    · rw [funext e1]
      exact hb.compact.mul_left
  have hu := hb1.sub hb
  have h0 : ∫ s, (Op.kapOf κ (s - 1) - Op.kapOf κ s) = 0 := by
    rw [integral_sub (hi.comp_sub_right 1) hi, integral_sub_right_eq_self, sub_self]
  have e2 : win κ = fun ε => ∫ s in Ioi ε, (Op.kapOf κ (s - 1) - Op.kapOf κ s) := by
    funext ε
    rw [integral_sub (hi.comp_sub_right 1).integrableOn hi.integrableOn, win,
      Op.gSm_eq_integral hk, Op.gSm_eq_integral hk]
    congr 1
    have := (measurePreserving_sub_right volume (1 : ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.subRight (1 : ℝ)).measurableEmbedding (Op.kapOf κ) (Ioi (ε - 1))
    rw [← this]
    congr 2
    ext s
    simp
  obtain ⟨h1, h2⟩ := hu.tail h0
  rw [← e2] at h1 h2
  refine ⟨h1, fun t ht => ?_⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [abs_zero] at ht
    linarith [hk.pos]
  rw [h2 t ht0, hatR_sub hb1.integrable hi, e1, Op.hatR_kapOf hk, hk.supp t ht]
  simp

theorem rapid_win (hk : IsSmoother t₀ κ) : Rapid (win κ) := rapid_of_band (band_win hk).1

/-! ## 3. Shifts of the potential -/

theorem fcal_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    fcal f (T - ((c : ℝ) : ℂ) • 1) = fcal (fun t => f (t - c)) T := by
  have e : T - ((c : ℝ) : ℂ) • 1 = fcal (fun t => t - c) T := by
    rw [Asm.fcal_sub (f := fun t => t) continuous_id continuous_const, Asm.fcal_const c hT,
      Asm.fcal_id hT]
  rw [e]
  exact (cfc_comp f (fun t => t - c) T hT hf.continuousOn (by fun_prop)).symm

/-- Adding `ch` to the potential shifts the energy `H/h` by `-c`. -/
theorem dens_shift {h : ℝ} (hh : 0 < h) (m : Pos d → ℝ) {U : Pos d → ℝ}
    (hU : MemLp (fun x => (U x : ℂ)) ∞ (volume : Measure (Pos d))) (χ : 𝓢(Pos d, ℂ)) {f : ℝ → ℝ}
    (hf : Continuous f) (c : ℝ) (x : Pos d) :
    dens h m (fun x => U x + c * h) χ f x = dens h m U χ (fun ε => f (ε - c)) x := by
  have hs := Op.isSelfAdjoint_hamh h m U
  have e1 : hamh h m (fun x => U x + c * h) = hamh h m U - ((c : ℝ) : ℂ) • 1 := by
    have h1 : opX (fun x => U x + c * h) = opX U + ((c * h : ℝ) : ℂ) • (1 : L2 d →L[ℂ] L2 d) := by
      rw [← Op.opX_const, opX, opX, opX]
      have := Kinetic.mulFn_add (K := ℂ) hU (memLp_top_const ((c * h : ℝ) : ℂ))
      rw [← this]
      congr 1; funext x; push_cast; ring
    rw [hamh, hamh, ham, ham, h1, ← sub_sub, smul_sub, smul_smul]
    congr 2
    push_cast; field_simp
  rw [dens, dens, e1, fcal_sub_const hf c hs]

/-- The bounds `B`, with a larger bound for the functions themselves. -/
def shiftB (B : ℕ → ℝ) (n : ℕ) : ℝ := B n + if n = 0 then 1 else 0

theorem le_shiftB (B : ℕ → ℝ) (n : ℕ) : B n ≤ shiftB B n := by
  rw [shiftB]; split_ifs <;> linarith

theorem isFrame_shiftB (hF : IsFrame B K v₀ t₀ m χ κ) : IsFrame (shiftB B) K v₀ t₀ m χ κ where
  hv := hF.hv
  hK := hF.hK
  ht₀ := hF.ht₀
  ht₀' := hF.ht₀'
  small := by simpa [shiftB] using hF.small
  hm := ⟨hF.hm.cb.mono (le_shiftB B), hF.hm.eq_sq, hF.hm.ge⟩
  hχ := hF.hχ
  hk := hF.hk

theorem isPot_shift {U : Pos d → ℝ} (hU : IsPot B K v₀ U) (h1 : ∀ x, 2 * v₀ ≤ U x)
    (h2 : ∀ x, U x ≤ K ^ 2 - 2) {c : ℝ} (hc : |c| ≤ min v₀ 1) :
    IsPot (shiftB B) K v₀ fun x => U x + c := by
  have h3 := abs_le.1 (hc.trans (min_le_left _ _))
  have h4 := abs_le.1 (hc.trans (min_le_right _ _))
  refine ⟨((hU.cb.add zero_le_one (CbB.const 1 c)).mono fun n => ?_), fun x => ?_, fun x => ?_⟩
  · rw [shiftB]
    split_ifs with hn
    · linarith [hc.trans (min_le_right _ _)]
    · linarith
  · linarith [h1 x, h3.1]
  · linarith [h2 x, h4.2]

/-- **One window**, with a constant `C` that depends on `d`, `K`, `v₀` only.  The bounds `B` enter
at the order `h²`. -/
theorem dens_win_le (hd : 1 ≤ d) (K : ℝ) {v₀ : ℝ} (hv : 0 < v₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {B : ℕ → ℝ} {t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ},
    IsFrame B K v₀ t₀ m χ κ → ∃ A : ℝ, 0 ≤ A ∧ ∀ (U : Pos d → ℝ) (h : ℝ), 0 < h → h ≤ 1 →
      IsPot B K v₀ U → (∀ x, 2 * v₀ ≤ U x) → (∀ x, U x ≤ K ^ 2 - 2) → ∀ n : ℝ,
      |n * h| ≤ min v₀ 1 → |(n + 1) * h| ≤ min v₀ 1 → ∀ x,
        (2 * Real.pi * h) ^ d * dens h m U χ (fun s => win κ (s - n)) x ≤ C * h + A * h ^ 2 := by
  obtain ⟨C, hC, HC⟩ := Op.Cell.exists_rpow_lipschitz hv (K ^ 2) (d / 2 : ℝ)
  have hvol : 0 ≤ Op.volB d := measureReal_nonneg
  refine ⟨Op.volB d * C, mul_nonneg hvol hC, fun {B t₀ m χ κ} hF => ?_⟩
  obtain ⟨A, hA, H⟩ := Op.density_formula (isFrame_shiftB hF) hd
  refine ⟨2 * A, by positivity, fun U h hh hh1 hU hl hu n hn hn1 x => ?_⟩
  have hg := Op.continuous_gSm hF.hk
  have hp := isPot_shift hU hl hu hn
  have hp1 := isPot_shift hU hl hu hn1
  have h1 := H _ hp h hh hh1 x
  have h2 := H _ hp1 h hh hh1 x
  rw [Op.rhoSm, dens_shift hh _ hU.cb.memLp _ hg] at h1 h2
  have h3 := (HC _ ⟨hp1.lower x, (hp1.upper x).trans (by linarith)⟩).2 _
    ⟨hp.lower x, (hp.upper x).trans (by linarith)⟩
  have h4 : |Op.volB d * (U x + (n + 1) * h) ^ (d / 2 : ℝ) -
      Op.volB d * (U x + n * h) ^ (d / 2 : ℝ)| ≤ Op.volB d * C * h := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hvol]
    refine (mul_le_mul_of_nonneg_left h3 hvol).trans_eq ?_
    rw [show U x + (n + 1) * h - (U x + n * h) = h by ring, abs_of_pos hh]; ring
  have e : dens h m U χ (fun s => win κ (s - n)) x =
      dens h m U χ (fun s => gSm κ (s - (n + 1))) x - dens h m U χ (fun s => gSm κ (s - n)) x := by
    have e1 : (fun s => win κ (s - n)) = fun s => gSm κ (s - (n + 1)) - gSm κ (s - n) := by
      funext s; rw [win, sub_sub]
    have hc : ∀ b : ℝ, Continuous fun s => gSm κ (s - b) := fun b =>
      hg.comp (continuous_id.sub continuous_const)
    rw [e1, dens, Asm.fcal_sub_apply (hc _) (hc _) (hamh h m U), inner_sub_right, sub_re]
    rfl
  rw [e, mul_sub]
  rw [abs_le] at h1 h2 h4
  linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-! ## 4. Arbitrary windows -/

theorem IsWindow.a_nonneg {lam : ℝ → ℝ} {a : ℤ → ℝ} (h : IsWindow lam a) (n : ℤ) : 0 ≤ a n :=
  (h.nonneg n).trans (h.le n n ⟨le_rfl, by linarith⟩)

theorem IsWindow.sum_le {lam : ℝ → ℝ} {a : ℤ → ℝ} (h : IsWindow lam a) (s : Finset ℤ) :
    ∑ n ∈ s, a n ≤ ∑' n, a n := h.summable.sum_le_tsum s fun n _ => IsWindow.a_nonneg h n

/-- `lam ≤ c⁻¹ ∑_{-N ≤ n < N} a_n win(·-n)` on `[-N,N)`. -/
theorem IsWindow.le_sum {lam : ℝ → ℝ} {a : ℤ → ℝ} (h : IsWindow lam a) (hk : IsSmoother t₀ κ)
    (h0 : ∀ e, 0 ≤ Op.kapOf κ e) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ e, |e| ≤ 1 → c ≤ Op.kapOf κ e) (N : ℕ) {s : ℝ} (hs : s ∈ Ico (-N : ℝ) N) :
    lam s ≤ c⁻¹ * ∑ n ∈ Finset.Ico (-N : ℤ) N, a n * win κ (s - n) := by
  have h1 : ⌊s⌋ ∈ Finset.Ico (-N : ℤ) N := by
    rw [Finset.mem_Ico, Int.le_floor, Int.floor_lt]
    exact ⟨by push_cast; exact hs.1, by push_cast; exact hs.2⟩
  have h2 := Finset.single_le_sum (f := fun n : ℤ => a n * win κ (s - n))
    (fun n _ => mul_nonneg (IsWindow.a_nonneg h n) (win_nonneg hk h0 _)) h1
  have h3 := win_ge hk hc (s := s - ⌊s⌋) ⟨sub_nonneg.2 (Int.floor_le s),
    by linarith [Int.lt_floor_add_one s]⟩
  have h4 := h.le ⌊s⌋ s ⟨Int.floor_le s, (Int.lt_floor_add_one s).le⟩
  calc lam s ≤ a ⌊s⌋ := h4
    _ = c⁻¹ * (a ⌊s⌋ * c) := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) (inv_nonneg.2 hc0.le)
      exact mul_le_mul_of_nonneg_left h3 (IsWindow.a_nonneg h _)

/-- A constant `D` in the bound of `lam`, and a number `h₀`, such that an error `E D h` is absorbed
for `h ≤ h₀`.  (If `∑ a_n = 0`, then `lam = 0` and `D = 0`.) -/
theorem IsWindow.exists_absorb {lam : ℝ → ℝ} {a : ℤ → ℝ} (h : IsWindow lam a) (n : ℕ) {E : ℝ}
    (hE : 0 ≤ E) : ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧ (∀ s, (1 + |s|) ^ n * lam s ≤ D) ∧
      ∀ h, 0 < h → h ≤ h₀ → E * D * h ≤ ∑' n, a n := by
  obtain ⟨D, hD, H⟩ := rapid_nonneg_const h.rapid n
  have hS : 0 ≤ ∑' n, a n := tsum_nonneg (IsWindow.a_nonneg h)
  rcases hS.eq_or_lt with hS0 | hS0
  · refine ⟨0, 1, le_rfl, one_pos, fun s => ?_, fun _ _ _ => by simp [← hS0]⟩
    have h1 := h.le ⌊s⌋ s ⟨Int.floor_le s, (Int.lt_floor_add_one s).le⟩
    have h2 := IsWindow.sum_le h {⌊s⌋}
    rw [Finset.sum_singleton, ← hS0] at h2
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h1.trans h2)
  · refine ⟨D, (∑' n, a n) / (E * D + 1), hD, by positivity, fun s => ?_, fun h hh hle => ?_⟩
    · have := H s
      rwa [abs_of_nonneg (h.nonneg s)] at this
    · rw [le_div_iff₀ (by positivity)] at hle
      nlinarith [mul_nonneg hE hD]

/-- The number `N` of windows: `Nh ≤ r`, and `1+|s| ≥ r/h` outside `[-N,N)`. -/
theorem exists_num {r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) : ∃ N : ℕ, N * h ≤ r ∧
    ∀ s : ℝ, s ∉ Ico (-N : ℝ) N → r / h ≤ 1 + |s| := by
  refine ⟨⌊r / h⌋₊, ?_, fun s hs => ?_⟩
  · rw [← le_div_iff₀ hh]; exact Nat.floor_le (by positivity)
  · have h1 := (Nat.lt_floor_add_one (r / h)).le
    have h2 : (⌊r / h⌋₊ : ℝ) ≤ |s| := by
      by_contra h3
      rw [not_le, abs_lt] at h3
      exact hs ⟨h3.1.le, h3.2⟩
    linarith

/-- All integers in the sum of `IsWindow.le_sum` satisfy the conditions of `dens_win_le`. -/
theorem num_bounds {N : ℕ} {r h : ℝ} (hh : 0 < h) (hN : N * h ≤ r) {n : ℤ}
    (hn : n ∈ Finset.Ico (-N : ℤ) N) : |(n : ℝ) * h| ≤ r ∧ |((n : ℝ) + 1) * h| ≤ r := by
  rw [Finset.mem_Ico] at hn
  have h1 : (-N : ℝ) ≤ n := by exact_mod_cast hn.1
  have h2 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn.2
  constructor
  · rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_right (abs_le.2 ⟨h1, by linarith⟩) hh.le).trans hN
  · rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, h2⟩) hh.le).trans hN

/-- The sum over the windows of `IsWindow.le_sum`, each of which contributes at most `M`. -/
theorem sum_win_le {a : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a) {c M : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (s : Finset ℤ) {w : ℤ → ℝ} (hw : ∀ n ∈ s, w n ≤ M) :
    c⁻¹ * ∑ n ∈ s, a n * w n ≤ c⁻¹ * M * ∑' n, a n := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
  calc ∑ n ∈ s, a n * w n ≤ ∑ n ∈ s, a n * M :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hw n hn) (ha n)
    _ = M * ∑ n ∈ s, a n := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum s fun n _ => ha n) hM

theorem dens_mono_all {h : ℝ} (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) {f₁ f₂ : ℝ → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hf : ∀ ε, f₁ ε ≤ f₂ ε) (x : Pos d) :
    dens h m U χ f₁ x ≤ dens h m U χ f₂ x := by
  have h1 := Kinetic.form_nonneg (Asm.fcal_nonneg (f := fun ε => f₂ ε - f₁ ε)
    (fun ε => sub_nonneg.2 (hf ε)) (hamh h m U)) (pt h x χ)
  rw [Asm.fcal_sub_apply h₂ h₁ (hamh h m U), inner_sub_right, sub_re] at h1
  exact sub_nonneg.1 h1

theorem dens_const {h : ℝ} (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (c : ℝ) (x : Pos d) :
    dens h m U χ (fun _ => c) x = c * ‖pt h x χ‖ ^ 2 := by
  rw [dens, Asm.fcal_const c (Op.isSelfAdjoint_hamh h m U)]
  change (⟪pt h x χ, (c : ℂ) • pt h x χ⟫_ℂ).re = _
  rw [inner_smul_right, re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem dens_finset_sum {h : ℝ} (m U : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) (b : ι → ℝ) (x : Pos d) :
    dens h m U χ (fun ε => ∑ i ∈ s, b i * f i ε) x = ∑ i ∈ s, b i * dens h m U χ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dens_const]
  | insert i s hi ih =>
    have hc : ∀ i, Continuous fun ε => b i * f i ε := fun i => continuous_const.mul (hf i)
    have hs : Continuous fun ε => ∑ i ∈ s, b i * f i ε := continuous_finsetSum _ fun i _ => hc i
    simp only [Finset.sum_insert hi]
    rw [Asm.dens_add (hc i) hs, Asm.dens_const_mul (hf i), ih]

/-- `(2πh)^d = h^{d-1} (2π)^d h`. -/
theorem pow_split (hd : 1 ≤ d) (h : ℝ) :
    (2 * Real.pi * h) ^ d = (2 * Real.pi) ^ d * h * h ^ (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_pow, pow_succ h]
  ring

/-- From the factor `(2πh)^d` in `dens_win_le` to `h^{d-1}`. -/
theorem pow_mul_le (hd : 1 ≤ d) {h C A D : ℝ} (hh : 0 < h)
    (hD : (2 * Real.pi * h) ^ d * D ≤ C * h + A * h ^ 2) (h1 : A * h ≤ 1) :
    h ^ (d - 1) * D ≤ cPi d * (C + 1) := by
  rw [pow_split hd] at hD
  have hp : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  rw [cPi, ← div_eq_inv_mul, le_div_iff₀ hp]
  refine le_of_mul_le_mul_right (a := h) ?_ hh
  nlinarith

end B4

open B4

/-- **Windows on `ℝ^d`**, for continuous windows. -/
theorem window_whole (hd : 1 ≤ d) (K v₀ t₀ : ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (κ : ℝ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ → ℝ, LFrame B K v₀ t₀ m χ κ → ∀ (F : ℝ → ℝ) (a : ℤ → ℝ),
    Continuous F → IsWindow F a → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (U : Pos d → ℝ) (h : ℝ) (x : Pos d),
      0 < h → h ≤ h₀ → IsPot B K v₀ U → (∀ x, 2 * v₀ ≤ U x) → (∀ x, U x ≤ K ^ 2 - 2) →
        h ^ (d - 1) * dens h m U χ F x ≤ C * ∑' n, a n := by
  by_cases hex : ∃ B, LFrame B K v₀ t₀ m χ κ
  swap
  · exact ⟨0, le_rfl, fun B hB => absurd ⟨B, hB⟩ hex⟩
  obtain ⟨B₀, hF₀⟩ := hex
  have hv := hF₀.frame.hv
  have hk := hF₀.frame.hk
  obtain ⟨c, hc0, hc⟩ := hF₀.kap_pos
  obtain ⟨C, hC, HC⟩ := dens_win_le hd K hv
  have hcpi := Op.Cell.cPi_pos d
  refine ⟨c⁻¹ * (cPi d * (C + 1)) + 1, by positivity, fun B hF F a hFc hFa => ?_⟩
  obtain ⟨A, hA, HA⟩ := HC hF.frame
  set X := ‖χ.toLp 2 (volume : Measure (Pos d))‖ ^ 2 with hX
  set r := min v₀ 1 with hr
  have hr0 : 0 < r := lt_min hv one_pos
  obtain ⟨D, h₁, hD, hh₁, HD, Habs⟩ := IsWindow.exists_absorb hFa 2 (E := cPi d * X / r ^ 2)
    (by positivity)
  refine ⟨min h₁ (min 1 (1 / (A + 1))), by positivity, fun U h x hh hle hU hl hu => ?_⟩
  have hh1 : h ≤ 1 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAh : A * h ≤ 1 := by
    have := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨N, hN, hout⟩ := exists_num hr0.le hh
  have hcw : ∀ n : ℤ, Continuous fun s : ℝ => win κ (s - n) := fun n =>
    (continuous_win hk).comp (continuous_id.sub continuous_const)
  set T : ℝ := D * (h / r) ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 : ∀ s, F s ≤ (∑ n ∈ Finset.Ico (-N : ℤ) N, (c⁻¹ * a n) * win κ (s - n)) + T := by
    intro s
    have e : ∑ n ∈ Finset.Ico (-N : ℤ) N, (c⁻¹ * a n) * win κ (s - n) =
        c⁻¹ * ∑ n ∈ Finset.Ico (-N : ℤ) N, a n * win κ (s - n) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    have hp : 0 ≤ ∑ n ∈ Finset.Ico (-N : ℤ) N, a n * win κ (s - n) := Finset.sum_nonneg fun n _ =>
      mul_nonneg (IsWindow.a_nonneg hFa n) (win_nonneg hk hF.kap_nonneg _)
    rw [e]
    by_cases hs : s ∈ Ico (-N : ℝ) N
    · exact (IsWindow.le_sum hFa hk hF.kap_nonneg hc0 hc N hs).trans (by linarith)
    · have h2 := hout s hs
      have h3 : F s ≤ T := by
        have h4 : (r / h) ^ 2 * F s ≤ D := le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) h2 2) (hFa.nonneg s)) (HD s)
        rw [hT, show (h / r) ^ 2 = ((r / h) ^ 2)⁻¹ by rw [← inv_pow, inv_div], ← div_eq_mul_inv,
          le_div_iff₀ (by positivity)]
        linarith
      have : 0 ≤ c⁻¹ * ∑ n ∈ Finset.Ico (-N : ℤ) N, a n * win κ (s - n) := by positivity
      linarith
  have hsc : Continuous fun s : ℝ => ∑ n ∈ Finset.Ico (-N : ℤ) N, (c⁻¹ * a n) * win κ (s - n) :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (hcw n)
  have hTc : Continuous fun _ : ℝ => T := continuous_const
  have h2 : dens h m U χ F x ≤ dens h m U χ (fun s : ℝ =>
      (∑ n ∈ Finset.Ico (-N : ℤ) N, (c⁻¹ * a n) * win κ (s - n)) + T) x :=
    dens_mono_all (h := h) m U χ hFc (hsc.add hTc) h1 x
  rw [Asm.dens_add hsc hTc, dens_const, dens_finset_sum m U χ _ hcw] at h2
  have h3 : h ^ (d - 1) * ∑ n ∈ Finset.Ico (-N : ℤ) N, (c⁻¹ * a n) *
      dens h m U χ (fun s => win κ (s - n)) x ≤ c⁻¹ * (cPi d * (C + 1)) * ∑' n, a n := by
    refine le_trans (le_of_eq ?_) (sum_win_le (IsWindow.a_nonneg hFa) hFa.summable hc0
      (by positivity) (Finset.Ico (-N : ℤ) N)
      (w := fun n => h ^ (d - 1) * dens h m U χ (fun s => win κ (s - n)) x) fun n hn => ?_)
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · obtain ⟨b1, b2⟩ := num_bounds hh hN hn
      exact pow_mul_le hd hh (HA U h hh hh1 hU hl hu n b1 b2 x) hAh
  have h4 : h ^ (d - 1) * (T * ‖pt h x χ‖ ^ 2) ≤ ∑' n, a n := by
    have e1 := Op.Point.norm_pt_sq hh x χ
    rw [← hX, pow_split hd] at e1
    refine le_trans (le_of_eq ?_) (Habs h hh (hle.trans (min_le_left _ _)))
    rw [← e1, hT, cPi]
    field_simp
  calc _ ≤ h ^ (d - 1) * (∑ n ∈ Finset.Ico (-N : ℤ) N, (c⁻¹ * a n) *
        dens h m U χ (fun s => win κ (s - n)) x + T * ‖pt h x χ‖ ^ 2) := by gcongr
    _ ≤ _ := by rw [mul_add, add_mul, one_mul]; exact add_le_add h3 h4

/-- The smoothed step function `g = gSm κ` of a frame and the window `lam = |1_(<0) - g| + 1_{0}`,
the input of (8.4).  `lam` is not continuous at `0`. -/
theorem LFrame.step {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}
    (hF : LFrame B K v₀ t₀ m χ κ) : ContDiff ℝ ∞ (gSm κ) ∧ (∀ s, gSm κ s ∈ Icc (0 : ℝ) 1) ∧
    ∃ lam : ℝ → ℝ, Rapid lam ∧ (∀ s, 0 ≤ lam s) ∧ (∀ s < 0, |1 - gSm κ s| ≤ lam s) ∧
      (∀ s > 0, |gSm κ s| ≤ lam s) ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t - gSm κ 0| ≤ lam 0 := by
  have hk := hF.frame.hk
  have h0 : ∀ s, 0 ≤ gSm κ s := fun s => by
    rw [Op.gSm_eq_integral hk]
    exact setIntegral_nonneg measurableSet_Ioi fun e _ => hF.kap_nonneg e
  set j : ℝ → ℝ := (Iio (0 : ℝ)).indicator 1 with hj
  have j1 : ∀ s < 0, j s = 1 := fun s hs => by rw [hj, indicator_of_mem (mem_Iio.2 hs)]; rfl
  have j2 : ∀ s, 0 ≤ s → j s = 0 := fun s hs => indicator_of_notMem (notMem_Iio.2 hs) _
  set p : ℝ → ℝ := ({0} : Set ℝ).indicator 1 with hp
  have p1 : ∀ s, s ≠ 0 → p s = 0 := fun s hs => indicator_of_notMem (by simpa using hs) _
  have p2 : p 0 = 1 := by rw [hp, indicator_of_mem (mem_singleton _)]; rfl
  have p0 : ∀ s, 0 ≤ p s := fun s => by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [p2]; exact zero_le_one
    · rw [p1 s hs]
  refine ⟨Op.contDiff_gSm hk, fun s => ⟨h0 s, ?_⟩, fun s => |gSm κ s - j s| + p s,
    fun n => ?_, fun s => add_nonneg (abs_nonneg _) (p0 s), fun s hs => ?_, fun s hs => ?_,
    fun t ht => ?_⟩
  · have := h0 (-s)
    rw [Op.gSm_neg] at this
    linarith
  · obtain ⟨A, hA, H⟩ := Op.gSm_decay hk n
    refine ⟨A + 1, fun s => ?_⟩
    dsimp only
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (p0 s)), mul_add]
    refine add_le_add ?_ ?_
    · have := H s
      rwa [← div_eq_mul_inv, le_div_iff₀' (by positivity)] at this
    · rcases eq_or_ne s 0 with rfl | hs
      · simp [p2]
      · rw [p1 s hs, mul_zero]; exact zero_le_one
  · dsimp only
    rw [j1 s hs, p1 s hs.ne, add_zero, abs_sub_comm]
  · dsimp only
    rw [j2 s hs.le, p1 s hs.ne', add_zero, sub_zero]
  · dsimp only
    rw [Op.gSm_zero, j2 0 le_rfl, p2, abs_le]
    norm_num
    constructor <;> linarith [ht.1, ht.2]

/-- Every rapidly decreasing `lam ≥ 0` is a window in the sense of `IsWindow`, with the numbers
`a_n = sup_[n,n+1] lam`. -/
theorem Rapid.exists_window {lam : ℝ → ℝ} (hR : Rapid lam) (h0 : ∀ s, 0 ≤ lam s) :
    ∃ a : ℤ → ℝ, IsWindow lam a := by
  obtain ⟨C, hC, H⟩ := rapid_nonneg_const hR 2
  have h1 : ∀ n : ℤ, ∀ s ∈ Icc (n : ℝ) (n + 1), lam s ≤ 4 * C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
    intro n s hs
    have h2 : (1 + |(n : ℝ)|) / 2 ≤ 1 + |s| := by
      have h3 : |(n : ℝ)| ≤ |s| + 1 := by
        have := abs_sub_abs_le_abs_sub (n : ℝ) s
        have h4 : |(n : ℝ) - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
        linarith
      linarith [abs_nonneg s]
    have h3 := H s
    rw [abs_of_nonneg (h0 s)] at h3
    have h4 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (h0 s)).trans h3
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨fun n => sSup (lam '' Icc (n : ℝ) (n + 1)), h0, hR, ?_, fun n s hs => ?_⟩
  · have hs : Summable fun n : ℤ => 4 * C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
      refine Summable.mul_left _ ?_
      have h2 : Summable fun n : ℤ => ((n : ℝ) ^ 2)⁻¹ := by
        simpa using (Real.summable_one_div_int_pow (p := 2)).2 one_lt_two
      refine Summable.of_norm_bounded_eventually h2 ?_
      filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by simpa using hn
      rw [Real.norm_of_nonneg (by positivity)]
      refine inv_anti₀ (by positivity) ?_
      rw [← sq_abs (n : ℝ)]
      gcongr
      linarith
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
    · refine Real.sSup_nonneg ?_
      rintro _ ⟨s, -, rfl⟩
      exact h0 s
    · refine csSup_le ((nonempty_Icc.2 (by linarith)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact h1 n s hs
  · refine le_csSup ⟨4 * C * ((1 + |(n : ℝ)|) ^ 2)⁻¹, ?_⟩ (mem_image_of_mem _ hs)
    rintro _ ⟨s, hs, rfl⟩
    exact h1 n s hs

end NextOrder.OneTheorem.Upper
