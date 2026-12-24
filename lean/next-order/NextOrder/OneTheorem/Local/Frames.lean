module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.Assembly.Cutoffs
public import NextOrder.Class.Frame
public import NextOrder.Profile.Kernel

/-!
# Frames for the local comparison (package B7)

* `B7.exists_smoother_pos`: a smoother `κ` with a time `t₀ ≤ T` whose kernel `kapOf κ` is `≥ 0`, and
  `≥ c > 0` on `[-1,1]`;
* `exists_lframe`: the frames `LFrame` exist; the time is chosen last, before the bounds `B n`,
  `n ≠ 1`;
* `LFrame.mono`: the bounds may be increased, except `B 1`.

**The kernel.**  Let `κ₀ ≥ 0` be an even band limited probability density (`Op.exists_kernel`), and
`κ₀(s₀) > 0`.  Then `κ₁(e) = (κ₀(e+s₀) + κ₀(e-s₀))/2` is `≥ 0`, even, `κ₁(0) = κ₀(s₀) > 0`, and its
transform is `cos(s₀t) κ₀^(t)`.  By continuity `κ₁ ≥ κ₁(0)/2` on some `[-δ,δ]`; a dilation takes
this interval to an interval that contains `[-1,1]`, and makes the band small.

**The cut-offs.**  `K = (V₁+3)^{1/2}`; `m` belongs to a pair of cut-offs for the potentials
`≤ (K+2)²`, so `m = |p|²` for `|p| ≤ K+2`; `χ` is a cut-off function between the radii `K`, `K+1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ContDiff SchwartzMap

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-! ## 1. The kernel -/

/-- Shifting a kernel to both sides: the smoother `cos(s₀t) k(t)`. -/
theorem B7.kapOf_cos_mul {t₀ : ℝ} {k : ℝ → ℝ} (hk : IsSmoother t₀ k) (s₀ e : ℝ) :
    Op.kapOf (fun t => Real.cos (s₀ * t) * k t) e =
      (Op.kapOf k (e + s₀) + Op.kapOf k (e - s₀)) / 2 := by
  have hi : ∀ a : ℝ, Integrable fun t => k t * Real.cos (t * a) := fun a =>
    (hk.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      hk.hasCompactSupport.mul_right
  simp only [Op.kapOf]
  rw [← mul_add, ← integral_add (hi _) (hi _), mul_div_assoc, ← integral_div]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub, mul_comm s₀ t]
  ring

/-- Dilations of a kernel: the smoother `k(ηt)`. -/
theorem B7.kapOf_dil (k : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (e : ℝ) :
    Op.kapOf (fun t => k (η * t)) e = η⁻¹ * Op.kapOf k (e / η) := by
  have h1 := Measure.integral_comp_mul_left (fun t => k t * Real.cos (t * (e / η))) η
  simp only [Op.kapOf]
  rw [abs_of_pos (inv_pos.2 hη), smul_eq_mul] at h1
  rw [mul_left_comm, ← h1]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [show η * t * (e / η) = t * e by field_simp]

/-- **A positive kernel**: for every `T > 0` there is a smoother `κ` for some `t₀ ≤ T` whose kernel
is `≥ 0`, and bounded from below on `[-1,1]`. -/
theorem B7.exists_smoother_pos {T : ℝ} (hT : 0 < T) : ∃ (t₀ : ℝ) (κ : ℝ → ℝ), t₀ ≤ T ∧
    IsSmoother t₀ κ ∧ (∀ e, 0 ≤ Op.kapOf κ e) ∧ ∃ c, 0 < c ∧ ∀ e, |e| ≤ 1 → c ≤ Op.kapOf κ e := by
  obtain ⟨κ₀, h0⟩ := Op.exists_kernel
  obtain ⟨k, hk, hre, -, -⟩ := IsKernel.smoother one_pos h0
  have e0 : κ₀ = Op.kapOf k := Op.kapOf_eq_of_hatR h0.band.cont h0.band.integrable hk hre
  have hnn : ∀ e, 0 ≤ Op.kapOf k e := fun e => by rw [← e0]; exact h0.nonneg e
  obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < Op.kapOf k s := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ s, κ₀ s = 0 := fun s => by
      rw [e0]; exact le_antisymm (hcon s) (hnn s)
    have h2 := h0.mass
    simp [h1] at h2
  -- the kernel is positive at `0`
  set k₁ : ℝ → ℝ := fun t => Real.cos (s₀ * t) * k t with hk₁
  have hk1 : IsSmoother 1 k₁ :=
    { smooth := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul hk.smooth
      even := fun t => by simp only [hk₁, hk.even, mul_neg, Real.cos_neg]
      supp := fun t ht => by simp only [hk₁, hk.supp t ht, mul_zero]
      zero := by simp only [hk₁, hk.zero, mul_zero, Real.cos_zero, mul_one] }
  have h1 : ∀ e, Op.kapOf k₁ e = (Op.kapOf k (e + s₀) + Op.kapOf k (e - s₀)) / 2 :=
    B7.kapOf_cos_mul hk s₀
  have hnn1 : ∀ e, 0 ≤ Op.kapOf k₁ e := fun e => by
    rw [h1]; linarith [hnn (e + s₀), hnn (e - s₀)]
  have hpos : 0 < Op.kapOf k₁ 0 := by
    rw [h1, zero_add, zero_sub, Op.kapOf_neg]; linarith
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1
    ((Op.continuous_kapOf hk1).continuousAt.eventually (lt_mem_nhds (half_lt_self hpos)))
  -- a dilation
  set η : ℝ := max (2 / δ) (1 / T) with hη
  have hη0 : 0 < η := lt_max_of_lt_left (by positivity)
  refine ⟨1 / η, fun t => k₁ (η * t), ?_, ?_, fun e => ?_, η⁻¹ * (Op.kapOf k₁ 0 / 2),
    by positivity, fun e he => ?_⟩
  · rw [div_le_comm₀ hη0 hT]; exact le_max_right _ _
  · refine ⟨hk1.smooth.comp (contDiff_const.mul contDiff_id), fun t => ?_, fun t ht => ?_, ?_⟩
    · simp only [mul_neg, hk1.even]
    · refine hk1.supp _ ?_
      rw [abs_mul, abs_of_pos hη0]
      rwa [div_le_iff₀' hη0] at ht
    · simp only [mul_zero, hk1.zero]
  · rw [B7.kapOf_dil _ hη0]
    exact mul_nonneg (inv_nonneg.2 hη0.le) (hnn1 _)
  · rw [B7.kapOf_dil _ hη0]
    refine mul_le_mul_of_nonneg_left (hδ1 ?_).le (inv_nonneg.2 hη0.le)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη0, div_lt_iff₀ hη0]
    have h2 : 2 / δ ≤ η := le_max_left _ _
    rw [div_le_iff₀ hδ] at h2
    linarith [mul_comm η δ]

/-! ## 2. Frames -/

/-- **Frames exist.** `V₁` is an upper bound for the potentials, `G` one for their gradients, `v₀`
a lower bound for the potentials.  `C₀`, `K`, `χ` and the bounds `B₀` come first, then an upper
bound `T` for the time; the bounds `B n`, `n ≠ 1`, may be increased later. -/
theorem exists_lframe (d : ℕ) (V₁ G : ℝ) {v₀ : ℝ} (hv : 0 < v₀) (hV : 0 ≤ V₁) :
    ∃ (C₀ : Cut d V₁) (K : ℝ) (χ : 𝓢(Pos d, ℂ)) (B₀ : ℕ → ℝ), V₁ + 3 ≤ K ^ 2 ∧ K + 2 ≤ C₀.K ∧
      G ≤ B₀ 1 ∧ HasCompactSupport χ ∧ ∀ T : ℝ, 0 < T → ∃ (t₀ : ℝ) (κ : ℝ → ℝ), t₀ ≤ T ∧
        ∀ B : ℕ → ℝ, (∀ n, B₀ n ≤ B n) → B 1 = B₀ 1 → LFrame B K v₀ t₀ C₀.m χ κ := by
  set K : ℝ := √(V₁ + 3) with hKdef
  have hK2 : K ^ 2 = V₁ + 3 := Real.sq_sqrt (by linarith)
  have hK : 0 < K := Real.sqrt_pos.2 (by linarith)
  obtain ⟨C⟩ := Op.exists_cut d (B := (K + 2) ^ 2) (sq_nonneg _)
  have hCK : K + 2 ≤ C.K := by
    refine (pow_le_pow_iff_left₀ (by linarith) C.K_pos.le two_ne_zero).1 ?_
    linarith [C.gap]
  let C₀ : Cut d V₁ :=
    { C with gap := by nlinarith [C.gap] }
  let f : ContDiffBump (0 : Pos d) := ⟨K, K + 1, hK, lt_add_one K⟩
  have hf : ∀ p, Kinetic.toTest (f : Pos d → ℝ) p = (f p : ℂ) :=
    Kinetic.toTest_apply f.contDiff f.hasCompactSupport
  obtain ⟨Bm, hm⟩ := exists_cbB C.m_smooth C.m_bounded
  refine ⟨C₀, K, Kinetic.toTest f, fun n => max (Bm n) |G|, hK2.ge, hCK,
    (le_abs_self G).trans (le_max_right _ _), ?_, fun T hT => ?_⟩
  · have : ((Kinetic.toTest (f : Pos d → ℝ) : 𝓢(Pos d, ℂ)) : Pos d → ℂ) = fun p => (f p : ℂ) :=
      funext hf
    rw [this]
    exact f.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  · set b : ℝ := max (Bm 1) |G| with hb
    have hb0 : 0 ≤ b := (abs_nonneg G).trans (le_max_right _ _)
    set r : ℝ := min (3 / (8 * K)) (√v₀ / 2) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    obtain ⟨t₀, κ, ht, hκ, hnn, hc⟩ := B7.exists_smoother_pos
      (T := min T (min (1 / 4) (min (r / (4 * (b + 1))) (1 / (64 * (b + 1))))))
      (by positivity)
    have ht0 := hκ.pos
    have h1 := ht.trans (min_le_left _ _)
    have h2 := (ht.trans (min_le_right _ _)).trans (min_le_left _ _)
    have h3 := ((ht.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h4 := ((ht.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3 h4
    refine ⟨t₀, κ, h1, fun B hB hB1 => ?_⟩
    have hB1' : B 1 = b := hB1
    exact
      { frame :=
          { hv := hv
            hK := hK
            ht₀ := ht0
            ht₀' := by linarith
            small := by rw [hB1']; linarith
            hm :=
              { cb := hm.mono fun n => (le_max_left _ _).trans (hB n)
                eq_sq := fun p hp => C.m_eq p (by linarith)
                ge := fun p hp => by
                  rcases le_total ‖p‖ C.K with h | h
                  · change K ^ 2 ≤ C.m p
                    rw [C.m_eq p h]; gcongr
                  · exact (pow_le_pow_left₀ hK.le (by linarith) 2).trans (C.m_ge p h) }
            hχ :=
              { real := fun p => Kinetic.conj_toTest _ _
                one := fun p hp => by
                  rw [hf, f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp),
                    Complex.ofReal_one] }
            hk := hκ }
        supp := fun p hp => by
          rw [hf, f.zero_of_le_dist (by rw [dist_zero_right]; exact hp), Complex.ofReal_zero]
        wide := fun p hp => C.m_eq p (hp.trans hCK)
        slow := by rw [hB1']; linarith
        kap_nonneg := hnn
        kap_pos := hc }

/-- The bounds of a frame may be increased, except `B 1`. -/
theorem LFrame.mono {B B' : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}
    (hF : LFrame B K v₀ t₀ m χ κ) (h : ∀ n, B n ≤ B' n) (h1 : B' 1 = B 1) :
    LFrame B' K v₀ t₀ m χ κ where
  frame :=
    { hv := hF.frame.hv
      hK := hF.frame.hK
      ht₀ := hF.frame.ht₀
      ht₀' := hF.frame.ht₀'
      small := by rw [h1]; exact hF.frame.small
      hm := ⟨hF.frame.hm.cb.mono h, hF.frame.hm.eq_sq, hF.frame.hm.ge⟩
      hχ := hF.frame.hχ
      hk := hF.frame.hk }
  supp := hF.supp
  wide := hF.wide
  slow := by rw [h1]; exact hF.slow
  kap_nonneg := hF.kap_nonneg
  kap_pos := hF.kap_pos

end NextOrder.OneTheorem.Upper
