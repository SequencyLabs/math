module

public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.OneTheorem.DefsTorus
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The radial map between two densities with equal ray integrals (package E3, first part)

`tail g x θ = ∫_θ^∞ g(sx) s^{d-1} ds`.  For a decaying `C¹` function `g` it is differentiable in
`θ` and in `x ≠ 0` (`hasDerivAt_tail`, `hasFDerivAt_tail`), and `x ↦ tail g x 1` is `C¹` outside 0.

`Pair ρ f S c`: a density `ρ > 0` and a density `f ≥ 0`, positive exactly in the cube `|x_i| < c`,
with the same integral over every ray, and equal on a star-shaped neighbourhood `S` of `0`.  The
map `x ↦ thG ρ f x • x`, `tail f x (thG ρ f x) = tail ρ x 1`, is of class `C¹`, equal to `x` on `S`,
and takes `ρ dx` to `f dy` (`Pair.contDiff_map`, `Pair.map_of_mem`, `Pair.integral_map`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.E3

variable {d : ℕ}

/-! ## Integrals over a part of a ray -/

/-- `∫_θ^∞ g(sx) s^{d-1} ds`. -/
noncomputable def tail (g : Pos d → ℝ) (x : Pos d) (θ : ℝ) : ℝ :=
  ∫ s in Ioi θ, g (s • x) * s ^ (d - 1)

/-- `∫_θ^∞ s^d Dg(sx) ds`, the derivative of `tail g x θ` in `x`. -/
noncomputable def dtail (g : Pos d → ℝ) (x : Pos d) (θ : ℝ) : Pos d →L[ℝ] ℝ :=
  ∫ s in Ioi θ, s ^ d • fderiv ℝ g (s • x)

/-- `|g| ≤ C⟨x⟩^{-d-η}`, `|Dg| ≤ C⟨x⟩^{-d-1-η}`. -/
structure Dec (g : Pos d → ℝ) (C η : ℝ) : Prop where
  hη : 0 < η
  smooth : ContDiff ℝ 1 g
  bd : ∀ x, ‖g x‖ ≤ C * jb x ^ (-(d + η))
  dbd : ∀ x, ‖fderiv ℝ g x‖ ≤ C * jb x ^ (-((d + 1 : ℕ) + η))

theorem jb_smul_ge {c : ℝ} (hc1 : c ≤ 1) {x : Pos d} (hx : c ≤ ‖x‖) (s : ℝ) :
    c / 2 * (1 + |s|) ≤ jb (s • x) := by
  refine le_trans ?_ (half_le_jb _)
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg s)]

theorem maj {F : Type*} [NormedAddCommGroup F] {g : Pos d → F} {m : ℕ} {C η : ℝ} (hη : 0 < η)
    (h : ∀ x, ‖g x‖ ≤ C * jb x ^ (-((m + 1 : ℕ) + η))) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) {x : Pos d} (hx : c ≤ ‖x‖) (s : ℝ) :
    ‖g (s • x)‖ * |s| ^ m ≤ C * (c / 2) ^ (-((m + 1 : ℕ) + η)) * (1 + ‖s‖) ^ (-(1 + η)) := by
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (h x)
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos (jb_pos x) _)
  have h2 : 0 < 1 + |s| := by positivity
  have h3 : jb (s • x) ^ (-((m + 1 : ℕ) + η)) ≤ (c / 2 * (1 + |s|)) ^ (-((m + 1 : ℕ) + η)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (jb_smul_ge hc1 hx s)
      (by have : (0 : ℝ) ≤ (m + 1 : ℕ) := by positivity
          linarith)
  have h4 : |s| ^ m ≤ (1 + |s|) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (abs_nonneg s) (by linarith) m
  calc _ ≤ C * (c / 2 * (1 + |s|)) ^ (-((m + 1 : ℕ) + η)) * (1 + |s|) ^ (m : ℝ) :=
        mul_le_mul ((h _).trans (mul_le_mul_of_nonneg_left h3 hC)) h4 (by positivity)
          (by positivity)
    _ = C * (c / 2) ^ (-((m + 1 : ℕ) + η)) *
          ((1 + |s|) ^ (-((m + 1 : ℕ) + η)) * (1 + |s|) ^ (m : ℝ)) := by
        rw [Real.mul_rpow (by positivity) h2.le]; ring
    _ = _ := by
        rw [← Real.rpow_add h2, Real.norm_eq_abs]
        congr 2; push_cast; ring

theorem int_maj {η : ℝ} (hη : 0 < η) (B : ℝ) :
    Integrable fun s : ℝ => B * (1 + ‖s‖) ^ (-(1 + η)) :=
  (integrable_one_add_norm (by simpa using hη)).const_mul B

variable {g : Pos d → ℝ} {C η : ℝ} {x : Pos d}

theorem Dec.maj0 (h : Dec g C η) (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hx : c ≤ ‖x‖)
    (s : ℝ) : ‖g (s • x) * s ^ (d - 1)‖ ≤
      C * (c / 2) ^ (-(d + η)) * (1 + ‖s‖) ^ (-(1 + η)) := by
  have e : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have := maj (m := d - 1) (g := g) h.hη (by rw [e]; exact h.bd) hc hc1 hx s
  rw [e] at this
  rwa [norm_mul, norm_pow, Real.norm_eq_abs s]

theorem Dec.maj1 (h : Dec g C η) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hx : c ≤ ‖x‖)
    (s : ℝ) : ‖s ^ d • fderiv ℝ g (s • x)‖ ≤
      C * (c / 2) ^ (-((d + 1 : ℕ) + η)) * (1 + ‖s‖) ^ (-(1 + η)) := by
  rw [norm_smul, norm_pow, mul_comm]
  exact maj (m := d) h.hη h.dbd hc hc1 hx s

theorem Dec.contDg (h : Dec g C η) : Continuous (fderiv ℝ g) :=
  h.smooth.continuous_fderiv (by simp)

/-- A lower bound `c ≤ 1` of the norm near `x ≠ 0`. -/
theorem exists_low (hx : x ≠ 0) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ y ∈ Metric.ball x c, c ≤ ‖y‖ := by
  have h0 := norm_pos_iff.2 hx
  refine ⟨min 1 (‖x‖ / 2), by positivity, min_le_left _ _, fun y hy => ?_⟩
  rw [mem_ball_iff_norm'] at hy
  have h1 := norm_sub_norm_le x y
  have h2 := min_le_right 1 (‖x‖ / 2)
  linarith

theorem Dec.integrable (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) :
    Integrable fun s : ℝ => g (s • x) * s ^ (d - 1) := by
  obtain ⟨c, hc, hc1, hl⟩ := exists_low hx
  have hg := h.smooth.continuous
  exact (int_maj h.hη _).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (.of_forall fun s => h.maj0 hd hc hc1 (hl x (Metric.mem_ball_self hc)) s)

theorem Dec.integrable_d (h : Dec g C η) (hx : x ≠ 0) :
    Integrable fun s : ℝ => s ^ d • fderiv ℝ g (s • x) := by
  obtain ⟨c, hc, hc1, hl⟩ := exists_low hx
  have hg := h.contDg
  exact (int_maj h.hη _).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (.of_forall fun s => h.maj1 hc hc1 (hl x (Metric.mem_ball_self hc)) s)

/-- The derivative of `tail` in `x`. -/
theorem Dec.hasFDerivAt_tail (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) (θ : ℝ) :
    HasFDerivAt (fun x => tail g x θ) (dtail g x θ) x := by
  obtain ⟨c, hc, hc1, hl⟩ := exists_low hx
  have hg := h.smooth.continuous
  have hg' := h.contDg
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x hc)
    (F := fun x s => g (s • x) * s ^ (d - 1)) (F' := fun x s => s ^ d • fderiv ℝ g (s • x))
    (.of_forall fun y => (by fun_prop : Continuous _).aestronglyMeasurable)
    (h.integrable hd hx).integrableOn (by fun_prop : Continuous _).aestronglyMeasurable
    (.of_forall fun s y hy => h.maj1 hc hc1 (hl y hy) s) (int_maj h.hη _).integrableOn
    (.of_forall fun s y _ => ?_)
  have h1 : HasFDerivAt g (fderiv ℝ g (s • y)) (s • y) :=
    (h.smooth.differentiable (by simp) _).hasFDerivAt
  have h2 := (h1.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul s)).mul_const (s ^ (d - 1))
  refine h2.congr_fderiv ?_
  ext v
  have e : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hd]
  simp [e, mul_assoc]

theorem Dec.continuousAt_dtail (h : Dec g C η) (hx : x ≠ 0) (θ : ℝ) :
    ContinuousAt (fun x => dtail g x θ) x := by
  obtain ⟨c, hc, hc1, hl⟩ := exists_low hx
  have hg' := h.contDg
  refine continuousAt_of_dominated
    (.of_forall fun y => (by fun_prop : Continuous _).aestronglyMeasurable)
    (eventually_of_mem (Metric.ball_mem_nhds x hc) fun y hy =>
      .of_forall fun s => h.maj1 hc hc1 (hl y hy) s)
    (int_maj h.hη _).integrableOn (.of_forall fun s => ?_)
  exact (by fun_prop : Continuous _).continuousAt

theorem Dec.contDiffAt_tail (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) (θ : ℝ) :
    ContDiffAt ℝ 1 (fun x => tail g x θ) x :=
  contDiffAt_one_iff.2 ⟨fun x => dtail g x θ, {0}ᶜ, isOpen_compl_singleton.mem_nhds hx,
    fun _ hy => (h.continuousAt_dtail hy θ).continuousWithinAt,
    fun _ hy => h.hasFDerivAt_tail hd hy θ⟩

/-- `tail g (tx) θ = t^{-d} tail g x (tθ)`. -/
theorem tail_smul (hd : 1 ≤ d) (g : Pos d → ℝ) (x : Pos d) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    t ^ d * tail g (t • x) θ = tail g x (t * θ) := by
  have h1 := integral_comp_mul_left_Ioi (fun s => g (s • x) * s ^ (d - 1)) θ ht
  have e : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h2 : ∫ s in Ioi θ, g ((t * s) • x) * (t * s) ^ (d - 1) = t ^ (d - 1) * tail g (t • x) θ := by
    rw [tail, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [smul_smul, mul_comm s t, mul_pow]; ring
  rw [h2] at h1
  rw [e, mul_right_comm, h1, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul, tail]

theorem Dec.tail_sub (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) (a b : ℝ) :
    tail g x a - tail g x b = ∫ s in a..b, g (s • x) * s ^ (d - 1) :=
  intervalIntegral.integral_Ioi_sub_Ioi' (h.integrable hd hx).integrableOn
    (h.integrable hd hx).integrableOn

/-- The derivative of `tail` in `θ`. -/
theorem Dec.hasDerivAt_tail (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) (θ : ℝ) :
    HasDerivAt (tail g x) (-(g (θ • x) * θ ^ (d - 1))) θ := by
  have hg := h.smooth.continuous
  have hc : Continuous fun s : ℝ => g (s • x) * s ^ (d - 1) := by fun_prop
  have h1 := (intervalIntegral.integral_hasDerivAt_right (a := θ) (b := θ)
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt).const_sub (tail g x θ)
  refine h1.congr_of_eventuallyEq (.of_forall fun b => ?_)
  change tail g x b = tail g x θ - ∫ s in θ..b, g (s • x) * s ^ (d - 1)
  rw [← h.tail_sub hd hx]; ring

theorem Dec.tail_lt (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hp : ∀ s ∈ Ioo a b, 0 < g (s • x)) : tail g x b < tail g x a := by
  have hg := h.smooth.continuous
  have hc : Continuous fun s : ℝ => g (s • x) * s ^ (d - 1) := by fun_prop
  rw [← sub_pos, h.tail_sub hd hx]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun s hs => mul_pos (hp s hs) (pow_pos (ha.trans_lt hs.1) _)) hab

theorem Dec.tendsto_tail (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) :
    Tendsto (tail g x) atTop (𝓝 0) := by
  have h8 := tendsto_setIntegral_of_antitone (μ := volume) (s := fun t : ℝ => Ioi t)
    (f := fun s : ℝ => g (s • x) * s ^ (d - 1)) (fun _ => measurableSet_Ioi)
    (fun a b h => Ioi_subset_Ioi h) ⟨0, (h.integrable hd hx).integrableOn⟩
  have h9 : (⋂ t : ℝ, Ioi t) = ∅ := by
    ext s
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨s, le_rfl⟩
  rw [h9, setIntegral_empty] at h8
  exact h8

theorem tail_nonneg (hg : ∀ x, 0 ≤ g x) {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ tail g x θ :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs =>
    mul_nonneg (hg _) (pow_nonneg (hθ.trans (mem_Ioi.1 hs).le) _)

/-- `tail` is `C¹` in both variables. -/
theorem Dec.contDiffAt_tail₂ (h : Dec g C η) (hd : 1 ≤ d) (hx : x ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ContDiffAt ℝ 1 (fun p : Pos d × ℝ => tail g p.1 p.2) (x, θ) := by
  have h1 : ContDiffAt ℝ 1 (fun p : Pos d × ℝ => p.2 ^ d * tail g (p.2 • p.1) 1) (x, θ) := by
    refine (contDiffAt_snd.pow d).mul ?_
    have h2 : ContDiffAt ℝ 1 (fun p : Pos d × ℝ => p.2 • p.1) (x, θ) :=
      contDiffAt_snd.smul contDiffAt_fst
    have h3 := h.contDiffAt_tail hd (x := θ • x) (smul_ne_zero hθ.ne' hx) 1
    exact ContDiffAt.comp (g := fun x => tail g x 1) (x, θ) h3 h2
  refine h1.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ p : Pos d × ℝ in 𝓝 (x, θ), 0 < p.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hθ)
  filter_upwards [h3] with p hp
  rw [tail_smul hd g p.1 hp, mul_one]

/-! ## Two densities with the same integral over every ray -/

/-- `ρ > 0`, `f ≥ 0` is positive exactly in the cube `|x_i| < c`, `ρ` and `f` have the same integral
over every ray, and agree on a star-shaped neighbourhood `S` of `0`. -/
structure Pair (ρ f : Pos d → ℝ) (S : Set (Pos d)) (c : ℝ) : Prop where
  hd : 1 ≤ d
  dρ : ∃ C η, Dec ρ C η
  df : ∃ C η, Dec f C η
  pos : ∀ x, 0 < ρ x
  nonneg : ∀ x, 0 ≤ f x
  cube : ∀ x, 0 < f x ↔ ∀ i, |x i| < c
  ray : ∀ x : Pos d, x ≠ 0 → rayInt f x = rayInt ρ x
  star : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S
  eq : ∀ x ∈ S, f x = ρ x
  near : S ∈ 𝓝 (0 : Pos d)

/-- The function `θ` of (5.5) for two densities. -/
noncomputable def thG (ρ f : Pos d → ℝ) (x : Pos d) : ℝ :=
  if x = 0 then 1 else sInf {θ : ℝ | 0 ≤ θ ∧ tail f x θ ≤ tail ρ x 1}

theorem thF_eq (ρ : Pos d → ℝ) (h ℓ : ℝ) : thF ρ h ℓ = thG ρ (f1 ρ h ℓ) := rfl

namespace Pair

variable {ρ f : Pos d → ℝ} {S : Set (Pos d)} {c : ℝ}

theorem lt_ρ (P : Pair ρ f S c) (hx : x ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tail ρ x b < tail ρ x a := by
  obtain ⟨_, _, h⟩ := P.dρ
  exact h.tail_lt P.hd hx ha hab fun s _ => P.pos _

theorem pos_ρ (P : Pair ρ f S c) (hx : x ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) : 0 < tail ρ x θ :=
  (tail_nonneg (fun x => (P.pos x).le) (by linarith)).trans_lt (P.lt_ρ hx hθ (lt_add_one θ))

theorem mem_zero (P : Pair ρ f S c) : (0 : Pos d) ∈ S := mem_of_mem_nhds P.near

/-- The set `{f > 0}` is star-shaped. -/
theorem f_pos_of_le (P : Pair ρ f S c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : 0 < f (b • x)) :
    0 < f (a • x) := by
  rw [P.cube] at h ⊢
  intro i
  refine lt_of_le_of_lt ?_ (h i)
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
  gcongr

theorem tail_eq_zero (P : Pair ρ f S c) {θ : ℝ} (hθ : 0 ≤ θ) (h : f (θ • x) = 0) :
    tail f x θ = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have : f (s • x) = 0 := by
    by_contra h2
    have := P.f_pos_of_le hθ (mem_Ioi.1 hs).le ((P.nonneg _).lt_of_ne' h2)
    exact this.ne' h
  rw [this, zero_mul]

theorem f_pos (P : Pair ρ f S c) {θ : ℝ} (hθ : 0 ≤ θ) (h : 0 < tail f x θ) : 0 < f (θ • x) :=
  (P.nonneg _).lt_of_ne' fun h2 => h.ne' (P.tail_eq_zero hθ h2)

/-- The equation determines `θ`. -/
theorem thG_eq (P : Pair ρ f S c) (hx : x ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : tail f x θ = tail ρ x 1) : thG ρ f x = θ := by
  obtain ⟨_, _, hf⟩ := P.df
  rw [thG, ite_eq_right hx]
  refine IsLeast.csInf_eq ⟨⟨hθ, h.le⟩, fun θ' h' => ?_⟩
  by_contra h1
  rw [not_le] at h1
  have h2 := P.f_pos hθ (h ▸ P.pos_ρ hx zero_le_one)
  have h3 := hf.tail_lt P.hd hx h'.1 h1 fun s hs =>
    P.f_pos_of_le (h'.1.trans hs.1.le) hs.2.le h2
  linarith [h'.2]

theorem c_pos (P : Pair ρ f S c) (hx : x ≠ 0) : 0 < c := by
  have h1 : 0 < f 0 := by rw [P.eq 0 P.mem_zero]; exact P.pos 0
  obtain ⟨i, -⟩ : ∃ i, x i ≠ 0 := by
    by_contra h2
    push Not at h2
    exact hx (by ext i; simpa using h2 i)
  simpa using (P.cube 0).1 h1 i

theorem exists_th (P : Pair ρ f S c) (hx : x ≠ 0) : ∃ θ : ℝ, 0 < θ ∧ tail f x θ = tail ρ x 1 := by
  obtain ⟨_, _, hf⟩ := P.df
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h2
    push Not at h2
    exact hx (by ext i; simpa using h2 i)
  have hc := P.c_pos hx
  set B : ℝ := c / |x i| with hB
  have hB0 : 0 < B := div_pos hc (abs_pos.2 hi)
  have h1 : tail f x B = 0 := by
    refine P.tail_eq_zero hB0.le ?_
    by_contra h2
    have h3 := (P.cube _).1 ((P.nonneg _).lt_of_ne' h2) i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hB0, hB,
      div_mul_cancel₀ _ (abs_pos.2 hi).ne'] at h3
    exact h3.false
  have h0 : tail f x 0 = tail ρ x 0 := P.ray x hx
  have h2 := P.lt_ρ hx le_rfl zero_lt_one
  have h3 := P.pos_ρ hx zero_le_one
  obtain ⟨θ, hθ, h4⟩ := intermediate_value_Icc' hB0.le
    (f := tail f x) (fun t _ => (hf.hasDerivAt_tail P.hd hx t).continuousAt.continuousWithinAt)
    (show tail ρ x 1 ∈ Icc (tail f x B) (tail f x 0) from ⟨by linarith, by linarith⟩)
  refine ⟨θ, hθ.1.lt_of_ne fun h5 => ?_, h4⟩
  rw [← h5] at h4
  linarith

/-- (5.5), and `θ(x)x` lies in the cube. -/
theorem spec (P : Pair ρ f S c) (hx : x ≠ 0) : 0 < thG ρ f x ∧
    tail f x (thG ρ f x) = tail ρ x 1 ∧ 0 < f (thG ρ f x • x) := by
  obtain ⟨θ, h1, h2⟩ := P.exists_th hx
  rw [P.thG_eq hx h1.le h2]
  exact ⟨h1, h2, P.f_pos h1.le (h2 ▸ P.pos_ρ hx zero_le_one)⟩

theorem thG_pos (P : Pair ρ f S c) (x : Pos d) : 0 < thG ρ f x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [thG]
  · exact (P.spec hx).1

theorem f_map_pos (P : Pair ρ f S c) (x : Pos d) : 0 < f (thG ρ f x • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero, P.eq 0 P.mem_zero]; exact P.pos 0
  · exact (P.spec hx).2.2

/-- `θ = 1` on `S`. -/
theorem thG_of_mem (P : Pair ρ f S c) (hx : x ∈ S) : thG ρ f x = 1 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [thG]
  obtain ⟨_, _, hf⟩ := P.df
  obtain ⟨_, _, hρ⟩ := P.dρ
  refine P.thG_eq h0 zero_le_one ?_
  have h1 := hf.tail_sub P.hd h0 0 1
  have h2 := hρ.tail_sub P.hd h0 0 1
  have h3 : tail f x 0 = tail ρ x 0 := P.ray x h0
  have h4 : ∫ s in (0 : ℝ)..1, f (s • x) * s ^ (d - 1) =
      ∫ s in (0 : ℝ)..1, ρ (s • x) * s ^ (d - 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    simp only [P.eq _ (P.star x hx s hs)]
  linarith

theorem map_of_mem (P : Pair ρ f S c) (hx : x ∈ S) : thG ρ f x • x = x := by
  rw [P.thG_of_mem hx, one_smul]

/-- Points outside `S` stay outside. -/
theorem map_notMem (P : Pair ρ f S c) (hx : x ∉ S) : thG ρ f x • x ∉ S := by
  intro h
  have h0 : x ≠ 0 := fun h1 => hx (h1 ▸ P.mem_zero)
  obtain ⟨h1, h2, -⟩ := P.spec h0
  set θ := thG ρ f x
  have hy : θ • x ≠ 0 := smul_ne_zero h1.ne' h0
  have h3 := (P.spec hy).2.1
  rw [P.thG_of_mem h] at h3
  have h4 := tail_smul P.hd f x h1 1
  have h5 := tail_smul P.hd ρ x h1 1
  rw [mul_one] at h4 h5
  rw [h3, h5, h2] at h4
  rcases lt_trichotomy θ 1 with h6 | h6 | h6
  · exact (P.lt_ρ h0 h1.le h6).ne h4.symm
  · rw [h6, one_smul] at h; exact hx h
  · exact (P.lt_ρ h0 zero_le_one h6).ne h4

/-! ### Differentiability -/

/-- `Φ(x,θ) = tail f x θ - tail ρ x 1`. -/
theorem contDiffAt_Phi (P : Pair ρ f S c) (hx : x ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ContDiffAt ℝ 1 (fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) (x, θ) := by
  obtain ⟨_, _, hf⟩ := P.df
  obtain ⟨_, _, hρ⟩ := P.dρ
  exact (hf.contDiffAt_tail₂ P.hd hx hθ).sub
    (ContDiffAt.comp (g := fun x => tail ρ x 1) (x, θ) (hρ.contDiffAt_tail P.hd hx 1)
      contDiffAt_fst)

theorem fderiv_Phi (P : Pair ρ f S c) (hx : x ≠ 0) {θ : ℝ} (hθ : 0 < θ) (v : Pos d) (τ : ℝ) :
    fderiv ℝ (fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) (x, θ) (v, τ) =
      dtail f x θ v - dtail ρ x 1 v - f (θ • x) * θ ^ (d - 1) * τ := by
  obtain ⟨_, _, hf⟩ := P.df
  obtain ⟨_, _, hρ⟩ := P.dρ
  have h0 := ((P.contDiffAt_Phi hx hθ).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) (x, θ)
  have h1 : D (v, 0) = dtail f x θ v - dtail ρ x 1 v := by
    have h2 : HasFDerivAt (fun y : Pos d => (y, θ)) (ContinuousLinearMap.inl ℝ (Pos d) ℝ) x :=
      hasFDerivAt_prodMk_left x θ
    have h3 := HasFDerivAt.comp x (g := fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) h0 h2
    have h4 := (hf.hasFDerivAt_tail P.hd hx θ).sub (hρ.hasFDerivAt_tail P.hd hx 1)
    have h5 := DFunLike.congr_fun (h3.unique h4) v
    simpa using h5
  have h6 : D (0, τ) = -(f (θ • x) * θ ^ (d - 1) * τ) := by
    have h2 : HasFDerivAt (fun y : ℝ => (x, y)) (ContinuousLinearMap.inr ℝ (Pos d) ℝ) θ :=
      hasFDerivAt_prodMk_right x θ
    have h3 := HasFDerivAt.comp θ (g := fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) h0 h2
    have h4 := ((hf.hasDerivAt_tail P.hd hx θ).sub_const (tail ρ x 1)).hasFDerivAt
    have h5 := DFunLike.congr_fun (h3.unique h4) τ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h5
    rw [h5]; ring
  have h7 : ((v, τ) : Pos d × ℝ) = (v, 0) + (0, τ) := by simp
  rw [h7, map_add, h1, h6]; ring

/-- `θ` is of class `C¹` outside `0`. -/
theorem contDiffAt_thG (P : Pair ρ f S c) (hx : x ≠ 0) : ContDiffAt ℝ 1 (thG ρ f) x := by
  obtain ⟨h1, h2, h3⟩ := P.spec hx
  set θ := thG ρ f x
  have cdf := P.contDiffAt_Phi hx h1
  have hn : f (θ • x) * θ ^ (d - 1) ≠ 0 := (mul_pos h3 (pow_pos h1 _)).ne'
  have inv : (fderiv ℝ (fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) (x, θ) ∘L
      .inr ℝ (Pos d) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (neg_ne_zero.2 hn)), ?_⟩
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, P.fderiv_Phi hx h1]
    simp
  have e0 := cdf.implicitFunction_apply_self one_ne_zero inv
  have e1 := cdf.eventually_apply_implicitFunction one_ne_zero inv
  have e2 := cdf.contDiffAt_implicitFunction one_ne_zero inv
  set ψ := cdf.implicitFunction one_ne_zero inv
  simp only at e0 e1 e2
  refine e2.congr_of_eventuallyEq ?_
  have e3 : ∀ᶠ y in 𝓝 x, 0 < ψ y := e2.continuousAt.eventually (lt_mem_nhds (by rw [e0]; exact h1))
  filter_upwards [e1, e3, isOpen_compl_singleton.mem_nhds hx] with y h4 h5 h6
  refine P.thG_eq h6 h5.le ?_
  rw [h2, sub_self] at h4
  linarith

theorem contDiffAt_thG' (P : Pair ρ f S c) (x : Pos d) : ContDiffAt ℝ 1 (thG ρ f) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem P.near fun y hy => P.thG_of_mem hy)
  · exact P.contDiffAt_thG hx

theorem hasFDerivAt_thG (P : Pair ρ f S c) (x : Pos d) :
    HasFDerivAt (thG ρ f) (fderiv ℝ (thG ρ f) x) x :=
  ((P.contDiffAt_thG' x).differentiableAt (by simp)).hasFDerivAt

/-- **The map is of class `C¹`.** -/
theorem contDiff_map (P : Pair ρ f S c) : ContDiff ℝ 1 fun x => thG ρ f x • x :=
  contDiff_iff_contDiffAt.2 fun x => (P.contDiffAt_thG' x).smul contDiffAt_id

theorem hasFDerivAt_map (P : Pair ρ f S c) (x : Pos d) : HasFDerivAt (fun x => thG ρ f x • x)
    (thG ρ f x • ContinuousLinearMap.id ℝ (Pos d) + (fderiv ℝ (thG ρ f) x).smulRight x) x :=
  (P.hasFDerivAt_thG x).smul (hasFDerivAt_id x)

/-- (5.5) differentiated in `x`. -/
theorem fderiv_thG (P : Pair ρ f S c) (hx : x ≠ 0) (v : Pos d) :
    f (thG ρ f x • x) * thG ρ f x ^ (d - 1) * fderiv ℝ (thG ρ f) x v =
      dtail f x (thG ρ f x) v - dtail ρ x 1 v := by
  obtain ⟨h1, h2, h3⟩ := P.spec hx
  have h4 := ((P.contDiffAt_Phi hx h1).differentiableAt (by simp)).hasFDerivAt
  have h5 : HasFDerivAt (fun y => (y, thG ρ f y))
      ((ContinuousLinearMap.id ℝ (Pos d)).prod (fderiv ℝ (thG ρ f) x)) x :=
    (hasFDerivAt_id x).prodMk (P.hasFDerivAt_thG x)
  have h6 := HasFDerivAt.comp x (g := fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) h4 h5
  have h7 : HasFDerivAt ((fun p : Pos d × ℝ => tail f p.1 p.2 - tail ρ p.1 1) ∘
      fun y => (y, thG ρ f y)) (0 : Pos d →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    simp only [Function.comp_apply]
    rw [(P.spec hy).2.1, sub_self]
  have h8 := DFunLike.congr_fun (h6.unique h7) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, P.fderiv_Phi hx h1, zero_apply] at h8
  linarith

/-- The derivative along the ray: `f(θx) θ^{d-1}(θ + x·∇θ) = ρ(x)`. -/
theorem fderiv_ray (P : Pair ρ f S c) (x : Pos d) :
    f (thG ρ f x • x) * thG ρ f x ^ (d - 1) * (thG ρ f x + fderiv ℝ (thG ρ f) x x) = ρ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [P.thG_of_mem P.mem_zero]
    simp [P.eq 0 P.mem_zero]
  obtain ⟨_, _, hf⟩ := P.df
  obtain ⟨_, _, hρ⟩ := P.dρ
  have h1 : HasDerivAt (fun t : ℝ => t * thG ρ f (t • x))
      (thG ρ f x + fderiv ℝ (thG ρ f) x x) 1 := by
    have h2 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h3 := P.hasFDerivAt_thG x
    rw [← one_smul ℝ x] at h3
    have h4 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) h3 h2
    have h5 := (hasDerivAt_id (1 : ℝ)).mul h4
    refine HasDerivAt.congr_deriv (f := fun t : ℝ => t * thG ρ f (t • x)) h5 ?_
    simp
  have h6 := hf.hasDerivAt_tail P.hd hx (1 * thG ρ f ((1 : ℝ) • x))
  have h7 := HasDerivAt.comp (1 : ℝ) h6 h1
  have h8 : HasDerivAt (tail f x ∘ fun t : ℝ => t * thG ρ f (t • x))
      (-(ρ ((1 : ℝ) • x) * 1 ^ (d - 1))) 1 := by
    refine (hρ.hasDerivAt_tail P.hd hx 1).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    have ht' : t • x ≠ 0 := smul_ne_zero ht.ne' hx
    rw [Function.comp_apply, ← tail_smul P.hd f x ht, (P.spec ht').2.1, tail_smul P.hd ρ x ht,
      mul_one]
  have h9 := h7.unique h8
  simp only [one_smul, one_mul, one_pow, mul_one] at h9
  linarith

/-! ### The change of variables -/

theorem injective_map (P : Pair ρ f S c) : Function.Injective fun x => thG ρ f x • x := by
  intro x x' h
  simp only at h
  have h1 := P.thG_pos x
  have h2 := P.thG_pos x'
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero] at h
    exact ((smul_eq_zero.1 h.symm).resolve_left h2.ne').symm
  set a : ℝ := (thG ρ f x')⁻¹ * thG ρ f x with ha
  have ha0 : 0 < a := by positivity
  have e : x' = a • x := by rw [ha, mul_smul, h, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
  have hx' : x' ≠ 0 := by rw [e]; exact smul_ne_zero ha0.ne' hx
  have h3 := (P.spec hx').2.1
  have h4 := tail_smul P.hd f x ha0 (thG ρ f x')
  have h5 := tail_smul P.hd ρ x ha0 1
  have h6 : a * thG ρ f x' = thG ρ f x := by rw [ha]; field_simp
  rw [← e, h3, h6, (P.spec hx).2.1, e, h5, mul_one] at h4
  have h7 : a = 1 := by
    rcases lt_trichotomy a 1 with h8 | h8 | h8
    · exact absurd h4 (P.lt_ρ hx ha0.le h8).ne'
    · exact h8
    · exact absurd h4 (P.lt_ρ hx zero_le_one h8).ne
  rw [e, h7, one_smul]

theorem range_map (P : Pair ρ f S c) : (fun x => thG ρ f x • x) '' univ = {y | 0 < f y} := by
  obtain ⟨_, _, hf⟩ := P.df
  obtain ⟨_, _, hρ⟩ := P.dρ
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact P.f_map_pos x
  rcases eq_or_ne y 0 with rfl | h0
  · exact ⟨0, mem_univ _, smul_zero _⟩
  -- a point of the ray with `tail ρ y t = tail f y 1`
  have h1 : 0 < tail f y 1 := by
    have h2 := (P.cube y).1 hy
    -- `f > 0` a little beyond `y`
    have hg := hf.smooth.continuous
    have h3 : ∀ᶠ t : ℝ in 𝓝 1, 0 < f (t • y) :=
      (by fun_prop : Continuous fun t : ℝ => f (t • y)).continuousAt.eventually
        (lt_mem_nhds (by simpa using hy))
    obtain ⟨b, hb, h4⟩ := (h3.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ))) |>.exists
    exact (tail_nonneg P.nonneg (zero_le_one.trans (mem_Ioi.1 h4).le)).trans_lt
      (hf.tail_lt P.hd h0 zero_le_one h4 fun s hs =>
        P.f_pos_of_le (zero_le_one.trans hs.1.le) hs.2.le hb)
  have h5 : tail f y 1 < tail ρ y 0 := by
    have h6 : tail f y 0 = tail ρ y 0 := P.ray y h0
    rw [← h6]
    exact hf.tail_lt P.hd h0 le_rfl zero_lt_one fun s hs =>
      P.f_pos_of_le hs.1.le hs.2.le (by rwa [one_smul])
  have h7 := hρ.tendsto_tail P.hd h0
  obtain ⟨B, hB, hB0⟩ := ((h7.eventually (gt_mem_nhds h1)).and (eventually_ge_atTop 0)).exists
  obtain ⟨t, ht, h10⟩ := intermediate_value_Icc' hB0
    (f := tail ρ y) (fun t _ => (hρ.hasDerivAt_tail P.hd h0 t).continuousAt.continuousWithinAt)
    (show tail f y 1 ∈ Icc (tail ρ y B) (tail ρ y 0) from ⟨hB.le, h5.le⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne fun h11 => by rw [← h11] at h10; linarith
  have h12 : t • y ≠ 0 := smul_ne_zero ht0.ne' h0
  refine ⟨t • y, mem_univ _, ?_⟩
  have h13 : thG ρ f (t • y) = t⁻¹ := by
    refine P.thG_eq h12 (by positivity) ?_
    have h14 := tail_smul P.hd f y ht0 t⁻¹
    have h15 := tail_smul P.hd ρ y ht0 1
    rw [mul_inv_cancel₀ ht0.ne'] at h14
    rw [mul_one, h10, ← h14] at h15
    exact (mul_left_cancel₀ (pow_pos ht0 d).ne' h15).symm
  simp only [h13, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

/-- The Jacobian determinant: `f(F(x)) det DF(x) = ρ(x)`. -/
theorem det_map (P : Pair ρ f S c) (x : Pos d) : f (thG ρ f x • x) *
    (thG ρ f x • ContinuousLinearMap.id ℝ (Pos d) + (fderiv ℝ (thG ρ f) x).smulRight x).det =
      ρ x := by
  have h1 := P.thG_pos x
  set θ := thG ρ f x with hθ
  set L := fderiv ℝ (thG ρ f) x
  have h2 : ((θ • ContinuousLinearMap.id ℝ (Pos d) + L.smulRight x : Pos d →L[ℝ] Pos d) :
      Pos d →ₗ[ℝ] Pos d) = θ • LinearMap.transvection (θ⁻¹ • (L : Pos d →ₗ[ℝ] ℝ)) x := by
    ext1 v
    simp only [LinearMap.transvection.apply, LinearMap.smul_apply, smul_add,
      smul_smul, ContinuousLinearMap.coe_coe]
    simp [h1.ne']
  rw [ContinuousLinearMap.det, h2, LinearMap.det_smul, LinearMap.transvection.det,
    ← P.fderiv_ray x]
  have e : θ ^ Module.finrank ℝ (Pos d) = θ ^ (d - 1) * θ := by
    rw [← pow_succ, Nat.sub_add_cancel P.hd]; simp
  rw [e]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
  have e' : θ * (1 + θ⁻¹ * L x) = θ + L x := by field_simp
  rw [mul_assoc, mul_assoc (f (θ • x)), e']

/-- **The map takes `ρ dx` to `f dy`.** -/
theorem integral_map (P : Pair ρ f S c) (G : Pos d → ℂ) :
    ∫ x, G (thG ρ f x • x) * ρ x = ∫ y, G y * f y := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (P.hasFDerivAt_map x).hasFDerivWithinAt) (P.injective_map.injOn)
    fun y => G y * f y
  rw [P.range_map, setIntegral_univ] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_] at h1
  · rw [h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h2 := P.det_map x
    have h3 := P.f_map_pos x
    have h4 := P.pos x
    simp only
    set D := (thG ρ f x • ContinuousLinearMap.id ℝ (Pos d) +
      (fderiv ℝ (thG ρ f) x).smulRight x).det
    have h5 : 0 < D := by
      by_contra h6
      rw [not_lt] at h6
      nlinarith
    rw [abs_of_pos h5, ← h2, Complex.real_smul]
    push_cast; ring
  · have : f y = 0 := le_antisymm (not_lt.1 hy) (P.nonneg y)
    simp [this]

end Pair

end NextOrder.OneTheorem.Upper.E3
