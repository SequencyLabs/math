module

public import NextOrder.OneTheorem.DefsOrbit
public import NextOrder.OneTheorem.Stub.C3
public import NextOrder.Dynamics.Modified
public import NextOrder.Class.Frame

/-!
# Majorants for the contributions of packets at a fixed pair of points

Package C4, part 1.  `x ≠ y`, `H = m(hD) - W - hV`, and `Fk` is the contribution of the packet at
`(y,ξ)` to the kernel at `(x,y)`.

* `flow_eq_expR`: for `|e| = 1` the orbit of `(y, r e)` is at `expR W r y (t e)` at the time `t`,
  for both signs of `t` (reversal of the time).
* `lower_near`: if there is a short orbit from `y` to `x`, with the momentum `ξ₀` at `y`, and `T` is
  its time, then `|m(ξ)-W(y)| + |x - X^{-t}(y,ξ)|`, times `1+|ξ|`, is at least
  `c (dist(ξ,±ξ₀) + ||t|-T|)`.  This is the anti-Lipschitz bound of `expR W r y`.
* `lower_far`: if there is no such orbit, the sum is bounded from below.
* `majorant_near`, `majorant_far`: the bounds of `Fk` that follow from `Fk_decay`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper.C4

variable {d : ℕ} {W : Pos d → ℝ} {V₁ v₀ : ℝ}

/-! ### Orbits near the energy surface -/

/-- For energies `< 4` the orbits of `|p|² - W` are trajectories of `m(p) - W`. -/
theorem traj_flow (C₀ : Cut d V₁) (hW : Pots W 0 v₀ V₁) {z : Phase d}
    (hz : ‖z.2‖ ^ 2 - W z.1 < 4) :
    Traj C₀.m W (fun t => (flow W t z).1) (fun t => (flow W t z).2) := by
  have hP := hW.isPotential
  have h := (Dyn.IsPotential.isGlobalFlow hP).hasDerivAt
  have h1 : ∀ t, ‖(flow W t z).2‖ < C₀.K := fun t => by
    refine lt_of_pow_lt_pow_left₀ 2 C₀.K_pos.le ?_
    have h2 := Dyn.ham_flow hP t z
    simp only [Dyn.ham] at h2
    linarith [hW.upper (flow W t z).1, C₀.gap]
  refine ⟨fun t => ?_, fun t => (h t z).snd⟩
  have h2 := (h t z).fst
  rwa [show gradient C₀.m (flow W t z).2 = (2 : ℝ) • (flow W t z).2 from C₀.gradient_m (h1 t)]

/-- Every point lies on a trajectory of `m(p) - W(x)`. -/
theorem exists_traj (C₀ : Cut d V₁) (hW : Pots W 0 v₀ V₁) (y ξ : Pos d) :
    ∃ q p : ℝ → Pos d, Traj C₀.m W q p ∧ q 0 = y ∧ p 0 = ξ := by
  obtain ⟨Bn, h1, h2, -⟩ := Ret.exists_bounds C₀ hW
  have h := Dyn.isGlobalFlow_flowM h1 h2
  exact ⟨fun t => (flowM C₀.m W t (y, ξ)).1, fun t => (flowM C₀.m W t (y, ξ)).2,
    ⟨fun t => (h.hasDerivAt t _).fst, fun t => (h.hasDerivAt t _).snd⟩,
    by simp only [h.zero], by simp only [h.zero]⟩

/-- Reversal of the time, for the positions. -/
theorem flow_neg_fst (hW : IsPotential W) (y p : Pos d) (t : ℝ) :
    (flow W (-t) (y, -p)).1 = (flow W t (y, p)).1 := by
  have h := congrArg (fun z : Phase d => z.1) (Dyn.flow_reversal hW t (y, p))
  exact h

/-- The position at the time `t`, for both signs of `t`, of the orbit in the direction `e`. -/
theorem flow_eq_expR (hW : IsPotential W) (y : Pos d) {e : Pos d} (he : ‖e‖ = 1) (r t : ℝ) :
    (flow W t (y, r • e)).1 = expR W r y (t • e) := by
  have hn : ‖t • e‖ = |t| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  rw [expR, hn, smul_smul]
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [abs_of_neg ht, show r / -t * t = -r by rw [div_neg, neg_mul, div_mul_cancel₀ _ ht.ne],
      neg_smul, flow_neg_fst hW]
  · subst ht
    simp only [abs_zero, (Dyn.IsPotential.isGlobalFlow hW).zero]
  · rw [abs_of_pos ht, div_mul_cancel₀ _ ht.ne']

/-- `expR` depends on the energy in a Lipschitz continuous way. -/
theorem exists_lip (hW : IsPotential W) (y w : Pos d) (r₁ : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ r ∈ Icc 0 r₁, ∀ r' ∈ Icc 0 r₁, ‖expR W r y w - expR W r' y w‖ ≤ L * |r - r'| := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × Phase d => flow W q.1 q.2 :=
    Dyn.contDiff_flow' hW (by exact_mod_cast Dyn.IsPotential.contDiffNat hW 2)
  have h2 : ContDiff ℝ 1 fun r : ℝ => ((‖w‖, (y, (r / ‖w‖) • w)) : ℝ × Phase d) :=
    contDiff_const.prodMk (contDiff_const.prodMk ((contDiff_id.div_const _).smul contDiff_const))
  have h3 : ContDiff ℝ 1 fun r : ℝ => expR W r y w := contDiff_fst.comp (h1.comp h2)
  obtain ⟨L, hL⟩ := h3.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 r₁) isCompact_Icc
  refine ⟨L, L.2, fun r hr r' hr' => ?_⟩
  simpa [dist_eq_norm, Real.dist_eq] using hL.dist_le_mul r hr r' hr'

/-! ### Lower bounds for the energy and the distance -/

/-- Geometry: `ε t' = |t'|`-parametrised points in the directions `±e`. -/
theorem dir_bound {e w : Pos d} (he : ‖e‖ = 1) (hw : w ≠ 0) {ε τ r r₀ : ℝ} (hε : |ε| = 1)
    (hτ : 0 ≤ τ) (hr₀ : 0 ≤ r₀) :
    ‖r • e - ε • ((r₀ / ‖w‖) • w)‖ ≤ |r - r₀| + 2 * r₀ / ‖w‖ * ‖(ε * τ) • e - w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have h1 : |‖w‖ - τ| ≤ ‖(ε * τ) • e - w‖ := by
    have := abs_norm_sub_norm_le ((ε * τ) • e) w
    rwa [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, hε, one_mul, abs_of_nonneg hτ,
      abs_sub_comm] at this
  have h2 : r • e - ε • ((r₀ / ‖w‖) • w) =
      (r - r₀) • e + (ε * (r₀ / ‖w‖)) • ((ε * (‖w‖ - τ)) • e + ((ε * τ) • e - w)) := by
    have e1 : ε * (r₀ / ‖w‖) * (ε * (‖w‖ - τ)) + ε * (r₀ / ‖w‖) * (ε * τ) = r₀ := by
      calc _ = ε * ε * (r₀ / ‖w‖ * ‖w‖) := by ring
        _ = r₀ := by rw [hεε, one_mul, div_mul_cancel₀ _ hw'.ne']
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, sub_smul, ← add_sub_assoc,
      ← add_smul, e1]
    abel
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  gcongr
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hε, one_mul, abs_of_nonneg (by positivity)]
  calc r₀ / ‖w‖ * ‖(ε * (‖w‖ - τ)) • e + ((ε * τ) • e - w)‖
      ≤ r₀ / ‖w‖ * (‖(ε * (‖w‖ - τ)) • e‖ + ‖(ε * τ) • e - w‖) := by
        gcongr; exact norm_add_le _ _
    _ = r₀ / ‖w‖ * (|‖w‖ - τ| + ‖(ε * τ) • e - w‖) := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, hε, one_mul]
    _ ≤ r₀ / ‖w‖ * (‖(ε * τ) • e - w‖ + ‖(ε * τ) • e - w‖) := by gcongr
    _ = _ := by ring

/-- The momentum at `y` of the orbit of energy `0` in the direction `w`: `√W(y) w/|w|`. -/
noncomputable def dirp (W : Pos d → ℝ) (y w : Pos d) : Pos d := (√(W y) / ‖w‖) • w

/-- The distance from `ξ` to the pair of points `±ξ₀`. -/
noncomputable def dpm (ξ₀ ξ : Pos d) : ℝ := min ‖ξ - ξ₀‖ ‖ξ + ξ₀‖

theorem dpm_nonneg (ξ₀ ξ : Pos d) : 0 ≤ dpm ξ₀ ξ := le_min (norm_nonneg _) (norm_nonneg _)

theorem norm_dirp (y : Pos d) {w : Pos d} (hw : w ≠ 0) : ‖dirp W y w‖ = √(W y) := by
  rw [dirp, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **The lower bound near a short orbit.** -/
theorem lower_near (C₀ : Cut d V₁) (hW : Pots W 0 v₀ V₁) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {b : ℝ} (hb : b < s) {y w : Pos d} (hy : ‖y‖ ≤ R) (hw : w ≠ 0)
    (hws : ‖w‖ < s) : ∃ c : ℝ, 0 < c ∧ ∀ ξ : Pos d, ∃ q p : ℝ → Pos d, Traj C₀.m W q p ∧
      q 0 = y ∧ p 0 = ξ ∧ ∀ t, |t| ≤ b →
        c * (dpm (dirp W y w) ξ + |(|t| - ‖w‖)|) ≤
          (|C₀.m ξ - W y| + ‖Dyn.expMap W y w - q (-t)‖) * (1 + ‖ξ‖) := by
  have hP := hW.isPotential
  have hWy := hP.pos y
  have hs1 := hL.le_one
  have hT : 0 < ‖w‖ := norm_pos_iff.2 hw
  set r₀ := √(W y) with hr₀
  have hr0 : 0 < r₀ := Real.sqrt_pos.2 hWy
  have hr2 : r₀ ^ 2 = W y := Real.sq_sqrt hWy.le
  obtain ⟨L, hL0, hLip⟩ := exists_lip hP y w (2 * r₀)
  set e₀ : ℝ := min 1 (r₀ ^ 2 / 2) with he₀
  have he0 : 0 < e₀ := lt_min one_pos (by positivity)
  set C₂ : ℝ := 1 / r₀ + (2 * r₀ / ‖w‖ + 1) * (2 / r₀) * (1 + L / r₀) with hC₂
  have hC2 : 0 < C₂ := by positivity
  refine ⟨min (e₀ / (1 + r₀)) C₂⁻¹, lt_min (by positivity) (by positivity), fun ξ => ?_⟩
  have hξ0 := norm_nonneg ξ
  have hρ0 := dpm_nonneg (dirp W y w) ξ
  rcases le_or_gt e₀ |C₀.m ξ - W y| with hE | hE
  · -- away from the energy surface
    obtain ⟨q, p, h1, h2, h3⟩ := exists_traj C₀ hW y ξ
    refine ⟨q, p, h1, h2, h3, fun t ht => ?_⟩
    have h4 : dpm (dirp W y w) ξ ≤ ‖ξ‖ + r₀ :=
      (min_le_left _ _).trans ((norm_sub_le _ _).trans_eq (by rw [norm_dirp y hw]))
    have h5 : |(|t| - ‖w‖)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [abs_nonneg t]
    calc _ ≤ e₀ / (1 + r₀) * ((‖ξ‖ + r₀) + 1) := by
          gcongr; exact min_le_left _ _
      _ ≤ e₀ / (1 + r₀) * ((1 + r₀) * (1 + ‖ξ‖)) := by gcongr; nlinarith
      _ = e₀ * (1 + ‖ξ‖) := by field_simp
      _ ≤ _ := by gcongr; exact hE.trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hE1 : |C₀.m ξ - W y| < 1 := hE.trans_le (min_le_left _ _)
    have hE2 : |C₀.m ξ - W y| < r₀ ^ 2 / 2 := hE.trans_le (min_le_right _ _)
    have hK : ‖ξ‖ ≤ C₀.K := by
      by_contra hcon
      have := C₀.m_ge ξ (not_le.1 hcon).le
      linarith [(abs_lt.1 hE1).2, hW.upper y, C₀.gap]
    rw [C₀.m_eq ξ hK] at hE1 hE2 ⊢
    set r := ‖ξ‖ with hr
    have hrl : r₀ / 2 ≤ r := by
      by_contra hcon
      nlinarith [(abs_lt.1 hE2).1, not_le.1 hcon]
    have hru : r ≤ 2 * r₀ := by
      by_contra hcon
      nlinarith [(abs_lt.1 hE2).2, not_le.1 hcon]
    have hr0' : 0 < r := (by positivity : 0 < r₀ / 2).trans_le hrl
    set e : Pos d := r⁻¹ • ξ with he
    have he1 : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, ← hr, inv_mul_cancel₀ hr0'.ne']
    have hre : r • e = ξ := by rw [he, smul_smul, mul_inv_cancel₀ hr0'.ne', one_smul]
    refine ⟨_, _, traj_flow C₀ hW (z := (y, ξ)) ?_, ?_, ?_, fun t ht => ?_⟩
    · simp only; linarith [(abs_lt.1 hE1).2]
    · simp only [(Dyn.IsPotential.isGlobalFlow hP).zero]
    · simp only [(Dyn.IsPotential.isGlobalFlow hP).zero]
    set D := ‖Dyn.expMap W y w - (flow W (-t) (y, ξ)).1‖ with hD
    set E := |r ^ 2 - W y| with hEd
    have hE0 : 0 ≤ E := abs_nonneg _
    have hD0 : 0 ≤ D := norm_nonneg _
    set u := ‖(-t) • e - w‖ with hu
    have hu0 : 0 ≤ u := norm_nonneg _
    have h1 : |r - r₀| ≤ E / r₀ := by
      rw [le_div_iff₀ hr0, hEd, ← hr2, show r ^ 2 - r₀ ^ 2 = (r - r₀) * (r + r₀) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < r + r₀)]
      gcongr; linarith
    have h2 : r₀ / 2 * u ≤ D + L * (E / r₀) := by
      have h3 := hL.anti y hy r hrl hru ((-t) • e) (mem_ball_zero_iff.2 (by
        rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_neg]; exact ht.trans_lt hb)) w
        (mem_ball_zero_iff.2 hws)
      rw [← flow_eq_expR hP y he1, hre] at h3
      have h4 := hLip r ⟨hr0'.le, hru⟩ r₀ ⟨hr0.le, by linarith⟩
      rw [hr₀, expR_sqrt, ← hr₀] at h4
      calc r₀ / 2 * u ≤ r * u := by gcongr
        _ ≤ _ := h3
        _ = ‖-(Dyn.expMap W y w - (flow W (-t) (y, ξ)).1) -
              (expR W r y w - Dyn.expMap W y w)‖ := by congr 1; abel
        _ ≤ D + ‖expR W r y w - Dyn.expMap W y w‖ := by
            refine (norm_sub_le _ _).trans_eq ?_; rw [norm_neg]
        _ ≤ D + L * (E / r₀) := by gcongr; exact h4.trans (by gcongr)
    have h5 : |(|t| - ‖w‖)| ≤ u := by
      have := abs_norm_sub_norm_le ((-t) • e) w
      rwa [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_neg] at this
    have h6 : dpm (dirp W y w) ξ ≤ |r - r₀| + 2 * r₀ / ‖w‖ * u := by
      rcases le_total t 0 with ht0 | ht0
      · refine (min_le_left _ _).trans ?_
        have := dir_bound (r := r) (ε := 1) (τ := -t) he1 hw (by simp) (by linarith) hr0.le
        rwa [one_smul, one_mul, hre] at this
      · refine (min_le_right _ _).trans ?_
        have := dir_bound (r := r) (ε := -1) (τ := t) he1 hw (by simp) ht0 hr0.le
        rwa [neg_one_mul, hre, neg_one_smul, sub_neg_eq_add] at this
    have h7 : u ≤ 2 / r₀ * (1 + L / r₀) * (E + D) := by
      have h8 : u = 2 / r₀ * (r₀ / 2 * u) := by field_simp
      rw [h8, mul_assoc (2 / r₀)]
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
      have h9 : L * (E / r₀) = L / r₀ * E := by ring
      have h10 : 0 ≤ L / r₀ := by positivity
      rw [h9]
      nlinarith [mul_nonneg h10 hD0]
    calc _ ≤ C₂⁻¹ * ((|r - r₀| + 2 * r₀ / ‖w‖ * u) + u) := by
          gcongr; exact min_le_right _ _
      _ ≤ C₂⁻¹ * (E / r₀ + (2 * r₀ / ‖w‖ + 1) * (2 / r₀ * (1 + L / r₀) * (E + D))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ = |r - r₀| + (2 * r₀ / ‖w‖ + 1) * u := by ring
            _ ≤ _ := by gcongr
      _ ≤ C₂⁻¹ * ((E + D) / r₀ + (2 * r₀ / ‖w‖ + 1) * (2 / r₀ * (1 + L / r₀) * (E + D))) := by
          gcongr; linarith
      _ = C₂⁻¹ * (C₂ * (E + D)) := by rw [hC₂]; ring
      _ = E + D := inv_mul_cancel_left₀ hC2.ne' _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)

/-- **The lower bound if there is no short orbit from `y` to `x ≠ y`.** -/
theorem lower_far (C₀ : Cut d V₁) (hW : Pots W 0 v₀ V₁) {R s : ℝ} {lg : Pos d → Pos d → Pos d}
    (hL : IsLog W R s lg) {b : ℝ} (hb : b < s) {x y : Pos d} (hy : ‖y‖ ≤ R) (hne : x ≠ y)
    (hlg : lg y x = 0) : ∃ c : ℝ, 0 < c ∧ ∀ ξ : Pos d, ∃ q p : ℝ → Pos d, Traj C₀.m W q p ∧
      q 0 = y ∧ p 0 = ξ ∧ ∀ t, |t| ≤ b → c ≤ |C₀.m ξ - W y| + ‖x - q (-t)‖ := by
  have hP := hW.isPotential
  have hWy := hP.pos y
  have hno : ∀ w ∈ Metric.ball (0 : Pos d) s, Dyn.expMap W y w ≠ x := fun w hw hx => by
    have h1 := hL.inv y hy w hw
    rw [hx, hlg] at h1
    subst h1
    refine hne ?_
    rw [← hx]
    simp [Dyn.expMap, (Dyn.IsPotential.isGlobalFlow hP).zero]
  set φ : Pos d × ℝ → ℝ := fun a => |‖a.1‖ ^ 2 - W y| + ‖x - (flow W (-a.2) (y, a.1)).1‖ with hφ
  have hφc : Continuous φ := by
    have h1 : Continuous fun a : Pos d × ℝ => flow W (-a.2) (y, a.1) :=
      (Dyn.IsPotential.isGlobalFlow hP).cont.comp
        (by fun_prop : Continuous fun a : Pos d × ℝ => ((-a.2, (y, a.1)) : ℝ × Phase d))
    fun_prop
  have hφp : ∀ a ∈ Metric.closedBall (0 : Pos d) C₀.K ×ˢ Icc (-b) b, 0 < φ a := by
    rintro ⟨ξ, t⟩ ⟨-, ht⟩
    have ht' : |t| ≤ b := abs_le.2 ht
    by_contra hcon
    have h0 : φ (ξ, t) = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
    simp only [hφ] at h0
    have h1 : |‖ξ‖ ^ 2 - W y| = 0 := by
      linarith [abs_nonneg (‖ξ‖ ^ 2 - W y), norm_nonneg (x - (flow W (-t) (y, ξ)).1)]
    have h2 : ‖x - (flow W (-t) (y, ξ)).1‖ = 0 := by linarith
    have h3 : ‖ξ‖ = √(W y) := by
      rw [← sub_eq_zero.1 (abs_eq_zero.1 h1), Real.sqrt_sq (norm_nonneg _)]
    have h4 : 0 < ‖ξ‖ := h3 ▸ Real.sqrt_pos.2 hWy
    have he1 : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4.ne']
    have h5 := flow_eq_expR hP y he1 ‖ξ‖ (-t)
    rw [smul_smul, mul_inv_cancel₀ h4.ne', one_smul] at h5
    rw [h3, expR_sqrt, ← sub_eq_zero.1 (norm_eq_zero.1 h2)] at h5
    refine hno _ (mem_ball_zero_iff.2 ?_) h5.symm
    rw [← h3, norm_smul, he1, mul_one, Real.norm_eq_abs, abs_neg]
    exact ht'.trans_lt hb
  obtain ⟨c, hc, hcφ⟩ := ((isCompact_closedBall (0 : Pos d) C₀.K).prod
    isCompact_Icc).exists_forall_le' hφc.continuousOn hφp
  refine ⟨min c 1, lt_min hc one_pos, fun ξ => ?_⟩
  rcases le_or_gt 1 |C₀.m ξ - W y| with hE | hE
  · obtain ⟨q, p, h1, h2, h3⟩ := exists_traj C₀ hW y ξ
    exact ⟨q, p, h1, h2, h3, fun t _ => (min_le_right _ _).trans
      (hE.trans (le_add_of_nonneg_right (norm_nonneg _)))⟩
  · have hK : ‖ξ‖ ≤ C₀.K := by
      by_contra hcon
      have := C₀.m_ge ξ (not_le.1 hcon).le
      linarith [(abs_lt.1 hE).2, hW.upper y, C₀.gap]
    rw [C₀.m_eq ξ hK] at hE ⊢
    refine ⟨_, _, traj_flow C₀ hW (z := (y, ξ)) ?_, ?_, ?_, fun t ht => ?_⟩
    · simp only; linarith [(abs_lt.1 hE).2]
    · simp only [(Dyn.IsPotential.isGlobalFlow hP).zero]
    · simp only [(Dyn.IsPotential.isGlobalFlow hP).zero]
    exact (min_le_left _ _).trans (hcφ (ξ, t) ⟨mem_closedBall_zero_iff.2 hK, abs_le.1 ht⟩)

/-! ### The bounds of `Fk` -/

theorem isCompact_window (a b : ℝ) : IsCompact {t : ℝ | a ≤ |t| ∧ |t| ≤ b} := by
  refine isCompact_Icc.of_isClosed_subset (s := Icc (-b) b) ?_ fun t ht => abs_le.1 ht.2
  exact (isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)

theorem sq_int : Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine this.congr (.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity)]; norm_cast

/-- The integral over the time near the arrival. -/
theorem time_integral {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    Integrable (fun t : ℝ => ((1 + |t - T| / δ) ^ 2)⁻¹) ∧
      ∫ t : ℝ, ((1 + |t - T| / δ) ^ 2)⁻¹ = δ * ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ := by
  have h1 : (fun t : ℝ => ((1 + |t - T| / δ) ^ 2)⁻¹) =
      fun t => (fun t => (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) (t / δ)) (t - T) := by
    funext t; simp only [abs_div, abs_of_pos hδ]
  rw [h1]
  refine ⟨(sq_int.comp_div hδ.ne').comp_sub_right T, ?_⟩
  rw [integral_sub_right_eq_self (fun t => (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) (t / δ)) T,
    Measure.integral_comp_div (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) δ, abs_of_pos hδ, smul_eq_mul]

theorem window_integral {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    Integrable (fun t : ℝ => ((1 + |(|t| - T)| / δ) ^ 2)⁻¹) ∧
      ∫ t : ℝ, ((1 + |(|t| - T)| / δ) ^ 2)⁻¹ ≤ 2 * δ * ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := time_integral hδ T
  obtain ⟨h3, h4⟩ := time_integral hδ (-T)
  have h5 : ∀ t : ℝ, ((1 + |(|t| - T)| / δ) ^ 2)⁻¹ ≤
      ((1 + |t - T| / δ) ^ 2)⁻¹ + ((1 + |t - -T| / δ) ^ 2)⁻¹ := fun t => by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_nonpos h, show -t - T = -(t - -T) by ring, abs_neg]
      exact le_add_of_nonneg_left (by positivity)
  have h6 : Continuous fun t : ℝ => ((1 + |(|t| - T)| / δ) ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => by positivity
  refine ⟨(h1.add h3).mono' h6.aestronglyMeasurable (.of_forall fun t => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]; exact h5 t
  · calc _ ≤ ∫ t : ℝ, (((1 + |t - T| / δ) ^ 2)⁻¹ + ((1 + |t - -T| / δ) ^ 2)⁻¹) :=
          integral_mono_of_nonneg (.of_forall fun t => by positivity) (h1.add h3) (.of_forall h5)
      _ = _ := by rw [integral_add h1 h3, h2, h4]; ring

theorem rpow_neg_half_mul {h : ℝ} (hh : 0 < h) : h ^ (-(1 / 2) : ℝ) * √h = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]

/-- `w` is supported in `{a ≤ -σt ≤ b}`, so in `{a ≤ |t| ≤ b}`. -/
theorem window_abs {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) {t : ℝ}
    (h : a ≤ -(σ * t) ∧ -(σ * t) ≤ b) : a ≤ |t| ∧ |t| ≤ b := by
  have h1 : |t| = -(σ * t) := by
    rw [← abs_of_pos (ha.trans_le h.1), abs_neg, abs_mul]
    rcases hσ with rfl | rfl <;> simp
  rwa [h1]

/-- **The majorant near a short orbit**: `|Fk(ξ)| ≤ A (1 + dist(ξ,±ξ₀)/√h)^{-(d+1)}`, where `ξ₀` is
the momentum at `y` of the orbit from `y` to `x`. -/
theorem majorant_near (C₀ : Cut d V₁) (f₁ f₂ : 𝓢(Pos d, ℂ)) (hW : Pots W 0 v₀ V₁) {R s : ℝ}
    {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hb : b < s) (hwJ : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b) {y v : Pos d}
    (hy : ‖y‖ ≤ R) (hv : v ≠ 0) (hvs : ‖v‖ < s) {V : Pos d → ℝ} (hV : Pots W V v₀ V₁) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ξ : Pos d,
      ‖Fk h C₀.m (fun x => W x + h * V x) f₁ f₂ w (Dyn.expMap W y v) y ξ‖ ≤
        A * ((1 + dpm (dirp W y v) ξ / √h) ^ (d + 1))⁻¹ := by
  obtain ⟨Bn, hBm, hBW, hBV⟩ := Ret.exists_bounds C₀ hV
  obtain ⟨A, hA, hF⟩ := Fk_decay Bn f₁ f₂ (d + 3) hw hwJ
  obtain ⟨c, hc, hlow⟩ := lower_near C₀ hW hL hb hy hv hvs
  set I₀ : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ with hI₀
  have hI0 : 0 ≤ I₀ := integral_nonneg fun u => by positivity
  set c' : ℝ := min 1 c with hc'
  have hc0 : 0 < c' := lt_min one_pos hc
  refine ⟨A * (c' ^ (d + 3))⁻¹ * (2 * I₀), by positivity, fun h hh h1 ξ => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  obtain ⟨q, p, hT, hq, hp, hl⟩ := hlow ξ
  have h2 := hF C₀.m W V hBm hBW hBV q p hT h hh h1 (Dyn.expMap W y v)
  rw [hq, hp] at h2
  refine h2.trans ?_
  set ρ := dpm (dirp W y v) ξ with hρ
  have hρ0 : 0 ≤ ρ := dpm_nonneg _ _
  set E := |C₀.m ξ - W y| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hξ0 := norm_nonneg ξ
  obtain ⟨hi, hile⟩ := window_integral hs ‖v‖
  -- the integrand
  have h3 : ∀ t : ℝ, |t| ≤ b → ((1 + E / √h) ^ (d + 3))⁻¹ * ((1 + ‖ξ‖) ^ (d + 3))⁻¹ *
      ((1 + ‖Dyn.expMap W y v - q (-t)‖ / √h) ^ (d + 3))⁻¹ ≤
        (c' ^ (d + 3))⁻¹ * ((1 + ρ / √h) ^ (d + 1))⁻¹ * ((1 + |(|t| - ‖v‖)| / √h) ^ 2)⁻¹ := by
    intro t ht
    have h4 := hl t ht
    set D := ‖Dyn.expMap W y v - q (-t)‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    set k := |(|t| - ‖v‖)| with hk
    have hk0 : 0 ≤ k := abs_nonneg _
    have h5 : c' * (1 + (ρ + k) / √h) ≤ (1 + E / √h) * (1 + ‖ξ‖) * (1 + D / √h) := by
      have e1 : c' * (1 + (ρ + k) / √h) ≤ 1 + c * (ρ + k) / √h := by
        have : c' * (1 + (ρ + k) / √h) = c' * 1 + c' * (ρ + k) / √h := by ring
        rw [this]
        gcongr
        · rw [mul_one]; exact min_le_left _ _
        · exact min_le_right _ _
      have e2 : c * (ρ + k) / √h ≤ (E + D) * (1 + ‖ξ‖) / √h := by gcongr
      have e3 : 0 ≤ E / √h := by positivity
      have e4 : 0 ≤ D / √h := by positivity
      have e5 : (E + D) * (1 + ‖ξ‖) / √h = (E / √h + D / √h) * (1 + ‖ξ‖) := by ring
      calc _ ≤ 1 + (E / √h + D / √h) * (1 + ‖ξ‖) := by linarith
        _ ≤ (1 + ‖ξ‖) * (1 + (E / √h + D / √h)) := by nlinarith
        _ ≤ (1 + ‖ξ‖) * ((1 + E / √h) * (1 + D / √h)) := by
            gcongr; nlinarith [mul_nonneg e3 e4]
        _ = _ := by ring
    have h6 : (1 + ρ / √h) ^ (d + 1) * (1 + k / √h) ^ 2 ≤ (1 + (ρ + k) / √h) ^ (d + 3) := by
      have e1 : 1 + ρ / √h ≤ 1 + (ρ + k) / √h := by gcongr; linarith
      have e2 : 1 + k / √h ≤ 1 + (ρ + k) / √h := by gcongr; linarith
      calc _ ≤ (1 + (ρ + k) / √h) ^ (d + 1) * (1 + (ρ + k) / √h) ^ 2 := by gcongr
        _ = _ := (pow_add _ _ _).symm
    rw [← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv, ← mul_pow, ← mul_pow]
    refine inv_anti₀ (by positivity) ?_
    calc _ = c' ^ (d + 3) * ((1 + ρ / √h) ^ (d + 1) * (1 + k / √h) ^ 2) := by ring
      _ ≤ c' ^ (d + 3) * (1 + (ρ + k) / √h) ^ (d + 3) := by gcongr
      _ = (c' * (1 + (ρ + k) / √h)) ^ (d + 3) := (mul_pow _ _ _).symm
      _ ≤ _ := by gcongr
  set J : Set ℝ := {t : ℝ | a ≤ |t| ∧ |t| ≤ b} with hJ
  have hJm : MeasurableSet J := (isCompact_window a b).measurableSet
  have h7 : ((1 + E / √h) ^ (d + 3))⁻¹ * ((1 + ‖ξ‖) ^ (d + 3))⁻¹ *
      ∫ t in J, ((1 + ‖Dyn.expMap W y v - q (-t)‖ / √h) ^ (d + 3))⁻¹ ≤
        (c' ^ (d + 3))⁻¹ * ((1 + ρ / √h) ^ (d + 1))⁻¹ * (2 * √h * I₀) := by
    rw [← integral_const_mul]
    calc _ ≤ ∫ t in J, (c' ^ (d + 3))⁻¹ * ((1 + ρ / √h) ^ (d + 1))⁻¹ *
          ((1 + |(|t| - ‖v‖)| / √h) ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg (.of_forall fun t => by positivity)
            (hi.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_mem hJm] with t ht using h3 t ht.2
      _ ≤ ∫ t : ℝ, (c' ^ (d + 3))⁻¹ * ((1 + ρ / √h) ^ (d + 1))⁻¹ *
          ((1 + |(|t| - ‖v‖)| / √h) ^ 2)⁻¹ :=
          setIntegral_le_integral (hi.const_mul _) (.of_forall fun t => by positivity)
      _ ≤ _ := by
          rw [integral_const_mul]; gcongr
  calc _ = A * h ^ (-(1 / 2) : ℝ) * (((1 + E / √h) ^ (d + 3))⁻¹ * ((1 + ‖ξ‖) ^ (d + 3))⁻¹ *
        ∫ t in J, ((1 + ‖Dyn.expMap W y v - q (-t)‖ / √h) ^ (d + 3))⁻¹) := by ring
    _ ≤ A * h ^ (-(1 / 2) : ℝ) *
        ((c' ^ (d + 3))⁻¹ * ((1 + ρ / √h) ^ (d + 1))⁻¹ * (2 * √h * I₀)) := by gcongr
    _ = A * (c' ^ (d + 3))⁻¹ * (2 * I₀) * ((1 + ρ / √h) ^ (d + 1))⁻¹ *
        (h ^ (-(1 / 2) : ℝ) * √h) := by ring
    _ = _ := by rw [rpow_neg_half_mul hh, mul_one]

/-- **The majorant if there is no short orbit**: `|Fk(ξ)| ≤ A h^{(d+1)/2} (1+|ξ|)^{-(d+1)}`. -/
theorem majorant_far (C₀ : Cut d V₁) (f₁ f₂ : 𝓢(Pos d, ℂ)) (hW : Pots W 0 v₀ V₁) {R s : ℝ}
    {lg : Pos d → Pos d → Pos d} (hL : IsLog W R s lg) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hb : b < s) (hwJ : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b) {x y : Pos d}
    (hy : ‖y‖ ≤ R) (hne : x ≠ y) (hlg : lg y x = 0) {V : Pos d → ℝ} (hV : Pots W V v₀ V₁) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ξ : Pos d,
      ‖Fk h C₀.m (fun x => W x + h * V x) f₁ f₂ w x y ξ‖ ≤
        A * √h ^ (d + 1) * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ := by
  obtain ⟨Bn, hBm, hBW, hBV⟩ := Ret.exists_bounds C₀ hV
  obtain ⟨A, hA, hF⟩ := Fk_decay Bn f₁ f₂ (d + 2) hw hwJ
  obtain ⟨c, hc, hlow⟩ := lower_far C₀ hW hL hb hy hne hlg
  set J : Set ℝ := {t : ℝ | a ≤ |t| ∧ |t| ≤ b} with hJ
  have hJm : MeasurableSet J := (isCompact_window a b).measurableSet
  have hJf : volume J ≠ ⊤ := (isCompact_window a b).measure_lt_top.ne
  refine ⟨A * (c ^ (d + 2))⁻¹ * volume.real J, by positivity, fun h hh h1 ξ => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  obtain ⟨q, p, hT, hq, hp, hl⟩ := hlow ξ
  have h2 := hF C₀.m W V hBm hBW hBV q p hT h hh h1 x
  rw [hq, hp] at h2
  refine h2.trans ?_
  set E := |C₀.m ξ - W y| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hξ0 := norm_nonneg ξ
  have h3 : ∀ t : ℝ, |t| ≤ b → ((1 + E / √h) ^ (d + 2))⁻¹ *
      ((1 + ‖x - q (-t)‖ / √h) ^ (d + 2))⁻¹ ≤ (c ^ (d + 2))⁻¹ * √h ^ (d + 2) := by
    intro t ht
    have h4 := hl t ht
    set D := ‖x - q (-t)‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    have h5 : c / √h ≤ (1 + E / √h) * (1 + D / √h) := by
      have e3 : 0 ≤ E / √h := by positivity
      have e4 : 0 ≤ D / √h := by positivity
      calc c / √h ≤ (E + D) / √h := by gcongr
        _ = E / √h + D / √h := add_div _ _ _
        _ ≤ _ := by nlinarith [mul_nonneg e3 e4]
    calc _ = (((1 + E / √h) * (1 + D / √h)) ^ (d + 2))⁻¹ := by rw [mul_pow, mul_inv]
      _ ≤ ((c / √h) ^ (d + 2))⁻¹ := by gcongr
      _ = _ := by rw [div_pow, inv_div, div_eq_inv_mul]
  have h6 : ((1 + E / √h) ^ (d + 2))⁻¹ * ∫ t in J, ((1 + ‖x - q (-t)‖ / √h) ^ (d + 2))⁻¹ ≤
      (c ^ (d + 2))⁻¹ * √h ^ (d + 2) * volume.real J := by
    rw [← integral_const_mul]
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ?_)
    refine norm_setIntegral_le_of_norm_le_const hJf.lt_top fun t ht => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact h3 t ht.2
  have h7 : ((1 + ‖ξ‖) ^ (d + 2))⁻¹ ≤ ((1 + ‖ξ‖) ^ (d + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  calc _ = A * h ^ (-(1 / 2) : ℝ) * ((1 + ‖ξ‖) ^ (d + 2))⁻¹ * (((1 + E / √h) ^ (d + 2))⁻¹ *
        ∫ t in J, ((1 + ‖x - q (-t)‖ / √h) ^ (d + 2))⁻¹) := by ring
    _ ≤ A * h ^ (-(1 / 2) : ℝ) * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ *
        ((c ^ (d + 2))⁻¹ * √h ^ (d + 2) * volume.real J) := by gcongr
    _ = A * (c ^ (d + 2))⁻¹ * volume.real J * √h ^ (d + 1) * ((1 + ‖ξ‖) ^ (d + 1))⁻¹ *
        (h ^ (-(1 / 2) : ℝ) * √h) := by rw [pow_succ (√h) (d + 1)]; ring
    _ = _ := by rw [rpow_neg_half_mul hh, mul_one]

end NextOrder.OneTheorem.Upper.C4
