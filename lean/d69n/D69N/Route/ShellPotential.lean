/-
D69N formalization, the route to `WitnessHartree`: node S2 (`S2_ShellPotential`), the potential of a
cubical shell of polar clusters, from the node K9 (visible hypothesis).
-/
module

public import D69N.Route.ShellArray
public import D69N.Route.Transport
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Node S2: the potential of the shell

`S2_ShellPotential_of`: the mean potential of the array `shellArr σ p b P H j` satisfies
`|B_w(z) + σ V profile_K(z/d)| ≤ ε` for all `z`, if `b ≥ b₀(q, p, C₀, ε)`.

## Proof

Put `ξ = z/d`.  `B_w(z)` is the sum over the sites `n` of the potentials `T_n = S1.cPot` of the
cells (`S2.shellArr_B`).

* `S2.cPot_est`: always `|T_n| ≤ 8 Z₀ c₀/d`; and if `|ξ - c_n| ≥ 2`, then `T_n` is the potential of
  a point dipole up to `2 C₃ Z₀ b²/(d |ξ - c_n|)³ + 3η/(d |ξ - c_n|)²`.  This is K3 inside the mean
  over the reference state.  The dipole of a turned cell is the turned dipole (`S2.dipole_moved`,
  from the transport of means, A6), that is `σ |p| ν_n` for the cells of the shell and `0` for
  hydrogen, up to the cut-off error `η`.
* `S2.sites_bound`: by K6 at most `C₆` sites have `|ξ - c_n| < 2`, and the sum of the errors of the
  others is at most `2 C₃ Z₀ b² d⁻³ C₆ (1 + log K) + 3η d⁻² (4K)³`.
* K9: the sum over the shell of the dipole potentials with `|ξ - c_n| ≥ 2` is
  `-σ 4π|p| K d⁻² profile_K(ξ) = -σ V profile_K(ξ)`, up to `|p| d⁻² C₉ (1 + log K)`.

With `d = b⁸`, `K ≤ C b¹⁶` and `η = C₀ e^{-b/C₀}` all errors tend to `0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace S2

variable {n k : ℕ}

/-! ## Means over the reference state of a cell -/

/-- The dipole moment about its centre of a moved cell, in the direction `e`, is `⟪O p, e⟫`, with
`p` the dipole moment of the cell at `0`. -/
theorem dipole_moved (O : Isom3) (v e : E3) (Y : Finset E3) (f : Wavefn n)
    (hint : ∀ s, ∀ j : Fin n, ∀ a, Integrable fun x : Pos n => x j a * ‖f s x‖ ^ 2) :
    ∑ a ∈ Y.image (fun a => v + O a), inner ℝ e (a - v)
      - mean (tp O v f) (fun x => ∑ j, inner ℝ e (x j - v)) = inner ℝ e (O (dipVec Y f)) := by
  have hinj : Function.Injective fun a => v + O a := fun a a' h => O.injective (add_left_cancel h)
  have h6 := mean_tp O v f fun x => ∑ j, inner ℝ e (x j - v)
  rw [h6, Finset.sum_image fun a _ a' _ h => hinj h]
  simp only [add_sub_cancel_left]
  have hO : ∀ x : E3, inner ℝ e (O x) = inner ℝ (O.symm e) x := fun x => by
    rw [← LinearIsometryEquiv.inner_map_map O (O.symm e) x, O.apply_symm_apply]
  simp only [hO]
  obtain ⟨c, hc⟩ : ∃ c, c = O.symm e := ⟨_, rfl⟩
  rw [← hc]
  have hI : ∀ x : E3, inner ℝ c x = ∑ a, c a * x a := fun x => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  simp only [hI, dipVec, dip, mean]
  have e1 : ∀ s, ∫ x, (∑ j, ∑ a, c a * x j a) * ‖f s x‖ ^ 2
      = ∑ a, c a * ∫ x, (∑ j, x j a) * ‖f s x‖ ^ 2 := fun s => by
    have : ∀ x : Pos n, (∑ j, ∑ a, c a * x j a) * ‖f s x‖ ^ 2
        = ∑ a, c a * ((∑ j, x j a) * ‖f s x‖ ^ 2) := fun x => by
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]; ring
    simp only [this]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro a _
      refine Integrable.const_mul ?_ _
      simp only [Finset.sum_mul]
      exact integrable_finsetSum _ fun j _ => hint s j a
  simp only [e1]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]

/-- The mean charge applied to a function `g` is the mean of the charge applied to `g`. -/
theorem mean_chg {v : Wavefn k} (hi : ∀ s, Integrable fun x => ‖v s x‖ ^ 2) (h1 : nSq v = 1)
    (Y : Finset E3) (g : E3 → ℝ)
    (hg : ∀ s, Integrable fun x : Pos k => (∑ j, g (x j)) * ‖v s x‖ ^ 2) :
    ∑ a ∈ Y, g a - mean v (fun x => ∑ j, g (x j))
      = mean v fun x => (chg Y Finset.univ x).sum fun a q => q * g a := by
  unfold mean
  simp only [K10.sum_chg, sub_mul]
  rw [Finset.sum_congr rfl fun t _ => integral_sub ((hi t).const_mul _) (hg t),
    Finset.sum_sub_distrib]
  simp only [integral_const_mul]
  rw [← Finset.mul_sum]
  change _ = _ * nSq v - _
  rw [h1, mul_one]

/-- A measurable function that is bounded where `v ≠ 0` is integrable against `|v|²`. -/
theorem integrable_supp {v : Wavefn k} (hi : ∀ s, Integrable fun x => ‖v s x‖ ^ 2) {F : Pos k → ℝ}
    (hF : Measurable F) {M : ℝ} (h : ∀ s x, v s x ≠ 0 → |F x| ≤ M) (s : Spin k) :
    Integrable fun x => F x * ‖v s x‖ ^ 2 := by
  refine ((hi s).const_mul M).mono' (hF.aestronglyMeasurable.mul (hi s).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases h0 : v s x = 0
  · simp [h0]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact h s x h0

/-! ## One cell -/

/-- The potential `T` of a moved cell with centre `y`: `|T(z)| ≤ 8 Z₀ c₀/d` for all `z`; and if
`|z - y| ≥ 2d`, then `|T(z) - (z - y)·O p₀/|z - y|³| ≤ 2 C₃ Z₀ b²/|z - y|³ + 3δ/|z - y|²`, where
`p₀` is the dipole moment of the cell at `0` up to `δ` in every component and `C₃` is the constant
of K3. -/
theorem cPot_est {C3 : ℝ} (hC3 : 0 < C3)
    (hK3 : ∀ (c₀ s b : ℝ) (w : E3 → ℝ), IsKernel c₀ s w → 0 < s → 0 < b →
      ∀ (y z : E3) (ρ : Charge), NeutralIn y b ρ → s + b ≤ ‖z - y‖ → 2 * b ≤ ‖z - y‖ →
      |pot w ρ z - (ρ.sum fun a q => q * inner ℝ (a - y) (z - y)) / ‖z - y‖ ^ 3|
        ≤ C3 * absCharge ρ * b ^ 2 / ‖z - y‖ ^ 3)
    {q : Quality} (hq : q.Ok) {b η d : ℝ} {w : E3 → ℝ} (hb : 0 < b) (h16 : 16 * b ≤ d)
    (hw : IsKernel q.c₀ (d / 4) w) {c : CellData} (hc : IsCell q b η 0 c.Y c.Z c.u c.e)
    {p₀ : E3} {δ : ℝ} (hp : ∀ a, |dip c.Y (c.u 0) a - p₀ a| ≤ δ) (nn : Fin 3 → ℤ) (O : Isom3)
    (z : E3) :
    |S1.cPot w d nn O c z| ≤ 8 * q.Z₀ * q.c₀ / d ∧
    (2 * d ≤ ‖z - d • ctr nn‖ →
      |S1.cPot w d nn O c z - inner ℝ (z - d • ctr nn) (O p₀) / ‖z - d • ctr nn‖ ^ 3|
        ≤ 2 * C3 * q.Z₀ * b ^ 2 / ‖z - d • ctr nn‖ ^ 3 + 3 * δ / ‖z - d • ctr nn‖ ^ 2) := by
  have hd : 0 < d := by linarith
  have hc₀ := hq.c₀
  have hc' := A11_CellTransport_holds q b η _ _ _ _ _ hc O (d • ctr nn)
  obtain ⟨y, hy⟩ : ∃ y, y = d • ctr nn := ⟨_, rfl⟩
  rw [S1.cPot, ← hy]
  rw [← hy] at hc'
  obtain ⟨v, hv⟩ : ∃ v, v = tp O y (c.u 0) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = c.Y.image fun a => y + O a := ⟨_, rfl⟩
  have hvi : ∀ s, Integrable fun x => ‖v s x‖ ^ 2 := fun s => by
    rw [hv]; exact (hc'.frame.1 0 s).integrable_norm_pow (by norm_num)
  have hv1 : nSq v = 1 := by rw [hv]; exact M5.frame_nSq hc'.frame 0
  have hvs : ∀ s x, v s x ≠ 0 → ∀ j, ‖x j - y‖ ≤ b := fun s x hx j => by
    have := hc'.supp 0 s x (by rw [hv] at hx; exact hx) j (Finset.mem_univ _)
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    linarith
  have hYn : ∀ a ∈ Y, ‖a - y‖ ≤ b := fun a ha => by
    rw [hY] at ha; exact (hc'.near a ha).trans (by linarith)
  have hYc : Y.card = c.Z := by rw [hY]; exact hc'.card_eq
  have hZ : (c.Z : ℝ) ≤ q.Z₀ := by exact_mod_cast hc.card_le
  rw [← hv, ← hY]
  have hkb : ∀ u, |w u| ≤ q.c₀ / (d / 4) := fun u => by
    rw [abs_of_nonneg (hw.nonneg _)]; exact hw.le_const _
  have hsum : ∀ {g : E3 → ℝ} {M : ℝ} {x : Pos c.Z}, (∀ j, |g (x j)| ≤ M) →
      |∑ j, g (x j)| ≤ c.Z * M := fun {g M x} h => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ (fun j => |g (x j)|) M fun j _ => h j
    simpa using this
  have hwm := hw.meas
  have ig1 : ∀ s, Integrable fun x : Pos c.Z => (∑ j, w (z - x j)) * ‖v s x‖ ^ 2 :=
    integrable_supp hvi (by fun_prop) fun s x _ => hsum fun j => hkb _
  have r1 := mean_chg hvi hv1 Y (fun a => w (z - a)) ig1
  have r1' : ∀ x : Pos c.Z, ((chg Y Finset.univ x).sum fun a q => q * w (z - a))
      = pot w (chg Y Finset.univ x) z := fun x => rfl
  simp only [r1'] at r1
  rw [r1]
  constructor
  · refine (S1.abs_mean_le hvi (fun s x _ => S1.pot_bdd hw _ _ _ _)).trans ?_
    rw [hv1, mul_one, hYc, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ (q.Z₀ + q.Z₀ : ℝ) * (q.c₀ / (d / 4)) := by gcongr
      _ = _ := by field_simp; ring
  · intro hz
    have hD : 0 < ‖z - y‖ := by linarith
    have ig2 : ∀ s, Integrable fun x : Pos c.Z =>
        (∑ j, inner ℝ (x j - y) (z - y)) * ‖v s x‖ ^ 2 :=
      integrable_supp hvi (by fun_prop) fun s x hx =>
        hsum (g := fun a => inner ℝ (a - y) (z - y)) (M := b * ‖z - y‖) fun j =>
          (abs_real_inner_le_norm _ _).trans (by gcongr; exact hvs s x hx j)
    have r2 := mean_chg hvi hv1 Y (fun a => inner ℝ (a - y) (z - y)) ig2
    -- the dipole
    have hint : ∀ s, ∀ j : Fin c.Z, ∀ a, Integrable fun x : Pos c.Z => x j a * ‖c.u 0 s x‖ ^ 2 := by
      intro s j a
      refine integrable_supp (fun s => (hc.frame.1 0 s).integrable_norm_pow (by norm_num))
        (F := fun x => x j a) (by fun_prop) (M := b) (fun s x hx => ?_) s
      have := hc.supp 0 s x hx j (Finset.mem_univ _)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      have h2 := PiLp.norm_apply_le (x j) a
      rw [Real.norm_eq_abs] at h2
      linarith
    have r3 := dipole_moved O y (z - y) c.Y (c.u 0) hint
    rw [← hv, ← hY] at r3
    have r4 : mean v (fun x => (chg Y Finset.univ x).sum fun a q => q * inner ℝ (a - y) (z - y))
        = inner ℝ (z - y) (O (dipVec c.Y (c.u 0))) := by
      rw [← r2, ← r3]
      simp only [real_inner_comm (z - y)]
    have hF1 : ∀ s, Integrable fun x => pot w (chg Y Finset.univ x) z * ‖v s x‖ ^ 2 :=
      integrable_supp hvi (S1.pot_meas hw _ _ _) fun s x _ => S1.pot_bdd hw _ _ _ _
    have hF2 : ∀ s, Integrable fun x => ((chg Y Finset.univ x).sum fun a q =>
        q * inner ℝ (a - y) (z - y)) * ‖v s x‖ ^ 2 := fun s => by
      simp only [K10.sum_chg, sub_mul]
      exact ((hvi s).const_mul _).sub (ig2 s)
    have r5 : mean v (fun x => pot w (chg Y Finset.univ x) z
          - ((chg Y Finset.univ x).sum fun a q => q * inner ℝ (a - y) (z - y)) / ‖z - y‖ ^ 3)
        = mean v (fun x => pot w (chg Y Finset.univ x) z)
          - inner ℝ (z - y) (O (dipVec c.Y (c.u 0))) / ‖z - y‖ ^ 3 := by
      rw [← r4]
      simp only [mean, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_div, ← integral_sub (hF1 s) ((hF2 s).div_const _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      beta_reduce
      ring
    have r6 := S1.abs_mean_le hvi (F := fun x => pot w (chg Y Finset.univ x) z
          - ((chg Y Finset.univ x).sum fun a q => q * inner ℝ (a - y) (z - y)) / ‖z - y‖ ^ 3)
      (M := 2 * C3 * q.Z₀ * b ^ 2 / ‖z - y‖ ^ 3) fun s x hx => by
        refine (hK3 _ _ _ _ hw (by positivity) hb y z _ (K10.neutralIn_chg (by simp [hYc]) hYn
          fun j _ => hvs s x hx j) (by linarith) (by linarith)).trans ?_
        have h3 := K10.absCharge_chg_le Y Finset.univ x
        rw [hYc, Finset.card_univ, Fintype.card_fin] at h3
        calc _ ≤ C3 * (q.Z₀ + q.Z₀) * b ^ 2 / ‖z - y‖ ^ 3 := by gcongr; linarith
          _ = _ := by ring
    rw [r5, hv1, mul_one] at r6
    -- the dipole of the cut-off cell against `p₀`
    have r7 : ‖dipVec c.Y (c.u 0) - p₀‖ ≤ 3 * δ := by
      have h3 : ‖dipVec c.Y (c.u 0) - p₀‖ ≤ ∑ a, ‖(dipVec c.Y (c.u 0) - p₀) a‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
      refine h3.trans ((Finset.sum_le_sum fun a _ => (?_ : _ ≤ δ)).trans (by simp))
      exact hp a
    have r8 : |inner ℝ (z - y) (O (dipVec c.Y (c.u 0))) / ‖z - y‖ ^ 3
        - inner ℝ (z - y) (O p₀) / ‖z - y‖ ^ 3| ≤ 3 * δ / ‖z - y‖ ^ 2 := by
      rw [← sub_div, ← inner_sub_right, ← map_sub, abs_div, abs_of_pos (pow_pos hD 3)]
      have h4 := abs_real_inner_le_norm (z - y) (O (dipVec c.Y (c.u 0) - p₀))
      rw [LinearIsometryEquiv.norm_map] at h4
      calc _ ≤ ‖z - y‖ * (3 * δ) / ‖z - y‖ ^ 3 := by gcongr; exact h4.trans (by gcongr)
        _ = _ := by field_simp
    calc _ = |(mean v (fun x => pot w (chg Y Finset.univ x) z)
          - inner ℝ (z - y) (O (dipVec c.Y (c.u 0))) / ‖z - y‖ ^ 3)
          + (inner ℝ (z - y) (O (dipVec c.Y (c.u 0))) / ‖z - y‖ ^ 3
            - inner ℝ (z - y) (O p₀) / ‖z - y‖ ^ 3)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add r6 r8)

/-! ## Sums over the sites -/

/-- A sum over a part `s` of the box, from the clauses 1, 4, 5 of K6: the terms `T n` of the sites
with `|ξ - c_n| < 2` are bounded one by one, the other terms are replaced by `D n`. -/
theorem sites_bound {C6 : ℝ} {K : ℕ} {ξ : E3}
    (k1 : ∑ n ∈ box K with 1 / 2 ≤ ‖ξ - ctr n‖, 1 / ‖ξ - ctr n‖ ^ 3 ≤ C6 * (1 + Real.log K))
    (k4 : (((box K).filter fun n => ‖ξ - ctr n‖ < 4).card : ℝ) ≤ C6)
    (k5 : (box K).card = (4 * K) ^ 3)
    {s : Finset (Fin 3 → ℤ)} (hs : s ⊆ box K) {T D : (Fin 3 → ℤ) → ℝ} {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : ∀ n ∈ s, |T n| ≤ α)
    (h2 : ∀ n ∈ s, 2 ≤ ‖ξ - ctr n‖ → |T n - D n| ≤ β / ‖ξ - ctr n‖ ^ 3 + γ / ‖ξ - ctr n‖ ^ 2) :
    |∑ n ∈ s, T n - ∑ n ∈ s with 2 ≤ ‖ξ - ctr n‖, D n|
      ≤ C6 * α + β * (C6 * (1 + Real.log K)) + γ * (4 * K) ^ 3 := by
  have e : ∑ n ∈ s, T n - ∑ n ∈ s with 2 ≤ ‖ξ - ctr n‖, D n
      = ∑ n ∈ s with ¬ 2 ≤ ‖ξ - ctr n‖, T n + ∑ n ∈ s with 2 ≤ ‖ξ - ctr n‖, (T n - D n) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not s fun n => 2 ≤ ‖ξ - ctr n‖]
    ring
  rw [e]
  have a1 : |∑ n ∈ s with ¬ 2 ≤ ‖ξ - ctr n‖, T n| ≤ C6 * α := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ α fun n hn =>
      h1 n (Finset.mem_filter.1 hn).1).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ k4) hα
    refine Nat.cast_le.2 (Finset.card_le_card fun n hn => ?_)
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨hs h3, by linarith [not_le.1 h4]⟩
  have hsub : (s.filter fun n => 2 ≤ ‖ξ - ctr n‖) ⊆ (box K).filter fun n => 1 / 2 ≤ ‖ξ - ctr n‖ :=
    fun n hn => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_filter.2 ⟨hs h3, by linarith⟩
  have a2 : |∑ n ∈ s with 2 ≤ ‖ξ - ctr n‖, (T n - D n)|
      ≤ β * (C6 * (1 + Real.log K)) + γ * (4 * K) ^ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n hn =>
      h2 n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2).trans ?_)
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left k1 hβ)
      rw [Finset.mul_sum]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => div_eq_mul_one_div _ _)) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    · refine (Finset.sum_le_card_nsmul _ _ γ fun n hn => ?_).trans ?_
      · have h4 := (Finset.mem_filter.1 hn).2
        refine div_le_self hγ ?_
        nlinarith
      · rw [nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hγ
        have : (s.filter fun n => 2 ≤ ‖ξ - ctr n‖).card ≤ (4 * K) ^ 3 := by
          rw [← k5]; exact Finset.card_le_card ((Finset.filter_subset _ _).trans hs)
        exact_mod_cast this
  linarith [(abs_add_le (∑ n ∈ s with ¬ 2 ≤ ‖ξ - ctr n‖, T n)
    (∑ n ∈ s with 2 ≤ ‖ξ - ctr n‖, (T n - D n)))]

/-- The mean potential of the shell array: sum over the shell sites plus sum over the first `j`
cavity sites. -/
theorem shellArr_B (w : E3 → ℝ) (σ : ℤˣ) (p : E3) (b : ℕ) (P H : CellData) {j : ℕ}
    (hj : j ≤ (cavity (shK p b)).card) (z : E3) : ∃ s : Finset (Fin 3 → ℤ), s ⊆ cavity (shK p b) ∧
      (shellArr σ p b P H j).B w z
        = ∑ n ∈ shell (shK p b), S1.cPot w (shD b) n (orient p (((σ : ℤ) : ℝ) • nrm n)) P z
          + ∑ n ∈ s, S1.cPot w (shD b) n (LinearIsometryEquiv.refl ℝ E3) H z := by
  refine ⟨Finset.univ.image fun l : Fin j => cavPt (shK p b) l, fun n hn => ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hn
    exact cavPt_mem (l.2.trans_le hj)
  have e1 : (shellArr σ p b P H j).B w z = ∑ i : Fin ((shell (shK p b)).card + j),
      S1.cPot w (shD b) (Fin.append (shellPt (shK p b)) (fun l : Fin j => cavPt (shK p b) l) i)
        (Fin.append (fun i => orient p (((σ : ℤ) : ℝ) • nrm (shellPt (shK p b) i)))
          (fun _ : Fin j => LinearIsometryEquiv.refl ℝ E3) i)
        (Fin.append (fun _ : Fin (shell (shK p b)).card => P) (fun _ : Fin j => H) i) z := rfl
  rw [e1, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  · rw [← Finset.sum_coe_sort (shell (shK p b))]
    exact Fintype.sum_equiv (shell (shK p b)).equivFin.symm _ _ fun i => rfl
  · rw [Finset.sum_image]
    intro i _ l _ h
    have hi := i.2.trans_le hj
    have hl := l.2.trans_le hj
    simp only [cavPt, hi, hl, dite_true] at h
    exact Fin.ext (Fin.mk.inj_iff.1 ((cavity _).equivFin.symm.injective (Subtype.ext h)))

end S2

/-- **Node S2, the potential of the shell**, from K9.  For every `ε > 0` there is `b₀`,
depending on `q`, `p`, `C₀`, `ε`, such that for all natural `b ≥ b₀`, all cells of radius `b`, every
kernel `w` of length `d/4`, both directions `σ` and all `j ≤ |cavity K|`:
`|B_w(z) + σ V profile_K(z/d)| ≤ ε` for all `z ∈ ℝ³`. -/
theorem S2_ShellPotential_of (h9 : K9_ShellSum) : S2_ShellPotential := by
  intro q p C₀ hs ε hε
  obtain ⟨C3, hC3, hK3⟩ := K3_ChargeBounds_holds
  obtain ⟨C6, hC6, hK6⟩ := K6_LatticeSums_holds
  obtain ⟨C9, hC9, hK9⟩ := h9
  obtain ⟨Cs, hCs, hsize⟩ := S1b_ShellArray_holds q p C₀ hs
  have hC₀ := hs.pos
  have hc₀ := hs.ok.c₀
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hs.dip_ne
  -- `b₀`: the errors are `X₁/b`, `X₂/b`, `X₄/b` and one with the factor `b⁴⁸ e^{-b/C₀}`
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = 16 * C6 * q.Z₀ * q.c₀ := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = 4 * C3 * q.Z₀ * C6 * (|1 + Real.log Cs| + 16) := ⟨_, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ X4, X4 = ‖p‖ * C9 * (|1 + Real.log Cs| + 16) := ⟨_, rfl⟩
  have ev2 : ∀ᶠ x : ℝ in Filter.atTop,
      x ^ 48 * Real.exp (-x / C₀) ≤ ε / 4 / (384 * C₀ * Cs ^ 3) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 48).comp
      (Filter.tendsto_id.atTop_div_const hC₀)).const_mul (C₀ ^ 48)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iic_mem_nhds
      (show (0 : ℝ) < ε / 4 / (384 * C₀ * Cs ^ 3) by positivity))] with x hx
    refine le_trans (le_of_eq ?_) hx
    simp only [Function.comp, id]
    rw [neg_div]
    field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev2
  obtain ⟨b₀, hb₀⟩ := exists_nat_ge (max (max (max x₀ Cs) 2)
    (max (max (4 * X1 / ε) (4 * X2 / ε)) (4 * X4 / ε)))
  refine ⟨b₀, fun b hb P H hc w hw σ j hj z => ?_⟩
  have hb' := hb₀.trans (Nat.cast_le (α := ℝ).2 hb)
  simp only [max_le_iff] at hb'
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, ⟨hb4, hb5⟩, hb6⟩ := hb'
  have e2 := hx₀ b hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1' : (1 : ℝ) ≤ b := by linarith
  have small : ∀ X : ℝ, 4 * X / ε ≤ b → X / b ≤ ε / 4 := fun X hX => by
    rw [div_le_iff₀ hε] at hX
    rw [div_le_div_iff₀ hb0 (by norm_num)]
    linarith
  obtain ⟨hK2, hKle, -, -⟩ := hsize b hb2
  have hd : shD b = (b : ℝ) ^ 8 := rfl
  have hd0 : 0 < shD b := pow_pos hb0 8
  have h16 : 16 * (b : ℝ) ≤ shD b := by
    have : (2 : ℝ) ^ 7 ≤ (b : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hb3 7
    rw [hd]; nlinarith
  have hK1 : (1 : ℝ) ≤ shK p b := by exact_mod_cast (by omega : 1 ≤ shK p b)
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + Real.log (shK p b) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; linarith [Real.log_nonneg hK1]
  have hL2 : L ≤ (|1 + Real.log Cs| + 16) * b := by
    have h1 := Real.log_le_log (by linarith) hKle
    rw [Real.log_mul hCs.ne' (by positivity), Real.log_pow] at h1
    push_cast at h1
    have h2 := Real.log_le_self hb0.le
    have h3 := le_abs_self (1 + Real.log Cs)
    have h4 : |1 + Real.log Cs| * 1 ≤ |1 + Real.log Cs| * b := by gcongr
    linarith
  -- lattice units
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = (shD b)⁻¹ • z := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = C₀ * Real.exp (-(b : ℝ) / C₀) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  obtain ⟨k1, -, -, k4, k5, -⟩ := hK6 (shK p b) (by omega)
  have hzn : ∀ n : Fin 3 → ℤ, z - shD b • ctr n = shD b • (ξ - ctr n) := fun n => by
    rw [hξ, smul_sub, smul_smul, mul_inv_cancel₀ hd0.ne', one_smul]
  have hzn' : ∀ n : Fin 3 → ℤ, ‖z - shD b • ctr n‖ = shD b * ‖ξ - ctr n‖ := fun n => by
    rw [hzn, norm_smul, Real.norm_eq_abs, abs_of_pos hd0]
  -- one site
  have hsite : ∀ (c : CellData) (p₀ : E3), IsCell q b η 0 c.Y c.Z c.u c.e →
      (∀ a, |dip c.Y (c.u 0) a - p₀ a| ≤ η) → ∀ (n : Fin 3 → ℤ) (O : Isom3),
      |S1.cPot w (shD b) n O c z| ≤ 8 * q.Z₀ * q.c₀ / shD b ∧ (2 ≤ ‖ξ - ctr n‖ →
        |S1.cPot w (shD b) n O c z - inner ℝ (z - shD b • ctr n) (O p₀) / ‖z - shD b • ctr n‖ ^ 3|
          ≤ 2 * C3 * q.Z₀ * b ^ 2 / shD b ^ 3 / ‖ξ - ctr n‖ ^ 3
            + 3 * η / shD b ^ 2 / ‖ξ - ctr n‖ ^ 2) := by
    intro c p₀ hcc hp n O
    obtain ⟨g1, g2⟩ := S2.cPot_est hC3 (fun c₀ s b w hw hs hb y z ρ h1 h2 h3 =>
      ((hK3 c₀ s b w hw hs hb).1 y z ρ h1 h2 h3).2) hs.ok hb0 h16 hw hcc hp n O z
    refine ⟨g1, fun h => ?_⟩
    have h1 : 2 * shD b ≤ ‖z - shD b • ctr n‖ := by rw [hzn']; nlinarith
    refine (g2 h1).trans (le_of_eq ?_)
    rw [hzn', mul_pow, mul_pow, div_div, div_div]
  obtain ⟨s, hs', hB⟩ := S2.shellArr_B w σ p b P H hj z
  have hα : 0 ≤ 8 * q.Z₀ * q.c₀ / shD b := by positivity
  have hβ : 0 ≤ 2 * C3 * q.Z₀ * b ^ 2 / shD b ^ 3 := by positivity
  have hγ : 0 ≤ 3 * η / shD b ^ 2 := by positivity
  rw [← hξ]
  have hpol := hc.polar
  have hpd := hc.polar_dip
  have hat := hc.atom
  have had := hc.atom_dip
  rw [← hη] at hpol hpd hat had
  -- the sites in the cavity
  have b1 := S2.sites_bound (k1 ξ) (k4 ξ) k5
    (hs'.trans (Finset.filter_subset _ _)) (T := fun n =>
      S1.cPot w (shD b) n (LinearIsometryEquiv.refl ℝ E3) H z) (D := fun _ => 0) hα hβ hγ
    (fun n _ => (hsite H 0 hat (fun a => by simpa using had a) n _).1)
    (fun n _ h => by
      have := (hsite H 0 hat (fun a => by simpa using had a) n
        (LinearIsometryEquiv.refl ℝ E3)).2 h
      simpa using this)
  rw [Finset.sum_const_zero, sub_zero] at b1
  -- the sites of the shell
  have hshb : shell (shK p b) ⊆ box (shK p b) := Finset.filter_subset _ _
  have b2 := S2.sites_bound (s := shell (shK p b)) (k1 ξ) (k4 ξ) k5 hshb (T := fun n =>
      S1.cPot w (shD b) n (orient p (((σ : ℤ) : ℝ) • nrm n)) P z)
    (D := fun n => ((σ : ℤ) : ℝ) * ‖p‖ / shD b ^ 2
      * (inner ℝ (nrm n) (ξ - ctr n) / ‖ξ - ctr n‖ ^ 3)) hα hβ hγ
    (fun n _ => (hsite P p hpol hpd n _).1)
    (fun n _ h => by
      have h1 := (hsite P p hpol hpd n (orient p (((σ : ℤ) : ℝ) • nrm n))).2 h
      have hr : 0 < ‖ξ - ctr n‖ := by linarith
      have h2 : inner ℝ (z - shD b • ctr n) (orient p (((σ : ℤ) : ℝ) • nrm n) p)
            / ‖z - shD b • ctr n‖ ^ 3
          = ((σ : ℤ) : ℝ) * ‖p‖ / shD b ^ 2
            * (inner ℝ (nrm n) (ξ - ctr n) / ‖ξ - ctr n‖ ^ 3) := by
        rw [orient_nrm, hzn', hzn, inner_smul_left, inner_smul_right, real_inner_comm]
        simp only [conj_trivial]
        field_simp
      rwa [h2] at h1)
  rw [← Finset.mul_sum] at b2
  -- the sum of the dipole potentials
  have b3 := hK9 (shK p b) ξ (by omega)
  rw [← hL] at b1 b2 b3
  obtain ⟨S9, hS9⟩ : ∃ S9, S9 = ∑ n ∈ shell (shK p b) with 2 ≤ ‖ξ - ctr n‖,
    (inner ℝ (nrm n) (ξ - ctr n) / ‖ξ - ctr n‖ ^ 3 : ℝ) := ⟨_, rfl⟩
  rw [← hS9] at b2 b3
  have hσ : |((σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have b4 : |((σ : ℤ) : ℝ) * ‖p‖ / shD b ^ 2 * S9
      + ((σ : ℤ) : ℝ) * shV p b * profile (shK p b) ξ| ≤ ‖p‖ / shD b ^ 2 * (C9 * L) := by
    have e : ((σ : ℤ) : ℝ) * ‖p‖ / shD b ^ 2 * S9
        + ((σ : ℤ) : ℝ) * shV p b * profile (shK p b) ξ
        = ((σ : ℤ) : ℝ) * (‖p‖ / shD b ^ 2
          * (S9 + 4 * Real.pi * shK p b * profile (shK p b) ξ)) := by
      rw [shV]; field_simp
    rw [e, abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
  -- the four errors
  have pw : ∀ {X : ℝ} {k l : ℕ}, 0 ≤ X → k + 1 ≤ l → X * (b : ℝ) ^ k / (b : ℝ) ^ l ≤ X / b :=
    fun hX h => S1.div_pow_le hX hb1' h
  have t1 : 2 * (C6 * (8 * q.Z₀ * q.c₀ / shD b)) ≤ ε / 4 := by
    refine le_trans ?_ (small _ hb4)
    have h1 := pw (X := X1) (k := 0) (l := 8) (by rw [hX1]; positivity) (by norm_num)
    refine le_trans (le_of_eq ?_) h1
    rw [hX1, hd]; ring
  have t2 : 2 * (2 * C3 * q.Z₀ * b ^ 2 / shD b ^ 3 * (C6 * L)) ≤ ε / 4 := by
    refine le_trans ?_ (small _ hb5)
    have h1 := pw (X := X2) (k := 3) (l := 24) (by rw [hX2]; positivity) (by norm_num)
    refine le_trans ?_ h1
    calc _ ≤ 2 * (2 * C3 * q.Z₀ * b ^ 2 / shD b ^ 3
          * (C6 * ((|1 + Real.log Cs| + 16) * b))) := by gcongr
      _ = _ := by rw [hX2, hd]; ring
  have t3 : 2 * (3 * η / shD b ^ 2 * (4 * shK p b) ^ 3) ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at e2
    refine le_trans ?_ e2
    calc _ ≤ 2 * (3 * η / 1 * (4 * (Cs * (b : ℝ) ^ 16)) ^ 3) := by
          gcongr
          rw [hd, ← pow_mul]; exact one_le_pow₀ hb1'
      _ = _ := by rw [hη]; ring
  have t4 : ‖p‖ / shD b ^ 2 * (C9 * L) ≤ ε / 4 := by
    refine le_trans ?_ (small _ hb6)
    have h1 := pw (X := X4) (k := 1) (l := 16) (by rw [hX4]; positivity) (by norm_num)
    refine le_trans ?_ h1
    calc _ ≤ ‖p‖ / shD b ^ 2 * (C9 * ((|1 + Real.log Cs| + 16) * b)) := by gcongr
      _ = _ := by rw [hX4, hd]; ring
  rw [hB]
  obtain ⟨a1, a2⟩ := abs_le.1 b1
  obtain ⟨a3, a4⟩ := abs_le.1 b2
  obtain ⟨a5, a6⟩ := abs_le.1 b4
  refine abs_le.2 ⟨by linarith, by linarith⟩

end D69N
