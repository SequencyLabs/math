import Results.Wall.PairLower.Steps
import Results.Wall.Carleman.Smooth
import Results.Wall.Weights.Ell

/-! The cut-off `φ₁(|x|/s) φ₂(|x|/ℓ)` of package A45: smoothness, symmetry, support. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PL

variable {n : ℕ} {ρ s Q : ℝ} {φ₁ φ₂ : ℝ → ℝ}

/-- A compactly supported smooth function of a linear map and a map with bounded derivatives. -/
theorem sb_comp_lin {m : ℕ} {g : E3 × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (L : Pos m →L[ℝ] E3) {h : Pos m → ℝ} (hh : SmoothBdd h) :
    SmoothBdd fun z => g (L z, h z) := by
  have hf : ContDiff ℝ ∞ fun z => (L z, h z) := L.contDiff.prodMk hh.1
  refine ⟨hg.comp hf, fun k hk => ?_⟩
  obtain ⟨C1, h1⟩ := hh.2 1 (by omega)
  obtain ⟨C2, h2⟩ := hh.2 2 (by omega)
  obtain ⟨C3, h3⟩ := hh.2 3 (by omega)
  set D : ℝ := 1 + ‖L‖ + |C1| + |C2| + |C3| with hD
  have hL0 := norm_nonneg L
  have a1 := abs_nonneg C1
  have a2 := abs_nonneg C2
  have a3 := abs_nonneg C3
  have hD1 : 1 ≤ D := by linarith
  have hL : ∀ z i, 1 ≤ i → ‖iteratedFDeriv ℝ i L z‖ ≤ ‖L‖ := by
    intro z i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ L = fun _ => L := funext fun x => L.fderiv
    rw [e]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hj]; simp
  have hfi : ∀ z, ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedFDeriv ℝ i (fun z => (L z, h z)) z‖ ≤ D ^ i := by
    intro z i hi hi3
    have hb : ‖iteratedFDeriv ℝ i (fun z => (L z, h z)) z‖ ≤ D := by
      rw [iteratedFDeriv_prodMk L.contDiff.contDiffAt hh.1.contDiffAt
        (i := i) (n := ∞) (by exact_mod_cast le_top), ContinuousMultilinearMap.opNorm_prod]
      refine max_le ((hL z i hi).trans (by linarith)) ?_
      interval_cases i
      · exact (h1 z).trans ((le_abs_self _).trans (by linarith))
      · exact (h2 z).trans ((le_abs_self _).trans (by linarith))
      · exact (h3 z).trans ((le_abs_self _).trans (by linarith))
    exact hb.trans (le_self_pow₀ hD1 (by omega))
  have hbd : ∀ i : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ B := fun i =>
    (hg.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hc.iteratedFDeriv i)
  choose B hB using hbd
  set C : ℝ := |B 0| + |B 1| + |B 2| + |B 3| with hC
  refine ⟨(Nat.factorial k) * C * D ^ k, fun z => ?_⟩
  refine norm_iteratedFDeriv_comp_le hg hf (by exact_mod_cast le_top) z (fun i hi => ?_)
    (fun i hi hik => hfi z i hi (hik.trans hk))
  refine (hB i _).trans ((le_abs_self _).trans ?_)
  have := abs_nonneg (B 0); have := abs_nonneg (B 1); have := abs_nonneg (B 2)
  have := abs_nonneg (B 3)
  have : i ≤ 3 := hi.trans hk
  interval_cases i <;> linarith

/-- The smooth floor is below the maximum. -/
theorem fl_le_max {c t : ℝ} (hc : 0 < c) : Carl.fl c t ≤ max c t := by
  unfold Carl.fl
  rcases le_total (t - c / 2) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (by linarith))]
    exact le_max_of_le_left (by linarith)
  · have := mul_le_of_le_one_right h
      (Real.smoothTransition.le_one ((t - c / 2) / (c / 2)))
    exact le_max_of_le_right (by linarith)

/-- The cut-off `φ₁(|x|/s) φ₂(|x|/ℓ)`, with a floor under `ℓ`. -/
def cutC (φ₁ φ₂ : ℝ → ℝ) (ρ s Q : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  φ₁ (‖z 0‖ / s) * φ₂ (‖z 0‖ / Carl.fl (s / (4 * Q)) (ell ρ z))

/-- The hypotheses on the two steps of a cut-off. -/
structure CutHyp (φ₁ φ₂ : ℝ → ℝ) (B ρ s Q : ℝ) : Prop where
  ρ0 : 0 < ρ
  s0 : 0 < s
  Q0 : 0 < Q
  Q2 : Q ≤ 2
  B0 : 0 ≤ B
  st1 : Step φ₁ B
  st2 : Step φ₂ B
  z1 : ∀ t ≤ 1 / 2, φ₁ t = 0
  z2 : ∀ q, Q ≤ q → φ₂ q = 0

/-- The closed set that contains the support of a cut-off. -/
def Tset (ρ s Q : ℝ) (n : ℕ) : Set (Pos (n + 2)) := {z | s / 2 ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ Q * ell ρ z}

/-- An open neighbourhood of it, on which the floor does nothing. -/
def Uset (ρ s Q : ℝ) (n : ℕ) : Set (Pos (n + 2)) := {z | s / 4 < ‖z 0‖ ∧ s / (4 * Q) < ell ρ z}

variable {B : ℝ} {z : Pos (n + 2)}

/-- The floor level is positive. -/
theorem CutHyp.c0 (H : CutHyp φ₁ φ₂ B ρ s Q) : 0 < s / (4 * Q) :=
  div_pos H.s0 (by have := H.Q0; positivity)

/-- Where the cut-off is not zero. -/
theorem cut_ne (H : CutHyp φ₁ φ₂ B ρ s Q) (h : cutC φ₁ φ₂ ρ s Q z ≠ 0) :
    s / 2 < ‖z 0‖ ∧ ‖z 0‖ < Q * ell ρ z := by
  have hs := H.s0
  have hQ := H.Q0
  have h1 : s / 2 < ‖z 0‖ := by
    by_contra h'
    refine h ?_
    rw [cutC, H.z1 _ (by rw [div_le_iff₀ hs]; linarith), zero_mul]
  have hf : 0 < Carl.fl (s / (4 * Q)) (ell ρ z) := Carl.fl_pos H.c0 _
  have h2 : ‖z 0‖ < Q * Carl.fl (s / (4 * Q)) (ell ρ z) := by
    by_contra h'
    refine h ?_
    rw [cutC, H.z2 _ (by rw [le_div_iff₀ hf]; exact le_of_not_gt h'), mul_zero]
  refine ⟨h1, ?_⟩
  have hl : s / (4 * Q) < ell ρ z := by
    by_contra h'
    have h3 : Carl.fl (s / (4 * Q)) (ell ρ z) ≤ s / (4 * Q) :=
      (fl_le_max H.c0).trans (max_le le_rfl (le_of_not_gt h'))
    have h4 := mul_le_mul_of_nonneg_left h3 hQ.le
    have e : Q * (s / (4 * Q)) = s / 4 := by field_simp
    linarith
  rwa [Carl.fl_eq H.c0 hl.le] at h2

/-- The support set lies in the neighbourhood. -/
theorem T_sub_U (H : CutHyp φ₁ φ₂ B ρ s Q) : Tset ρ s Q n ⊆ Uset ρ s Q n := by
  rintro z ⟨h1, h2⟩
  have hs := H.s0
  have hQ := H.Q0
  refine ⟨by linarith, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- The support set is closed. -/
theorem isClosed_T (H : CutHyp φ₁ φ₂ B ρ s Q) : IsClosed (Tset ρ s Q n) :=
  (isClosed_le continuous_const (continuous_apply 0).norm).inter
    (isClosed_le (continuous_apply 0).norm
      (continuous_const.mul (Wts.ell_cd H.ρ0).continuous))

/-- The neighbourhood is open. -/
theorem isOpen_U (H : CutHyp φ₁ φ₂ B ρ s Q) : IsOpen (Uset ρ s Q n) := by
  have h : Continuous fun z : Pos (n + 2) => ‖z 0‖ := (continuous_apply 0).norm
  exact (isOpen_lt continuous_const h).inter
    (isOpen_lt continuous_const (Wts.ell_cd H.ρ0).continuous)

/-- Outside the support set the cut-off vanishes nearby. -/
theorem cut_ev_zero (H : CutHyp φ₁ φ₂ B ρ s Q) (h : z ∉ Tset ρ s Q n) :
    (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(isClosed_T H).isOpen_compl.mem_nhds h] with y hy
  by_contra h'
  obtain ⟨a, b⟩ := cut_ne H h'
  exact hy ⟨a.le, b.le⟩

/-- The one-electron part of the cut-off, as a function of `(x, ℓ)`. -/
theorem cut_g_smooth (H : CutHyp φ₁ φ₂ B ρ s Q) :
    ContDiff ℝ ∞ fun p : E3 × ℝ =>
      φ₁ (‖p.1‖ / s) * φ₂ (‖p.1‖ / Carl.fl (s / (4 * Q)) p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hs := H.s0
  by_cases h : ‖p.1‖ < s / 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have : {p : E3 × ℝ | ‖p.1‖ < s / 2} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst.norm continuous_const).mem_nhds h
    filter_upwards [this] with y hy
    have hy' : ‖y.1‖ < s / 2 := hy
    rw [H.z1 _ (by rw [div_le_iff₀ hs]; linarith), zero_mul]
  · have hp : p.1 ≠ 0 := by
      intro e
      rw [e, norm_zero] at h
      exact h (by linarith)
    have hn : ContDiffAt ℝ ∞ (fun p : E3 × ℝ => ‖p.1‖) p :=
      (contDiffAt_norm ℝ hp).comp p contDiffAt_fst
    have hf : ContDiffAt ℝ ∞ (fun p : E3 × ℝ => Carl.fl (s / (4 * Q)) p.2) p :=
      ((Carl.fl_contDiff _).comp contDiff_snd).contDiffAt
    exact (H.st1.smooth.contDiffAt.comp p (hn.div_const s)).mul
      (H.st2.smooth.contDiffAt.comp p (hn.div hf (Carl.fl_pos H.c0 _).ne'))

/-- `ℓ` is bounded for a fixed number of spectators. -/
theorem abs_ell_le (z : Pos (n + 2)) : |ell ρ z| ≤ n + 1 := by
  have h0 : 0 ≤ chi0 ρ (z 1) := Real.smoothTransition.nonneg _
  have h1 : chi0 ρ (z 1) ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ ∑ a : Fin n, chi ρ (spec z a) :=
    Finset.sum_nonneg fun a _ => Real.smoothTransition.nonneg _
  have h3 : ∑ a : Fin n, chi ρ (spec z a) ≤ n := by
    refine (Finset.sum_le_sum fun (a : Fin n) _ =>
      (Real.smoothTransition.le_one _ : chi ρ (spec z a) ≤ 1)).trans ?_
    simp
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold ell
  rw [abs_le]
  constructor <;> linarith

/-- The cut-off is smooth with bounded derivatives. -/
theorem cut_sb (H : CutHyp φ₁ φ₂ B ρ s Q) : SmoothBdd (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set β : ContDiffBump (0 : ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩ with hβ
  set g : E3 × ℝ → ℝ := fun p =>
    (φ₁ (‖p.1‖ / s) * φ₂ (‖p.1‖ / Carl.fl (s / (4 * Q)) p.2)) * β p.2 with hg
  have gs : ContDiff ℝ ∞ g := (cut_g_smooth H).mul (β.contDiff.comp contDiff_snd)
  have gc : HasCompactSupport g := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : E3) (Q * max (s / (4 * Q)) (n + 2))).prod
        (isCompact_closedBall (0 : ℝ) (n + 2))) fun p hp => ?_
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have hb : p.2 ∈ Metric.ball (0 : ℝ) (n + 2) := by
      have : p.2 ∈ Function.support β := h2
      rwa [β.support_eq] at this
    have hf : 0 < Carl.fl (s / (4 * Q)) p.2 := Carl.fl_pos H.c0 _
    have hx : ‖p.1‖ < Q * Carl.fl (s / (4 * Q)) p.2 := by
      by_contra h'
      exact (mul_ne_zero_iff.1 h1).2
        (H.z2 _ (by rw [le_div_iff₀ hf]; exact le_of_not_gt h'))
    refine hp ⟨?_, Metric.ball_subset_closedBall hb⟩
    rw [mem_closedBall_zero_iff]
    refine hx.le.trans (mul_le_mul_of_nonneg_left ?_ H.Q0.le)
    refine (fl_le_max H.c0).trans (max_le_max le_rfl ?_)
    have : |p.2| < n + 2 := by simpa using hb
    exact (le_abs_self _).trans this.le
  have e : (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) = fun z => g (z 0, ell ρ z) := by
    funext z
    have : β (ell ρ z) = 1 := by
      refine β.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact abs_ell_le z
    simp only [hg, this, mul_one, cutC]
  rw [e]
  exact sb_comp_lin gs gc (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0)
    (Wts.ell_sb H.ρ0)

/-- The cut-off does not see the spectators far from the window. -/
theorem cut_blind (ρ0 : 0 < ρ) (φ₁ φ₂ : ℝ → ℝ) (s Q : ℝ) :
    Blind ρ (cutC φ₁ φ₂ ρ s Q : Pos (n + 2) → ℝ) := by
  obtain ⟨b1, b2⟩ := Wts.ell_blind (n := n) ρ0
  refine ⟨fun π z => ?_, fun z z' h => ?_⟩
  · have h0 : (z ∘ liftP π) 0 = z 0 := rfl
    simp only [cutC, h0, b1 π z]
  · simp only [cutC, h.1, b2 z z' h]

/-- The values of the cut-off are in `[0,1]`. -/
theorem cut_nn (H : CutHyp φ₁ φ₂ B ρ s Q) : 0 ≤ cutC φ₁ φ₂ ρ s Q z :=
  mul_nonneg (H.st1.nn _) (H.st2.nn _)

/-- The values of the cut-off are at most one. -/
theorem cut_le (H : CutHyp φ₁ φ₂ B ρ s Q) : cutC φ₁ φ₂ ρ s Q z ≤ 1 :=
  by
  refine le_trans (mul_le_mul (H.st1.le _) (H.st2.le _) (H.st2.nn _) zero_le_one) ?_
  rw [one_mul]

end Results.Wall.PL
