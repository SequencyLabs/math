import Results.Wall.Coercive
import Results.Wall.MovedPot.Harmonic
import Results.Wall.MovedPot.Lower

/-! Package A35: the potential under a motion. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open MovedPot in
/-- Package A35: the potential under a motion is analytic with constants free of `N`. -/
theorem moved_pot (P : Par) : ∃ C C₂ r₁ : ℝ, 0 ≤ C ∧ 0 ≤ C₂ ∧ 0 < r₁ ∧ r₁ ≤ 1 / 2 ∧ ∀ S : Sit P,
    (∀ Φ : H1State (S.n + 2), Φ.normSq + kinOn P.D Φ + avg (fun x => cnt P.D x ^ 2) Φ.ψ
      ≤ C * ((S.ham (S.n + 2)).en Φ - S.E * Φ.normSq + C₂ * Φ.normSq)) ∧
    ∀ (w : E3 → ℝ) (e : E3), IsPush P.K S.mol w e →
      ∃ A : ℂ → FormSpace (S.n + 2) →L⋆[ℂ] FormSpace (S.n + 2) →L[ℂ] ℂ,
        DifferentiableOn ℂ A (Metric.ball 0 r₁) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ Φ Ψ : H1State (S.n + 2),
          ‖A t Φ.toForm Ψ.toForm - A 0 Φ.toForm Ψ.toForm‖ ≤ C * ‖t‖
            * Real.sqrt ((S.ham (S.n + 2)).en Φ - S.E * Φ.normSq + C₂ * Φ.normSq)
            * Real.sqrt ((S.ham (S.n + 2)).en Ψ - S.E * Ψ.normSq + C₂ * Ψ.normSq)) ∧
        ∀ t : ℝ, |t| < r₁ → ∀ Φ Ψ Φ' Ψ' : H1State (S.n + 2),
          Φ'.toL2 = moved (push w e t) Φ.toL2 → Ψ'.toL2 = moved (push w e t) Ψ.toL2 →
            A t Φ'.toForm Ψ'.toForm = ∑ s, ∫ x, (coulomb S.mol (S.n + 2) x : ℂ)
              * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := by
  obtain ⟨c, Cc, hc, hCc, hcoer⟩ := coercive P
  obtain ⟨Ck, rk, hCk, hrk, hrk4, hlow⟩ := lower P
  obtain ⟨Ch, ch, hCh, hch, hch1, hline⟩ := harnack_line
  set C₃ : ℝ := 2 + Ck / c with hC₃
  have hC₃0 : 0 ≤ C₃ := add_nonneg zero_le_two (div_nonneg hCk hc.le)
  set C : ℝ := max (1 + 1 / c) (2 * (Ch / rk * C₃)) with hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hr1 : ch * rk ≤ rk := mul_le_of_le_one_left hrk.le hch1
  refine ⟨C, Cc + 1, ch * rk, hC0, by linarith, mul_pos hch hrk, by linarith, fun S => ?_⟩
  set H : H1State (S.n + 2) → ℝ := fun Φ =>
    (S.ham (S.n + 2)).en Φ - S.E * Φ.normSq + (Cc + 1) * Φ.normSq with hH
  have hn0 : ∀ Φ : H1State (S.n + 2), 0 ≤ Φ.normSq := fun Φ => Φ.normSq_nonneg
  have hco : ∀ Φ : H1State (S.n + 2),
      c * (kinOn P.D Φ + avg (fun x => cnt P.D x ^ 2) Φ.ψ) + Φ.normSq ≤ H Φ := fun Φ => by
    have := hcoer S Φ
    simp only [hH]
    linarith
  have hnH : ∀ Φ : H1State (S.n + 2), Φ.normSq ≤ H Φ := fun Φ => by
    obtain ⟨h1, -, h3⟩ := local_nonneg P.D Φ
    have := hco Φ
    have := mul_nonneg hc.le (add_nonneg h1 h3)
    linarith
  have hlocH : ∀ Φ : H1State (S.n + 2),
      kinOn P.D Φ + avg (fun x => cnt P.D x ^ 2) Φ.ψ ≤ H Φ / c := fun Φ => by
    rw [le_div_iff₀' hc]
    linarith [hco Φ, hn0 Φ]
  refine ⟨fun Φ => ?_, fun w e hpush => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((hn0 Φ).trans (hnH Φ)))
    have h1 := hlocH Φ
    have h2 := hnH Φ
    have e1 : (1 + 1 / c) * H Φ = H Φ + H Φ / c := by ring
    rw [e1]
    linarith
  have hD : Disp S.mol w e := disp_of_push hpush
  refine ⟨Afam hD (S.n + 2), ?_⟩
  have hdiff : DifferentiableOn ℂ (Afam hD (S.n + 2)) (Metric.ball 0 (ch * rk)) :=
    (differentiableOn_Afam hD).mono (Metric.ball_subset_ball (by linarith))
  refine ⟨hdiff, ?_, ?_⟩
  swap
  · -- the identity on the real axis
    intro t ht Φ Ψ Φ' Ψ' hΦ hΨ
    exact Afam_real hpush (by linarith) Φ Ψ Φ' Ψ' hΦ hΨ
  · -- the bound
    intro t ht Φ Ψ
    obtain ⟨a, ha, -⟩ := (sit_nice S (S.n + 2)).exists_form
    set Q := shiftForm a (formIncl (S.n + 2)) (((Cc + 1 - S.E : ℝ)) : ℂ) with hQ
    have hQH : ∀ Φ : H1State (S.n + 2), (Q Φ.toForm Φ.toForm).re = H Φ := fun Φ => by
      rw [hQ, shiftForm_apply, ha, Φ.formIncl_toForm, inner_self_eq_norm_sq_to_K]
      have : ((‖Φ.toL2‖ : ℂ)) ^ 2 = ((Φ.normSq : ℝ) : ℂ) := by
        rw [← Φ.norm_toL2_sq]
        push_cast
        rfl
      rw [show (RCLike.ofReal ‖Φ.toL2‖ : ℂ) = ((‖Φ.toL2‖ : ℝ) : ℂ) from rfl, this,
        ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      simp only [hH, Ham.en]
      ring
    have hmain : ∀ v : H1State (S.n + 2),
        ‖Afam hD (S.n + 2) t v.toForm v.toForm - Afam hD (S.n + 2) 0 v.toForm v.toForm‖
          ≤ Ch / rk * C₃ * ‖t‖ * H v := by
      intro v
      set h : E3 → ℝ := fun τ => (∑ s, ∫ x,
        (pot S.mol w τ x - coulomb S.mol (S.n + 2) x) * ‖v.ψ s x‖ ^ 2) + C₃ * H v with hh
      have hint : ∀ (τ : E3), ‖τ‖ ≤ 1 / 2 → ∀ s,
          Integrable fun x => pot S.mol w τ x * ‖v.ψ s x‖ ^ 2 := fun τ hτ s =>
        integrable_pot hD hτ v s
      have hint0 : ∀ s, Integrable fun x => coulomb S.mol (S.n + 2) x * ‖v.ψ s x‖ ^ 2 :=
        fun s => by simpa only [pot_zero] using hint 0 (by simp) s
      have hsplit : ∀ (τ : E3), ‖τ‖ ≤ 1 / 2 → h τ
          = avg (pot S.mol w τ) v.ψ - avg (coulomb S.mol (S.n + 2)) v.ψ + C₃ * H v := by
        intro τ hτ
        simp only [hh, avg]
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← integral_sub (hint τ hτ s) (hint0 s)]
        simp only [sub_mul]
      have h00 : h 0 = C₃ * H v := by
        rw [hsplit 0 (by simp), show pot S.mol w 0 = coulomb S.mol (S.n + 2) from
          funext fun x => pot_zero x, sub_self, zero_add]
      have hHv : 0 ≤ H v := (hn0 v).trans (hnH v)
      have hharm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 rk) :=
        ((harmonic_change hD v).add
          (fun τ _ => InnerProductSpace.harmonicAt_const (C₃ * H v))).mono
          (Metric.ball_subset_ball (by linarith))
      have hpos : ∀ τ ∈ Metric.ball (0 : E3) rk, 0 ≤ h τ := by
        intro τ hτ
        rw [mem_ball_zero_iff] at hτ
        have h1 := hlow S w e hpush v τ hτ
        have hloc : loc P.K v ≤ H v / c := (loc_le P v).trans (hlocH v)
        have h2 := mul_le_mul_of_nonneg_left hloc hCk
        have h3 : (S.ham (S.n + 2)).en v - S.E * v.normSq ≤ H v := by
          have := mul_nonneg (show (0 : ℝ) ≤ Cc + 1 by linarith) (hn0 v)
          simp only [hH]
          linarith
        have h4 : C₃ * H v = 2 * H v + Ck * (H v / c) := by rw [hC₃]; ring
        rw [hsplit τ (by linarith), h4]
        linarith [hnH v, hn0 v]
      obtain ⟨F, hF, hFb, hFr⟩ := hline rk h hrk hharm hpos e hpush.unit
      have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (ch * rk) :=
        Metric.mem_ball_self (mul_pos hch hrk)
      have heq : Set.EqOn (fun z => Afam hD (S.n + 2) z v.toForm v.toForm
            - Afam hD (S.n + 2) 0 v.toForm v.toForm) (fun z => F z - F 0)
          (Metric.ball 0 (ch * rk)) := by
        have hreal : ∀ s : ℝ, |s| < ch * rk →
            Afam hD (S.n + 2) (s : ℂ) v.toForm v.toForm
              - Afam hD (S.n + 2) 0 v.toForm v.toForm = F s - F 0 := by
          intro s hs
          have hs4 : |s| ≤ 1 / 4 := by linarith
          have hse : ‖s • e‖ ≤ 1 / 2 := by
            rw [norm_smul, hpush.unit, mul_one, Real.norm_eq_abs]
            linarith
          have hF0 : F 0 = (h 0 : ℂ) := by
            have := hFr 0 (by simpa using mul_pos hch hrk)
            simpa using this
          have hA0 := Afam_diag (N := S.n + 2) hD (t := 0) (by norm_num) v
          rw [Complex.ofReal_zero, zero_smul] at hA0
          rw [Afam_diag hD hs4, hA0, hFr s hs, hF0, h00, hsplit _ hse,
            show pot S.mol w 0 = coulomb S.mol (S.n + 2) from funext fun x => pot_zero x]
          push_cast
          ring
        have hf : AnalyticOnNhd ℂ (fun z => Afam hD (S.n + 2) z v.toForm v.toForm
            - Afam hD (S.n + 2) 0 v.toForm v.toForm) (Metric.ball 0 (ch * rk)) :=
          ((differentiableOn_apply₂ hdiff v.toForm v.toForm).sub_const _).analyticOnNhd
            Metric.isOpen_ball
        have hg : AnalyticOnNhd ℂ (fun z => F z - F 0) (Metric.ball 0 (ch * rk)) :=
          (hF.sub_const _).analyticOnNhd Metric.isOpen_ball
        refine hf.eqOn_of_preconnected_of_frequently_eq hg
          (convex_ball _ _).isPreconnected h0mem ?_
        have hev : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| < ch * rk := by
          refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos hch hrk)] with s hs
          simpa using hs
        have htend : Filter.Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            simpa using hs
        exact htend.frequently (hev.mono hreal).frequently
      have h1 := heq ht
      simp only at h1
      rw [h1]
      refine (hFb t ht).trans (le_of_eq ?_)
      rw [h00]
      ring
    have hpb := polar_bound (Afam hD (S.n + 2) t) (Afam hD (S.n + 2) 0) Q
      (M := Ch / rk * C₃ * ‖t‖)
      (mul_nonneg (mul_nonneg (div_nonneg hCh hrk.le) hC₃0) (norm_nonneg _))
      (fun u hu => by
        obtain ⟨χ, rfl⟩ := D69N.FormSpace.exists_state u
        rw [hQH]
        refine lt_of_lt_of_le ?_ (hnH χ)
        rw [← χ.norm_toL2_sq]
        refine pow_pos (norm_pos_iff.2 fun h0 => hu ?_) 2
        exact D69N.formIncl_injective _ (by rw [χ.formIncl_toForm, h0, map_zero]))
      (fun u => by
        obtain ⟨χ, rfl⟩ := D69N.FormSpace.exists_state u
        rw [hQH]
        exact hmain χ) Φ.toForm Ψ.toForm
    rw [hQH, hQH] at hpb
    refine hpb.trans ?_
    have h1 : 2 * (Ch / rk * C₃ * ‖t‖) ≤ C * ‖t‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

end Results.Wall
