import Results.Wall.Motions.Form
import Results.Wall.Motions.Moved

/-! Package A36: Lemma 8.1. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

set_option maxHeartbeats 1000000 in
open Motions in
/-- Lemma 8.1: the moved state is, up to `γ + ξ`, a bounded holomorphic function of `t`. -/
theorem motions (P : Par) : ∃ r₁ C : ℝ, 0 < r₁ ∧ r₁ ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ (S : Sit P) (w : E3 → ℝ)
    (e : E3), IsPush P.K S.mol w e → ∃ Φ : ℂ → Fin S.r → Sec (S.n + 2),
      (∀ a, DifferentiableOn ℂ (fun t => Φ t a) (Metric.ball 0 r₁)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∑ a, ‖Φ t a‖ ^ 2 ≤ C ^ 2) ∧
      ∀ t : ℝ, |t| < r₁ →
        ∑ a, ‖moved (push w e t) (S.ψ a).toL2 - Φ t a‖ ^ 2 ≤ (C * (S.γ + S.ξ)) ^ 2 := by
  obtain ⟨Cp, C₂p, rp, hCp, hC₂p, hrp, hrp2, hpot⟩ := moved_pot P
  obtain ⟨Ck, rk, hCk, hrk, -, hkin⟩ := moved_kin
  obtain ⟨Cg, rg, hCg, hrg, -, hgen⟩ := moved_deriv
  set L : ℝ := Ck * Cp + Cp with hL
  have hL0 : 0 ≤ L := add_nonneg (mul_nonneg hCk hCp) hCp
  set r₁ : ℝ := min (min rp rk) (min rg (1 / (4 * (L + 1)))) with hr₁
  have hr0 : 0 < r₁ := lt_min (lt_min hrp hrk) (lt_min hrg (by positivity))
  have hr_p : r₁ ≤ rp := (min_le_left _ _).trans (min_le_left _ _)
  have hr_k : r₁ ≤ rk := (min_le_left _ _).trans (min_le_right _ _)
  have hr_g : r₁ ≤ rg := (min_le_right _ _).trans (min_le_left _ _)
  have hrL : L * r₁ ≤ 1 / 4 := by
    have h1 : r₁ ≤ 1 / (4 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hr2 : r₁ ≤ 1 / 2 := hr_p.trans hrp2
  obtain ⟨Ca, hCa, habs⟩ := abstract_motions (Cg * Cp) (C₂p + 1) r₁ (mul_nonneg hCg hCp)
    (by linarith) hr0
  refine ⟨r₁, 2 * Ca, hr0, hr2, mul_nonneg zero_le_two hCa, fun S w e hpush => ?_⟩
  obtain ⟨hcoer, hmove⟩ := hpot S
  obtain ⟨Ap, hApd, hApb, hApr⟩ := hmove w e hpush
  have hKm := MovedPot.measurableSet_K P
  have hKb := MovedPot.isBounded_K P
  obtain ⟨Ak, hAkd, hAkb, hAkr⟩ := hkin P.K hKm hKb (S.n + 2) S.mol w e hpush
  obtain ⟨G, hGd, hGb, hGder⟩ := hgen P.K hKm hKb (S.n + 2) S.mol w e hpush
  obtain ⟨af, haf, hcl⟩ := (MovedPot.sit_nice S (S.n + 2)).exists_form
  set κ : ℝ := C₂p + 1 - S.E with hκ
  set Q := MovedPot.shiftForm af (formIncl (S.n + 2)) (κ : ℂ) with hQ
  set Rop : Sec (S.n + 2) →L[ℂ] Sec (S.n + 2) :=
    (S.γ : ℂ) • S.W.rem S.j (S.n + 2) + (κ : ℂ) • ContinuousLinearMap.id ℂ _ with hRop
  set R : FormSpace (S.n + 2) →L⋆[ℂ] FormSpace (S.n + 2) →L[ℂ] ℂ :=
    (innerSL ℂ).bilinearComp (formIncl (S.n + 2)) (Rop ∘L formIncl (S.n + 2)) with hR
  have hRv : ∀ u v, R u v = ⟪formIncl (S.n + 2) u, Rop (formIncl (S.n + 2) v)⟫_ℂ :=
    fun _ _ => rfl
  have hRa : ∀ b : Sec (S.n + 2), Rop b = (S.γ : ℂ) • S.W.rem S.j (S.n + 2) b + (κ : ℂ) • b :=
    fun _ => rfl
  -- the energy form
  have hQv : ∀ u v, Q u v
      = af u v + (κ : ℂ) * ⟪formIncl (S.n + 2) u, formIncl (S.n + 2) v⟫_ℂ := fun _ _ => rfl
  have hQd : ∀ u, (Q u u).re = (af u u).re + κ * ‖formIncl (S.n + 2) u‖ ^ 2 := fun u => by
    rw [hQv, Complex.add_re, Complex.re_ofReal_mul]
    exact congrArg (fun z => (af u u).re + κ * z) (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have hQH : ∀ Φ : H1State (S.n + 2), (Q Φ.toForm Φ.toForm).re
      = (S.ham (S.n + 2)).en Φ - S.E * Φ.normSq + C₂p * Φ.normSq + Φ.normSq := fun Φ => by
    rw [hQd, haf, Φ.formIncl_toForm, Φ.norm_toL2_sq, Ham.en, hκ]
    ring
  have hnQ : ∀ Φ : H1State (S.n + 2), Φ.normSq ≤ (Q Φ.toForm Φ.toForm).re := fun Φ => by
    have h1 : S.E * Φ.normSq ≤ (S.ham (S.n + 2)).en Φ :=
      (MovedPot.sit_nice S (S.n + 2)).inf_le Φ
    have h2 := mul_nonneg hC₂p Φ.normSq_nonneg
    rw [hQH]
    linarith
  have hHQ : ∀ Φ : H1State (S.n + 2),
      (S.ham (S.n + 2)).en Φ - S.E * Φ.normSq + C₂p * Φ.normSq ≤ (Q Φ.toForm Φ.toForm).re :=
    fun Φ => by
      rw [hQH]
      linarith [Φ.normSq_nonneg]
  have hlocQ : ∀ Φ : H1State (S.n + 2),
      Real.sqrt (loc P.K Φ) ≤ Real.sqrt Cp * Real.sqrt (Q Φ.toForm Φ.toForm).re := fun Φ => by
    rw [← Real.sqrt_mul hCp]
    refine Real.sqrt_le_sqrt ?_
    have h1 : loc P.K Φ ≤ kinOn P.D Φ + avg (fun x => cnt P.D x ^ 2) Φ.ψ := MovedPot.loc_le P Φ
    have h2 := hcoer Φ
    have h3 := mul_le_mul_of_nonneg_left (hHQ Φ) hCp
    linarith [Φ.normSq_nonneg]
  have hloc2 : ∀ Φ Ψ : H1State (S.n + 2),
      Real.sqrt (loc P.K Φ) * Real.sqrt (loc P.K Ψ)
        ≤ Cp * (Real.sqrt (Q Φ.toForm Φ.toForm).re * Real.sqrt (Q Ψ.toForm Ψ.toForm).re) :=
    fun Φ Ψ => by
      refine (mul_le_mul (hlocQ Φ) (hlocQ Ψ) (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans (le_of_eq ?_)
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hCp]
  have hherm : ∀ u v, Q u v = conj (Q v u) := fun u v => by
    rw [hQv, hQv, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm, ← hcl.hermitian]
  have hcoe : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ (Q u u).re := by
    obtain ⟨c, hc, Cc, hg⟩ := hcl.garding
    refine ⟨c / (1 + |Cc - κ|), div_pos hc (by positivity), fun u => ?_⟩
    have h1 : ‖formIncl (S.n + 2) u‖ ^ 2 ≤ (Q u u).re := by
      obtain ⟨Φ, rfl⟩ := D69N.FormSpace.exists_state u
      rw [Φ.formIncl_toForm, Φ.norm_toL2_sq]
      exact hnQ Φ
    have h2 := hg u
    have h3 : (Cc - κ) * ‖formIncl (S.n + 2) u‖ ^ 2 ≤ |Cc - κ| * (Q u u).re :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h4 := hQd u
    linarith
  have hιQ : ∀ u, ‖formIncl (S.n + 2) u‖ ^ 2 ≤ (Q u u).re := fun u => by
    obtain ⟨Φ, rfl⟩ := D69N.FormSpace.exists_state u
    rw [Φ.formIncl_toForm, Φ.norm_toL2_sq]
    exact hnQ Φ
  -- the moved form at time 0
  have h0 : ∀ Φ Ψ : H1State (S.n + 2), Q Φ.toForm Ψ.toForm
      = Ak 0 Φ.toForm Ψ.toForm + Ap 0 Φ.toForm Ψ.toForm + R Φ.toForm Ψ.toForm
        + (S.γ : ℂ) * ⟪Φ.toL2, S.W.M S.j (S.n + 2) Ψ.toL2⟫_ℂ := by
    intro Φ Ψ
    have h1 := hAkr 0 (by simpa using lt_of_lt_of_le hr0 hr_k) Φ Ψ Φ Ψ
      (moved_push_zero hpush _).symm (moved_push_zero hpush _).symm
    have h2 := hApr 0 (by simpa using lt_of_lt_of_le hr0 hr_p) Φ Ψ Φ Ψ
      (moved_push_zero hpush _).symm (moved_push_zero hpush _).symm
    rw [Complex.ofReal_zero] at h1 h2
    have h3 : af Φ.toForm Ψ.toForm = (S.ham (S.n + 2)).form Φ Ψ := haf Φ Ψ
    rw [hQv, h3, Sit.ham, sit_form, ← h1, ← h2, hRv, Φ.formIncl_toForm, Ψ.formIncl_toForm,
      hRa, tot_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hball : ∀ {r : ℝ}, r₁ ≤ r → Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball 0 r := fun h =>
    Metric.ball_subset_ball h
  have hBQ : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ u v, ‖Ak t u v + Ap t u v + R u v - Q u v‖
      ≤ 1 / 2 * Real.sqrt (Q u u).re * Real.sqrt (Q v v).re := by
    intro t ht u v
    obtain ⟨Φ, rfl⟩ := D69N.FormSpace.exists_state u
    obtain ⟨Ψ, rfl⟩ := D69N.FormSpace.exists_state v
    set qΦ := Real.sqrt (Q Φ.toForm Φ.toForm).re with hqΦ
    set qΨ := Real.sqrt (Q Ψ.toForm Ψ.toForm).re with hqΨ
    have hq : 0 ≤ qΦ * qΨ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have htr : ‖t‖ ≤ r₁ := (mem_ball_zero_iff.1 ht).le
    have h1 : ‖Ak t Φ.toForm Ψ.toForm - Ak 0 Φ.toForm Ψ.toForm‖ ≤ Ck * Cp * r₁ * (qΦ * qΨ) := by
      refine (hAkb t (hball hr_k ht) Φ Ψ).trans ?_
      rw [mul_assoc]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left htr hCk) (hloc2 Φ Ψ)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg hCk hr0.le)).trans (le_of_eq ?_)
      ring
    have h2 : ‖Ap t Φ.toForm Ψ.toForm - Ap 0 Φ.toForm Ψ.toForm‖ ≤ Cp * r₁ * (qΦ * qΨ) := by
      refine (hApb t (hball hr_p ht) Φ Ψ).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left htr hCp)
        (mul_le_mul (Real.sqrt_le_sqrt (hHQ Φ)) (Real.sqrt_le_sqrt (hHQ Ψ))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg hCp hr0.le)
    have h3 : ‖(S.γ : ℂ) * ⟪Φ.toL2, S.W.M S.j (S.n + 2) Ψ.toL2⟫_ℂ‖ ≤ 1 / 4 * (qΦ * qΨ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S.γ0]
      refine mul_le_mul S.γ1 ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by norm_num)
      have hn : ∀ χ : H1State (S.n + 2), ‖χ.toL2‖ ≤ Real.sqrt (Q χ.toForm χ.toForm).re :=
        fun χ => by
          refine Real.le_sqrt_of_sq_le ?_
          rw [χ.norm_toL2_sq]
          exact hnQ χ
      refine mul_le_mul (hn Φ) (((S.W.M S.j (S.n + 2)).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (S.W.norm _ _)).trans (hn Ψ)))
        (norm_nonneg _) (Real.sqrt_nonneg _)
    have e1 : Ak t Φ.toForm Ψ.toForm + Ap t Φ.toForm Ψ.toForm + R Φ.toForm Ψ.toForm
          - Q Φ.toForm Ψ.toForm
        = (Ak t Φ.toForm Ψ.toForm - Ak 0 Φ.toForm Ψ.toForm)
          + (Ap t Φ.toForm Ψ.toForm - Ap 0 Φ.toForm Ψ.toForm)
          - (S.γ : ℂ) * ⟪Φ.toL2, S.W.M S.j (S.n + 2) Ψ.toL2⟫_ℂ := by
      rw [h0 Φ Ψ]
      ring
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
      h3).trans ?_)
    have h4 := mul_le_mul_of_nonneg_right hrL hq
    have e2 : L * r₁ * (qΦ * qΨ) = Ck * Cp * r₁ * (qΦ * qΨ) + Cp * r₁ * (qΦ * qΨ) := by
      rw [hL]
      ring
    rw [mul_assoc (1 / 2 : ℝ)]
    linarith
  have hGQ : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ∀ u v,
      ‖G t u v‖ ≤ Cg * Cp * Real.sqrt (Q u u).re * Real.sqrt (Q v v).re := by
    intro t ht u v
    obtain ⟨Φ, rfl⟩ := D69N.FormSpace.exists_state u
    obtain ⟨Ψ, rfl⟩ := D69N.FormSpace.exists_state v
    refine (hGb t (hball hr_g ht) Φ Ψ).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hloc2 Φ Ψ) hCg).trans (le_of_eq ?_)
    ring
  -- one state of the memory
  have hone : ∀ a : Fin S.r, ∃ Φ : ℂ → Sec (S.n + 2),
      DifferentiableOn ℂ Φ (Metric.ball 0 r₁) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖Φ t‖ ≤ Ca * ‖(S.ψ a).toL2‖) ∧
      ∀ t : ℝ, |t| < r₁ → ‖moved (push w e t) (S.ψ a).toL2 - Φ t‖
        ≤ Ca * (‖(S.ζ a).toL2‖ + S.γ * ‖(S.ψ a).toL2‖) := by
    intro a
    have hmot : ∀ t : ℝ, |t| ≤ 1 / 2 → IsMotion P.K (push w e t) := fun t ht =>
      push_motion hpush ht
    have hex : ∀ t : ℝ, ∃ χ : H1State (S.n + 2), |t| ≤ 1 / 2 →
        χ.toL2 = moved (push w e t) (S.ψ a).toL2 := fun t => by
      by_cases ht : |t| ≤ 1 / 2
      · obtain ⟨χ, hχ⟩ := moved_h1 hKb (hmot t ht) (S.ψ a)
        exact ⟨χ, fun _ => hχ⟩
      · exact ⟨S.ψ a, fun h => absurd h ht⟩
    choose χ hχ using hex
    have h2 : ∀ t : ℝ, |t| < r₁ → |t| ≤ 1 / 2 := fun t ht => ht.le.trans hr2
    have h00 : |(0 : ℝ)| < r₁ := by simpa using hr0
    have heq : ∀ t : ℝ, |t| < r₁ → ∀ u,
        Ak t u (χ t).toForm + Ap t u (χ t).toForm + R u (χ t).toForm
          = ((C₂p + 1 : ℝ) : ℂ) * ⟪formIncl (S.n + 2) u, formIncl (S.n + 2) (χ t).toForm⟫_ℂ
            + ⟪formIncl (S.n + 2) u, moved (push w e t) ((S.ζ a).toL2
                - (S.γ : ℂ) • S.W.M S.j (S.n + 2) (S.ψ a).toL2)⟫_ℂ := by
      intro t ht u
      obtain ⟨Φ', rfl⟩ := D69N.FormSpace.exists_state u
      have hm := hmot t (h2 t ht)
      obtain ⟨g, hg, hgm, -⟩ := hm.inv
      obtain ⟨Φ, hΦ⟩ := moved_h1 hKb hg Φ'
      have hback : Φ'.toL2 = moved (push w e t) Φ.toL2 := by
        rw [hΦ, moved_inv hg hm hgm]
      have hψt := hχ t (h2 t ht)
      have htC : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hAkr t (lt_of_lt_of_le ht hr_k) Φ (S.ψ a) Φ' (χ t) hback hψt,
        hApr t (lt_of_lt_of_le ht hr_p) Φ (S.ψ a) Φ' (χ t) hback hψt, hRv,
        Φ'.formIncl_toForm, (χ t).formIncl_toForm, hback, hψt]
      have hRm : Rop (moved (push w e t) (S.ψ a).toL2)
          = moved (push w e t) (Rop (S.ψ a).toL2) := by
        rw [hRa, hRa, rem_moved S hm, ← movedLin_apply hm, ← movedLin_apply hm,
          ← movedLin_apply hm (_ + _), map_add, map_smul, map_smul]
      rw [hRm, inner_moved hm, inner_moved hm, inner_moved hm, hRa]
      have hS := S.eq a Φ
      rw [sit_form, tot_eq] at hS
      have hE : ((molHam S.mol (S.n + 2) ((S.γ : ℂ) • S.W.tot (S.n + 2))).inf : ℂ)
          = (S.E : ℂ) := rfl
      rw [hE, inner_add_right] at hS
      have hκC : (κ : ℂ) = ((C₂p + 1 : ℝ) : ℂ) - (S.E : ℂ) := by
        rw [hκ, Complex.ofReal_sub]
      rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, hκC]
      linear_combination hS
    have hder : ∀ t : ℝ, |t| < r₁ → ∃ d : Sec (S.n + 2),
        HasDerivAt (fun t => formIncl (S.n + 2) (χ t).toForm) d t ∧
          ∀ u, ⟪formIncl (S.n + 2) u, d⟫_ℂ = G t u (χ t).toForm := by
      intro t ht
      obtain ⟨d, hd, hdG⟩ := hGder (S.ψ a) t (lt_of_lt_of_le ht hr_g)
      refine ⟨d, hd.congr_of_eventuallyEq ?_, fun u => ?_⟩
      · have hev : ∀ᶠ s in 𝓝 t, |s| < r₁ :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds ht
        filter_upwards [hev] with s hs
        rw [(χ s).formIncl_toForm]
        exact hχ s (h2 s hs)
      · obtain ⟨v, rfl⟩ := D69N.FormSpace.exists_state u
        rw [v.formIncl_toForm]
        exact hdG (χ t) v (hχ t (h2 t ht))
    have hen : ∀ t : ℝ, |t| < r₁ → ‖moved (push w e t) ((S.ζ a).toL2
          - (S.γ : ℂ) • S.W.M S.j (S.n + 2) (S.ψ a).toL2)‖
        ≤ ‖(S.ζ a).toL2‖ + S.γ * ‖(S.ψ a).toL2‖ := by
      intro t ht
      rw [norm_moved (hmot t (h2 t ht))]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg S.γ0]
      refine mul_le_mul_of_nonneg_left (((S.W.M S.j (S.n + 2)).le_opNorm _).trans ?_) S.γ0
      exact mul_le_of_le_one_left (norm_nonneg _) (S.W.norm _ _)
    -- applied argument by argument: one single application makes unification very slow
    have k1 := habs (FormSpace (S.n + 2)) (Sec (S.n + 2))
    have k2 := k1 (formIncl (S.n + 2))
    have k3 := k2 Q Ak Ap R G
    have k4 := k3 hherm hcoe hιQ
    have k5 := k4 (hAkd.mono (hball hr_k)) (hApd.mono (hball hr_p))
    have k6 := k5 (hGd.mono (hball hr_g))
    have k7 := k6 hBQ
    have k8 := k7 hGQ
    have k9 := k8 (fun t => (χ t).toForm)
      (fun t => moved (push w e t) ((S.ζ a).toL2
        - (S.γ : ℂ) • S.W.M S.j (S.n + 2) (S.ψ a).toL2))
      (‖(S.ζ a).toL2‖ + S.γ * ‖(S.ψ a).toL2‖)
    have k10 := k9 heq
    have k11 := k10 hder
    obtain ⟨Φ, hΦd, hΦb, hΦe⟩ := k11 hen
    have hn0 : ‖formIncl (S.n + 2) (χ 0).toForm‖ = ‖(S.ψ a).toL2‖ := by
      rw [(χ 0).formIncl_toForm, hχ 0 (h2 0 h00), norm_moved (hmot 0 (h2 0 h00))]
    refine ⟨Φ, hΦd, fun t ht => (hΦb t ht).trans (le_of_eq ?_), fun t ht => ?_⟩
    · exact congrArg (fun z => Ca * z) hn0
    · have h := hΦe t ht
      rwa [(χ t).formIncl_toForm, hχ t (h2 t ht)] at h
  choose Φ hΦd hΦb hΦe using hone
  have hunit : ∑ a, ‖(S.ψ a).toL2‖ ^ 2 = 1 := by
    simp only [D69N.H1State.norm_toL2_sq]
    exact S.unit
  have hζ : ∑ a, ‖(S.ζ a).toL2‖ ^ 2 ≤ S.ξ ^ 2 := by
    simp only [D69N.H1State.norm_toL2_sq]
    exact S.ζ1
  refine ⟨fun t a => Φ a t, hΦd, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ∑ a, ‖Φ a t‖ ^ 2 ≤ ∑ a, Ca ^ 2 * ‖(S.ψ a).toL2‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hΦb a t ht) 2
    rw [← Finset.mul_sum, hunit, mul_one] at h1
    refine h1.trans (pow_le_pow_left₀ hCa (by linarith) 2)
  · have h1 : ∑ a, ‖moved (push w e t) (S.ψ a).toL2 - Φ a t‖ ^ 2
        ≤ ∑ a, (2 * Ca ^ 2 * ‖(S.ζ a).toL2‖ ^ 2
          + 2 * Ca ^ 2 * S.γ ^ 2 * ‖(S.ψ a).toL2‖ ^ 2) :=
      Finset.sum_le_sum fun a _ => by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hΦe a t ht) 2).trans ?_
        rw [mul_pow]
        refine (mul_le_mul_of_nonneg_left (add_sq_le (a := ‖(S.ζ a).toL2‖)
          (b := S.γ * ‖(S.ψ a).toL2‖)) (sq_nonneg Ca)).trans (le_of_eq ?_)
        ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hunit, mul_one] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hζ (mul_nonneg zero_le_two (sq_nonneg Ca))
    have h3 := mul_nonneg (mul_nonneg (sq_nonneg Ca) S.γ0) S.ξ0
    have h4 := mul_nonneg (sq_nonneg Ca) (add_nonneg (sq_nonneg S.γ) (sq_nonneg S.ξ))
    have e1 : (2 * Ca * (S.γ + S.ξ)) ^ 2
        = 2 * Ca ^ 2 * S.ξ ^ 2 + 2 * Ca ^ 2 * S.γ ^ 2
          + (2 * (Ca ^ 2 * (S.γ ^ 2 + S.ξ ^ 2)) + 8 * (Ca ^ 2 * S.γ * S.ξ)) := by ring
    rw [e1]
    linarith

end Results.Wall
