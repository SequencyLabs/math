import Results.DiluteGas.Defs
import Results.DiluteGas.Background
import Results.DiluteGas.Spins
import Results.DiluteGas.AddBall.Rotation
import Results.DiluteGas.AddBall.State
import Results.DiluteGas.AddBall.Potential
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! Package C15: adding a ball (PROOF-2, 6.3). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

open AddBall

/-- The cross energy of a neutral ball and exterior charges, averaged over rotations. -/
theorem exists_rotation {r : ℝ} (hr : 0 < r) (c : E3) {V : E3 → ℝ} (hV : Continuous V)
    (hmean : ∀ t, 0 < t → t ≤ r →
      ∫ y in Metric.ball c t, V y = V c * (4 * Real.pi / 3 * t ^ 3)) {f : E3 → ℝ}
    (hf : Integrable f) (hs : ∀ y, f y ≠ 0 → y ∈ Metric.closedBall c r) (h0 : ∫ y, f y = 0) :
    ∃ O : E3 ≃ₗᵢ[ℝ] E3, ∫ y, V (c + O (y - c)) * f y ≤ 0 :=
  exists_rotation_aux hr c hV hmean hf hs h0

/-- `U_S` is invariant under translations. -/
theorem jell_translate {S : Set E3} (c : E3) {N : ℕ} (x : Pos N) :
    jell ((fun y => c + y) '' S) (fun i => c + x i) = jell S x :=
  jell_image (IsometryEquiv.addLeft c) (measurePreserving_add_left volume c) S x

namespace AddBall

/-- A continuous function is integrable on a bounded set. -/
theorem integrableOn_of_bounded {f : E3 → ℝ} (hf : Continuous f) {S : Set E3}
    (hb : Bornology.IsBounded S) : IntegrableOn f S :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- The energy of two groups of particles in two disjoint regions. -/
theorem jell_union_append {A B : Set E3} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) (hd : Disjoint A B)
    (hcomm : ∫ z in B, bg A z = ∫ u in A, bg B u) {n m : ℕ} (x : Pos n) (y : Pos m) :
    jell (A ∪ B) (Fin.append x y)
      = jell A x + jell B y + (∑ i, ∑ j, 1 / ‖x i - y j‖ - ∑ i, bg B (x i)
        - ∑ j, bg A (y j) + ∫ u in A, bg B u) := by
  have hbg : bg (A ∪ B) = fun z => bg A z + bg B z := funext (bg_union hB hAb hBb hd)
  have cA := continuous_bg hA hAb
  have cB := continuous_bg hB hBb
  have hI : ∫ z in A ∪ B, bg (A ∪ B) z
      = (∫ z in A, bg A z) + (∫ z in B, bg B z) + 2 * ∫ u in A, bg B u := by
    have c2 : Continuous fun z => bg A z + bg B z := cA.add cB
    rw [hbg, setIntegral_union hd hB (integrableOn_of_bounded c2 hAb)
      (integrableOn_of_bounded c2 hBb),
      integral_add (integrableOn_of_bounded cA hAb) (integrableOn_of_bounded cB hAb),
      integral_add (integrableOn_of_bounded cA hBb) (integrableOn_of_bounded cB hBb), hcomm]
    ring
  unfold jell
  rw [hI, coul_append, hbg]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_add_distrib]
  ring

/-- Some rotation of a ball of particles has a nonpositive interaction with the outside. -/
theorem exists_cross {c : E3} {r r₁ δ : ℝ} (hr : 0 < r) (hr₁ : r₁ < r) (hδ : 0 < δ)
    {S : Set E3} (hS : MeasurableSet S) (hSb : Bornology.IsBounded S)
    (hd : Disjoint S (Metric.closedBall c r))
    (μ ν : Measure E3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμac : μ ≪ volume)
    (hμ : ∀ᵐ y ∂μ, y ∈ Metric.closedBall (0 : E3) r₁)
    (hμm : μ.real Set.univ = 4 * Real.pi / 3 * r ^ 3)
    (hν : ∀ᵐ z ∂ν, r < ‖c - z‖ ∧ ∀ u ∈ Metric.closedBall c r, δ ≤ ‖u - z‖) :
    ∃ O : E3 ≃ₗᵢ[ℝ] E3, ∫ w, (pot δ ν (c + O w) - bg S (c + O w)) ∂μ
      ≤ ∫ u in Metric.closedBall c r, (pot δ ν u - bg S u) := by
  set V : E3 → ℝ := fun y => pot δ ν y - bg S y with hVdef
  have hV : Continuous V := (continuous_pot hδ ν).sub (continuous_bg hS hSb)
  have hmean : ∀ t, 0 < t → t ≤ r →
      ∫ y in Metric.ball c t, V y = V c * (4 * Real.pi / 3 * t ^ 3) := by
    intro t ht htr
    have hb : Bornology.IsBounded (Metric.ball c t) := Metric.isBounded_ball
    rw [hVdef]
    dsimp only
    rw [integral_sub (integrableOn_of_bounded (continuous_pot hδ ν) hb)
      (integrableOn_of_bounded (continuous_bg hS hSb) hb),
      setIntegral_ball_pot hδ ht htr ν hν, setIntegral_ball_bg ht htr hS hSb hd, sub_mul]
  -- the density of `μ`
  set K : Set E3 := Metric.closedBall (0 : E3) r₁ with hK
  set ρ : E3 → ℝ := K.indicator fun y => (μ.rnDeriv volume y).toReal with hρdef
  have hρint : Integrable ρ :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := volume)).indicator measurableSet_closedBall
  have hρae : ρ =ᵐ[volume] fun y => (μ.rnDeriv volume y).toReal := by
    have h0 : μ Kᶜ = 0 := hμ
    rw [← Measure.withDensity_rnDeriv_eq μ volume hμac,
      withDensity_apply _ measurableSet_closedBall.compl,
      setLIntegral_eq_zero_iff measurableSet_closedBall.compl
        (Measure.measurable_rnDeriv _ _)] at h0
    filter_upwards [h0] with y hy
    by_cases h : y ∈ K
    · rw [hρdef, Set.indicator_of_mem h]
    · rw [hρdef, Set.indicator_of_notMem h, hy h, ENNReal.toReal_zero]
  have hρ : ∀ g : E3 → ℝ, ∫ w, g w * ρ w = ∫ w, g w ∂μ := by
    intro g
    rw [← integral_rnDeriv_smul hμac]
    refine integral_congr_ae (hρae.mono fun w hw => ?_)
    change g w * ρ w = (μ.rnDeriv volume w).toReal • g w
    rw [hw, smul_eq_mul, mul_comm]
  set B : Set E3 := Metric.closedBall c r with hB
  set f : E3 → ℝ := fun y => ρ (y - c) - B.indicator 1 y with hfdef
  have hBint : Integrable (B.indicator (1 : E3 → ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hρc : Integrable fun y => ρ (y - c) := hρint.comp_sub_right c
  have hf : Integrable f := hρc.sub hBint
  have hfs : ∀ y, f y ≠ 0 → y ∈ Metric.closedBall c r := by
    intro y hy
    by_contra h
    have h1 : y - c ∉ K := by
      rw [hK, mem_closedBall_zero_iff]
      rw [mem_closedBall_iff_norm] at h
      linarith
    apply hy
    rw [hfdef]
    dsimp only
    rw [hρdef, Set.indicator_of_notMem h1, Set.indicator_of_notMem (by rwa [hB]), sub_zero]
  have hvol : volume.real B = 4 * Real.pi / 3 * r ^ 3 := by
    rw [measureReal_def, hB, measure_congr (ball_ae_closedBall c r).symm, ← measureReal_def,
      measureReal_ball c hr.le]
  have h0 : ∫ y, f y = 0 := by
    rw [hfdef, integral_sub hρc hBint, integral_sub_right_eq_self ρ c,
      integral_indicator_one measurableSet_closedBall, hvol]
    have h1 := hρ fun _ => 1
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h1
    rw [h1, hμm, sub_self]
  obtain ⟨O, hO⟩ := exists_rotation hr c hV hmean hf hfs h0
  refine ⟨O, ?_⟩
  have hVO : Continuous fun y => V (c + O (y - c)) :=
    hV.comp (continuous_const.add (O.continuous.comp (continuous_id.sub continuous_const)))
  have i1 : Integrable fun y => V (c + O (y - c)) * ρ (y - c) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hVO.continuousOn
    refine Integrable.mono' (hρc.norm.const_mul M)
      (hVO.aestronglyMeasurable.mul hρc.aestronglyMeasurable) (.of_forall fun y => ?_)
    rcases eq_or_ne (ρ (y - c)) 0 with h | h
    · simp [h]
    have h1 : y - c ∈ K := Set.mem_of_indicator_ne_zero (hρdef ▸ h)
    rw [hK, mem_closedBall_zero_iff] at h1
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hM y (mem_closedBall_iff_norm.2 (h1.trans hr₁.le))) (norm_nonneg _)
  have i2 : Integrable fun y => V (c + O (y - c)) * B.indicator 1 y := by
    have e : (fun y => V (c + O (y - c)) * B.indicator 1 y)
        = B.indicator fun y => V (c + O (y - c)) := by
      funext y
      by_cases h : y ∈ B <;> simp [h]
    rw [e, integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_of_bounded hVO Metric.isBounded_closedBall
  have e1 : ∫ y, V (c + O (y - c)) * ρ (y - c) = ∫ w, V (c + O w) ∂μ := by
    rw [integral_sub_right_eq_self (fun w => V (c + O w) * ρ w) c]
    exact hρ fun w => V (c + O w)
  have e2 : ∫ y, V (c + O (y - c)) * B.indicator 1 y = ∫ u in B, V u := by
    have h1 : MeasurePreserving (fun y : E3 => c + O (y - c)) volume volume :=
      (measurePreserving_add_left volume c).comp
        (O.measurePreserving.comp (measurePreserving_sub_right volume c))
    have h2 : MeasurableEmbedding (fun y : E3 => c + O (y - c)) :=
      (((Homeomorph.subRight c).trans O.toHomeomorph).trans
        (Homeomorph.addLeft c)).measurableEmbedding
    have h3 : (fun y : E3 => c + O (y - c)) ⁻¹' B = B := by
      ext y
      rw [hB, Set.mem_preimage, mem_closedBall_iff_norm, mem_closedBall_iff_norm,
        add_sub_cancel_left, O.norm_map]
    have h4 := h1.setIntegral_preimage_emb h2 V B
    rw [h3] at h4
    rw [← h4, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change V (c + O (y - c)) * B.indicator 1 y = B.indicator (fun x => V (c + O (x - c))) y
    by_cases h : y ∈ B <;> simp [h]
  have e3 : ∫ y, V (c + O (y - c)) * f y = (∫ w, V (c + O w) ∂μ) - ∫ u in B, V u := by
    rw [← e1, ← e2, ← integral_sub i1 i2]
    simp only [hfdef, mul_sub]
  rw [e3] at hO
  exact sub_nonpos.1 hO

end AddBall

/-- A neutral ball of particles can be added to a neutral system without extra energy. -/
theorem add_ball {q n m : ℕ} (hn : 1 ≤ n) (c : E3) {S : Set E3} (hS : Region S m)
    (hd : Disjoint S (Metric.closedBall c (radius n 1))) {Ψ₁ : (Fin n → Fin q) → Pos n → ℂ}
    {Ψ₂ : (Fin m → Fin q) → Pos m → ℂ} (h₁ : QState Ψ₁) (h₂ : QState Ψ₂) {r₁ : ℝ}
    (hr₁ : r₁ < radius n 1) (s₁ : InSet (Metric.closedBall 0 r₁) Ψ₁) {T : Set E3}
    (hT : IsCompact T) (hT' : Disjoint T (Metric.closedBall c (radius n 1))) (s₂ : InSet T Ψ₂)
    (h : ℝ) : ∃ Ψ : (Fin (n + m) → Fin q) → Pos (n + m) → ℂ, QState Ψ ∧
      InSet (Metric.closedBall c r₁ ∪ T) Ψ ∧
      enS h (jell (Metric.closedBall c (radius n 1) ∪ S)) Ψ
        ≤ enS h (jell (droplet n 1)) Ψ₁ + enS h (jell S) Ψ₂ := by
  set r : ℝ := radius n 1 with hrdef
  have hr : 0 < r := radius_pos hn one_pos
  set B : Set E3 := Metric.closedBall c r with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBb : Bornology.IsBounded B := Metric.isBounded_closedBall
  -- the distance between the ball and `T`
  obtain ⟨δ, hδ, hδT⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ B, ∀ z ∈ T, δ ≤ ‖u - z‖ := by
    obtain ⟨d, hd0, hdT⟩ := Metric.exists_pos_forall_lt_edist (isCompact_closedBall c r)
      hT.isClosed hT'.symm
    refine ⟨d, by exact_mod_cast hd0, fun u hu z hz => ?_⟩
    have h1 := hdT u hu z hz
    rw [eDist_nnDist, ENNReal.coe_lt_coe] at h1
    rw [← dist_eq_norm, ← coe_nnDist]
    exact_mod_cast h1.le
  have := isFiniteMeasure_oneBody h₁
  have := isFiniteMeasure_oneBody h₂
  set μ := oneBody Ψ₁ with hμdef
  set ν := oneBody Ψ₂ with hνdef
  have hνT : ∀ᵐ z ∂ν, z ∈ T := ae_mem_oneBody hT.measurableSet s₂
  have hν : ∀ᵐ z ∂ν, r < ‖c - z‖ ∧ ∀ u ∈ Metric.closedBall c r, δ ≤ ‖u - z‖ :=
    hνT.mono fun z hz =>
      ⟨lt_norm_of_notMem (Set.disjoint_left.1 hT' hz), fun u hu => hδT u hu z hz⟩
  have hμm : μ.real Set.univ = 4 * Real.pi / 3 * r ^ 3 := by
    rw [hμdef, measureReal_oneBody h₁, hrdef, radius_cube n one_pos]
    field_simp
  obtain ⟨O, hO⟩ := exists_cross hr hr₁ hδ hS.meas hS.bdd hd μ ν
    (oneBody_absolutelyContinuous Ψ₁) (ae_mem_oneBody measurableSet_closedBall s₁) hμm hν
  set Φ := moved O c Ψ₁ with hΦdef
  have hΦ : QState Φ := qstate_moved O c h₁
  have hΦs : InSet (Metric.closedBall c r₁) Φ := inSet_moved O c s₁
  obtain ⟨Ψ, hΨ, hΨs, hΨe⟩ := exists_wedge hΦ h₂ (isCompact_closedBall c r₁) hT
    ((hT'.symm).mono_left (Metric.closedBall_subset_closedBall hr₁.le)) hΦs s₂
  refine ⟨Ψ, hΨ, hΨs, ?_⟩
  have cB := continuous_bg hBm hBb
  have cS := continuous_bg hS.meas hS.bdd
  have hcomm : ∫ z in S, bg B z = ∫ u in B, bg S u := setIntegral_bg_comm hr hS.meas hS.bdd hd
  set K0 : ℝ := ∫ u in B, bg S u with hK0
  -- the interaction between the two groups
  set X : Pos n → Pos m → ℝ := fun x y =>
    ∑ i, ∑ j, cut δ (x i - y j) - ∑ i, bg S (x i) - ∑ j, bg B (y j) + K0 with hXdef
  have hXc : Continuous fun p : Pos n × Pos m => X p.1 p.2 := by
    have hc := continuous_cut hδ
    simp only [hXdef]
    fun_prop
  set a : (Fin n → Fin q) → Pos n → ℝ := fun s x => ‖Φ s x‖ ^ 2 with hadef
  set b : (Fin m → Fin q) → Pos m → ℝ := fun t y => ‖Ψ₂ t y‖ ^ 2 with hbdef
  have ha : ∀ s, Integrable (a s) := fun s => integrable_sq hΦ s
  have hb : ∀ t, Integrable (b t) := fun t => integrable_sq h₂ t
  have hab : ∀ s t, Integrable (fun p : Pos n × Pos m => X p.1 p.2 * (a s p.1 * b t p.2))
      (volume.prod volume) := by
    intro s t
    have h2 : Continuous fun z : ℂ => ‖z‖ ^ 2 := continuous_norm.pow 2
    have ca : Continuous (a s) := h2.comp (hΦ.smooth s).1.continuous
    have cb : Continuous (b t) := h2.comp (h₂.smooth t).1.continuous
    refine (hXc.mul ((ca.comp continuous_fst).mul (cb.comp continuous_snd)))
      |>.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro ((hΦ.smooth s).2.prod (h₂.smooth t).2) fun p hp => ?_
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · have h0 : a s p.1 = 0 := by simp [hadef, image_eq_zero_of_notMem_tsupport hp]
      change X p.1 p.2 * (a s p.1 * b t p.2) = 0
      rw [h0, zero_mul, mul_zero]
    · have h0 : b t p.2 = 0 := by simp [hbdef, image_eq_zero_of_notMem_tsupport hp]
      change X p.1 p.2 * (a s p.1 * b t p.2) = 0
      rw [h0, mul_zero, mul_zero]
  have hsplit : ∀ s t (p : Pos n × Pos m),
      jell (B ∪ S) (Fin.append p.1 p.2) * (a s p.1 * b t p.2)
        = (jell B p.1 * a s p.1) * b t p.2 + a s p.1 * (jell S p.2 * b t p.2)
          + X p.1 p.2 * (a s p.1 * b t p.2) := by
    intro s t p
    rcases eq_or_ne (a s p.1) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (b t p.2) 0 with h0' | h0'
    · simp [h0']
    have hx : ∀ i, p.1 i ∈ B := fun i => by
      have h1 : Φ s p.1 ≠ 0 := fun e => h0 (by simp [hadef, e])
      exact Metric.closedBall_subset_closedBall hr₁.le (hΦs s _ h1 i)
    have hy : ∀ j, p.2 j ∈ T := fun j => by
      have h1 : Ψ₂ t p.2 ≠ 0 := fun e => h0' (by simp [hbdef, e])
      exact s₂ t _ h1 j
    have hcut : ∑ i, ∑ j, cut δ (p.1 i - p.2 j) = ∑ i, ∑ j, 1 / ‖p.1 i - p.2 j‖ :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        cut_eq (hδT _ (hx i) _ (hy j))
    rw [jell_union_append hBm hS.meas hBb hS.bdd hd.symm hcomm]
    simp only [hXdef, hcut]
    ring
  have iA : ∀ s, Integrable fun x => jell B x * a s x := fun s =>
    integrable_jell hBm hBb (hΦ.smooth s)
  have iB : ∀ t, Integrable fun y => jell S y * b t y := fun t =>
    integrable_jell hS.meas hS.bdd (h₂.smooth t)
  have hint : ∀ s t, Integrable (fun p : Pos n × Pos m =>
      jell (B ∪ S) (Fin.append p.1 p.2) * (a s p.1 * b t p.2)) (volume.prod volume) := by
    intro s t
    simp only [hsplit]
    exact (((iA s).mul_prod (hb t)).add ((ha s).mul_prod (iB t))).add (hab s t)
  have hsum : ∀ s t, ∫ p : Pos n × Pos m,
      jell (B ∪ S) (Fin.append p.1 p.2) * (a s p.1 * b t p.2) ∂(volume.prod volume)
        = (∫ x, jell B x * a s x) * (∫ y, b t y) + (∫ x, a s x) * (∫ y, jell S y * b t y)
          + ∫ x, ∫ y, X x y * (a s x * b t y) := by
    intro s t
    have i1 : Integrable (fun p : Pos n × Pos m => (jell B p.1 * a s p.1) * b t p.2)
        (volume.prod volume) := (iA s).mul_prod (hb t)
    have i2 : Integrable (fun p : Pos n × Pos m => a s p.1 * (jell S p.2 * b t p.2))
        (volume.prod volume) := (ha s).mul_prod (iB t)
    have i12 : Integrable (fun p : Pos n × Pos m => (jell B p.1 * a s p.1) * b t p.2
        + a s p.1 * (jell S p.2 * b t p.2)) (volume.prod volume) := i1.add i2
    simp only [hsplit]
    rw [integral_add i12 (hab s t), integral_add i1 i2,
      integral_prod_mul (fun x => jell B x * a s x) (b t),
      integral_prod_mul (a s) (fun y => jell S y * b t y), integral_prod _ (hab s t)]
  -- the sum of the interaction over the spins of the second group
  have hbg : Integrable (bg B) ν := by
    obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn cB.continuousOn
    exact Integrable.mono' (integrable_const M) cB.aestronglyMeasurable
      (hνT.mono fun z hz => hM z hz)
  set V : E3 → ℝ := fun y => pot δ ν y - bg S y with hVdef
  have hV : Continuous V := (continuous_pot hδ ν).sub cS
  set L : ℝ := K0 - ∫ z, bg B z ∂ν with hL
  have hinner : ∀ x : Pos n, ∑ t, ∫ y, X x y * b t y = (∑ i, V (x i)) + L := by
    intro x
    set g : E3 → ℝ := fun z => ∑ i, cut δ (x i - z) - bg B z with hgdef
    have hg : Continuous g := by
      have hc := continuous_cut hδ
      simp only [hgdef]
      fun_prop
    set C : ℝ := K0 - ∑ i, bg S (x i) with hC
    have hXg : ∀ y : Pos m, X x y = (∑ j, g (y j)) + C := by
      intro y
      simp only [hXdef, hgdef, hC, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun j i => cut δ (x i - y j))]
      ring
    have h1 : ∀ t, ∫ y, X x y * b t y = (∫ y, (∑ j, g (y j)) * b t y) + C * ∫ y, b t y := by
      intro t
      have j1 : Integrable fun y => (∑ j, g (y j)) * b t y :=
        integrable_weight h₂ t (W := fun y => ∑ j, g (y j)) (by fun_prop)
      simp only [hXg, add_mul]
      rw [integral_add j1 ((hb t).const_mul C), integral_const_mul]
    have h2 : ∑ t, ∫ y, (∑ j, g (y j)) * b t y = ∫ z, g z ∂ν :=
      (integral_oneBody h₂ hg).symm
    have h3 : ∑ t, ∫ y, b t y = 1 := h₂.mass
    have h4 : ∫ z, g z ∂ν = (∑ i, pot δ ν (x i)) - ∫ z, bg B z ∂ν := by
      have j1 : ∀ i, Integrable (fun z => cut δ (x i - z)) ν := fun i =>
        Integrable.mono' (integrable_const δ⁻¹)
          ((continuous_cut hδ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (.of_forall fun z => norm_cut_le hδ _)
      simp only [hgdef]
      rw [integral_sub (integrable_finsetSum _ fun i _ => j1 i) hbg,
        integral_finsetSum _ fun i _ => j1 i]
      rfl
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3, h4]
    simp only [hVdef, Finset.sum_sub_distrib, hC, hL]
    ring
  -- the total interaction is not positive
  have hcross : ∑ s, ∑ t, ∫ x, ∫ y, X x y * (a s x * b t y) ≤ 0 := by
    have h1 : ∀ s, ∑ t, ∫ x, ∫ y, X x y * (a s x * b t y)
        = (∫ x, (∑ i, V (x i)) * a s x) + L * ∫ x, a s x := by
      intro s
      have e : ∀ t x, ∫ y, X x y * (a s x * b t y) = a s x * ∫ y, X x y * b t y := by
        intro t x
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y => by ring)
      have j1 : ∀ t, Integrable fun x => a s x * ∫ y, X x y * b t y := by
        intro t
        have := (hab s t).integral_prod_left
        simpa only [e] using this
      have j2 : Integrable fun x => (∑ i, V (x i)) * a s x :=
        integrable_weight hΦ s (W := fun x => ∑ i, V (x i)) (by fun_prop)
      simp only [e]
      rw [← integral_finsetSum _ fun t _ => j1 t, ← integral_const_mul,
        ← integral_add j2 ((ha s).const_mul L)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change ∑ t, a s x * ∫ y, X x y * b t y = (∑ i, V (x i)) * a s x + L * a s x
      rw [← Finset.mul_sum, hinner]
      ring
    have h2 : ∑ s, ∫ x, (∑ i, V (x i)) * a s x = ∫ w, V (c + O w) ∂μ := by
      have cVO : Continuous fun w => V (c + O w) :=
        hV.comp (continuous_const.add O.continuous)
      rw [hμdef, integral_oneBody h₁ cVO]
      exact Finset.sum_congr rfl fun s _ =>
        integral_moved O c Ψ₁ s (fun x => ∑ i, V (x i))
    have h3 : ∑ s, ∫ x, a s x = 1 := hΦ.mass
    have h4 : ∫ u in B, V u = (∫ z, bg B z ∂ν) - K0 := by
      have i3 : IntegrableOn (pot δ ν) B := integrableOn_of_bounded (continuous_pot hδ ν) hBb
      have i4 : IntegrableOn (bg S) B := integrableOn_of_bounded cS hBb
      simp only [hVdef]
      rw [integral_sub i3 i4, setIntegral_closedBall_pot hδ ν (hν.mono fun z hz => hz.2)]
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3]
    have h5 : ∫ w, V (c + O w) ∂μ ≤ ∫ u in B, V u := hO
    rw [h4] at h5
    rw [hL]
    linarith
  -- the energy of the moved ball
  have hjell : ∀ s, ∫ x, jell B x * a s x = ∫ w, jell (droplet n 1) w * ‖Ψ₁ s w‖ ^ 2 := by
    intro s
    refine (integral_moved O c Ψ₁ s (jell B)).trans (integral_congr_ae (.of_forall fun w => ?_))
    set A : E3 ≃ᵢ E3 := O.toIsometryEquiv.trans (IsometryEquiv.addLeft c) with hA
    have hAm : MeasurePreserving A volume volume :=
      (measurePreserving_add_left volume c).comp O.measurePreserving
    have hAB : A '' Metric.closedBall 0 r = B := by
      rw [A.image_closedBall]
      congr 1
      change c + O 0 = c
      rw [map_zero, add_zero]
    have h1 := jell_image A hAm (Metric.closedBall 0 r) w
    rw [hAB, jell_closedBall (0 : E3)] at h1
    exact congrArg (fun z => z * ‖Ψ₁ s w‖ ^ 2) h1
  have hkin : ∀ s, kinS Finset.univ (Φ s) = kinS Finset.univ (Ψ₁ s) := fun s =>
    kinS_moved O c (h₁.smooth s) _
  have hW : ∀ (π : Equiv.Perm (Fin (n + m))) (x : Pos (n + m)),
      jell (B ∪ S) (x ∘ π) = jell (B ∪ S) x := fun π x => jell_comp_perm _ π x
  have hE := hΨe h (jell (B ∪ S)) hW hint
  have hmb : ∑ t, ∫ y, b t y = 1 := h₂.mass
  have hma : ∑ s, ∫ x, a s x = 1 := hΦ.mass
  have htot : ∑ s, ∑ t, ∫ p : Pos n × Pos m,
      jell (B ∪ S) (Fin.append p.1 p.2) * (a s p.1 * b t p.2) ∂(volume.prod volume)
        ≤ (∑ s, ∫ w, jell (droplet n 1) w * ‖Ψ₁ s w‖ ^ 2)
          + ∑ t, ∫ y, jell S y * b t y := by
    simp only [hsum, Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hmb, hma, mul_one, one_mul]
    simp only [hjell]
    linarith
  rw [hE]
  unfold enS en
  simp only [hkin, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htot' := htot
  simp only [hadef, hbdef] at htot' ⊢
  linarith

end Results.DiluteGas
