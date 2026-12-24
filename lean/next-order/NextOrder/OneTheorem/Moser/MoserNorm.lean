module

public import NextOrder.OneTheorem.Moser.MoserMap
public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Stub.F5
public import NextOrder.Dynamics.WellPosed

/-!
# Moser's map in weighted `L²` norms, and Lemma 16

Node N20; `notes/onetheorem/PROOF.md`, Section 9.  The pointwise bound `F4.Scale.sq_le` is
integrated over the cell.  For fixed `t` the substitution `x = ψ_t(y)` on the torus
(`TMap.integral_comp`) and `det Dψ_t ≥ 1/2` give `∫ G(ψ_t(y)) dy ≤ 2 ∫ G`; Fubini's theorem gives
the bound for `w = id - ψ_{π/2}`.

* `F4.tmap`: `ψ_t` is a diffeomorphism of the torus;
* `F4.integral_flow_le`: `∫_cell ∫_0^T G(ψ_t(y)) dt dy ≤ 2 T ∫_cell G`;
* `n20`: Lemma 16.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.OneTheorem.Upper

namespace F4

variable {d : ℕ}

/-- `det A > 1/2` for `A` close to `1`. -/
theorem exists_det (d : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ A : Pos d →L[ℝ] Pos d, ‖A - 1‖ < ε → 1 / 2 < A.det := by
  have h1 : Continuous fun A : Pos d →L[ℝ] Pos d => A.det := ContinuousLinearMap.continuous_det
  have h2 : (1 : Pos d →L[ℝ] Pos d).det = 1 := LinearMap.det_id
  have h3 : ∀ᶠ A in 𝓝 (1 : Pos d →L[ℝ] Pos d), 1 / 2 < A.det :=
    h1.tendsto _ |>.eventually (lt_mem_nhds (by rw [h2]; norm_num))
  obtain ⟨ε, h4, h5⟩ := Metric.eventually_nhds_iff.1 h3
  exact ⟨ε, h4, fun A hA => h5 (by rwa [dist_eq_norm])⟩

variable {ℓ : ℝ} {V : ℝ → Pos d → Pos d} {ψ φ : ℝ → Pos d → Pos d}

theorem TFlow.contDiff_x (F : TFlow V ψ φ) (t : ℝ) : ContDiff ℝ ∞ (ψ t) := by
  have h1 : ContDiff ℝ ∞ fun y : Pos d => (t, y) := contDiff_const.prodMk contDiff_id
  exact F.smooth.comp h1

theorem TFlow.fderiv_sub (F : TFlow V ψ φ) (t : ℝ) (y : Pos d) :
    fderiv ℝ (fun y => y - ψ t y) y = 1 - fderiv ℝ (ψ t) y := by
  have h1 : HasFDerivAt (ψ t) _ y := ((F.contDiff_x t).differentiable (by simp) y).hasFDerivAt
  exact ((hasFDerivAt_id y).sub h1).fderiv

/-- `ψ_t = id - w_t` is a diffeomorphism of the torus. -/
theorem tmap (F : TFlow V ψ φ) (hV : ∀ t, Geom.Invariant (V t) (.periodic ℓ)) (t : ℝ) :
    TMap ℓ (fun y => y - ψ t y) (φ t) where
  smooth := contDiff_id.sub (F.contDiff_x t)
  per := fun k x => by
    simp only
    rw [F.translate _ fun s x => hV s k x]
    abel
  smooth' := F.smooth' t
  left := fun y => by simp only [sub_sub_cancel, F.left]
  right := fun x => by simp only [sub_sub_cancel, F.right]

theorem intT {F : Pos d → ℝ} (hF : Continuous F) : IntegrableOn F (tcell d ℓ) :=
  (hF.continuousOn.integrableOn_compact (Loc.isBounded_geomCell ℓ).isCompact_closure).mono_set
    subset_closure

/-- **Substitution**: `∫ G(ψ_t(y)) dy ≤ 2 ∫ G` if `det Dψ_t ≥ 1/2`. -/
theorem integral_comp_le (hℓ : 0 < ℓ) (F : TFlow V ψ φ)
    (hV : ∀ t, Geom.Invariant (V t) (.periodic ℓ)) (t : ℝ)
    (hdet : ∀ y, 1 / 2 < (fderiv ℝ (ψ t) y).det) {G : Pos d → ℝ} (hG : Continuous G)
    (hG0 : ∀ x, 0 ≤ G x) (hGp : Geom.Invariant G (.periodic ℓ)) :
    ∫ y in tcell d ℓ, G (ψ t y) ≤ 2 * ∫ x in tcell d ℓ, G x := by
  have h0 : ∀ y, 1 - fderiv ℝ (fun y => y - ψ t y) y = fderiv ℝ (ψ t) y := fun y => by
    rw [F.fderiv_sub, sub_sub_cancel]
  have h1 := TMap.integral_comp hℓ (tmap F hV t)
    (fun y => by rw [h0]; linarith [hdet y]) hG hGp
  simp only [h0, sub_sub_cancel, smul_eq_mul] at h1
  have hc : Continuous fun y => G (ψ t y) := hG.comp (F.contDiff_x t).continuous
  have hd : Continuous fun y => (fderiv ℝ (ψ t) y).det :=
    ContinuousLinearMap.continuous_det.comp ((F.contDiff_x t).continuous_fderiv (by simp))
  rw [← h1, ← integral_const_mul]
  refine setIntegral_mono (intT hc) (intT (continuous_const.mul (hd.mul hc))) fun y => ?_
  have h2 := hdet y
  have h3 := hG0 (ψ t y)
  simp only
  nlinarith

/-- `∫_cell ∫_0^T G(ψ_t(y)) dt dy ≤ 2 T ∫_cell G`. -/
theorem integral_flow_le (hℓ : 0 < ℓ) (F : TFlow V ψ φ)
    (hV : ∀ t, Geom.Invariant (V t) (.periodic ℓ)) {T : ℝ} (hT : 0 ≤ T)
    (hdet : ∀ t ∈ Icc 0 T, ∀ y, 1 / 2 < (fderiv ℝ (ψ t) y).det) {G : Pos d → ℝ}
    (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x) (hGp : Geom.Invariant G (.periodic ℓ)) :
    IntegrableOn (fun y => ∫ t in (0 : ℝ)..T, G (ψ t y)) (tcell d ℓ) ∧
    ∫ y in tcell d ℓ, ∫ t in (0 : ℝ)..T, G (ψ t y) ≤ 2 * T * ∫ x in tcell d ℓ, G x := by
  have hc : Continuous (Function.uncurry fun (y : Pos d) (t : ℝ) => G (ψ t y)) :=
    hG.comp (F.smooth.continuous.comp continuous_swap)
  have hI : Integrable (Function.uncurry fun (y : Pos d) (t : ℝ) => G (ψ t y))
      ((volume.restrict (tcell d ℓ)).prod (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((Loc.isBounded_geomCell ℓ).prod
      (Metric.isBounded_Ioc 0 T)).isCompact_closure).mono_set subset_closure
  simp only [intervalIntegral.integral_of_le hT]
  refine ⟨hI.integral_prod_left, ?_⟩
  rw [integral_integral_swap hI]
  calc ∫ t in Ioc 0 T, ∫ y in tcell d ℓ, G (ψ t y) ≤
      ∫ _t in Ioc 0 T, 2 * ∫ x in tcell d ℓ, G x := by
        refine setIntegral_mono_on hI.integral_prod_right (integrableOn_const (by simp))
          measurableSet_Ioc fun t ht => ?_
        exact integral_comp_le hℓ F hV t (hdet t ⟨ht.1.le, ht.2⟩) hG hG0 hGp
    _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, smul_eq_mul]
        ring

theorem per_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pos d → E}
    (hf : Geom.Invariant f (.periodic ℓ)) : Geom.Invariant (fderiv ℝ f) (.periodic ℓ) := by
  intro k x
  rw [← fderiv_comp_add_right]
  congr 1
  funext y
  exact hf k y

end F4

/-- **N20 (Lemma 16, Moser).** -/
theorem n20 : N20 := by
  intro d _ A₀
  obtain ⟨ε, hε, hdet⟩ := F4.exists_det d
  by_cases hA : 1 ≤ A₀
  swap
  · refine ⟨0, 1, one_pos, fun ℓ q f r l om Z _ _ _ _ _ _ _ _ h1 h2 => ?_⟩
    have h3 := (h2 0 0 (by simpa using (h1 0).2.1.le)).2.2
    have h4 := (h1 0).2.2.1
    exact absurd h3 (by push Not at hA; nlinarith)
  set K := 6 * A₀ + 2 with hK
  have hK8 : 8 ≤ K := by linarith
  set C := A₀ * (16 + 5 * K ^ 2) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨max (16 + 3 * K) (2 * C * (2 * 2)), min (1 / (16 * K)) (ε / (6 * K)), by positivity, ?_⟩
  intro ℓ q f r l om Z hℓ hq0 hq hf hr hZ hlc hoc h1 h2 hfp hrp hZp hlp hop
  have hq1 : K * q ≤ 1 / 16 := by
    have := hq.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hq2 : 3 * K * q < ε := by
    have := hq.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hq' : q ≤ 1 / 16 := by nlinarith
  have hng : ∀ (g : Pos d → ℝ) x, ‖gradient g x‖ = ‖fderiv ℝ g x‖ := fun g x =>
    (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
  have D : F4.Data f r Z := ⟨hf, hr, hZ, fun x => (h1 x).1, fun x => (h1 x).2.2.2.1,
    fun x => (h1 x).2.2.2.2.2.2.2⟩
  have S : F4.Scale A₀ q f r l om Z :=
    { l_pos := fun x => (h1 x).2.1
      om_pos := fun x => (h1 x).2.2.1
      gf := fun x => by rw [← hng]; exact (h1 x).2.2.2.2.1
      gr := fun x => by rw [← hng]; exact (h1 x).2.2.2.2.2.1
      size := fun x => (h1 x).2.2.2.2.2.2.1
      slow := h2 }
  have hVp : ∀ t, Geom.Invariant (F4.fld f r Z t) (.periodic ℓ) := fun t k x => by
    simp only [F4.fld, F4.ft, hfp k x, hrp k x, hZp k x]
  obtain ⟨B, hB⟩ := Dyn.bddAbove_of_periodic hℓ hZ.continuous.norm fun k x => by rw [hZp k x]
  obtain ⟨ψ, φ, F⟩ := F4.exists_tflow D.contDiff_fld (2 * B) fun t x =>
    (D.norm_fld_le t x).trans (by linarith [hB x])
  set T := Real.pi / 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hT2 : T ≤ 2 := by linarith [Real.pi_le_four]
  have TM := F4.tmap F hVp T
  have hdetT : ∀ t ∈ Icc 0 T, ∀ y, 1 / 2 < (fderiv ℝ (ψ t) y).det := fun t ht y =>
    hdet _ (((S.near_fderiv D F hq1 y t ⟨ht.1, ht.2.trans hT2⟩).2).trans_lt hq2)
  have hw : ∀ y, ‖fderiv ℝ (fun y => y - ψ T y) y‖ = ‖fderiv ℝ (ψ T) y - 1‖ := fun y => by
    rw [F.fderiv_sub, norm_sub_rev]
  refine ⟨fun y => y - ψ T y, φ T, TM.smooth, TM.per, TM.smooth', TM.left, TM.right, ?_, ?_, ?_⟩
  · intro y
    have h3 := D.conservation F T y
    have h4 : F4.ft f r T (ψ T y) = f (ψ T y) := by simp [F4.ft, hT]
    rw [h4] at h3
    rw [F.fderiv_sub, sub_sub_cancel]
    simpa only [sub_sub_cancel] using h3
  · intro y
    have hl := S.l_pos y
    have h3 := S.near D F hq0 hq' y T ⟨hT0, hT2⟩
    have h4 := (S.near_fderiv D F hq1 y T ⟨hT0, hT2⟩).2
    have h5 : ‖y - ψ T y‖ / l y ≤ 8 * q := by rw [div_le_iff₀ hl, norm_sub_rev]; exact h3
    rw [hw]
    calc _ ≤ 8 * q + 3 * K * q := add_le_add h5 h4
      _ ≤ (16 + 3 * K) * q := by nlinarith
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hli : Continuous fun x => (l x)⁻¹ := hlc.inv₀ fun x => (S.l_pos x).ne'
    have hsq : ∀ {W : Pos d → Pos d}, ContDiff ℝ ∞ W → Continuous (F4.sqd l om W) := fun hW =>
      hoc.mul (((hW.continuous_fderiv (by simp)).norm.pow 2).add
        ((hli.pow 2).mul (hW.continuous.norm.pow 2)))
    have hG := hsq hZ
    have hG0 : ∀ x, 0 ≤ F4.sqd l om Z x := fun x => mul_nonneg (S.om_pos x).le (by positivity)
    have hGp : Geom.Invariant (F4.sqd l om Z) (.periodic ℓ) := fun k x => by
      simp only [F4.sqd, hop k x, hlp k x, hZp k x, F4.per_fderiv hZp k x]
    obtain ⟨h3, h4⟩ := F4.integral_flow_le hℓ F hVp hT0 hdetT hG hG0 hGp
    have h5 : ∀ y, F4.sqd l om (fun y => y - ψ T y) y ≤
        2 * C * ∫ t in (0 : ℝ)..T, F4.sqd l om Z (ψ t y) := fun y => by
      have := S.sq_le D F hG hq0 hq1 hT0 hT2 y
      rw [F4.sqd, hw, norm_sub_rev y]
      exact this
    have hI : 0 ≤ ∫ x in tcell d ℓ, F4.sqd l om Z x := integral_nonneg hG0
    calc _ ≤ ∫ y in tcell d ℓ, 2 * C * ∫ t in (0 : ℝ)..T, F4.sqd l om Z (ψ t y) :=
          setIntegral_mono (F4.intT (hsq TM.smooth)) (h3.const_mul _) h5
      _ = 2 * C * ∫ y in tcell d ℓ, ∫ t in (0 : ℝ)..T, F4.sqd l om Z (ψ t y) :=
          integral_const_mul _ _
      _ ≤ 2 * C * (2 * T * ∫ x in tcell d ℓ, F4.sqd l om Z x) := by gcongr
      _ ≤ 2 * C * (2 * 2 * ∫ x in tcell d ℓ, F4.sqd l om Z x) := by gcongr
      _ = 2 * C * (2 * 2) * ∫ x in tcell d ℓ, F4.sqd l om Z x := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (le_max_right _ _) hI

end NextOrder.OneTheorem.Upper
