module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Stub.D4
public import NextOrder.Stub.D6
public import NextOrder.Stub.K1

/-!
# Finite sets of potentials (node A21 of ASSEMBLY)

`Asm.net_lower`, `Asm.net_upper`: finitely many smooth periodic potentials are enough for the lower
and for the upper bound, for all `h`.  They follow from the finite net of DYNAMICS
(`Dyn.finite_net`), the Euler-Lagrange equation and the bounds of the functional.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

theorem SmoothPer.of_trial {Λ : ℝ} (h : IsTrial (.periodic Λ) W V) (hs : ContDiff ℝ ∞ V) :
    SmoothPer (latt Λ) V := ⟨hs, fun a x => h.invariant a x⟩

/-- A21, lower bound: finitely many potentials are enough for all `h`. -/
theorem Asm.net_lower (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (Pos d → ℝ), (∀ V ∈ s, SmoothPer (latt Λ) V) ∧ ∀ h, 0 < h →
      ∃ V ∈ s, mh (.periodic Λ) W h - ε ≤ functionalJ (.periodic Λ) W h V := by
  obtain ⟨κ, hκ⟩ := Op.exists_kernel
  set 𝒜 := orbitWeight (.periodic Λ) W with h𝒜
  have h0 : 0 ≤ 𝒜 := ENNReal.toReal_nonneg
  set S := √(𝒜 / 2 + 2) + √(𝒜 / 4) + √𝒜 with hS
  have hS0 : 0 < S := by positivity
  set δ := min 1 (2 * ε / S) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨N, hN, hnet⟩ := Dyn.finite_net hd hW hκ.mollifier hδ0
  refine ⟨N, fun V hV => .of_trial (hN V hV).1 (hN V hV).2, fun h hh => ?_⟩
  obtain ⟨V, hV, hmax⟩ := Dyn.exists_max_functionalJ hd hW h
  obtain ⟨V', hV', hd'⟩ := (hnet h hh).1 V hV hmax
  have ht := (hN V' hV').1
  refine ⟨V', hV', ?_⟩
  have hb := Dyn.functionalJ_bounds hd hW hV h
  have h1 : quadTerm (.periodic Λ) W V ≤ 𝒜 / 4 := by
    linarith [hb.1.trans (hmax 0 (Dyn.isTrial_zero _ _)), hb.2]
  have h2 : quadTerm (.periodic Λ) W V' ≤ 𝒜 / 2 + 2 := by
    have := Dyn.quadTerm_le_two hd hW hV ht
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le (min_le_left _ _)
    linarith
  have h3 : mh (.periodic Λ) W h = functionalJ (.periodic Λ) W h V := by
    obtain ⟨V₁, hV₁, e⟩ := (Dyn.isGreatest_mh hd hW h).1
    exact le_antisymm (e ▸ hmax V₁ hV₁) ((Dyn.isGreatest_mh hd hW h).2 ⟨V, hV, rfl⟩)
  have h4 := (abs_le.1 (Dyn.functionalJ_lipschitz hd hW ht hV h)).1
  have h5 : √(quadTerm (.periodic Λ) W (V' - V)) ≤ δ := Real.sqrt_le_iff.2 ⟨hδ0.le, hd'⟩
  have h6 : 1 / 2 * (√(quadTerm (.periodic Λ) W V') + √(quadTerm (.periodic Λ) W V) + √𝒜) *
      √(quadTerm (.periodic Λ) W (V' - V)) ≤ ε := by
    calc _ ≤ 1 / 2 * (√(𝒜 / 2 + 2) + √(𝒜 / 4) + √𝒜) * δ := by gcongr
      _ = 1 / 2 * S * δ := by rw [hS]
      _ ≤ 1 / 2 * S * (2 * ε / S) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  rw [h3]; linarith

/-- A21, upper bound.  `M` does not depend on `η`. -/
theorem Asm.net_upper (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) {κ : ℝ → ℝ}
    (hκ : IsKernel κ 1) :
    ∃ M : ℝ≥0, ∀ η, 0 < η → η ≤ 1 → ∃ L : ℝ≥0, ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      ∃ s : Finset (Pos d → ℝ), (∀ V ∈ s, SmoothPer (latt Λ) V ∧
        eLpNorm V 2 (volume.restrict (Geom.cell d (.periodic Λ))) ≤ M) ∧ ∀ h, 0 < h → ∃ V ∈ s,
          AEStronglyMeasurable (resid W (kscale κ η) h V)
            (volume.restrict (Geom.cell d (.periodic Λ))) ∧
          eLpNorm (resid W (kscale κ η) h V) 2 (volume.restrict (Geom.cell d (.periodic Λ))) ≤
            L * ε := by
  classical
  have hm := hκ.mollifier
  set 𝒜 := orbitWeight (.periodic Λ) W with h𝒜
  obtain ⟨c, hc⟩ := Dyn.eLpNorm_le_quadTerm hd hW
  refine ⟨c * Real.toNNReal √(𝒜 / 2 + 2), fun η hη hη1 => ?_⟩
  obtain ⟨L, hL⟩ := Dyn.resid_lipschitz hd hW hm hη
  refine ⟨L, fun ε hε hε1 => ?_⟩
  obtain ⟨N, hN, hnet⟩ := Dyn.finite_net hd hW hm (ε := ε) hε
  refine ⟨N.filter fun V => quadTerm (.periodic Λ) W V ≤ 𝒜 / 2 + 2, fun V hV => ?_, fun h hh => ?_⟩
  · obtain ⟨hV1, hV2⟩ := Finset.mem_filter.1 hV
    refine ⟨.of_trial (hN V hV1).1 (hN V hV1).2, (hc V (hN V hV1).1).trans ?_⟩
    rw [ENNReal.coe_mul]
    gcongr
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hV2)
  obtain ⟨V, hV, hmax⟩ := Dyn.exists_max_functionalJS hd hW hm hη h
  obtain ⟨V', hV', hd'⟩ := (hnet h hh).2 η hη hη1 V hV hmax
  have ht := (hN V' hV').1
  have hb := Dyn.functionalJS_bounds hd hW hm hη hV h
  have h1 : quadTerm (.periodic Λ) W V ≤ 𝒜 / 4 := by
    linarith [hb.1.trans (hmax 0 (Dyn.isTrial_zero _ _)), hb.2]
  have h2 : quadTerm (.periodic Λ) W V' ≤ 𝒜 / 2 + 2 := by
    have := Dyn.quadTerm_le_two hd hW hV ht
    have : (ε : ℝ) ^ 2 ≤ 1 := pow_le_one₀ ε.2 (by exact_mod_cast hε1)
    linarith
  refine ⟨V', Finset.mem_filter.2 ⟨hV', h2⟩, (hL h hh V' V ht hV).1, ?_⟩
  have h3 := (hL h hh V' V ht hV).2
  have h4 : eLpNorm (resid W (kscale κ η) h V') 2 (volume.restrict (Geom.cell d (.periodic Λ))) =
      eLpNorm (fun x => resid W (kscale κ η) h V' x - resid W (kscale κ η) h V x) 2
        (volume.restrict (Geom.cell d (.periodic Λ))) :=
    eLpNorm_congr_ae ((Dyn.resid_eq_zero hd hW hm hη h hV hmax).mono fun x hx => by
      simp only [hx, sub_zero])
  rw [h4]
  refine h3.trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨ε.2, hd'⟩)

end NextOrder
