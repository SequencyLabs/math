import Results.Wall.Lift.Drift

/-! Package A38: the remote operators `γ Σ_{i ≠ j} M_i` on functions of `(x, c, y)`.

The operator is `γ M` applied to every fibre `(x, c)` (on the antisymmetric part of `L²(dy)`):
`Lift/Curry.lean` and `Lift/Fibre.lean` construct it, `Lift/Remote.lean` proves that it commutes
with blind multipliers, integral operators in `x` and motions, `Lift/Skew.lean` and
`Lift/Drift.lean` prove that it commutes with `2 X · ∇ + div X`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open LiftAux

/-- There is a remote operator on `L²(x, c, y)` that acts on every fibre as `γ Σ_{i ≠ j} M_i`. -/
theorem exists_lift {ρ : ℝ} (hρ : 0 < ρ) (W : Wins ρ) (j : Fin W.m) (hj : W.p j = 0) (γ : ℝ)
    (r n : ℕ) : ∃ 𝔇 : ZL r n →L[ℂ] ZL r n, Remote ρ 𝔇 ∧
      ∀ a : ZL r n, TailAnti (fun l => (a l : Pos (n + 2) → ℂ)) → ∀ (i : Fin r) (σ₁ σ₂ : Fin 2),
        ∀ᵐ p : E3 × E3, ∃ b : Sec n,
          (∀ s, ∀ᵐ y, wf b s y
            = a (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y))) ∧
          ∀ s, ∀ᵐ y, 𝔇 a (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y))
            = (γ : ℂ) * wf (W.rem j n b) s y := by
  have hM : Far ρ (W.rem j n) := far_rem hρ W j hj
  refine ⟨amp (fibT γ (W.rem j n)), ?_, ?_⟩
  · refine ⟨isSelfAdjoint_amp _ (isSelfAdjoint_fibT γ hM.sa), ?_, ?_, ?_, ?_⟩
    · exact fun F hF hC hB a b ha hb l => comm_mul_blind γ hM F hF hC hB a b ha hb l
    · exact fun θ θ' hθ hθ' a b _ hb l => comm_int _ hθ hθ' a b hb l
    · intro m₀ m hm₀ hm a b ha hb l
      have hg : QuasiMeasurePreserving (fun p : E3 × E3 => (p.1, m₀ p.2)) volume volume :=
        (QuasiMeasurePreserving.id (volume : Measure E3)).prodMap (qmp_motion hm₀)
      have e : ∀ z : Pos (n + 2), zmap (fun p : E3 × E3 => (p.1, m₀ p.2)) m z = zmove m₀ m z := by
        intro z
        obtain ⟨⟨p, y⟩, rfl⟩ := (splitE n).surjective z
        rw [zmap_splitE, splitE_apply, splitE_apply]
        rfl
      have h := comm_zmap hρ γ hM hg hm a b ha (fun l => by simpa only [e] using hb l) l
      simpa only [e] using h
    · intro X hX u hu a b ha hb
      exact comm_drift_amp hρ γ hM X hX u hu a b ha hb
  · intro a ha i σ₁ σ₂
    set k : Fin r × Fin 2 × Fin 2 := (i, σ₁, σ₂) with hk
    filter_upwards [ae_secL_mem a ha k, ae_rep a k, ae_secL_amp (fibT γ (W.rem j n)) a k,
      ae_rep (amp (fibT γ (W.rem j n)) a) k] with p h1 h2 h3 h4
    set b : Sec n := ⟨secL a k p, h1⟩ with hb
    refine ⟨b, fun s => ?_, fun s => ?_⟩
    · filter_upwards [h2 s] with y hy
      rw [splitE_apply] at hy
      exact hy
    · have e : secL (amp (fibT γ (W.rem j n)) a) k p
          = (γ : ℂ) • ((W.rem j n b : Sec n) : L2Spin n) := h3.trans (fibT_coe γ _ b)
      have h5 := h4 s
      rw [e, PiLp.smul_apply] at h5
      filter_upwards [h5, Lp.coeFn_smul (γ : ℂ) (((W.rem j n b : Sec n) : L2Spin n) s)]
        with y u v
      rw [splitE_apply] at u
      exact u.symm.trans v

end Results.Wall
