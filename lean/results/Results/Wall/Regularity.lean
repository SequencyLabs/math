import Results.Wall.Regularity.Approx
import Results.Wall.Regularity.Sit
import Results.Wall.Regularity.ZPot

/-! Package A37: `H²` regularity of the state, and the products shared by later packages. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- `Δu = g` in the sense of distributions with `u, g ∈ L²` implies `u ∈ H²`. -/
theorem h2_of_laplace {m : ℕ} {u g : Pos m → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ φ : Pos m → ℂ, IsTestFunction φ →
      ∫ x, u x * ∑ j, ∑ a, partialDeriv (partialDeriv φ j a) j a x = ∫ x, g x * φ x) :
    ∃ H : H2Fun m, H.u = u ∧ ∀ᵐ x, ∑ j, ∑ a, H.dd j a j a x = g x :=
  Reg.h2_of_lap hu hg h

/-- Test functions are dense in `H²`, with control of the support. -/
theorem h2_approx {m : ℕ} (H : H2Fun m) {ε : ℝ} (hε : 0 < ε) : ∃ φ : Pos m → ℂ, IsTestFunction φ ∧
    (∫ x, ‖φ x - H.u x‖ ^ 2) ≤ ε ∧ (∀ j a, (∫ x, ‖partialDeriv φ j a x - H.d j a x‖ ^ 2) ≤ ε) ∧
    (∀ j a k b, (∫ x, ‖partialDeriv (partialDeriv φ j a) k b x - H.dd j a k b x‖ ^ 2) ≤ ε) ∧
    tsupport φ ⊆ Metric.cthickening ε (Function.support H.u) :=
  Reg.h2_dense H hε

/-- The state of the situation is in `H²` and solves `(H' - E')ψ = ζ` almost everywhere. -/
theorem sit_h2 {P : Par} (S : Sit P) (a : Fin S.r) (s : Spin (S.n + 2)) :
    ∃ H : H2Fun (S.n + 2), H.u = (S.ψ a).ψ s ∧ (∀ j b, H.d j b = (S.ψ a).grad j b s) ∧
      ∀ᵐ x, -(1 / 2 : ℂ) * (∑ j, ∑ b, H.dd j b j b x)
          + (coulomb S.mol (S.n + 2) x : ℂ) * (S.ψ a).ψ s x
          + (S.γ : ℂ) * wf (S.W.tot (S.n + 2) (S.ψ a).toL2) s x
        = (S.E : ℂ) * (S.ψ a).ψ s x + (S.ζ a).ψ s x :=
  Reg.sit_h2_aux S a s

/-- A `ZState` times a bounded function of `x` and a smooth function that is symmetric in the
spectators. -/
theorem ZState.exists_mul {r n : ℕ} (w : ZState r n) {θ : E3 → ℂ} (hθ : Measurable θ) {C : ℝ}
    (hC : ∀ x, ‖θ x‖ ≤ C) {F : Pos (n + 2) → ℝ} (hF : SmoothBdd F)
    (hs : ∀ (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)), F (z ∘ liftP π) = F z) :
    ∃ v : ZState r n, (∀ l z, v.w l z = θ (z 0) * ((F z : ℂ) * w.w l z)) ∧
      ∀ j a l z, v.g j a l z
        = θ (z 0) * ((F z : ℂ) * w.g j a l z + (pd F j.succ a z : ℂ) * w.w l z) :=
  by
  obtain ⟨B, hB⟩ := Reg.bdd_of_smoothBdd hF
  obtain ⟨B₁, hB₁⟩ := Reg.bdd_pd hF
  have hθ0 : Measurable fun z : Pos (n + 2) => θ (z 0) := hθ.comp (measurable_pi_apply 0)
  have m1 : ∀ {f : Pos (n + 2) → ℂ}, MemLp f 2 volume →
      MemLp (fun z => (F z : ℂ) * f z) 2 volume := fun hf =>
    Reg.memLp_real_mul hF.1.continuous hB hf
  have m2 : ∀ {f : Pos (n + 2) → ℂ}, MemLp f 2 volume →
      MemLp (fun z => θ (z 0) * f z) 2 volume := fun hf =>
    Reg.memLp_bdd_mul hθ0.aestronglyMeasurable (fun z => hC _) hf
  have m3 : ∀ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n), MemLp
      (fun z => (F z : ℂ) * w.g j a l z + (pd F j.succ a z : ℂ) * w.w l z) 2 volume :=
    fun j a l => (m1 (w.g_memLp j a l)).add (Reg.memLp_real_mul
      (Reg.contDiff_pd hF.1 j.succ a).continuous (hB₁ j.succ a) (w.w_memLp l))
  refine ⟨{ w := fun l z => θ (z 0) * ((F z : ℂ) * w.w l z)
            g := fun j a l z => θ (z 0)
              * ((F z : ℂ) * w.g j a l z + (pd F j.succ a z : ℂ) * w.w l z)
            w_memLp := fun l => m2 (m1 (w.w_memLp l))
            g_memLp := fun j a l => m2 (m3 j a l)
            weak := fun j a l => Reg.weak_first (m1 (w.w_memLp l)) (m3 j a l)
              (Reg.weak_mul hF.1 (w.w_memLp l) (w.g_memLp j a l) (w.weak j a l)) hθ hC
            anti := ?_ }, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  intro π a s
  filter_upwards [w.anti π a s] with z hz
  have e0 : (z ∘ liftP π) 0 = z 0 := rfl
  simp only [e0, hs π z, hz]
  ring

/-- A smooth function times an `H²` function. -/
theorem H2Fun.exists_mul {m : ℕ} (W : H2Fun m) {F : Pos m → ℝ} (hF : SmoothBdd F) :
    ∃ V : H2Fun m, (∀ z, V.u z = (F z : ℂ) * W.u z) ∧
      (∀ j a z, V.d j a z = (F z : ℂ) * W.d j a z + (pd F j a z : ℂ) * W.u z) ∧
      ∀ j a k b z, V.dd j a k b z = (F z : ℂ) * W.dd j a k b z + (pd F k b z : ℂ) * W.d j a z
        + (pd F j a z : ℂ) * W.d k b z + (pd (pd F j a) k b z : ℂ) * W.u z :=
  ⟨Reg.mulH2 W F hF, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- The potential energy of a `ZState` converges, for every measurable parameter map `T`. -/
theorem zpot_integrable (mol : Molecule) (E : ℝ) {T : E3 → E3} (hT : Measurable T) {r n : ℕ}
    (w : ZState r n) (l : Lab r n) :
    Integrable fun z => zpot mol E (T (z 0)) (z 1) (spec z) * ‖w.w l z‖ ^ 2 :=
  Reg.zpot_int mol E hT w l

end Results.Wall
