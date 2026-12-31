/-
D69N formalization, route node H6 (`H6_Responses`): the explicit responses
`(h + ½)[(α + β r) H φ] = [ℓα/r + (ℓ+1)β(1 - 1/r)] H φ` for `H` a harmonic homogeneous polynomial
of degree `ℓ ∈ {0, 1, 2}`.
-/
module

public import D69N.Route.ResponsesAuxBase
public import D69N.Route.ResponsesAuxExcise
public import D69N.Route.ResponsesAuxDiv
public import D69N.Route.ResponsesAuxHarm

/-!
# H6: explicit responses

For `H` a harmonic homogeneous polynomial of degree `ℓ ∈ {0, 1, 2}` (a constant, `p·z`, or
`z·Mz` with `M` symmetric and traceless), the function `(α + β r) H φ` (with `φ(z) = π^{-1/2}
e^{-r}`, `r = |z|`) is in `H¹(ℝ³)` and satisfies, weakly,

  `(h + ½)[(α + β r) H φ] = [ℓα/r + (ℓ+1)β(1 - 1/r)] H φ`,    `h = -½Δ - 1/r`.

The proof (files `ResponsesAux*.lean`):

* `ResponsesAuxBase`: `H¹` membership, with the weak gradient `respGrad` (Rademacher for
  `r e^{-r}`).
* `ResponsesAuxHarm`: the three cases of `H` (`HarmData`: Euler relation, `ΔH = 0`, growth).
* `ResponsesAuxDiv`: off the origin, the classical divergence of `respGrad` is
  `H (w' + (2ℓ+2) w/r)`, and the pointwise equation `-½ Δu + (-1/r + ½) u = G` holds.
* `ResponsesAuxExcise`: cutting out a small ball (boundary term `O(ε²)`) turns the classical
  divergence into the weak one, `∑_b ∫ g_b ∂_bψ = -∫ (div g) ψ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

/-! ## Test functions and conjugation -/

private theorem isTestFunction_conj {φ : Pos 1 → ℂ} (hφ : IsTestFunction φ) :
    IsTestFunction fun x => conj (φ x) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ.1, hφ.2.comp_left (map_zero _)⟩

private theorem partialDeriv_conj' {φ : Pos 1 → ℂ} (hφ : IsTestFunction φ) (a : Fin 3)
    (x : Pos 1) : partialDeriv (fun x => conj (φ x)) 0 a x = conj (partialDeriv φ 0 a x) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := φ x)).comp x
    (hφ.1.differentiable (by simp) x).hasFDerivAt
  have e : (fun x => conj (φ x)) = Complex.conjCLE.toContinuousLinearMap ∘ φ := rfl
  rw [partialDeriv, e, h.fderiv]
  rfl

/-! ## Membership in `H¹` -/

theorem exists_resp_of_harm {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) (α β : ℝ) :
    ∃ f : H1Fun 1, f.ψ = resp H α β ∧ ∀ b, f.grad 0 b = respGrad H α β b := by
  obtain ⟨C, d, hC, hH, hH'⟩ := hD.bound
  have hev : ContDiff ℝ ∞ (fun x : Pos 1 => x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0).contDiff
  refine exists_h1Fun_resp (d := d) α β (Complex.ofRealCLM.contDiff.comp (hD.smooth.comp hev)) hC
    (fun x => ?_) (fun b x => ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact hH (x 0)
  · rw [partialDeriv_comp_eval b x (hD.smooth.differentiable (by simp) _), Complex.norm_real,
      Real.norm_eq_abs]
    exact hH' b (x 0)

/-! ## The weak equation -/

theorem weakEq_resp {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) (α β : ℝ) (f : H1Fun 1)
    (hψ : f.ψ = resp H α β) (hg : ∀ b, f.grad 0 b = respGrad H α β b) :
    WeakEq (fun x => atomPot x + 1 / 2) f fun x =>
      (((l * α / ‖x 0‖ + (l + 1) * β * (1 - 1 / ‖x 0‖)) * H (x 0) * hyd (x 0) : ℝ) : ℂ) := by
  intro φ hφ
  have hψt := isTestFunction_conj hφ
  have hHd : Differentiable ℝ H := hD.smooth.differentiable (by simp)
  have hgb : ∀ b, f.grad 0 b = fun x => ((gradComp H α β b (x 0) : ℝ) : ℂ) := fun b => by
    rw [hg b]; exact funext fun x => respGrad_eq hHd α β b x
  obtain ⟨KL, mL, hKL⟩ := norm_Ldr_le hD α β
  obtain ⟨KG, mG, hKG⟩ := norm_Gr_le hD α β
  obtain ⟨M, hM⟩ := norm_respGrad_le hD α β
  have hmeasL : Measurable fun x : Pos 1 => ((Ldr H l α β (x 0) : ℝ) : ℂ) := by
    have : Measurable fun x : Pos 1 => Ldr H l α β (x 0) := by
      unfold Ldr w1r wr
      have := hD.smooth.continuous.measurable
      fun_prop
    exact Complex.measurable_ofReal.comp this
  have hmeasG : Measurable fun x : Pos 1 => ((Gr H l α β (x 0) : ℝ) : ℂ) := by
    have : Measurable fun x : Pos 1 => Gr H l α β (x 0) := by
      unfold Gr hyd
      have := hD.smooth.continuous.measurable
      fun_prop
    exact Complex.measurable_ofReal.comp this
  have hdiv := weak_divergence_of_excised
    (g := fun b x => ((gradComp H α β b (x 0) : ℝ) : ℂ))
    (Ld := fun x => ((Ldr H l α β (x 0) : ℝ) : ℂ))
    (fun b => by
      have := ((f.grad_memLp 0 b).locallyIntegrable one_le_two)
      rwa [hgb b] at this)
    ((integrable_of_dom hmeasL.aestronglyMeasurable hKL).locallyIntegrable)
    ⟨M, fun b x hx => by
      have := hM b x hx
      rwa [respGrad_eq hHd α β b x] at this⟩
    (fun b x hx => by
      have := contDiffAt_respGrad hD.smooth α β b hx
      have e : respGrad H α β b = fun x : Pos 1 => ((gradComp H α β b (x 0) : ℝ) : ℂ) :=
        funext fun x => respGrad_eq hHd α β b x
      rwa [e] at this)
    (fun x hx => by
      have hd : ∀ b, DifferentiableAt ℝ (gradComp H α β b) (x 0) := fun b =>
        (contDiffAt_gradComp hD.smooth α β b hx).differentiableAt (by simp)
      simp only [partialDeriv_comp_eval _ x (hd _)]
      rw [← Complex.ofReal_sum, sum_pd3_gradComp hD α β hx]
      rfl)
    hψt
  -- the left side
  have h1 : ∑ j : Fin 1, ∑ a : Fin 3, ∫ x : Pos 1, conj (partialDeriv φ j a x) * f.grad j a x
      = -∫ x : Pos 1, ((Ldr H l α β (x 0) : ℝ) : ℂ) * conj (φ x) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [← hdiv]
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hgb a, partialDeriv_conj' hφ a x, mul_comm]
  rw [h1]
  -- the right side
  have iL : Integrable fun x : Pos 1 => conj (φ x) * ((Ldr H l α β (x 0) : ℝ) : ℂ) :=
    integrable_mul_of_dom hmeasL.aestronglyMeasurable hKL hψt.1.continuous hψt.2
  have iG : Integrable fun x : Pos 1 => conj (φ x) * ((Gr H l α β (x 0) : ℝ) : ℂ) :=
    integrable_mul_of_dom hmeasG.aestronglyMeasurable hKG hψt.1.continuous hψt.2
  have hpt : ∀ᵐ x : Pos 1 ∂volume, conj (φ x) * ((Gr H l α β (x 0) : ℝ) : ℂ)
      = -(1 / 2) * (conj (φ x) * ((Ldr H l α β (x 0) : ℝ) : ℂ))
        + ((atomPot x + 1 / 2 : ℝ) : ℂ) * (conj (φ x) * f.ψ x) := by
    filter_upwards [compl_mem_ae_iff.2 (volume_electron_at 1 0 0)] with x hx
    have hx0 : x 0 ≠ 0 := by simpa using hx
    have := local_identity H l α β hx0
    rw [hψ, resp_eq_real, ← this]
    simp only [atomPot]
    push_cast
    ring
  have iV : Integrable fun x : Pos 1 =>
      ((atomPot x + 1 / 2 : ℝ) : ℂ) * (conj (φ x) * f.ψ x) := by
    refine (iG.sub (iL.const_mul (-(1 / 2 : ℂ)))).congr ?_
    filter_upwards [hpt] with x hx
    simp only [Pi.sub_apply]
    rw [hx]; ring
  have e2 : ∫ x : Pos 1, conj (φ x) * ((Gr H l α β (x 0) : ℝ) : ℂ)
      = -(1 / 2 : ℂ) * (∫ x : Pos 1, conj (φ x) * ((Ldr H l α β (x 0) : ℝ) : ℂ))
        + ∫ x : Pos 1, ((atomPot x + 1 / 2 : ℝ) : ℂ) * (conj (φ x) * f.ψ x) := by
    calc ∫ x : Pos 1, conj (φ x) * ((Gr H l α β (x 0) : ℝ) : ℂ)
        = ∫ x : Pos 1, (-(1 / 2 : ℂ) * (conj (φ x) * ((Ldr H l α β (x 0) : ℝ) : ℂ))
          + ((atomPot x + 1 / 2 : ℝ) : ℂ) * (conj (φ x) * f.ψ x)) := integral_congr_ae hpt
      _ = (∫ x : Pos 1, -(1 / 2 : ℂ) * (conj (φ x) * ((Ldr H l α β (x 0) : ℝ) : ℂ)))
          + ∫ x : Pos 1, ((atomPot x + 1 / 2 : ℝ) : ℂ) * (conj (φ x) * f.ψ x) :=
          integral_add (iL.const_mul _) iV
      _ = _ := by rw [integral_const_mul]
  show (1 / 2 * -(∫ x : Pos 1, ((Ldr H l α β (x 0) : ℝ) : ℂ) * conj (φ x)))
      + (∫ x : Pos 1, ((atomPot x + 1 / 2 : ℝ) : ℂ) * (conj (φ x) * f.ψ x))
      = ∫ x : Pos 1, conj (φ x) * ((Gr H l α β (x 0) : ℝ) : ℂ)
  rw [e2]
  have e3 : ∫ x : Pos 1, ((Ldr H l α β (x 0) : ℝ) : ℂ) * conj (φ x)
      = ∫ x : Pos 1, conj (φ x) * ((Ldr H l α β (x 0) : ℝ) : ℂ) :=
    integral_congr_ae (.of_forall fun x => mul_comm _ _)
  rw [e3]
  ring

/-! ## The theorem -/

theorem H6_of_harm {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) (α β : ℝ) :
    ∃ f : H1Fun 1, f.ψ = resp H α β ∧
      WeakEq (fun x => atomPot x + 1 / 2) f fun x =>
        (((l * α / ‖x 0‖ + (l + 1) * β * (1 - 1 / ‖x 0‖)) * H (x 0) * hyd (x 0) : ℝ) : ℂ) := by
  obtain ⟨f, hψ, hg⟩ := exists_resp_of_harm hD α β
  exact ⟨f, hψ, weakEq_resp hD α β f hψ hg⟩

/-- **H6, explicit responses.**  For `H` a harmonic homogeneous polynomial of degree `ℓ ∈ {0, 1, 2}`
(a constant, `p·z`, or `z·Mz` with `M` symmetric and traceless), `(α + β r) H φ` is in `H¹(ℝ³)` and
`(h + ½)[(α + β r) H φ] = [ℓα/r + (ℓ+1)β(1 - 1/r)] H φ` weakly, with `h = -½Δ - 1/r`. -/
theorem H6_Responses_holds : H6_Responses := by
  intro α β l H hH
  rcases hH with ⟨rfl, c, hc⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, M, hs, ht, hq⟩
  · obtain rfl : H = fun _ => c := funext hc
    exact H6_of_harm (harmData_const c) α β
  · obtain rfl : H = fun z => inner ℝ p z := funext hp
    exact H6_of_harm (harmData_linear p) α β
  · obtain rfl : H = fun z => ∑ i, ∑ j, M i j * z i * z j := funext hq
    exact H6_of_harm (harmData_quad M hs ht) α β

end D69N
