/-
D69N formalization, the route to `WitnessHartree`: node A7, the commutator formula for
eigenfunctions.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.ResponsePropsAux

/-!
# Node A7: the commutator formula

Let `V` be a labelled Coulomb potential, `(-½Δ + V) f = e f` weakly, and `G` real, smooth, bounded
with bounded first derivatives.  Then `g = G f` is in `H¹` and

* `∂g/∂x_{j,a} = G ∂f/∂x_{j,a} + (∂G/∂x_{j,a}) f` almost everywhere, for *every* element `g` of
  `H¹` that is `G f` as a function (`H1Fun.grad_ae_of_smooth_mul`,
  `H1Fun.grad_ae_of_real_smooth_mul`; no bounds on `G` are needed);
* `form_V(g) - e ‖g‖² = ½ ∑_{j,a} ∫ |∂_{ja}G|² |f|²` (`A7_first`);
* `⟨φ, (-½Δ + V - e) g⟩ = ½ ∑_{j,a} ∫ (conj(∂_{ja}φ) f - conj(φ) ∂_{ja}f) ∂_{ja}G` for every test
  function `φ` (`A7_second`; the version for an arbitrary right side and an arbitrary real potential
  is `WeakEq.smooth_mul`).

The first identity is the equation tested with `G² f`: `ResponseProps.sform_mulR`, which rests on
the extension of the weak equation from test functions to `H¹` (node F3).  The second identity is
the equation tested with `G φ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {N : ℕ}

namespace A7

/-- A continuous function times a locally integrable function is locally integrable. -/
theorem locallyIntegrable_continuous_mul {χ f : Pos N → ℂ} (hχ : Continuous χ)
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun x => χ x * f x) volume := by
  rw [← locallyIntegrableOn_univ] at hf ⊢
  exact hf.continuousOn_mul hχ.continuousOn isOpen_univ.isLocallyClosed

/-- The partial derivatives of a smooth function are continuous. -/
theorem continuous_partialDeriv {χ : Pos N → ℂ} (hχ : ContDiff ℝ ∞ χ) (j : Fin N) (a : Fin 3) :
    Continuous (partialDeriv χ j a) :=
  (hχ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The partial derivatives of a real function are real. -/
theorem conj_partialDeriv_ofReal {G : Pos N → ℝ} (hG : Differentiable ℝ G) (j : Fin N) (a : Fin 3)
    (x : Pos N) : conj (partialDeriv (fun x => (G x : ℂ)) j a x)
      = partialDeriv (fun x => (G x : ℂ)) j a x := by
  rw [ResponseProps.partialDeriv_ofReal hG, Complex.conj_ofReal]

end A7

/-! ## The weak gradient of a product -/

/-- **The weak gradient of a product.**  If `f, g ∈ H¹`, `χ` is smooth and `g = χ f` almost
everywhere, then `∂g/∂x_{j,a} = χ ∂f/∂x_{j,a} + (∂χ/∂x_{j,a}) f` almost everywhere. -/
theorem H1Fun.grad_ae_of_smooth_mul {f g : H1Fun N} {χ : Pos N → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (h : g.ψ =ᵐ[volume] fun x => χ x * f.ψ x) (j : Fin N) (a : Fin 3) :
    g.grad j a =ᵐ[volume] fun x => χ x * f.grad j a x + partialDeriv χ j a x * f.ψ x := by
  have hf := f.ψ_memLp.locallyIntegrable one_le_two
  have hd := (f.grad_memLp j a).locallyIntegrable one_le_two
  exact (g.weak j a).ae_eq (((f.weak j a).smooth_mul χ hχ hf hd).congr_ae h.symm .rfl)
    ((g.grad_memLp j a).locallyIntegrable one_le_two)
    ((A7.locallyIntegrable_continuous_mul hχ.continuous hd).add
      (A7.locallyIntegrable_continuous_mul (A7.continuous_partialDeriv hχ j a) hf))

/-- **The weak gradient of `G f`, `G` real.**  If `f, g ∈ H¹`, `G` is real and smooth, and
`g = G f` almost everywhere, then `∂g/∂x_{j,a} = G ∂f/∂x_{j,a} + (∂G/∂x_{j,a}) f` almost
everywhere. -/
theorem H1Fun.grad_ae_of_real_smooth_mul {f g : H1Fun N} {G : Pos N → ℝ} (hG : ContDiff ℝ ∞ G)
    (h : g.ψ =ᵐ[volume] fun x => (G x : ℂ) * f.ψ x) (j : Fin N) (a : Fin 3) :
    g.grad j a =ᵐ[volume] fun x => (G x : ℂ) * f.grad j a x
      + partialDeriv (fun x => (G x : ℂ)) j a x * f.ψ x :=
  H1Fun.grad_ae_of_smooth_mul (χ := fun x => (G x : ℂ)) (Complex.ofRealCLM.contDiff.comp hG) h j a

/-! ## The second identity -/

/-- **Equation of a product.**  If `(-½Δ + V) f = F` weakly, `G` is real and smooth, and `g ∈ H¹`
is `G f`, then `(-½Δ + V) g = G F - ∇G·∇f - ½ (ΔG) f`, in the weak form
`½ ∑ ∫ conj(∂_{ja}φ) ∂_{ja}g + ∫ V conj(φ) g
  = ∫ conj(φ) G F + ½ ∑ ∫ (conj(∂_{ja}φ) f - conj(φ) ∂_{ja}f) ∂_{ja}G`. -/
theorem WeakEq.smooth_mul {V : Pos N → ℝ} {f g : H1Fun N} {F : Pos N → ℂ} (h : WeakEq V f F)
    {G : Pos N → ℝ} (hG : ContDiff ℝ ∞ G) (hg : g.ψ =ᵐ[volume] fun x => (G x : ℂ) * f.ψ x)
    {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    1 / 2 * (∑ j, ∑ a, ∫ x, conj (partialDeriv φ j a x) * g.grad j a x)
        + ∫ x, (V x : ℂ) * (conj (φ x) * g.ψ x) =
      (∫ x, conj (φ x) * ((G x : ℂ) * F x))
        + 1 / 2 * ∑ j, ∑ a, ∫ x, (conj (partialDeriv φ j a x) * f.ψ x
          - conj (φ x) * f.grad j a x) * partialDeriv (fun x => (G x : ℂ)) j a x := by
  have hd := hG.differentiable (n := ∞) (by simp)
  have hGc : ContDiff ℝ ∞ fun x => (G x : ℂ) := Complex.ofRealCLM.contDiff.comp hG
  have hGφ : IsTestFunction fun x => (G x : ℂ) * φ x := ⟨hGc.mul hφ.1, hφ.2.mul_left⟩
  have key := h _ hGφ
  have e1 : ∀ j a, ∫ x, conj (partialDeriv φ j a x) * g.grad j a x
      = (∫ x, conj (partialDeriv (fun x => (G x : ℂ) * φ x) j a x) * f.grad j a x)
        + ∫ x, (conj (partialDeriv φ j a x) * f.ψ x
          - conj (φ x) * f.grad j a x) * partialDeriv (fun x => (G x : ℂ)) j a x := fun j a => by
    have i1 := integrable_conj_mul (hφ.partialDeriv j a).memLp_two (g.grad_memLp j a)
    have i2 := integrable_conj_mul (hGφ.partialDeriv j a).memLp_two (f.grad_memLp j a)
    rw [← sub_eq_iff_eq_add', ← integral_sub i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [H1Fun.grad_ae_of_real_smooth_mul hG hg j a] with x hx
    rw [hx, partialDeriv_mul (hGc.differentiable (by simp) x) (hφ.1.differentiable (by simp) x),
      map_add, map_mul, map_mul, Complex.conj_ofReal, A7.conj_partialDeriv_ofReal hd]
    ring
  have e2 : ∫ x, (V x : ℂ) * (conj (φ x) * g.ψ x)
      = ∫ x, (V x : ℂ) * (conj ((G x : ℂ) * φ x) * f.ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, map_mul, Complex.conj_ofReal]
    ring
  have e3 : ∫ x, conj (φ x) * ((G x : ℂ) * F x) = ∫ x, conj ((G x : ℂ) * φ x) * F x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    ring
  simp only [e1, Finset.sum_add_distrib]
  rw [e2, e3, ← key]
  ring

/-- **A7, second identity**, for every `g ∈ H¹` that is `G f` as a function; bounds on `G` are not
needed. -/
theorem A7_second {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c e : ℝ} {f g : H1Fun N}
    (h : WeakEq (labPot C R c) f fun x => (e : ℂ) * f.ψ x) {G : Pos N → ℝ} (hG : ContDiff ℝ ∞ G)
    (hg : g.ψ =ᵐ[volume] fun x => (G x : ℂ) * f.ψ x) {φ : Pos N → ℂ} (hφ : IsTestFunction φ) :
    1 / 2 * (∑ j, ∑ a, ∫ x, conj (partialDeriv φ j a x) * g.grad j a x)
        + ∫ x, ((labPot C R c x - e : ℝ) : ℂ) * (conj (φ x) * g.ψ x) =
      1 / 2 * ∑ j, ∑ a, ∫ x, (conj (partialDeriv φ j a x) * f.ψ x - conj (φ x) * f.grad j a x)
        * partialDeriv (fun x => (G x : ℂ)) j a x := by
  have h1 := h.smooth_mul hG hg hφ
  have i1 := integrable_labPot_mul C R c hφ g
  have i2 := (integrable_conj_mul hφ.memLp_two g.ψ_memLp).const_mul (e : ℂ)
  have e1 : ∫ x, ((labPot C R c x - e : ℝ) : ℂ) * (conj (φ x) * g.ψ x)
      = (∫ x, (labPot C R c x : ℂ) * (conj (φ x) * g.ψ x))
        - ∫ x, (e : ℂ) * (conj (φ x) * g.ψ x) := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    push_cast
    ring
  have e2 : ∫ x, conj (φ x) * ((G x : ℂ) * ((e : ℂ) * f.ψ x))
      = ∫ x, (e : ℂ) * (conj (φ x) * g.ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
    ring
  rw [e2] at h1
  rw [e1]
  linear_combination h1

/-! ## The first identity -/

namespace A7

/-- The hypothesis on `G` in A7 in terms of `ResponseProps.IsMult`. -/
theorem isMult {G : Pos N → ℝ} (hG : ContDiff ℝ ∞ G)
    (hb : ∃ M, ∀ x, |G x| ≤ M ∧ ∀ j a, ‖partialDeriv (fun x => (G x : ℂ)) j a x‖ ≤ M) :
    ResponseProps.IsMult G where
  smooth := hG
  bdd := hb.imp fun _ hM x => (hM x).1
  bdd' := hb.imp fun M hM j a x => by
    have h := (hM x).2 j a
    rwa [ResponseProps.partialDeriv_ofReal (hG.differentiable (by simp)), Complex.norm_real] at h

/-- Two elements of `H¹` that agree almost everywhere have the same form and the same norm. -/
theorem sform_congr {V : Pos N → ℝ} {f g : H1Fun N} (h : f.ψ =ᵐ[volume] g.ψ) :
    sform V f = sform V g ∧ f.nSq = g.nSq := by
  have hd : ∀ j a, f.grad j a =ᵐ[volume] g.grad j a := fun j a =>
    (f.weak j a).ae_eq ((g.weak j a).congr_ae h.symm .rfl)
      ((f.grad_memLp j a).locallyIntegrable one_le_two)
      ((g.grad_memLp j a).locallyIntegrable one_le_two)
  have e1 : ∀ j a, ∫ x, ‖f.grad j a x‖ ^ 2 = ∫ x, ‖g.grad j a x‖ ^ 2 := fun j a =>
    integral_congr_ae (by filter_upwards [hd j a] with x hx; rw [hx])
  have e2 : ∫ x, V x * ‖f.ψ x‖ ^ 2 = ∫ x, V x * ‖g.ψ x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  refine ⟨by simp only [sform, e1, e2], ?_⟩
  exact integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

end A7

/-- **A7, first identity**, for every `g ∈ H¹` that is `G f` as a function. -/
theorem A7_first {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c e : ℝ} {f g : H1Fun N}
    (h : WeakEq (labPot C R c) f fun x => (e : ℂ) * f.ψ x) {G : Pos N → ℝ} (hG : ContDiff ℝ ∞ G)
    (hb : ∃ M, ∀ x, |G x| ≤ M ∧ ∀ j a, ‖partialDeriv (fun x => (G x : ℂ)) j a x‖ ≤ M)
    (hg : g.ψ =ᵐ[volume] fun x => (G x : ℂ) * f.ψ x) :
    sform (labPot C R c) g - e * g.nSq =
      1 / 2 * ∑ j, ∑ a, ∫ x, ‖partialDeriv (fun x => (G x : ℂ)) j a x‖ ^ 2 * ‖f.ψ x‖ ^ 2 := by
  have hm := A7.isMult hG hb
  obtain ⟨h1, h2⟩ := A7.sform_congr (V := labPot C R c) (g := ResponseProps.mulR hm f) hg
  have e1 : (∫ x, conj ((G x : ℂ) * f.ψ x) * ((G x : ℂ) * ((e : ℂ) * f.ψ x))).re
      = e * (ResponseProps.mulR hm f).nSq := by
    rw [H1Fun.nSq, ← integral_const_mul, ← Complex.ofReal_re (∫ x, _), ← integral_complex_ofReal]
    refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
    have h3 := conj_mul_self_eq ((G x : ℂ) * f.ψ x)
    simp only [ResponseProps.mulR]
    push_cast at h3 ⊢
    rw [← h3]
    ring
  rw [h1, h2, ResponseProps.sform_mulR (f.ψ_memLp.const_mul (e : ℂ)) h hm, e1]
  simp only [ResponseProps.partialDeriv_ofReal (hG.differentiable (by simp)), Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  ring

/-! ## The node -/

/-- **A7, commutator.**  Let `V` be a labelled Coulomb potential, `(-½Δ + V) f = e f` weakly, and
`G` real, smooth, bounded with bounded first derivatives.  Then `g = G f ∈ H¹`,
`form_V(g) - e ‖g‖² = ½ ∑_{j,a} ∫ |∂_{ja}G|² |f|²`, and for test functions `φ`
`⟨φ, (-½Δ + V - e) g⟩ = ½ ∑_{j,a} ∫ (conj(∂_{ja}φ) f - conj(φ) ∂_{ja}f) ∂_{ja}G`. -/
theorem A7_Commutator_holds : A7_Commutator := fun _ _ _ _ _ f h _ hG hb =>
  ⟨ResponseProps.mulR (A7.isMult hG hb) f, fun _ => rfl, A7_first h hG hb .rfl,
    fun _ hφ => A7_second h hG .rfl hφ⟩

end D69N
