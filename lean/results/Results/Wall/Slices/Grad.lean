import Results.Wall.Slices.Cons
import Results.Wall.Slices.Uncurry

/-! Package A6: the gradient in the first electron as a field, and the converse. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin HasWeakPartial IsTestFunction)

noncomputable section

namespace Results.Wall.SlicesAux

open Results.Wall.FieldsAux (sect coeFn_sect ae_memLp_sect memLp_sect)

variable {n : ℕ}

/-- The product of two `L²` functions, one of them with values in a space, is integrable. -/
theorem integrable_smul_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : α → ℂ} {g : α → E} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x • g x) μ :=
  (MemLp.integrable_mul (p := 2) (q := 2) hf.norm hg.norm).mono'
    (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => (norm_smul (f x) (g x)).le)

/-! ### Pairing with a function -/

/-- `v ↦ ∫ φ(y) v(y, s) dy`. -/
def pair (s : Spin n) {φ : Pos n → ℂ} (hφ : MemLp (fun y => conj (φ y)) 2 volume) :
    Sec n →L[ℂ] ℂ :=
  (innerSL ℂ (hφ.toLp _)) ∘L
    (PiLp.proj 2 (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s) ∘L
    (AntisymL2 n).subtypeL

/-- `pair` as an integral. -/
theorem pair_apply (s : Spin n) {φ : Pos n → ℂ} (hφ : MemLp (fun y => conj (φ y)) 2 volume)
    (v : Sec n) : pair s hφ v = ∫ y, φ y * wf v s y := by
  have h := integral_mul_eq_inner (κ := volume) (f := φ) (u := wf v s) hφ (Lp.memLp _)
  have e : (Lp.memLp ((v : L2Spin n) s)).toLp (wf v s) = (v : L2Spin n) s := Lp.toLp_coeFn _ _
  rw [e] at h
  exact h.symm

/-- Real test functions separate the vectors of `Sec n`. -/
theorem sec_ext_pair {v w : Sec n}
    (h : ∀ (s : Spin n) (r : Pos n → ℝ), ContDiff ℝ ∞ r → HasCompactSupport r →
      ∫ y, (r y : ℂ) * wf v s y = ∫ y, (r y : ℂ) * wf w s y) : v = w := by
  refine Subtype.ext (PiLp.ext fun s => Lp.ext ?_)
  have hv : MemLp (wf v s) 2 volume := Lp.memLp _
  have hw : MemLp (wf w s) 2 volume := Lp.memLp _
  have h0 : ∀ᵐ y, wf v s y - wf w s y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hv.sub hw).locallyIntegrable one_le_two) fun r e1 e2 => ?_
    have s1 : ContDiff ℝ ∞ fun y => (r y : ℂ) := Complex.ofRealCLM.contDiff.comp e1
    have s2 : HasCompactSupport fun y => (r y : ℂ) := e2.comp_left Complex.ofReal_zero
    have m := memLp_testFn (μ := volume) s1 s2
    have i1 : Integrable (fun y => (r y : ℂ) * wf v s y) := m.integrable_mul hv
    have i2 : Integrable (fun y => (r y : ℂ) * wf w s y) := m.integrable_mul hw
    simp only [Complex.real_smul, mul_sub]
    rw [integral_sub i1 i2, h s r e1 e2, sub_self]
  filter_upwards [h0] with y hy
  exact sub_eq_zero.1 hy

/-- Fubini for a product with a tensor, first electron first. -/
theorem integral_eL_tensor {F : Pos (n + 1) → ℂ} (hF : MemLp F 2 volume) {g : E3 → ℂ}
    (hg : MemLp g 2 volume) {φ : Pos n → ℂ} (hφ : MemLp φ 2 volume) :
    ∫ z, F (eL n z) * (g z.1 * φ z.2) ∂(volume.prod volume)
      = ∫ x, g x * ∫ y, φ y * F (Fin.cons x y) := by
  have hm : AEStronglyMeasurable (fun z : E3 × Pos n => g z.1 * φ z.2) (volume.prod volume) :=
    hg.aestronglyMeasurable.comp_fst.mul hφ.aestronglyMeasurable.comp_snd
  have ht : MemLp (fun z : E3 × Pos n => g z.1 * φ z.2) 2 (volume.prod volume) := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp only [norm_mul, mul_pow]
    exact ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).mul_prod
      ((memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).1 hφ)
  have hF' : MemLp (fun z => F (eL n z)) 2 (volume.prod volume) :=
    hF.comp_measurePreserving (mp_eL n)
  have i : Integrable (fun z => F (eL n z) * (g z.1 * φ z.2)) (volume.prod volume) :=
    MemLp.integrable_mul (p := 2) (q := 2) hF' ht
  rw [integral_prod _ i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [eL_apply]
  ring

/-- The derivative of a real function seen as a complex one. -/
theorem fderiv_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (x v : E) :
    fderiv ℝ (fun x => (r x : ℂ)) x v = ((fderiv ℝ r x v : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun x => (r x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ r x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hr.differentiable (by simp) x).hasFDerivAt)
  rw [h.fderiv]
  rfl

/-! ### The gradient field of a state -/

/-- The gradient in the first electron of a state, as a field with values in `Sec n`. -/
theorem exists_grad_field (Φ : H1State (n + 1)) (a : Fin 3) (σ : Fin 2) :
    ∃ G : E3 → Sec n, MemLp G 2 volume ∧
      ∀ᵐ x : E3, ∀ s, ∀ᵐ y : Pos n,
        wf (G x) s y = rt n * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y) := by
  set g : Spin n → E3 × Pos n → ℂ := fun s z => Φ.grad 0 a (Fin.cons σ s) (eL n z) with hg
  have hgm : ∀ s, MemLp (g s) 2 (volume.prod volume) := fun s =>
    (Φ.grad_memLp 0 a _).comp_measurePreserving (mp_eL n)
  set V : E3 → L2Spin n := fun x => WithLp.toLp 2 fun s => rt n • sect volume (g s) x with hV
  have hVm : MemLp V 2 volume :=
    memLp_piLp_iff.2 fun s => (memLp_sect (hgm s)).1.const_smul (rt n)
  set P : L2Spin n →L[ℂ] Sec n := (AntisymL2 n).orthogonalProjectionOnto with hP
  refine ⟨fun x => P (V x), P.comp_memLp' hVm, ?_⟩
  have hsec : ∀ᵐ x : E3, ∀ s, MemLp (fun y => g s (x, y)) 2 volume :=
    ae_all_iff.2 fun s => ae_memLp_sect (hgm s)
  have hanti : ∀ᵐ x : E3, ∀ (π : Equiv.Perm (Fin n)) (s : Spin n), ∀ᵐ y : Pos n,
      Φ.grad 0 a (Fin.cons σ (s ∘ π)) (Fin.cons x (y ∘ π))
        = ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y) := by
    refine ae_all_iff.2 fun π => ae_all_iff.2 fun s => ?_
    set π' : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, π) with hπ'
    have e : ∀ {α : Type} (b : α) (f : Fin n → α), (Fin.cons b (f ∘ π) : Fin (n + 1) → α)
        = (Fin.cons b f : Fin (n + 1) → α) ∘ π' := by
      intro α b f
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [hπ']
      · simp [hπ']
    have h0 : π' 0 = 0 := by simp [hπ']
    have hs : Equiv.Perm.sign π' = Equiv.Perm.sign π := by
      rw [hπ', Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul]
    have h := grad_perm Φ π' 0 a (Fin.cons σ s)
    rw [h0, hs] at h
    filter_upwards [ae_ae_cons h] with x hx
    filter_upwards [hx] with y hy
    rw [e σ s, e x y]
    exact hy
  filter_upwards [hsec, hanti] with x h1 h2
  have hv : ∀ s, ∀ᵐ y : Pos n, (V x s : Pos n → ℂ) y
      = rt n * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y) := by
    intro s
    filter_upwards [Lp.coeFn_smul (rt n) (sect volume (g s) x), coeFn_sect (h1 s)] with y c d
    change ((rt n • sect volume (g s) x : Lp ℂ 2 (volume : Measure (Pos n))) : Pos n → ℂ) y = _
    rw [c, Pi.smul_apply, d, smul_eq_mul]
    rfl
  have mem : V x ∈ AntisymL2 n := by
    intro π s
    filter_upwards [(mp_permL π).quasiMeasurePreserving.ae (hv (s ∘ π)), hv s, h2 π s]
      with y c d e
    rw [permL_apply] at c
    rw [c, d, e]
    ring
  have hPx : P (V x) = ⟨V x, mem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := AntisymL2 n) ⟨V x, mem⟩
  intro s
  rw [hPx]
  exact hv s

/-- The field of gradients is the weak derivative of the field of the state. -/
theorem weak_grad_field (Φ : H1State (n + 1)) (a : Fin 3) (σ : Fin 2) {G : E3 → Sec n}
    (hG : MemLp G 2 volume) (hGe : ∀ᵐ x : E3, ∀ s, ∀ᵐ y : Pos n,
      wf (G x) s y = rt n * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y))
    (η : E3 → ℝ) (h1 : ContDiff ℝ ∞ η) (h2 : HasCompactSupport η) :
    ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • fld Φ.toL2 x σ
      = -∫ x, ((η x : ℝ) : ℂ) • G x := by
  have s1 : ContDiff ℝ ∞ fun x => (η x : ℂ) := Complex.ofRealCLM.contDiff.comp h1
  have s2 : HasCompactSupport fun x => (η x : ℂ) := h2.comp_left Complex.ofReal_zero
  set v : E3 := EuclideanSpace.single a 1 with hv
  set dη : E3 → ℂ := fun x => ((fderiv ℝ η x v : ℝ) : ℂ) with hdη
  have mdη : MemLp dη 2 volume := by
    have h := memLp_fderiv_apply (μ := volume) s1 s2 v
    simpa only [fderiv_ofReal h1] using h
  have mη : MemLp (fun x => (η x : ℂ)) 2 volume := memLp_testFn s1 s2
  have hfld : MemLp (fun x => fld Φ.toL2 x σ) 2 volume := (isFld_fld Φ.toL2).memLp σ
  have i1 : Integrable (fun x => dη x • fld Φ.toL2 x σ) := integrable_smul_two mdη hfld
  have i2 : Integrable (fun x => (η x : ℂ) • G x) := integrable_smul_two mη hG
  refine sec_ext_pair fun s r e1 e2 => ?_
  have t1 : ContDiff ℝ ∞ fun y => (r y : ℂ) := Complex.ofRealCLM.contDiff.comp e1
  have t2 : HasCompactSupport fun y => (r y : ℂ) := e2.comp_left Complex.ofReal_zero
  have mr : MemLp (fun y => (r y : ℂ)) 2 volume := memLp_testFn t1 t2
  have mr' : MemLp (fun y => conj (r y : ℂ)) 2 volume := mr.star
  rw [← pair_apply s mr', ← pair_apply s mr', map_neg,
    ← (pair s mr').integral_comp_comm i1, ← (pair s mr').integral_comp_comm i2]
  simp only [map_smul, smul_eq_mul]
  -- the left side as an integral over all electrons
  have L : ∫ x, dη x * pair s mr' (fld Φ.toL2 x σ)
      = rt n * ∫ z, Φ.ψ (Fin.cons σ s) (eL n z) * (dη z.1 * (r z.2 : ℂ))
          ∂(volume.prod volume) := by
    rw [integral_eL_tensor (Φ.ψ_memLp _) mdη mr, ← integral_const_mul]
    refine integral_congr_ae ?_
    have c : ∀ᵐ z, wf Φ.toL2 (Fin.cons σ s) z = Φ.ψ (Fin.cons σ s) z :=
      Φ.coeFn_toL2 (Fin.cons σ s)
    filter_upwards [fld_ae Φ.toL2 σ s, ae_ae_cons
      (p := fun z => wf Φ.toL2 (Fin.cons σ s) z = Φ.ψ (Fin.cons σ s) z) c] with x e3 e4
    have e : ∫ y, (r y : ℂ) * wf (fld Φ.toL2 x σ) s y
        = rt n * ∫ y, (r y : ℂ) * Φ.ψ (Fin.cons σ s) (Fin.cons x y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [e3, e4] with y f1 f2
      rw [f1, f2, ← rt]
      ring
    rw [pair_apply, e]
    ring
  have R : ∫ x, (η x : ℂ) * pair s mr' (G x)
      = rt n * ∫ z, Φ.grad 0 a (Fin.cons σ s) (eL n z) * ((η z.1 : ℂ) * (r z.2 : ℂ))
          ∂(volume.prod volume) := by
    rw [integral_eL_tensor (Φ.grad_memLp _ _ _) mη mr, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hGe] with x e3
    have e : ∫ y, (r y : ℂ) * wf (G x) s y
        = rt n * ∫ y, (r y : ℂ) * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [e3 s] with y f1
      rw [f1]
      ring
    rw [pair_apply, e]
    ring
  rw [L, R, ← mul_neg]
  congr 1
  have W := (weakD_of_partial (Φ.weak 0 a (Fin.cons σ s))).comp_equiv (eL n) (mp_eL n)
  have d : (eL n).symm (Pi.single 0 v) = (v, 0) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, eL_zero]
  rw [← hv, d] at W
  have T := W.tensor (φ := fun x => (η x : ℂ)) (η := fun y => (r y : ℂ)) s1 s2 t1 t2
  simpa only [fderiv_ofReal h1] using T

/-! ### The converse -/

/-- A vector of `n+1` electrons whose field has a weak gradient in `L²`: the gradient in the
first electron is the weak gradient of the function. -/
theorem weakD_of_grad_field (Ψ : Sec (n + 1)) (a : Fin 3) (G : Fin 2 → E3 → Sec n)
    (hG : ∀ σ, MemLp (G σ) 2 volume)
    (h : ∀ σ (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • fld Ψ x σ
        = -∫ x, ((η x : ℝ) : ℂ) • G σ x) :
    ∃ d : Wavefn (n + 1), (∀ t, MemLp (d t) 2 volume) ∧
      (∀ t, WeakD volume (wf Ψ t) (d t) (Pi.single 0 (EuclideanSpace.single a 1))) ∧
      ∀ σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n,
        wf (G σ x) s y = rt n * d (Fin.cons σ s) (Fin.cons x y) := by
  set v : E3 := EuclideanSpace.single a 1 with hv
  have hU : ∀ σ s, MemLp (fun x => (G σ x : L2Spin n) s) 2 volume := fun σ s =>
    ((PiLp.proj 2 (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) s) ∘L
      (AntisymL2 n).subtypeL).comp_memLp' (hG σ)
  have hun : ∀ σ s, ∃ H : E3 × Pos n → ℂ, MemLp H 2 (volume.prod volume) ∧
      ∀ᵐ x : E3, wf (G σ x) s =ᵐ[volume] fun y => H (x, y) := fun σ s =>
    exists_uncurry _ (hU σ s)
  choose H Hm He using hun
  have mp' : MeasurePreserving (eL n).symm volume (volume.prod volume) :=
    MeasurePreserving.symm (eL n).toHomeomorph.toMeasurableEquiv (mp_eL n)
  set d : Wavefn (n + 1) := fun t z => (rt n)⁻¹ * H (t 0) (Fin.tail t) ((eL n).symm z) with hd
  have dm : ∀ t, MemLp (d t) 2 volume := fun t =>
    ((Hm _ _).comp_measurePreserving mp').const_mul _
  have dcons : ∀ σ s (z : E3 × Pos n), d (Fin.cons σ s) (eL n z) = (rt n)⁻¹ * H σ s z := by
    intro σ s z
    simp only [hd, Fin.cons_zero, Fin.tail_cons, (eL n).symm_apply_apply]
  have Ge : ∀ σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n,
      wf (G σ x) s y = rt n * d (Fin.cons σ s) (Fin.cons x y) := by
    intro σ s
    filter_upwards [He σ s] with x hx
    filter_upwards [hx] with y hy
    rw [hy, ← eL_apply, dcons, mul_inv_cancel_left₀ (rt_ne_zero n)]
  have Ψm : ∀ t, MemLp (wf Ψ t) 2 volume := fun t => Lp.memLp _
  refine ⟨d, dm, fun t => ?_, Ge⟩
  obtain ⟨σ, s, rfl⟩ : ∃ σ s, t = Fin.cons σ s := ⟨t 0, Fin.tail t, (Fin.cons_self_tail t).symm⟩
  have Ψe : MemLp (fun z => wf Ψ (Fin.cons σ s) (eL n z)) 2 (volume.prod volume) :=
    (Ψm _).comp_measurePreserving (mp_eL n)
  have de : MemLp (fun z => d (Fin.cons σ s) (eL n z)) 2 (volume.prod volume) :=
    (dm _).comp_measurePreserving (mp_eL n)
  -- real test functions
  have real : ∀ (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∀ (r : Pos n → ℝ), ContDiff ℝ ∞ r → HasCompactSupport r →
      ∫ z, wf Ψ (Fin.cons σ s) (eL n z) * (((fderiv ℝ η z.1 v : ℝ) : ℂ) * (r z.2 : ℂ))
          ∂(volume.prod volume)
        = -∫ z, d (Fin.cons σ s) (eL n z) * ((η z.1 : ℂ) * (r z.2 : ℂ))
          ∂(volume.prod volume) := by
    intro η h1 h2 r e1 e2
    have s1 : ContDiff ℝ ∞ fun x => (η x : ℂ) := Complex.ofRealCLM.contDiff.comp h1
    have s2 : HasCompactSupport fun x => (η x : ℂ) := h2.comp_left Complex.ofReal_zero
    have mdη : MemLp (fun x => ((fderiv ℝ η x v : ℝ) : ℂ)) 2 volume := by
      have h := memLp_fderiv_apply (μ := volume) s1 s2 v
      simpa only [fderiv_ofReal h1] using h
    have mη : MemLp (fun x => (η x : ℂ)) 2 volume := memLp_testFn s1 s2
    have t1 : ContDiff ℝ ∞ fun y => (r y : ℂ) := Complex.ofRealCLM.contDiff.comp e1
    have t2 : HasCompactSupport fun y => (r y : ℂ) := e2.comp_left Complex.ofReal_zero
    have mr : MemLp (fun y => (r y : ℂ)) 2 volume := memLp_testFn t1 t2
    have mr' : MemLp (fun y => conj (r y : ℂ)) 2 volume := mr.star
    have hfld : MemLp (fun x => fld Ψ x σ) 2 volume := (isFld_fld Ψ).memLp σ
    have i1 : Integrable (fun x => ((fderiv ℝ η x v : ℝ) : ℂ) • fld Ψ x σ) :=
      integrable_smul_two mdη hfld
    have i2 : Integrable (fun x => (η x : ℂ) • G σ x) := integrable_smul_two mη (hG σ)
    have key := congrArg (pair s mr') (h σ η h1 h2)
    rw [map_neg, ← (pair s mr').integral_comp_comm i1,
      ← (pair s mr').integral_comp_comm i2] at key
    simp only [map_smul, smul_eq_mul] at key
    have L : ∫ x, ((fderiv ℝ η x v : ℝ) : ℂ) * pair s mr' (fld Ψ x σ)
        = rt n * ∫ z, wf Ψ (Fin.cons σ s) (eL n z)
            * (((fderiv ℝ η z.1 v : ℝ) : ℂ) * (r z.2 : ℂ)) ∂(volume.prod volume) := by
      rw [integral_eL_tensor (Ψm _) mdη mr, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [fld_ae Ψ σ s] with x e3
      have e : ∫ y, (r y : ℂ) * wf (fld Ψ x σ) s y
          = rt n * ∫ y, (r y : ℂ) * wf Ψ (Fin.cons σ s) (Fin.cons x y) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [e3] with y f1
        rw [f1, ← rt]
        ring
      rw [pair_apply, e]
      ring
    have R : ∫ x, (η x : ℂ) * pair s mr' (G σ x)
        = rt n * ∫ z, d (Fin.cons σ s) (eL n z) * ((η z.1 : ℂ) * (r z.2 : ℂ))
            ∂(volume.prod volume) := by
      rw [integral_eL_tensor (dm _) mη mr, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Ge σ s] with x e3
      have e : ∫ y, (r y : ℂ) * wf (G σ x) s y
          = rt n * ∫ y, (r y : ℂ) * d (Fin.cons σ s) (Fin.cons x y) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [e3] with y f1
        rw [f1]
        ring
      rw [pair_apply, e]
      ring
    rw [L, R, ← mul_neg] at key
    exact mul_left_cancel₀ (rt_ne_zero n) key
  -- the sections have weak derivatives
  have sec : ∀ᵐ y : Pos n, WeakD volume (fun x => wf Ψ (Fin.cons σ s) (eL n (x, y)))
      (fun x => d (Fin.cons σ s) (eL n (x, y))) v := by
    refine ae_weakD_sect (μ := volume) (ν := volume) Ψe de v fun φ p1 p2 r e1 e2 => ?_
    have t1 : ContDiff ℝ ∞ fun y => (r y : ℂ) := Complex.ofRealCLM.contDiff.comp e1
    have t2 : HasCompactSupport fun y => (r y : ℂ) := e2.comp_left Complex.ofReal_zero
    have mr : MemLp (fun y => (r y : ℂ)) 2 volume := memLp_testFn t1 t2
    -- real and imaginary parts of the test function
    have re1 : ContDiff ℝ ∞ fun x => (φ x).re := Complex.reCLM.contDiff.comp p1
    have re2 : HasCompactSupport fun x => (φ x).re := p2.comp_left Complex.zero_re
    have im1 : ContDiff ℝ ∞ fun x => (φ x).im := Complex.imCLM.contDiff.comp p1
    have im2 : HasCompactSupport fun x => (φ x).im := p2.comp_left Complex.zero_im
    have split : ∀ x, fderiv ℝ φ x v
        = ((fderiv ℝ (fun x => (φ x).re) x v : ℝ) : ℂ)
          + Complex.I * ((fderiv ℝ (fun x => (φ x).im) x v : ℝ) : ℂ) := by
      intro x
      have d0 := (p1.differentiable (by simp) x).hasFDerivAt
      have dr : HasFDerivAt (fun x => (φ x).re) (Complex.reCLM.comp (fderiv ℝ φ x)) x :=
        Complex.reCLM.hasFDerivAt.comp x d0
      have di : HasFDerivAt (fun x => (φ x).im) (Complex.imCLM.comp (fderiv ℝ φ x)) x :=
        Complex.imCLM.hasFDerivAt.comp x d0
      rw [dr.fderiv, di.fderiv, mul_comm]
      exact (Complex.re_add_im _).symm
    have md : ∀ (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        MemLp (fun x => ((fderiv ℝ η x v : ℝ) : ℂ)) 2 volume ∧
        MemLp (fun x => (η x : ℂ)) 2 volume := by
      intro η q1 q2
      have s1 : ContDiff ℝ ∞ fun x => (η x : ℂ) := Complex.ofRealCLM.contDiff.comp q1
      have s2 : HasCompactSupport fun x => (η x : ℂ) := q2.comp_left Complex.ofReal_zero
      refine ⟨?_, memLp_testFn s1 s2⟩
      have h := memLp_fderiv_apply (μ := volume) s1 s2 v
      simpa only [fderiv_ofReal q1] using h
    have int : ∀ (F : Pos (n + 1) → ℂ), MemLp F 2 volume → ∀ g : E3 → ℂ, MemLp g 2 volume →
        Integrable (fun z => F (eL n z) * (g z.1 * (r z.2 : ℂ))) (volume.prod volume) := by
      intro F hF g hg
      have hm : AEStronglyMeasurable (fun z : E3 × Pos n => g z.1 * (r z.2 : ℂ))
          (volume.prod volume) :=
        hg.aestronglyMeasurable.comp_fst.mul mr.aestronglyMeasurable.comp_snd
      have ht : MemLp (fun z : E3 × Pos n => g z.1 * (r z.2 : ℂ)) 2 (volume.prod volume) := by
        rw [memLp_two_iff_integrable_sq_norm hm]
        simp only [norm_mul, mul_pow]
        exact ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).mul_prod
          ((memLp_two_iff_integrable_sq_norm mr.aestronglyMeasurable).1 mr)
      have hF' : MemLp (fun z => F (eL n z)) 2 (volume.prod volume) :=
        hF.comp_measurePreserving (mp_eL n)
      exact MemLp.integrable_mul (p := 2) (q := 2) hF' ht
    have lin : ∀ (F : Pos (n + 1) → ℂ), MemLp F 2 volume → ∀ g g1 g2 : E3 → ℂ,
        MemLp g1 2 volume → MemLp g2 2 volume → (∀ x, g x = g1 x + Complex.I * g2 x) →
        ∫ z, F (eL n z) * (g z.1 * (r z.2 : ℂ)) ∂(volume.prod volume)
          = (∫ z, F (eL n z) * (g1 z.1 * (r z.2 : ℂ)) ∂(volume.prod volume))
            + Complex.I * ∫ z, F (eL n z) * (g2 z.1 * (r z.2 : ℂ)) ∂(volume.prod volume) := by
      intro F hF g g1 g2 q1 q2 e
      rw [← integral_const_mul, ← integral_add (int F hF g1 q1) ((int F hF g2 q2).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [e]
      ring
    have a1 := real _ re1 re2 r e1 e2
    have a2 := real _ im1 im2 r e1 e2
    rw [lin _ (Ψm _) (fun x => fderiv ℝ φ x v) _ _ (md _ re1 re2).1 (md _ im1 im2).1 split,
      lin _ (dm _) φ _ _ (md _ re1 re2).2 (md _ im1 im2).2
        (fun x => by rw [mul_comm]; exact (Complex.re_add_im _).symm), a1, a2]
    ring
  have W := weakD_prod (μ := volume) (ν := volume) Ψe de v sec
  have W2 := W.comp_equiv (eL n).symm mp'
  simp only [(eL n).apply_symm_apply, ContinuousLinearEquiv.symm_symm, eL_zero] at W2
  exact W2

/-- A vector whose field has a weak gradient in `L²` is an `H¹` state. -/
theorem h1_of_grad (Ψ : Sec (n + 1)) (G : Fin 3 → E3 → Fin 2 → Sec n)
    (h1 : ∀ a σ, MemLp (fun x => G a x σ) 2 volume)
    (h2 : ∀ a σ (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ) • fld Ψ x σ
        = -∫ x, ((η x : ℝ) : ℂ) • G a x σ) :
    ∃ Φ : H1State (n + 1), Φ.toL2 = Ψ ∧ ∀ a σ s, ∀ᵐ x : E3, ∀ᵐ y : Pos n, wf (G a x σ) s y
      = rt n * Φ.grad 0 a (Fin.cons σ s) (Fin.cons x y) := by
  choose d dm dw de using fun a : Fin 3 =>
    weakD_of_grad_field Ψ a (fun σ x => G a x σ) (h1 a) (h2 a)
  have Ψm : ∀ t, MemLp (wf Ψ t) 2 volume := fun t => Lp.memLp _
  set π : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun j => Equiv.swap 0 j with hπ
  set D : Fin (n + 1) → Fin 3 → Wavefn (n + 1) := fun j a t x =>
    ((Equiv.Perm.sign (π j) : ℤ) : ℂ) * d a (t ∘ π j) (x ∘ π j) with hD
  have Dm : ∀ j a t, MemLp (D j a t) 2 volume := fun j a t =>
    ((dm a _).comp_measurePreserving (mp_permL (π j))).const_mul _
  have Dw : ∀ j a t, HasWeakPartial (wf Ψ t) (D j a t) j a := by
    intro j a t
    have W := (dw a (t ∘ π j)).comp_equiv (permL (π j)) (mp_permL (π j))
    rw [permL_symm_single] at W
    have h0 : π j 0 = j := Equiv.swap_apply_left 0 j
    rw [h0] at W
    refine partial_of_weakD ((W.const_mul ((Equiv.Perm.sign (π j) : ℤ) : ℂ)).congr ?_
      (Eventually.of_forall fun _ => rfl))
    filter_upwards [Ψ.2 (π j) t] with x hx
    have hx' : wf Ψ (t ∘ π j) (permL (π j) x)
        = ((Equiv.Perm.sign (π j) : ℤ) : ℂ) * wf Ψ t x := hx
    rw [hx', ← mul_assoc]
    have sq : ((Equiv.Perm.sign (π j) : ℤ) : ℂ) * ((Equiv.Perm.sign (π j) : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (π j)) with h | h <;> simp [h]
    rw [sq, one_mul]
  obtain ⟨Φ, hΦ⟩ := (D69N.exists_state_iff Ψ).2 ⟨D, Dm, Dw⟩
  refine ⟨Φ, hΦ, fun a σ s => ?_⟩
  have e0 : D 0 a (Fin.cons σ s) = d a (Fin.cons σ s) := by
    funext x
    have h0 : π 0 = Equiv.refl _ := Equiv.swap_self 0
    have hs : Equiv.Perm.sign (π 0) = 1 := by rw [h0]; exact Equiv.Perm.sign_refl
    simp only [hD, hs, Units.val_one, Int.cast_one, one_mul]
    rw [h0]
    rfl
  have c : ∀ᵐ z, Φ.ψ (Fin.cons σ s) z = wf Ψ (Fin.cons σ s) z := by
    have h := Φ.coeFn_toL2 (Fin.cons σ s)
    rw [hΦ] at h
    exact h.symm
  have W1 : WeakD volume (wf Ψ (Fin.cons σ s)) (Φ.grad 0 a (Fin.cons σ s))
      (Pi.single 0 (EuclideanSpace.single a 1)) :=
    (weakD_of_partial (Φ.weak 0 a _)).congr c (Eventually.of_forall fun _ => rfl)
  have W2 := weakD_of_partial (Dw 0 a (Fin.cons σ s))
  rw [e0] at W2
  have u := W1.unique W2 (Φ.grad_memLp _ _ _) (dm a _)
  filter_upwards [de a σ s, ae_ae_cons u] with x e3 e4
  filter_upwards [e3, e4] with y f1 f2
  rw [f1, f2]

end Results.Wall.SlicesAux
