/-
D69N formalization, the route to `WitnessHartree`: node A6, transport of functions of several
electrons under isometries of `ℝ³`.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.Cutoff
public import D69N.Route.Statements

/-!
# Transport by isometries (node A6)

`pull O v π` is the map `(T x)_j = O_j⁻¹ (x_{π j} - v_j)` of `(ℝ³)^N`: a separate isometry for every
electron, after a relabelling.

* `pullHomeo`, `measurePreserving_pull`, `integral_comp_pull`: `T` is a homeomorphism that preserves
  the Lebesgue measure, so `∫ F(T x) dx = ∫ F(x) dx` for every function `F`.
* `partialDeriv_comp_pull`: `∂_{π j, a} (φ ∘ T) = ∑_c (O_j e_c)_a (∂_{j, c} φ) ∘ T`.
* `HasWeakPartial.comp_pull`: the same for weak derivatives.  The definition is tested with
  `φ ∘ T⁻¹`, and the variables are changed.
* `H1Fun.pull f O v π`: the function `f ∘ T` in `H¹`; `WeakEq.pull`: transport of weak equations.
* `A6_TransportEach_holds`, `A6_Transport_holds`: the node.  Its first part is the case of equal
  isometries for all electrons and `π = 1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

variable {n N : ℕ}

/-! ## The matrix of an isometry of `ℝ³` -/

/-- The matrix entry `(O e_c)_a` of a linear isometry `O` of `ℝ³`. -/
noncomputable def isoMat (O : Isom3) (a c : Fin 3) : ℝ := O (EuclideanSpace.single c (1 : ℝ)) a

/-- The columns of the matrix are orthonormal. -/
theorem isoMat_orthonormal (O : Isom3) (c d : Fin 3) :
    ∑ a, isoMat O a c * isoMat O a d = if c = d then 1 else 0 := by
  have h := O.inner_map_map (EuclideanSpace.single c (1 : ℝ)) (EuclideanSpace.single d (1 : ℝ))
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simp only [RCLike.inner_apply, conj_trivial, one_mul, PiLp.single_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- `O⁻¹ e_a = ∑_c (O e_c)_a e_c`: the inverse of an orthogonal matrix is its transpose. -/
theorem isom_symm_single (O : Isom3) (a : Fin 3) :
    O.symm (EuclideanSpace.single a (1 : ℝ))
      = ∑ c, isoMat O a c • EuclideanSpace.single c (1 : ℝ) := by
  ext c
  have h := O.inner_map_map (EuclideanSpace.single c (1 : ℝ))
    (O.symm (EuclideanSpace.single a (1 : ℝ)))
  rw [O.apply_symm_apply, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h
  simp only [conj_trivial, one_mul] at h
  rw [← h]
  simp [isoMat, Pi.single_apply]

/-- An orthogonal matrix preserves the scalar product of `ℂ³`:
`∑_a conj(∑_c M_{ac} w_c) (∑_d M_{ad} z_d) = ∑_c conj(w_c) z_c`. -/
theorem sum_conj_isoMat_mul (O : Isom3) (w z : Fin 3 → ℂ) :
    ∑ a, conj (∑ c, (isoMat O a c : ℂ) * w c) * (∑ d, (isoMat O a d : ℂ) * z d)
      = ∑ c, conj (w c) * z c := by
  have h : ∀ c d, ∑ a, (isoMat O a c : ℂ) * (isoMat O a d : ℂ) = if c = d then 1 else 0 :=
    fun c d => by
      have h := congrArg Complex.ofReal (isoMat_orthonormal O c d)
      split_ifs at h ⊢ <;> exact_mod_cast h
  calc ∑ a, conj (∑ c, (isoMat O a c : ℂ) * w c) * (∑ d, (isoMat O a d : ℂ) * z d)
      = ∑ a, ∑ c, ∑ d, (isoMat O a c : ℂ) * (isoMat O a d : ℂ) * (conj (w c) * z d) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
    _ = ∑ c, ∑ d, (∑ a, (isoMat O a c : ℂ) * (isoMat O a d : ℂ)) * (conj (w c) * z d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = ∑ c, conj (w c) * z c := by simp [h]

/-- An orthogonal matrix preserves the norm of `ℂ³`. -/
theorem sum_norm_isoMat_mul_sq (O : Isom3) (z : Fin 3 → ℂ) :
    ∑ a, ‖∑ c, (isoMat O a c : ℂ) * z c‖ ^ 2 = ∑ c, ‖z c‖ ^ 2 := by
  have h := sum_conj_isoMat_mul O z z
  simp only [Complex.conj_mul'] at h
  exact_mod_cast h

/-! ## The map `pull` -/

/-- The inverse of `pull O v π`: `(T⁻¹ y)_{π j} = v_j + O_j y_j`.  It is again a map `pull`. -/
noncomputable def pullInv (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) :
    Pos N → Pos N :=
  pull (fun k => (O (π.symm k)).symm) (fun k => -(O (π.symm k)).symm (v (π.symm k))) π.symm

theorem pullInv_apply (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) (y : Pos N)
    (k : Fin N) : pullInv O v π y k = v (π.symm k) + O (π.symm k) (y (π.symm k)) := by
  simp [pullInv, pull, add_comm]

theorem pull_pullInv (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) (y : Pos N) :
    pull O v π (pullInv O v π y) = y := by
  funext j
  simp [pull, pullInv_apply]

theorem pullInv_pull (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) (x : Pos N) :
    pullInv O v π (pull O v π x) = x := by
  funext j
  simp [pull, pullInv_apply]

/-- The linear part of `pull O v π`. -/
noncomputable def pullL (O : Fin N → Isom3) (π : Equiv.Perm (Fin N)) : Pos N →L[ℝ] Pos N :=
  ContinuousLinearMap.pi fun j =>
    ((O j).symm.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (ContinuousLinearMap.proj (π j))

theorem pullL_apply (O : Fin N → Isom3) (π : Equiv.Perm (Fin N)) (x : Pos N) (j : Fin N) :
    pullL O π x j = (O j).symm (x (π j)) := rfl

/-- `pull` is the sum of its linear part and a constant. -/
theorem pull_eq (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) :
    pull O v π = fun x => pullL O π x - fun j => (O j).symm (v j) := by
  funext x j
  simp [pull, pullL_apply]

theorem contDiff_pull (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) :
    ContDiff ℝ ∞ (pull O v π) := by
  rw [pull_eq]
  exact (pullL O π).contDiff.sub contDiff_const

theorem hasFDerivAt_pull (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N))
    (x : Pos N) : HasFDerivAt (pull O v π) (pullL O π) x := by
  rw [pull_eq]
  exact (pullL O π).hasFDerivAt.sub_const _

/-- `pull O v π` as a homeomorphism of `(ℝ³)^N`. -/
noncomputable def pullHomeo (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) :
    Pos N ≃ₜ Pos N where
  toFun := pull O v π
  invFun := pullInv O v π
  left_inv := pullInv_pull O v π
  right_inv := pull_pullInv O v π
  continuous_toFun := (contDiff_pull O v π).continuous
  continuous_invFun := (contDiff_pull _ _ _).continuous

/-- `pull O v π` preserves the Lebesgue measure of `(ℝ³)^N`. -/
theorem measurePreserving_pull (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (pull O v π) volume volume :=
  (volume_preserving_pi fun j => (O j).symm.measurePreserving.comp
    (measurePreserving_sub_right volume (v j))).comp (measurePreserving_comp_perm π)

/-- `∫ F(T x) dx = ∫ F(x) dx` for `T = pull O v π` and every function `F`. -/
theorem integral_comp_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) (F : Pos N → E) :
    ∫ x, F (pull O v π x) = ∫ x, F x :=
  (measurePreserving_pull O v π).integral_comp (pullHomeo O v π).measurableEmbedding F

/-- Test functions are stable under `pull`. -/
theorem IsTestFunction.comp_pull {φ : Pos N → ℂ} (hφ : IsTestFunction φ) (O : Fin N → Isom3)
    (v : Fin N → E3) (π : Equiv.Perm (Fin N)) : IsTestFunction fun x => φ (pull O v π x) :=
  ⟨hφ.1.comp (contDiff_pull O v π), hφ.2.comp_homeomorph (pullHomeo O v π)⟩

/-! ## Derivatives -/

/-- The linear part of `pull` on the vector `e_a` of electron `π j`. -/
theorem pullL_single (O : Fin N → Isom3) (π : Equiv.Perm (Fin N)) (j : Fin N) (a : Fin 3) :
    pullL O π (Pi.single (π j) (EuclideanSpace.single a (1 : ℝ)))
      = ∑ c, isoMat (O j) a c • Pi.single j (EuclideanSpace.single c (1 : ℝ)) := by
  funext i
  rw [pullL_apply, Finset.sum_apply]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, isom_symm_single, Pi.smul_apply]
  · simp [h]

/-- Chain rule: `∂_{π j, a} (φ ∘ T) = ∑_c (O_j e_c)_a (∂_{j, c} φ) ∘ T`, `T = pull O v π`. -/
theorem partialDeriv_comp_pull {φ : Pos N → ℂ} (hφ : Differentiable ℝ φ) (O : Fin N → Isom3)
    (v : Fin N → E3) (π : Equiv.Perm (Fin N)) (j : Fin N) (a : Fin 3) (x : Pos N) :
    partialDeriv (fun x => φ (pull O v π x)) (π j) a x
      = ∑ c, (isoMat (O j) a c : ℂ) * partialDeriv φ j c (pull O v π x) := by
  have h : HasFDerivAt (fun x => φ (pull O v π x)) _ x :=
    (hφ (pull O v π x)).hasFDerivAt.comp x (hasFDerivAt_pull O v π x)
  rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, pullL_single, map_sum]
  simp only [map_smul, Complex.real_smul, partialDeriv]

/-- A square integrable function times a test function is integrable. -/
theorem integrable_mul_testFunction {f φ : Pos N → ℂ} (hf : MemLp f 2 volume)
    (hφ : IsTestFunction φ) : Integrable fun x => f x * φ x :=
  StateOps.integrable_mul_of_memLp_two hf hφ.1.continuous hφ.2

/-- Weak derivatives under `T = pull O v π`: if `g_c = ∂f/∂x_{j, c}` weakly, `f, g_c ∈ L²`, then
`∑_c (O_j e_c)_a g_c ∘ T` is the weak derivative of `f ∘ T` in the coordinate `a` of electron
`π j`. -/
theorem HasWeakPartial.comp_pull {f : Pos N → ℂ} {g : Fin 3 → Pos N → ℂ} {j : Fin N}
    (hf : MemLp f 2 volume) (hg : ∀ c, MemLp (g c) 2 volume) (h : ∀ c, HasWeakPartial f (g c) j c)
    (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) (a : Fin 3) :
    HasWeakPartial (fun x => f (pull O v π x))
      (fun x => ∑ c, (isoMat (O j) a c : ℂ) * g c (pull O v π x)) (π j) a := by
  intro φ hφ
  obtain ⟨ψ, hψ, hψφ⟩ : ∃ ψ, IsTestFunction ψ ∧ φ = fun x => ψ (pull O v π x) :=
    ⟨fun y => φ (pullInv O v π y), hφ.comp_pull _ _ _, by simp only [pullInv_pull]⟩
  subst hψφ
  simp only [partialDeriv_comp_pull (hψ.1.differentiable (by simp))]
  rw [integral_comp_pull O v π fun y => f y * ∑ c, (isoMat (O j) a c : ℂ) * partialDeriv ψ j c y,
    integral_comp_pull O v π fun y => (∑ c, (isoMat (O j) a c : ℂ) * g c y) * ψ y]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_left_comm (f _), mul_assoc]
  rw [integral_finsetSum _ fun c _ =>
      (integrable_mul_testFunction hf (hψ.partialDeriv j c)).const_mul _,
    integral_finsetSum _ fun c _ => (integrable_mul_testFunction (hg c) hψ).const_mul _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_const_mul, h c ψ hψ, mul_neg]

/-- The function `f ∘ T` of `H¹`, `T = pull O v π`, with its weak gradient. -/
noncomputable def H1Fun.pull (f : H1Fun N) (O : Fin N → Isom3) (v : Fin N → E3)
    (π : Equiv.Perm (Fin N)) : H1Fun N where
  ψ := fun x => f.ψ (D69N.pull O v π x)
  grad := fun k a x => ∑ c, (isoMat (O (π.symm k)) a c : ℂ)
    * f.grad (π.symm k) c (D69N.pull O v π x)
  ψ_memLp := f.ψ_memLp.comp_measurePreserving (measurePreserving_pull O v π)
  grad_memLp := fun k a => memLp_finsetSum _ fun c _ =>
    ((f.grad_memLp (π.symm k) c).comp_measurePreserving (measurePreserving_pull O v π)).const_mul _
  weak := fun k a => by
    have h := HasWeakPartial.comp_pull f.ψ_memLp (f.grad_memLp (π.symm k))
      (f.weak (π.symm k)) O v π a
    rwa [Equiv.apply_symm_apply] at h

/-- The gradient of `f ∘ T` for electron `π j`. -/
theorem H1Fun.pull_grad (f : H1Fun N) (O : Fin N → Isom3) (v : Fin N → E3)
    (π : Equiv.Perm (Fin N)) (j : Fin N) (a : Fin 3) (x : Pos N) :
    (f.pull O v π).grad (π j) a x
      = ∑ c, (isoMat (O j) a c : ℂ) * f.grad j c (D69N.pull O v π x) := by
  simp only [H1Fun.pull, Equiv.symm_apply_apply]

/-- `∑_a ∫ |∑_c M_{ac} F_c(T x)|² dx = ∑_c ∫ |F_c|²` for an orthogonal matrix `M` and functions
`F_c` with integrable squares. -/
theorem sum_integral_norm_isoMat_sq (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N))
    (Q : Isom3) {F : Fin 3 → Pos N → ℂ} (hF : ∀ c, MemLp (F c) 2 volume) :
    ∑ a, ∫ x, ‖∑ c, (isoMat Q a c : ℂ) * F c (pull O v π x)‖ ^ 2 = ∑ c, ∫ x, ‖F c x‖ ^ 2 := by
  have h : ∀ a, MemLp (fun x => ∑ c, (isoMat Q a c : ℂ) * F c x) 2 volume := fun a =>
    memLp_finsetSum _ fun c _ => (hF c).const_mul _
  simp only [fun a => integral_comp_pull O v π fun y => ‖∑ c, (isoMat Q a c : ℂ) * F c y‖ ^ 2]
  have hs : ∀ {u : Pos N → ℂ}, MemLp u 2 volume → Integrable fun x => ‖u x‖ ^ 2 := fun hu =>
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  rw [← integral_finsetSum _ fun a _ => hs (h a), ← integral_finsetSum _ fun c _ => hs (hF c)]
  simp only [sum_norm_isoMat_mul_sq]

/-- `(-½Δ + V) f = G` implies `(-½Δ + V ∘ T) (f ∘ T) = G ∘ T`, `T = pull O v π`. -/
theorem WeakEq.pull {V : Pos N → ℝ} {f : H1Fun N} {G : Pos N → ℂ} (h : WeakEq V f G)
    (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) :
    WeakEq (fun x => V (D69N.pull O v π x)) (f.pull O v π) fun x => G (D69N.pull O v π x) := by
  intro φ hφ
  obtain ⟨ψ, hψ, hψφ⟩ : ∃ ψ, IsTestFunction ψ ∧ φ = fun x => ψ (D69N.pull O v π x) :=
    ⟨fun y => φ (pullInv O v π y), hφ.comp_pull _ _ _, by simp only [pullInv_pull]⟩
  subst hψφ
  have hd : ∀ j c, MemLp (partialDeriv ψ j c) 2 volume := fun j c =>
    (hψ.partialDeriv j c).memLp_two
  have hi : ∀ {u w : Pos N → ℂ}, MemLp u 2 volume → MemLp w 2 volume →
      Integrable fun x => conj (u x) * w x := fun hu hw => hu.star.integrable_mul hw
  have kin : ∑ k, ∑ a, ∫ x, conj (partialDeriv (fun x => ψ (D69N.pull O v π x)) k a x)
        * (f.pull O v π).grad k a x
      = ∑ j, ∑ a, ∫ x, conj (partialDeriv ψ j a x) * f.grad j a x := by
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [partialDeriv_comp_pull (hψ.1.differentiable (by simp)), H1Fun.pull_grad]
    simp only [fun a => integral_comp_pull O v π fun y =>
      conj (∑ c, (isoMat (O j) a c : ℂ) * partialDeriv ψ j c y)
        * ∑ c, (isoMat (O j) a c : ℂ) * f.grad j c y]
    rw [← integral_finsetSum _ fun a _ =>
        hi (memLp_finsetSum _ fun c _ => (hd j c).const_mul (isoMat (O j) a c : ℂ))
          (memLp_finsetSum _ fun c _ => (f.grad_memLp j c).const_mul (isoMat (O j) a c : ℂ)),
      ← integral_finsetSum _ fun c _ => hi (hd j c) (f.grad_memLp j c)]
    simp only [sum_conj_isoMat_mul]
  rw [kin]
  exact (congrArg _ (integral_comp_pull O v π fun y => (V y : ℂ) * (conj (ψ y) * f.ψ y))).trans
    ((h ψ hψ).trans (integral_comp_pull O v π fun y => conj (ψ y) * G y).symm)

/-- **A6, second part: a separate isometry for every electron.**  For `T = pull O v π`, that is
`(T x)_j = O_j⁻¹ (x_{π j} - v_j)`: `∫ F ∘ T = ∫ F`; for `f ∈ H¹` also `g = f ∘ T ∈ H¹`, with
gradient `∂g/∂x_{π j, a} = ∑_c (O_j e_c)_a (∂f/∂x_{j, c}) ∘ T`, the kinetic energy of electron `π j`
in `g` is that of electron `j` in `f`, `⟨F ∘ T⟩_g = ⟨F⟩_f`, and weak equations are transported. -/
theorem A6_TransportEach_holds : A6_TransportEach := fun _ O v π =>
  ⟨integral_comp_pull O v π, fun f => ⟨f.pull O v π, fun _ => rfl, f.pull_grad O v π,
    fun j => by
      simp only [H1Fun.pull_grad]
      exact sum_integral_norm_isoMat_sq O v π (O j) (f.grad_memLp j),
    fun F => integral_comp_pull O v π fun x => F x * ‖f.ψ x‖ ^ 2,
    fun _ _ h => h.pull O v π⟩⟩

/-! ## The same isometry for all electrons -/

/-- `tp O v f = f ∘ T` with `T = pull O v 1`, the same isometry for all electrons. -/
theorem tp_eq_pull (O : Isom3) (v : E3) (f : Wavefn n) (s : Spin n) :
    tp O v f s = fun x => f s (pull (fun _ => O) (fun _ => v) 1 x) := rfl

/-- Undoing the motion: `v + O (T x)_j = x_j`. -/
theorem add_isom_pull (O : Isom3) (v : E3) (x : Pos n) :
    (fun j => v + O (pull (fun _ => O) (fun _ => v) 1 x j)) = x := by
  funext j
  simp [pull]

/-- The moved state is smooth if the state is. -/
theorem Smooth.tp {f : Wavefn n} (hf : Smooth f) (O : Isom3) (v : E3) : Smooth (tp O v f) :=
  fun s => (hf s).comp_pull (fun _ => O) (fun _ => v) 1

/-- The kinetic form of every group of electrons is invariant. -/
theorem kinOn_tp {f : Wavefn n} (hf : Smooth f) (O : Isom3) (v : E3) (S : Finset (Fin n)) :
    kinOn S (tp O v f) = kinOn S f := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ a x, partialDeriv (tp O v f s) j a x
      = ∑ c, (isoMat O a c : ℂ) * partialDeriv (f s) j c (pull (fun _ => O) (fun _ => v) 1 x) :=
    partialDeriv_comp_pull ((hf s).1.differentiable (by simp)) (fun _ => O) (fun _ => v) 1 j
  simp only [h]
  exact sum_integral_norm_isoMat_sq (fun _ => O) (fun _ => v) 1 O fun c =>
    ((hf s).partialDeriv j c).memLp_two

/-- Means are transported: `⟨F⟩_{f ∘ T} = ⟨F ∘ T⁻¹⟩_f`. -/
theorem mean_tp (O : Isom3) (v : E3) (f : Wavefn n) (F : Pos n → ℝ) :
    mean (tp O v f) F = mean f fun x => F fun j => v + O (x j) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Eq.trans ?_ (integral_comp_pull (fun _ => O) (fun _ => v) 1
    fun x => (F fun j => v + O (x j)) * ‖f s x‖ ^ 2)
  simp only [add_isom_pull, tp_eq_pull]

/-- Overlaps are invariant. -/
theorem ovl_tp (O : Isom3) (v : E3) (f g : Wavefn n) : ovl (tp O v f) (tp O v g) = ovl f g :=
  Finset.sum_congr rfl fun s _ =>
    integral_comp_pull (fun _ => O) (fun _ => v) 1 fun x => conj (f s x) * g s x

/-- `|(v + O x) - (v + O y)| = |x - y|`. -/
theorem norm_isom_sub (O : Isom3) (v x y : E3) : ‖v + O x - (v + O y)‖ = ‖x - y‖ := by
  rw [add_sub_add_left_eq_sub, ← map_sub, O.norm_map]

/-- Coulomb energies are invariant if protons and electrons are moved together. -/
theorem coulOn_isom (O : Isom3) (v : E3) (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) :
    coulOn (Y.image fun a => v + O a) S (fun j => v + O (x j)) = coulOn Y S x := by
  have hi : Function.Injective fun a => v + O a := (add_right_injective v).comp O.injective
  have h : ∀ g : E3 → ℝ, ∑ a ∈ Y.image (fun a => v + O a), g a = ∑ a ∈ Y, g (v + O a) :=
    fun g => Finset.sum_image hi.injOn
  simp only [coulOn, nucRep, Finset.sum_filter, h, norm_isom_sub, hi.ne_iff]

/-- **A6, transport.**  The map `T x = v + O x`, `O` a linear isometry of `ℝ³`, applied to all
electrons, preserves smoothness, the kinetic form of every group of electrons, antisymmetry on every
group and overlaps; `⟨F⟩_{Tf} = ⟨F ∘ T⟩_f`; Coulomb energies are invariant if the protons are moved
too; `H¹` is mapped to `H¹` with the same kinetic energy of every electron.  The second part is
`A6_TransportEach_holds`, with a separate isometry for every electron. -/
theorem A6_Transport_holds : A6_Transport := by
  refine ⟨fun O v n => ⟨fun f hf => ⟨hf.tp O v, kinOn_tp hf O v⟩,
    fun f S h π hπ s x => h π hπ s fun j => O.symm (x j - v), mean_tp O v, ovl_tp O v,
    coulOn_isom O v, fun f => ?_⟩, A6_TransportEach_holds⟩
  obtain ⟨g, h1, -, h3, -⟩ := (A6_TransportEach_holds n (fun _ => O) (fun _ => v) 1).2 f
  exact ⟨g, h1, h3⟩

end D69N
