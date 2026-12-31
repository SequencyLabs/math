import Results.Wall.Insertion.Trial
import Results.Wall.Fields
import Results.Wall.Locality

/-! Package A26, part 2: the trial state is `a*(b) w`, and what the operator part costs. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin HasWeakPartial IsTestFunction)

noncomputable section

namespace Results.Wall.Insertion

variable {n : ℕ} (d : Data n)

/-- `(y, x) ↦ (y, x₁, …, xₙ)` preserves Lebesgue measure. -/
theorem mp_cons (n : ℕ) : MeasurePreserving (fun p : E3 × Pos n => (Fin.cons p.1 p.2 : Pos (n + 1)))
    (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm :
      E3 × Pos n → Pos (n + 1)) = fun p => Fin.cons p.1 p.2 := by
    funext p
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  rwa [e, Measure.volume_eq_prod] at h

/-- Splitting off the first electron in an integral. -/
theorem integral_cons {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f : Pos (n + 1) → F) :
    ∫ x, f x = ∫ p : E3 × Pos n, f (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm
  have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) 0).symm :
      E3 × Pos n → Pos (n + 1)) = fun p => Fin.cons p.1 p.2 := by
    funext p
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  rw [← h.integral_comp' f, e, Measure.volume_eq_prod]

/-- Splitting off the first spin in a sum. -/
theorem sum_spin_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Spin (n + 1) → M) :
    ∑ s, f s = ∑ σ, ∑ s : Spin n, f (Fin.cons σ s) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- The inner product of two elements of `Sec`, through representatives. -/
theorem inner_sec {m : ℕ} (a c : Sec m) {f g : Spin m → Pos m → ℂ}
    (hf : ∀ s, wf a s =ᵐ[volume] f s) (hg : ∀ s, wf c s =ᵐ[volume] g s) :
    (inner ℂ a c : ℂ) = ∑ s, ∫ x, conj (f s x) * g s x := by
  change (inner ℂ (a : L2Spin m) (c : L2Spin m) : ℂ) = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf s, hg s] with x h1 h2
  unfold wf at h1 h2
  rw [h1, h2, RCLike.inner_apply]
  ring

/-- Representatives of `Sec` are in `L²`. -/
theorem memLp_wf {m : ℕ} (a : Sec m) (s : Spin m) : MemLp (wf a s) 2 volume :=
  Lp.memLp ((a : L2Spin m) s)

/-- Antisymmetry of an element of `Sec`. -/
theorem wf_anti {m : ℕ} (a : Sec m) (π : Equiv.Perm (Fin m)) (s : Spin m) :
    ∀ᵐ x, wf a (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * wf a s x :=
  a.2 π s

/-- `b` as an orbital, with spin `0`. -/
def Data.orbFun (y : E3) : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (d.b y)

/-- The orbital is in `L²`. -/
theorem memLp_orbFun : MemLp d.orbFun 2 volume := by
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · have h : Continuous fun z : ℂ => (EuclideanSpace.single (0 : Fin 2) z) :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.continuous.comp
        (continuous_single (A := fun _ : Fin 2 => ℂ) 0)
    exact h.comp d.smooth.continuous
  · exact d.compact.comp_left (g := fun z : ℂ => EuclideanSpace.single (0 : Fin 2) z) (by simp)

/-- The orbital. -/
def Data.orb : Orbital := (memLp_orbFun d).toLp d.orbFun

/-- The components of the orbital are `β`. -/
theorem orb_ae : ∀ᵐ y, ∀ σ, (d.orb y) σ = d.β σ y := by
  filter_upwards [(memLp_orbFun d).coeFn_toLp] with y hy σ
  rw [Data.orb, hy]
  unfold Data.orbFun Data.β
  fin_cases σ <;> simp

/-- The orbital is normalised. -/
theorem norm_orb (h1 : ∫ y, ‖d.b y‖ ^ 2 = 1) : ‖d.orb‖ = 1 := by
  have h : ‖d.orb‖ ^ 2 = 1 := by
    rw [← @inner_self_eq_norm_sq ℂ, L2.inner_def, ← h1]
    have e : (fun y => (inner ℂ (d.orb y) (d.orb y) : ℂ))
        =ᵐ[volume] fun y => ((‖d.b y‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [(memLp_orbFun d).coeFn_toLp] with y hy
      rw [Data.orb, hy, inner_self_eq_norm_sq_to_K]
      simp [Data.orbFun]
    rw [integral_congr_ae e, integral_complex_ofReal]
    simp
  nlinarith [norm_nonneg d.orb]

/-- The term in which electron `i` is in `b` is the first term at permuted electrons. -/
theorem T_cycle (i : Fin (n + 1)) (s : Spin (n + 1)) (x : Pos (n + 1)) :
    d.T i s x = d.T 0 (s ∘ i.cycleRange.symm) (x ∘ i.cycleRange.symm) := by
  have h1 : ∀ {α : Type} (z : Fin (n + 1) → α),
      (z ∘ i.cycleRange.symm) ∘ (0 : Fin (n + 1)).succAbove = z ∘ i.succAbove := by
    intro α z
    funext j
    simp [Fin.cycleRange_symm_succ]
  unfold Data.T
  rw [h1 s, h1 x]
  simp [Fin.cycleRange_symm_zero]

/-- All terms give the same contribution against an antisymmetric function. -/
theorem sum_T_eq (g : Spin (n + 1) → Pos (n + 1) → ℂ)
    (hg : ∀ (π : Equiv.Perm (Fin (n + 1))) s,
      ∀ᵐ x, g (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * g s x)
    (i : Fin (n + 1)) :
    ∑ s, ∫ x, conj (g s x) * d.T i s x
      = (-1 : ℂ) ^ (i : ℕ) * ∑ s, ∫ x, conj (g s x) * d.T 0 s x := by
  set π := i.cycleRange.symm with hπ
  have hsign : ((Equiv.Perm.sign π : ℤ) : ℂ) = (-1) ^ (i : ℕ) := by
    rw [hπ, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    simp
  have h1 : ∀ s, ∫ x, conj (g s x) * d.T i s x
      = (-1 : ℂ) ^ (i : ℕ) * ∫ x, conj (g (s ∘ π) x) * d.T 0 (s ∘ π) x := by
    intro s
    have hsq : ((-1 : ℂ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]
      simp
    have e : (fun x => conj (g s x) * d.T i s x)
        =ᵐ[volume] fun x => (-1 : ℂ) ^ (i : ℕ)
          * (conj (g (s ∘ π) (x ∘ π)) * d.T 0 (s ∘ π) (x ∘ π)) := by
      filter_upwards [hg π s] with x hx
      have hc : conj (g (s ∘ π) (x ∘ π)) = (-1 : ℂ) ^ (i : ℕ) * conj (g s x) := by
        rw [hx, hsign, map_mul, map_pow, map_neg, map_one]
      have ht : d.T i s x = d.T 0 (s ∘ π) (x ∘ π) := T_cycle d i s x
      rw [hc, ht]
      linear_combination (-(conj (g s x) * d.T 0 (s ∘ π) (x ∘ π))) * hsq
    rw [integral_congr_ae e, integral_const_mul,
      D69N.integral_comp_perm π fun x => conj (g (s ∘ π) x) * d.T 0 (s ∘ π) x]
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.mul_sum]
  have e : ∀ F : Spin (n + 1) → ℂ, ∑ s, F (s ∘ π) = ∑ s, F s := fun F => by
    refine Fintype.sum_bijective (fun s => s ∘ π) (Function.bijective_iff_has_inverse.2
      ⟨fun s => s ∘ π.symm, fun s => ?_, fun s => ?_⟩) _ _ (fun _ => rfl)
    · funext k
      simp
    · funext k
      simp
  exact congrArg _ (e fun s => ∫ x, conj (g s x) * d.T 0 s x)

/-- A term paired with an antisymmetric function is integrable. -/
theorem integrable_gT (g : Sec (n + 1)) (i : Fin (n + 1)) (s : Spin (n + 1)) :
    Integrable fun x => conj (wf g s x) * d.T i s x :=
  (memLp_wf g s).star.integrable_mul (memLp_T d i s)

/-- The inner product of the trial state with any antisymmetric function. -/
theorem inner_state_eq (g : Sec (n + 1)) :
    (inner ℂ g d.state.toL2 : ℂ)
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * ∑ s, ∫ x, conj (wf g s x) * d.T 0 s x := by
  rw [inner_sec g d.state.toL2 (f := fun s => wf g s) (g := d.Ψ) (fun s => EventuallyEq.rfl)
    (fun s => d.state.coeFn_toL2 s)]
  set I := ∑ s, ∫ x, conj (wf g s x) * d.T 0 s x with hI
  have h1 : ∀ s, ∫ x, conj (wf g s x) * d.Ψ s x
      = cst n * ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * ∫ x, conj (wf g s x) * d.T i s x := by
    intro s
    have e : (fun x => conj (wf g s x) * d.Ψ s x) = fun x => cst n *
        ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * (conj (wf g s x) * d.T i s x) := by
      funext x
      unfold Data.Ψ
      rw [mul_left_comm, Finset.mul_sum]
      simp only [mul_left_comm]
    rw [e, integral_const_mul, integral_finsetSum _ fun i _ => (integrable_gT d g i s).const_mul _]
    simp only [integral_const_mul]
  simp only [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin (n + 1),
      ∑ s, (-1 : ℂ) ^ (i : ℕ) * ∫ x, conj (wf g s x) * d.T i s x = I := by
    intro i
    rw [← Finset.mul_sum, sum_T_eq d (wf g) (wf_anti g) i, ← hI, ← mul_assoc, ← mul_pow]
    simp
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  congr 1
  have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h4 : (Real.sqrt ((n : ℝ) + 1))⁻¹ * ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  unfold cst
  exact_mod_cast h4

/-- The first term after splitting off the first electron. -/
theorem T_zero_cons (σ : Fin 2) (s : Spin n) (y : E3) (x : Pos n) :
    d.T 0 (Fin.cons σ s) (Fin.cons y x) = d.β σ y * d.w.ψ s x := by
  have h : ∀ {α : Type} (a : α) (z : Fin n → α),
      (Fin.cons a z : Fin (n + 1) → α) ∘ (0 : Fin (n + 1)).succAbove = z := by
    intro α a z
    funext j
    simp
  unfold Data.T
  rw [h, h]
  simp

/-- The integrand in the split variables is integrable. -/
theorem integrable_split (g : Sec (n + 1)) (σ : Fin 2) (s : Spin n) :
    Integrable (fun p : E3 × Pos n =>
      conj (wf g (Fin.cons σ s) (Fin.cons p.1 p.2)) * (d.β σ p.1 * d.w.ψ s p.2))
      (volume.prod volume) := by
  have h := (mp_cons n).integrable_comp_of_integrable (integrable_gT d g 0 (Fin.cons σ s))
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, T_zero_cons]

/-- The same inner product from the side of the annihilation operator. -/
theorem inner_ann_eq (g : Sec (n + 1)) :
    (inner ℂ (ann d.orb g : Sec n) d.w.toL2 : ℂ)
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * ∑ s, ∫ x, conj (wf g s x) * d.T 0 s x := by
  have hF := isFld_fld g
  -- the right side in the split variables
  have hI : ∑ s, ∫ x, conj (wf g s x) * d.T 0 s x
      = ∫ y, ∑ s : Spin n, d.b y * ∫ x, conj (wf g (Fin.cons 0 s) (Fin.cons y x)) * d.w.ψ s x := by
    have h1 : ∀ σ (s : Spin n), ∫ x, conj (wf g (Fin.cons σ s) x) * d.T 0 (Fin.cons σ s) x
        = ∫ y, d.β σ y * ∫ x, conj (wf g (Fin.cons σ s) (Fin.cons y x)) * d.w.ψ s x := by
      intro σ s
      rw [integral_cons]
      simp only [T_zero_cons]
      rw [integral_prod _ (integrable_split d g σ s)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← integral_const_mul]
      simp only [mul_left_comm]
    rw [sum_spin_cons]
    simp only [h1]
    rw [Fin.sum_univ_two]
    have h0 : d.β 0 = d.b := rfl
    have h2 : d.β 1 = 0 := rfl
    simp only [h0, h2, Pi.zero_apply, zero_mul, integral_zero, Finset.sum_const_zero, add_zero]
    rw [integral_finsetSum]
    intro s _
    refine ((integrable_split d g 0 s).integral_prod_left).congr (Eventually.of_forall fun y => ?_)
    simp only [h0]
    rw [← integral_const_mul]
    simp only [mul_left_comm]
  -- the annihilation operator
  have hint : ∀ σ, Integrable fun y => (conj ((d.orb y) σ)) • fld g y σ := by
    intro σ
    have hc : MemLp (fun y => (d.orb y) σ) 2 volume := memLp_component d.orb σ
    refine (hc.norm.integrable_mul (hF.memLp σ).norm).mono'
      (hc.star.aestronglyMeasurable.smul (hF.memLp σ).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, RCLike.norm_conj]
    rfl
  have hann : (ann d.orb g : Sec n) = ∫ y, (conj (d.b y)) • fld g y 0 := by
    rw [hF.ann_eq d.orb, Fin.sum_univ_two]
    have e0 : (∫ y, (conj ((d.orb y) 0)) • fld g y 0) = ∫ y, (conj (d.b y)) • fld g y 0 := by
      refine integral_congr_ae ?_
      filter_upwards [orb_ae d] with y hy
      rw [hy]
      rfl
    have e1 : (∫ y, (conj ((d.orb y) 1)) • fld g y 1) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [orb_ae d] with y hy
      have : d.β 1 y = 0 := rfl
      rw [hy, this, map_zero, zero_smul]
      rfl
    rw [e0, e1, add_zero]
  have hint0 : Integrable fun y => (conj (d.b y)) • fld g y 0 := by
    refine (hint 0).congr ?_
    filter_upwards [orb_ae d] with y hy
    rw [hy]
    rfl
  have hfld : ∀ᵐ y : E3, (inner ℂ d.w.toL2 (fld g y 0) : ℂ)
      = conj ((Real.sqrt ((n : ℝ) + 1) : ℂ)
        * ∑ s : Spin n, ∫ x, conj (wf g (Fin.cons 0 s) (Fin.cons y x)) * d.w.ψ s x) := by
    have h : ∀ᵐ y : E3, ∀ s : Spin n, ∀ᵐ x : Pos n, wf (fld g y 0) s x
        = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf g (Fin.cons 0 s) (Fin.cons y x) :=
      eventually_all.2 fun s => fld_ae g 0 s
    filter_upwards [h] with y hy
    rw [← inner_conj_symm, inner_sec (fld g y 0) d.w.toL2
      (f := fun s x => (Real.sqrt ((n : ℝ) + 1) : ℂ) * wf g (Fin.cons 0 s) (Fin.cons y x))
      (g := d.w.ψ) hy (fun s => d.w.coeFn_toL2 s)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal, mul_assoc]
  have key : (inner ℂ d.w.toL2 (ann d.orb g : Sec n) : ℂ)
      = conj ((Real.sqrt ((n : ℝ) + 1) : ℂ) * ∑ s, ∫ x, conj (wf g s x) * d.T 0 s x) := by
    rw [hann, ← integral_inner hint0, hI, ← integral_const_mul, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hfld] with y hy
    rw [inner_smul_right, hy, ← Finset.mul_sum]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [← inner_conj_symm, key, Complex.conj_conj]

/-- The trial state is `a*(b) w`. -/
theorem cre_eq_state : (cre d.orb (d.w.toL2) : Sec (n + 1)) = d.state.toL2 := by
  refine ext_inner_left ℂ fun g => ?_
  rw [cre, ContinuousLinearMap.adjoint_inner_right, inner_ann_eq, inner_state_eq]

end Results.Wall.Insertion
