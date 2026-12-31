import Results.Wall.PolyApproxSeq.Ann
import Results.Wall.Caccioppoli
import D69N.Route.OperatorCoreAuxHardy

/-! Package A55: the variables `(x₁, x₂, y)` and the `H¹` bound of the pair in these variables. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin Wavefn H1State HasWeakPartial)
open Results.Wall.SlicesAux (WeakD)

noncomputable section

namespace Results.Wall.PolyApx

variable {n : ℕ}

/-- `(x₁, x₂, y) ↦ (x₁, x₂, y₁, …, yₙ)`. -/
def eT (n : ℕ) : (E3 × E3 × Pos n) ≃L[ℝ] Pos (n + 2) :=
  (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ E3) (cns n)).trans (cns (n + 1))

/-- `eT` puts the two points in front. -/
theorem eT_apply (x₁ x₂ : E3) (y : Pos n) : eT n (x₁, x₂, y) = Fin.cons x₁ (Fin.cons x₂ y) := rfl

/-- `eT` preserves the measure. -/
theorem mp_eT (n : ℕ) :
    MeasurePreserving (eT n) (volume.prod (volume.prod volume)) volume :=
  (mp_cns (n + 1)).comp ((MeasurePreserving.id (volume : Measure E3)).prod (mp_cns n))

/-- A family is its first two members followed by the rest. -/
theorem cons_two {α : Type*} (X : Fin (n + 2) → α) :
    Fin.cons (X 0) (Fin.cons (X 1) fun a : Fin n => X a.succ.succ) = X := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  rfl

/-- Exchanging the first two members of a family. -/
theorem cons_swap {α : Type*} (a b : α) (t : Fin n → α) :
    (Fin.cons a (Fin.cons b t) : Fin (n + 2) → α) ∘ Equiv.swap 0 1
      = Fin.cons b (Fin.cons a t) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Function.comp_apply, Equiv.swap_apply_left]
    rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
    rfl
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (by rw [← Fin.succ_zero_eq_one]; exact fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
    rfl

/-- The wavefunction is antisymmetric in `x₁, x₂`. -/
theorem psi_swap (Ψ : H1State (n + 2)) (a b : Fin 2) (t : Spin n) (x₁ x₂ : E3) (y : Pos n) :
    Ψ.ψ (Fin.cons b (Fin.cons a t)) (eT n (x₂, x₁, y))
      = -Ψ.ψ (Fin.cons a (Fin.cons b t)) (eT n (x₁, x₂, y)) := by
  have h := Ψ.antisymm (Equiv.swap 0 1) (Fin.cons a (Fin.cons b t)) (eT n (x₁, x₂, y))
  rw [eT_apply, cons_swap, cons_swap, Equiv.Perm.sign_swap (zero_ne_one)] at h
  rw [eT_apply, eT_apply, h]
  push_cast
  ring

/-! ### The pair variables -/

/-- `(x, c, y) ↦ (c + x/2, c - x/2, y)` as a linear equivalence. -/
def toPairL (n : ℕ) : Pos (n + 2) ≃L[ℝ] Pos (n + 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := toPair
      map_add' := fun z w => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [toPair, Pi.add_apply, Fin.cons_zero]
          module
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [toPair, Pi.add_apply, Fin.cons_succ, Fin.cons_zero]
          module
        · simp only [toPair, Pi.add_apply, Fin.cons_succ]
      map_smul' := fun c z => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [toPair, Pi.smul_apply, Fin.cons_zero, RingHom.id_apply]
          module
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [toPair, Pi.smul_apply, Fin.cons_succ, Fin.cons_zero, RingHom.id_apply]
          module
        · simp only [toPair, Pi.smul_apply, Fin.cons_succ, RingHom.id_apply]
      invFun := fun X => Fin.cons (X 0 - X 1) (Fin.cons ((1 / 2 : ℝ) • (X 0 + X 1))
        fun a => X a.succ.succ)
      left_inv := fun z => by
        conv_rhs => rw [← cons_two z]
        have e0 : toPair z 0 = z 1 + (1 / 2 : ℝ) • z 0 := rfl
        have e1 : toPair z 1 = z 1 - (1 / 2 : ℝ) • z 0 := rfl
        have e2 : ∀ a : Fin n, toPair z a.succ.succ = z a.succ.succ := fun a => rfl
        dsimp only
        rw [e0, e1]
        simp only [e2]
        congr 1
        · module
        congr 1
        module
      right_inv := fun X => by
        conv_rhs => rw [← cons_two X]
        unfold toPair
        have e0 : ∀ (a b : E3) (t : Pos n), (Fin.cons a (Fin.cons b t) : Pos (n + 2)) 0 = a :=
          fun _ _ _ => rfl
        have e1 : ∀ (a b : E3) (t : Pos n), (Fin.cons a (Fin.cons b t) : Pos (n + 2)) 1 = b :=
          fun _ _ _ => rfl
        have e2 : ∀ (a b : E3) (t : Pos n) (i : Fin n),
            (Fin.cons a (Fin.cons b t) : Pos (n + 2)) i.succ.succ = t i := fun _ _ _ _ => rfl
        simp only [e0, e1, e2]
        congr 1
        · module
        congr 1
        module }

/-- `toPairL` is `toPair`. -/
theorem toPairL_apply (z : Pos (n + 2)) : toPairL n z = toPair z := rfl

/-- `toPair` in the variables `(x, c, y)`. -/
theorem toPair_eT (x c : E3) (y : Pos n) :
    toPair (eT n (x, c, y)) = eT n (c + (1 / 2 : ℝ) • x, c - (1 / 2 : ℝ) • x, y) := rfl

/-- A shear of the first two variables preserves the measure. -/
theorem mp_shear {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] {g : E3 → E3 → E3}
    (hg : Measurable (Function.uncurry g))
    (h : ∀ x, MeasurePreserving (g x) (volume : Measure E3) volume) :
    MeasurePreserving (fun p : E3 × E3 × Y => (p.1, g p.1 p.2.1, p.2.2))
      (volume.prod (volume.prod ν)) (volume.prod (volume.prod ν)) := by
  have h0 : MeasurePreserving (fun p : E3 × E3 => (p.1, g p.1 p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure E3)).skew_product (g := g) hg
      (Eventually.of_forall fun x => (h x).map_eq)
  have h1 := measurePreserving_prodAssoc (volume : Measure E3) (volume : Measure E3) ν
  exact h1.comp ((h0.prod (MeasurePreserving.id ν)).comp h1.symm)

/-- The shear `c ↦ c - x/2`. -/
theorem mp_shear1 {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] :
    MeasurePreserving (fun p : E3 × E3 × Y => (p.1, p.2.1 - (1 / 2 : ℝ) • p.1, p.2.2))
      (volume.prod (volume.prod ν)) (volume.prod (volume.prod ν)) :=
  mp_shear ν (g := fun x c => c - (1 / 2 : ℝ) • x)
    (show Measurable fun p : E3 × E3 => p.2 - (1 / 2 : ℝ) • p.1 by fun_prop)
    fun x => measurePreserving_sub_right (volume : Measure E3) ((1 / 2 : ℝ) • x)

/-- Exchange of the first two variables preserves the measure. -/
theorem mp_exch {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] :
    MeasurePreserving (swpE (X := E3) (Y := Y))
      (volume.prod (volume.prod ν)) (volume.prod (volume.prod ν)) :=
  mp_swp

/-- The shear `x ↦ x + x₂`. -/
theorem mp_shear2 {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] :
    MeasurePreserving (fun p : E3 × E3 × Y => (p.1 + p.2.1, p.2))
      (volume.prod (volume.prod ν)) (volume.prod (volume.prod ν)) := by
  have s := mp_shear ν (g := fun x c => c + x)
    (show Measurable fun p : E3 × E3 => p.2 + p.1 by fun_prop)
    fun x => measurePreserving_add_right (volume : Measure E3) x
  exact (mp_exch ν).comp (s.comp (mp_exch ν))

/-- The change to pair variables preserves the measure. -/
theorem mp_toPair (n : ℕ) : MeasurePreserving (toPairL n) volume volume := by
  have s1 := mp_shear1 (volume : Measure (Pos n))
  have s3 := mp_shear2 (volume : Measure (Pos n))
  have h := (mp_eT n).comp (s3.comp (s1.comp
    ((mp_eT n).symm (eT n).toHomeomorph.toMeasurableEquiv)))
  have e : ⇑(toPairL n) = (eT n) ∘ (fun p : E3 × E3 × Pos n => (p.1 + p.2.1, p.2))
      ∘ (fun p : E3 × E3 × Pos n => (p.1, p.2.1 - (1 / 2 : ℝ) • p.1, p.2.2)) ∘ (eT n).symm := by
    funext z
    obtain ⟨⟨x, c, y⟩, rfl⟩ := (eT n).surjective z
    simp only [Function.comp_apply, (eT n).symm_apply_apply, toPairL_apply, toPair_eT]
    congr 1
    refine Prod.ext ?_ rfl
    dsimp only
    module
  rw [e]
  exact h

/-! ### Weak derivatives -/

/-- A weak partial derivative is a weak directional derivative. -/
theorem weakD_of_weak {N : ℕ} {f g : Pos N → ℂ} {j : Fin N} {a : Fin 3}
    (h : HasWeakPartial f g j a) :
    WeakD volume f g (Pi.single j (EuclideanSpace.single a 1)) := fun φ h1 h2 => h φ ⟨h1, h2⟩

/-- The weak derivative is linear in the direction. -/
theorem weakD_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f g g' : E → ℂ} {v v' : E} (h : WeakD μ f g v) (h' : WeakD μ f g' v')
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ) (a b : ℝ) :
    WeakD μ f (fun x => (a : ℂ) * g x + (b : ℂ) * g' x) (a • v + b • v') := by
  intro φ h1 h2
  have i : ∀ w, Integrable (fun x => f x * fderiv ℝ φ x w) μ := fun w =>
    hf.integrable_mul (SlicesAux.memLp_fderiv_apply h1 h2 w)
  have j : ∀ u : E → ℂ, MemLp u 2 μ → Integrable (fun x => u x * φ x) μ := fun u hu =>
    hu.integrable_mul (SlicesAux.memLp_testFn h1 h2)
  have e1 : ∀ x, f x * fderiv ℝ φ x (a • v + b • v')
      = (a : ℂ) * (f x * fderiv ℝ φ x v) + (b : ℂ) * (f x * fderiv ℝ φ x v') := fun x => by
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    ring
  have e2 : ∀ x, ((a : ℂ) * g x + (b : ℂ) * g' x) * φ x
      = (a : ℂ) * (g x * φ x) + (b : ℂ) * (g' x * φ x) := fun x => by ring
  simp only [e1, e2]
  rw [integral_add ((i v).const_mul _) ((i v').const_mul _),
    integral_add ((j g hg).const_mul _) ((j g' hg').const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, h φ h1 h2, h' φ h1 h2]
  ring

/-- For almost every `(x₂, y)` the wavefunction is in `H¹` as a function of `x₁`. -/
theorem ae_grad_slice (Ψ : H1State (n + 2)) (σ : Spin (n + 2)) (F : E3 × E3 × Pos n → ℂ)
    (G : Fin 3 → E3 × E3 × Pos n → ℂ)
    (hF : F =ᵐ[volume.prod (volume.prod volume)] fun p => Ψ.ψ σ (eT n p))
    (hG : ∀ b, G b =ᵐ[volume.prod (volume.prod volume)] fun p => Ψ.grad 0 b σ (eT n p)) :
    ∀ᵐ w : E3 × Pos n ∂volume.prod volume, MemLp (fun x => F (x, w)) 2 volume ∧
      (∀ b, MemLp (fun x => G b (x, w)) 2 volume) ∧
      ∀ b, WeakD volume (fun x => F (x, w)) (fun x => G b (x, w))
        (EuclideanSpace.single b 1) := by
  have mF : MemLp F 2 (volume.prod (volume.prod volume)) :=
    ((Ψ.ψ_memLp σ).comp_measurePreserving (mp_eT n)).ae_eq hF.symm
  have mG : ∀ b, MemLp (G b) 2 (volume.prod (volume.prod volume)) := fun b =>
    ((Ψ.grad_memLp 0 b σ).comp_measurePreserving (mp_eT n)).ae_eq (hG b).symm
  have dir : ∀ v : E3, (eT n).symm (Pi.single 0 v) = (v, 0) := fun v => by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Pi.single_eq_same]
      rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      rfl
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      rfl
  have W : ∀ b, WeakD (volume.prod (volume.prod volume)) F (G b)
      (EuclideanSpace.single b 1, 0) := fun b => by
    have h := SlicesAux.WeakD.comp_equiv (eT n) (mp_eT n) (weakD_of_weak (Ψ.weak 0 b σ))
    rw [dir] at h
    exact h.congr hF.symm (hG b).symm
  have s := ae_all_iff.2 fun b => SlicesAux.WeakD.sect (W b) mF (mG b)
  filter_upwards [s, ae_slice_memLp mF, ae_all_iff.2 fun b => ae_slice_memLp (mG b)]
    with w h1 h2 h3
  exact ⟨h2, h3, h1⟩

/-- The `H¹` bound of `pair_bound` for the derivative in `x₁`. -/
theorem pair_grad {ρ R C₁ K₀ ε C κ : ℝ} {r : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}
    (A : PairSys ρ R C₁ K₀ ε u) (Ψ : Fin r → H1State (n + 2))
    (hu : ∀ l z, u l z = (κ : ℂ) * (Ψ l.1).ψ l.2 (toPair z))
    (hC : ∑ l, ∫ z in {z : Pos (n + 2) | ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 27 / 10 * ρ},
        ((∑ i, (‖(A.h2 l).d 0 i z‖ ^ 2 + ‖(A.h2 l).d 1 i z‖ ^ 2))
          + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 + ‖u l z‖ ^ 2) ≤ C) :
    ∑ l : Lab r n, ∑ b, ∫ X in toPairL n '' {z : Pos (n + 2) | ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 27 / 10 * ρ},
      ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2 ≤ 2 * C := by
  set T := {z : Pos (n + 2) | ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 27 / 10 * ρ} with hT
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  set ψ := (Ψ l.1).ψ l.2 with hψ
  have mψ : MemLp ψ 2 volume := (Ψ l.1).ψ_memLp l.2
  have hul : (A.h2 l).u = u l := A.h2u l
  have key : ∀ b, (fun z => (κ : ℂ) * (Ψ l.1).grad 0 b l.2 (toPairL n z))
      =ᵐ[volume] fun z => (A.h2 l).d 0 b z + (1 / 2 : ℂ) * (A.h2 l).d 1 b z := by
    intro b
    set g : Fin (n + 2) → Pos (n + 2) → ℂ := fun j => (Ψ l.1).grad j b l.2 with hg
    have mg : ∀ j, MemLp (g j) 2 volume := fun j => (Ψ l.1).grad_memLp j b l.2
    have w : ∀ j, WeakD volume ψ (g j) (Pi.single j (EuclideanSpace.single b 1)) := fun j =>
      weakD_of_weak ((Ψ l.1).weak j b l.2)
    have dir : ∀ (j : Fin (n + 2)) (a₀ a₁ : ℝ),
        toPairL n (Pi.single j (EuclideanSpace.single b 1))
            = a₀ • (Pi.single 0 (EuclideanSpace.single b 1) : Pos (n + 2))
              + a₁ • (Pi.single 1 (EuclideanSpace.single b 1) : Pos (n + 2)) →
        ∀ d : Pos (n + 2) → ℂ, WeakD volume (u l) d (Pi.single j (EuclideanSpace.single b 1)) →
          MemLp d 2 volume →
            d =ᵐ[volume] fun z => (κ : ℂ) * ((a₀ : ℂ) * g 0 (toPairL n z)
              + (a₁ : ℂ) * g 1 (toPairL n z)) := by
      intro j a₀ a₁ hj d hd md
      have h1 := weakD_lin (w 0) (w 1) mψ (mg 0) (mg 1) a₀ a₁
      rw [← hj] at h1
      have h2 := SlicesAux.WeakD.comp_equiv (toPairL n) (mp_toPair n) h1
      rw [(toPairL n).symm_apply_apply] at h2
      have h3 := (h2.const_mul (κ : ℂ)).congr
        (show (fun z => (κ : ℂ) * ψ (toPairL n z)) =ᵐ[volume] u l from
          Eventually.of_forall fun z => (hu l z).symm) (EventuallyEq.rfl)
      refine SlicesAux.WeakD.unique hd h3 md ?_
      exact ((((mg 0).const_mul _).add ((mg 1).const_mul _)).comp_measurePreserving
        (mp_toPair n)).const_mul _
    have pv : ∀ (x c : E3), toPairL n (Fin.cons x (Fin.cons c (0 : Pos n)))
        = Fin.cons (c + (1 / 2 : ℝ) • x) (Fin.cons (c - (1 / 2 : ℝ) • x) (0 : Pos n)) :=
      fun x c => rfl
    have s0 : ∀ v : E3, (Pi.single 0 v : Pos (n + 2)) = Fin.cons v (Fin.cons 0 (0 : Pos n)) := by
      intro v
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Pi.single_eq_same]
        rfl
      refine Fin.cases ?_ (fun k => ?_) j
      · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
        rfl
      · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
        rfl
    have s1 : ∀ v : E3, (Pi.single 1 v : Pos (n + 2)) = Fin.cons 0 (Fin.cons v (0 : Pos n)) := by
      intro v
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Pi.single_eq_of_ne zero_ne_one]
        rfl
      refine Fin.cases ?_ (fun k => ?_) j
      · rw [Fin.succ_zero_eq_one, Pi.single_eq_same]
        rfl
      · rw [Pi.single_eq_of_ne (by
          rw [← Fin.succ_zero_eq_one]
          exact fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
        rfl
    have cc : ∀ (a a' : ℝ) (v v' w w' : E3),
        a • (Fin.cons v (Fin.cons w (0 : Pos n)) : Pos (n + 2))
            + a' • (Fin.cons v' (Fin.cons w' (0 : Pos n)) : Pos (n + 2))
          = Fin.cons (a • v + a' • v') (Fin.cons (a • w + a' • w') (0 : Pos n)) := by
      intro a a' v v' w w'
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun k => ?_) j
      simp
    have d0 := dir 0 (1 / 2) (-(1 / 2)) (by
      rw [s0, s1, pv, cc]
      congr 1
      · module
      congr 1
      module) _ (by
        have h := weakD_of_weak ((A.h2 l).weak 0 b)
        rwa [hul] at h) ((A.h2 l).d_memLp 0 b)
    have d1 := dir 1 1 1 (by
      rw [s0, s1, pv, cc]
      congr 1
      · module
      congr 1
      module) _ (by
        have h := weakD_of_weak ((A.h2 l).weak 1 b)
        rwa [hul] at h) ((A.h2 l).d_memLp 1 b)
    filter_upwards [d0, d1] with z z0 z1
    rw [z0, z1]
    push_cast
    ring
  have md : ∀ (j : Fin (n + 2)) (i : Fin 3),
      Integrable (fun z => ‖(A.h2 l).d j i z‖ ^ 2) volume := fun j i =>
    int_sq ((A.h2 l).d_memLp j i)
  have mu : MemLp (u l) 2 volume := by
    have h := (A.h2 l).u_memLp
    rwa [hul] at h
  have hardy : Integrable (fun z : Pos (n + 2) => ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) volume := by
    have h := (D69N.integral_norm_sq_div_norm_sq_le_of_hasWeakPartial (A.h2 l).u
      (fun a => (A.h2 l).d 0 a) 0 (A.h2 l).u_memLp (fun a => (A.h2 l).d_memLp 0 a)
      (fun a => (A.h2 l).weak 0 a) (r := fun z => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0).differentiable
      (fun x a => by
        have h : fderiv ℝ (fun z : Pos (n + 2) => z 0) x
            = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0).fderiv
        rw [h, ContinuousLinearMap.proj_apply, Pi.single_eq_same])).1
    rwa [hul] at h
  set f : Pos (n + 2) → ℝ := fun z => (∑ i, (‖(A.h2 l).d 0 i z‖ ^ 2 + ‖(A.h2 l).d 1 i z‖ ^ 2))
    + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 + ‖u l z‖ ^ 2 with hf
  have ff : Integrable f volume :=
    ((integrable_finsetSum _ fun i _ => (md 0 i).add (md 1 i)).add hardy).add (int_sq mu)
  have each : ∀ b, Integrable (fun z => ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 (toPairL n z)‖ ^ 2)
      volume := fun b =>
    int_sq ((((Ψ l.1).grad_memLp 0 b l.2).comp_measurePreserving (mp_toPair n)).const_mul _)
  have img : ∀ b, ∫ X in toPairL n '' T, ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2
      = ∫ z in T, ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 (toPairL n z)‖ ^ 2 := fun b =>
    (mp_toPair n).setIntegral_image_emb (toPairL n).toHomeomorph.measurableEmbedding
      (fun X => ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2) T
  simp only [img]
  rw [← integral_finsetSum _ fun b _ => (each b).integrableOn, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun b _ => (each b).integrableOn)
    (ff.integrableOn.const_mul _) (ae_restrict_of_ae ?_)
  filter_upwards [ae_all_iff.2 key] with z hz
  have h1 : ∀ b, ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 (toPairL n z)‖ ^ 2
      ≤ 2 * (‖(A.h2 l).d 0 b z‖ ^ 2 + ‖(A.h2 l).d 1 b z‖ ^ 2) := by
    intro b
    rw [hz b]
    have h := norm_add_le ((A.h2 l).d 0 b z) ((1 / 2 : ℂ) * (A.h2 l).d 1 b z)
    have h2 : ‖(1 / 2 : ℂ) * (A.h2 l).d 1 b z‖ = 1 / 2 * ‖(A.h2 l).d 1 b z‖ := by
      rw [norm_mul]
      norm_num
    rw [h2] at h
    have h0 := norm_nonneg ((A.h2 l).d 0 b z + (1 / 2 : ℂ) * (A.h2 l).d 1 b z)
    nlinarith [mul_self_le_mul_self h0 h, norm_nonneg ((A.h2 l).d 1 b z),
      sq_nonneg (‖(A.h2 l).d 0 b z‖ - 1 / 2 * ‖(A.h2 l).d 1 b z‖),
      sq_nonneg (‖(A.h2 l).d 1 b z‖)]
  have h3 : 0 ≤ ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 := by positivity
  have h4 : 0 ≤ ‖u l z‖ ^ 2 := by positivity
  calc ∑ b, ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 (toPairL n z)‖ ^ 2
      ≤ ∑ b, 2 * (‖(A.h2 l).d 0 b z‖ ^ 2 + ‖(A.h2 l).d 1 b z‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => h1 b
    _ = 2 * ∑ b, (‖(A.h2 l).d 0 b z‖ ^ 2 + ‖(A.h2 l).d 1 b z‖ ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * f z := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        rw [hf]
        dsimp only
        linarith

end Results.Wall.PolyApx
