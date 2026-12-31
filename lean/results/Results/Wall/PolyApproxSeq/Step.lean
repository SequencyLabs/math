import Results.Wall.PolyApproxSeq.Change

/-! Package A55: the estimate on one cube. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin Wavefn H1State)
open Results.Wall.SlicesAux (WeakD)

noncomputable section

namespace Results.Wall.PolyApx

/-! ### Polynomials -/

/-- Substituting polynomials of degree at most one does not raise the degree. -/
theorem totalDegree_aeval_le (g : Fin 3 → MvPolynomial (Fin 3) ℂ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial (Fin 3) ℂ) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hg i)).trans_eq (mul_one _))

/-- The polynomial `x ↦ p(c + a x)`. -/
def shiftP (c : E3) (a : ℝ) (p : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (c i : ℂ)
    + MvPolynomial.C (a : ℂ) * MvPolynomial.X i) p

/-- A shift does not raise the degree. -/
theorem totalDegree_shiftP (c : E3) (a : ℝ) (p : MvPolynomial (Fin 3) ℂ) :
    (shiftP c a p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le _ (fun i => ?_) p
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]

/-- The value of the shifted polynomial. -/
theorem eval_shiftP (c x : E3) (a : ℝ) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (shiftP c a p) = pe p (c + a • x) := by
  have h := MvPolynomial.comp_aeval_apply (R := ℂ)
    (f := fun i => MvPolynomial.C (c i : ℂ) + MvPolynomial.C (a : ℂ) * MvPolynomial.X i)
    (MvPolynomial.aeval (fun i => (x i : ℂ))) p
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply] at h
  simp only [MvPolynomial.aeval_eq_eval] at h
  unfold shiftP pe
  refine h.trans ?_
  congr 2
  funext i
  simp

/-- Zero is a polynomial. -/
theorem isPoly_zero (d : ℕ) (hd : 0 < d) : IsPoly d fun _ => 0 :=
  ⟨0, by simpa using hd, fun x => by simp⟩

/-- Finite sums of polynomials of degree `< d`. -/
theorem isPoly_sum {d : ℕ} (hd : 0 < d) {ι : Type*} (s : Finset ι) {F : ι → E3 → ℂ}
    (h : ∀ i ∈ s, IsPoly d (F i)) : IsPoly d fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPoly_zero d hd
  | insert a s ha ih =>
    obtain ⟨p, p1, p2⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, q1, q2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt p1 q1), fun x => ?_⟩
    dsimp only at q2 ⊢
    rw [Finset.sum_insert ha, p2, q2, map_add]

/-! ### The data of one cube -/

/-- Everything that depends on the cube only. -/
structure CubeData (m L : ℕ) (CP s : ℝ) (q : E3) where
  nE : ℕ
  p : Fin nE → MvPolynomial (Fin 3) ℂ
  e : Fin nE → Lp ℂ 2 (muc s q)
  χ : (Fin 3 → Fin L) → Lp ℂ 2 (muc s q)
  J : ℕ
  f : Fin J → Lp ℂ 2 (muc s q)
  he : Orthonormal ℂ e
  deg : ∀ i, (p i).totalDegree < m
  ep : ∀ i, e i =ᵐ[muc s q] pe (p i)
  hχ : Orthonormal ℂ χ
  hf : Orthonormal ℂ f
  card : J ≤ L ^ 3
  fam : ∀ v : Lp ℂ 2 (muc s q), ‖v - ∑ i, (inner ℂ (e i) v : ℂ) • e i‖ ^ 2
    ≤ 2 * ∑ j, ‖(inner ℂ (f j) v : ℂ)‖ ^ 2
      + 8 * ‖v - ∑ k, (inner ℂ (χ k) v : ℂ) • χ k‖ ^ 2
  orth : ∀ j (q' : MvPolynomial (Fin 3) ℂ), q'.totalDegree < m →
    ∫ x, conj (f j x) * pe q' x ∂muc s q = 0
  poinc : ∀ (v : E3 → ℂ) (g : Fin 3 → E3 → ℂ), MemLp v 2 volume → (∀ b, MemLp (g b) 2 volume) →
    (∀ b, WeakD volume v (g b) (EuclideanSpace.single b 1)) →
      sq (muc s q) (fun x => v x - ∑ β, χ β x * ∫ x', conj (χ β x') * v x' ∂muc s q)
        ≤ CP * (s / L) ^ 2 * ∑ b, sq (muc s q) (g b)

/-- The data exist, with a Poincaré constant that does not depend on the cube. -/
theorem exists_cubeData : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ (m L : ℕ), 1 ≤ m → 0 < L →
    ∀ (s : ℝ) (q : E3), 0 < s → Nonempty (CubeData m L CP s q) := by
  obtain ⟨CP, hCP, hsub⟩ := exists_sub
  refine ⟨CP, hCP, fun m L hm hL s q hs => ?_⟩
  obtain ⟨nE, p, e, he, deg, ep, orth⟩ := poly_onb m hm s q
  obtain ⟨χ, hχ, poinc⟩ := hsub L hL s q hs
  obtain ⟨J, f, hf, hJ, hfe, fam⟩ := fam_bound he hχ
  exact ⟨{
    nE := nE, p := p, e := e, χ := χ, J := J, f := f, he := he, deg := deg, ep := ep
    hχ := hχ, hf := hf
    card := hJ.trans (by simp)
    fam := fam
    orth := fun j q' hq => orth q' hq (f j) fun i => hfe j i
    poinc := poinc }⟩

/-! ### The estimate -/

/-- A sum over spins, split into the first two and the rest. -/
theorem sum_spin {n : ℕ} (g : Spin (n + 2) → ℝ) :
    ∑ σ, g σ = ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ t : Spin n, g (Fin.cons σ₁ (Fin.cons σ₂ t)) := by
  have h : ∀ (N : ℕ) (g : (Fin (N + 1) → Fin 2) → ℝ),
      ∑ σ, g σ = ∑ a : Fin 2, ∑ t : Fin N → Fin 2, g (Fin.cons a t) := by
    intro N g
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (N + 1) => Fin 2) g, Fintype.sum_prod_type]
    rfl
  change ∑ σ : Fin (n + 2) → Fin 2, g σ = _
  rw [h (n + 1) g]
  exact Finset.sum_congr rfl fun a _ => h n _

variable {n r : ℕ}

/-- The polynomial on one cube and its error. -/
theorem cube_step {m L : ℕ} (hm : 1 ≤ m) {CP s : ℝ} {q : E3} (D : CubeData m L CP s q)
    {U : Set E3} (hU : MeasurableSet U) (Ψ : Fin r → H1State (n + 2)) (κ : ℝ)
    (hκ : κ ^ 2 = ((n : ℝ) + 2) * ((n : ℝ) + 1))
    (F : Fin r × Spin (n + 2) → E3 × E3 × Pos n → ℂ)
    (G : Fin 3 → Fin r × Spin (n + 2) → E3 × E3 × Pos n → ℂ)
    (hFm : ∀ l, StronglyMeasurable (F l))
    (hF : ∀ l, F l =ᵐ[volume.prod (volume.prod volume)]
      fun w => (κ : ℂ) * (Ψ l.1).ψ l.2 (eT n w))
    (hG : ∀ b l, G b l =ᵐ[volume.prod (volume.prod volume)]
      fun w => (κ : ℂ) * (Ψ l.1).grad 0 b l.2 (eT n w)) :
    ∃ P : Fin r × Spin (n + 2) → Pos (n + 2) → ℂ, (∀ l, Measurable (P l)) ∧
      (∀ l (z : Pos (n + 2)), IsPoly (2 * m) fun x => P l (toPair (Function.update z 0 x))) ∧
      (∀ l, MemLp (fun w => F l w - P l (eT n w)) 2
        ((muc s q).prod ((muc s q).prod (volume.restrict (outs U n))))) ∧
      ∑ l, sq ((muc s q).prod ((muc s q).prod (volume.restrict (outs U n))))
          (fun w => F l w - P l (eT n w))
        ≤ 72 * (CP * (s / L) ^ 2 * ∑ l, ∑ b,
            sq ((muc s q).prod ((muc s q).prod (volume.restrict (outs U n)))) (G b l))
          + 16 * ∑ j, ∑ β, ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ a,
            ‖out U n (two (orbQ σ₁ (D.f j)) (orbQ σ₂ (D.χ β)) (Ψ a).toL2)‖ ^ 2 := by
  set μ := muc s q with hμ
  set ν := (volume : Measure (Pos n)).restrict (outs U n) with hν
  set ρ := μ.prod (μ.prod ν) with hρ
  have le : ρ ≤ volume.prod (volume.prod volume) := by
    rw [hρ, hμ, hν, muc, Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have le2 : μ.prod ν ≤ volume.prod volume := by
    rw [hμ, hν, muc, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have mF0 : ∀ l, MemLp (F l) 2 (volume.prod (volume.prod volume)) := fun l =>
    ((((Ψ l.1).ψ_memLp l.2).comp_measurePreserving (mp_eT n)).const_mul (κ : ℂ)).ae_eq (hF l).symm
  have mG0 : ∀ b l, MemLp (G b l) 2 (volume.prod (volume.prod volume)) := fun b l =>
    ((((Ψ l.1).grad_memLp 0 b l.2).comp_measurePreserving (mp_eT n)).const_mul
      (κ : ℂ)).ae_eq (hG b l).symm
  have mF : ∀ l, MemLp (F l) 2 ρ := fun l => (mF0 l).mono_measure le
  have mG : ∀ b l, MemLp (G b l) 2 ρ := fun b l => (mG0 b l).mono_measure le
  set d : Fin r × Spin (n + 2) → Fin D.nE → Fin D.nE → Pos n → ℂ :=
    fun l i j => dcoef μ (D.e i) (D.e j) (F l) with hd
  have dm : ∀ l i j, Measurable (d l i j) := fun l i j => by
    have h1 : StronglyMeasurable (coef μ (D.e j) (fun w => F l (swpE w))) := by
      refine StronglyMeasurable.integral_prod_left' (μ := μ)
        (f := fun z : E3 × (E3 × Pos n) => conj (D.e j z.1) * F l (swpE z)) ?_
      exact ((RCLike.continuous_conj.comp_stronglyMeasurable
        (Lp.stronglyMeasurable (D.e j))).comp_measurable measurable_fst).mul
        ((hFm l).comp_measurable swpE.measurable)
    have h2 : StronglyMeasurable (d l i j) := by
      refine StronglyMeasurable.integral_prod_left' (μ := μ)
        (f := fun z : E3 × Pos n => conj (D.e i z.1) * coef μ (D.e j)
          (fun w => F l (swpE w)) z) ?_
      exact ((RCLike.continuous_conj.comp_stronglyMeasurable
        (Lp.stronglyMeasurable (D.e i))).comp_measurable measurable_fst).mul h1
    exact h2.measurable
  set P : Fin r × Spin (n + 2) → Pos (n + 2) → ℂ := fun l X =>
    ∑ i, ∑ j, pe (D.p i) (X 0) * pe (D.p j) (X 1) * d l i j (spec X) with hP
  have Pm : ∀ l, Measurable (P l) := fun l => by
    have sm : Measurable fun X : Pos (n + 2) => spec X :=
      Measurable.of_eval fun a => measurable_pi_apply _
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (((continuous_pe _).measurable.comp (measurable_pi_apply 0)).mul
      ((continuous_pe _).measurable.comp (measurable_pi_apply 1))).mul ((dm l i j).comp sm)
  have Pe : ∀ l, (fun w => P l (eT n w)) =ᵐ[ρ] proj D.e (two2 D.e (F l)) := by
    intro l
    have a1 : ∀ᵐ w ∂ρ, ∀ i, D.e i w.1 = pe (D.p i) w.1 :=
      ae_all_iff.2 fun i => Measure.quasiMeasurePreserving_fst.ae (D.ep i)
    have q2 : QuasiMeasurePreserving (fun w : E3 × E3 × Pos n => w.2.1) ρ μ :=
      Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
    have a2 : ∀ᵐ w ∂ρ, ∀ i, D.e i w.2.1 = pe (D.p i) w.2.1 :=
      ae_all_iff.2 fun i => q2.ae (D.ep i)
    filter_upwards [a1, a2, proj_two2 (ν := ν) D.e D.e (mF l)] with w h1 h2 h3
    rw [h3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h1 i, h2 j]
    rfl
  have mD : ∀ l, MemLp (fun w => F l w - P l (eT n w)) 2 ρ := fun l =>
    (mF l).sub ((memLp_proj D.e (memLp_two2 D.e (mF l))).ae_eq (Pe l).symm)
  refine ⟨P, Pm, fun l z => ?_, mD, ?_⟩
  · -- polynomials
    have e : ∀ x, P l (toPair (Function.update z 0 x))
        = ∑ i, ∑ j, pe (D.p i) (z 1 + (1 / 2 : ℝ) • x) * pe (D.p j) (z 1 + (-(1 / 2) : ℝ) • x)
            * d l i j (spec z) := by
      intro x
      have u0 : Function.update z 0 x 0 = x := Function.update_self _ _ _
      have u1 : Function.update z 0 x 1 = z 1 := Function.update_of_ne one_ne_zero _ _
      have us : spec (toPair (Function.update z 0 x)) = spec z := by
        funext a
        change Function.update z 0 x a.succ.succ = z a.succ.succ
        exact Function.update_of_ne (Fin.succ_ne_zero _) x z
      have t0 : toPair (Function.update z 0 x) 0 = z 1 + (1 / 2 : ℝ) • x := by
        change Function.update z 0 x 1 + (1 / 2 : ℝ) • Function.update z 0 x 0 = _
        rw [u0, u1]
      have t1 : toPair (Function.update z 0 x) 1 = z 1 + (-(1 / 2) : ℝ) • x := by
        change Function.update z 0 x 1 - (1 / 2 : ℝ) • Function.update z 0 x 0 = _
        rw [u0, u1, neg_smul, sub_eq_add_neg]
      simp only [hP, t0, t1, us]
    have d0 : 0 < 2 * m := by omega
    simp only [e]
    refine isPoly_sum d0 _ fun i _ => isPoly_sum d0 _ fun j _ => ?_
    refine ⟨shiftP (z 1) (1 / 2) (D.p i) * shiftP (z 1) (-(1 / 2)) (D.p j)
      * MvPolynomial.C (d l i j (spec z)), ?_, fun x => ?_⟩
    · have h1 := (MvPolynomial.totalDegree_mul
        (shiftP (z 1) (1 / 2) (D.p i) * shiftP (z 1) (-(1 / 2)) (D.p j))
        (MvPolynomial.C (d l i j (spec z))))
      have h2 := MvPolynomial.totalDegree_mul (shiftP (z 1) (1 / 2) (D.p i))
        (shiftP (z 1) (-(1 / 2)) (D.p j))
      have h3 := totalDegree_shiftP (z 1) (1 / 2) (D.p i)
      have h4 := totalDegree_shiftP (z 1) (-(1 / 2)) (D.p j)
      have h5 := D.deg i
      have h6 := D.deg j
      rw [MvPolynomial.totalDegree_C] at h1
      omega
    · rw [map_mul, map_mul, eval_shiftP, eval_shiftP, MvPolynomial.eval_C]
  -- the estimate
  set τ : Equiv.Perm (Fin r × Spin (n + 2)) :=
    Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.swap (0 : Fin (n + 2)) 1) (Equiv.refl (Fin 2))) with hτ
  have τa : ∀ l, τ l = (l.1, l.2 ∘ Equiv.swap (0 : Fin (n + 2)) 1) := fun l => rfl
  have anti : ∀ l, F (τ l) =ᵐ[ρ] fun z => -F l (swpE z) := by
    intro l
    have h1 := (mp_swp (μ := (volume : Measure E3)) (ν := (volume : Measure (Pos n)))
      ).quasiMeasurePreserving.ae (hF l)
    have h2 : ∀ᵐ w ∂volume.prod (volume.prod volume), F (τ l) w = -F l (swpE w) := by
      filter_upwards [h1, hF (τ l)] with w a b
      rw [b, a, τa]
      obtain ⟨x₁, x₂, y⟩ := w
      have hs := psi_swap (Ψ l.1) (l.2 0) (l.2 1) (fun k => l.2 k.succ.succ) x₂ x₁ y
      have c1 : (Fin.cons (l.2 0) (Fin.cons (l.2 1) fun k : Fin n => l.2 k.succ.succ)
          : Spin (n + 2)) = l.2 := cons_two l.2
      have c2 : (Fin.cons (l.2 1) (Fin.cons (l.2 0) fun k : Fin n => l.2 k.succ.succ)
          : Spin (n + 2)) = l.2 ∘ Equiv.swap (0 : Fin (n + 2)) 1 := by
        rw [← cons_swap, c1]
      rw [c1, c2] at hs
      change (κ : ℂ) * (Ψ l.1).ψ (l.2 ∘ Equiv.swap (0 : Fin (n + 2)) 1) (eT n (x₁, x₂, y))
        = -((κ : ℂ) * (Ψ l.1).ψ l.2 (eT n (x₂, x₁, y)))
      rw [hs, mul_neg]
    exact ae_mono le h2
  have T := tensor_bound (ν := ν) τ mF anti D.he D.hχ D.fam
  have e1 : ∑ l, sq ρ (fun w => F l w - P l (eT n w))
      = ∑ l, sq ρ (fun w => F l w - proj D.e (two2 D.e (F l)) w) := by
    refine Finset.sum_congr rfl fun l _ => sq_congr ?_
    filter_upwards [Pe l] with w hw
    rw [hw]
  have poin : ∀ l, sq ρ (fun z => F l z - proj D.χ (F l) z)
      ≤ CP * (s / L) ^ 2 * ∑ b, sq ρ (G b l) := by
    intro l
    have sl := ae_grad_slice (Ψ l.1) l.2 (fun w => (Ψ l.1).ψ l.2 (eT n w))
      (fun b w => (Ψ l.1).grad 0 b l.2 (eT n w)) (EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    have eqF : ∀ᵐ w : E3 × Pos n ∂volume.prod volume, ∀ᵐ x : E3,
        F l (x, w) = (κ : ℂ) * (Ψ l.1).ψ l.2 (eT n (x, w)) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hF l))
    have eqG : ∀ᵐ w : E3 × Pos n ∂volume.prod volume, ∀ b, ∀ᵐ x : E3,
        G b l (x, w) = (κ : ℂ) * (Ψ l.1).grad 0 b l.2 (eT n (x, w)) :=
      ae_all_iff.2 fun b => Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hG b l))
    have sl' : ∀ᵐ w : E3 × Pos n ∂volume.prod volume, MemLp (fun x => F l (x, w)) 2 volume ∧
        (∀ b, MemLp (fun x => G b l (x, w)) 2 volume) ∧
        ∀ b, WeakD volume (fun x => F l (x, w)) (fun x => G b l (x, w))
          (EuclideanSpace.single b 1) := by
      filter_upwards [sl, eqF, eqG] with w h a b
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨(h1.const_mul (κ : ℂ)).ae_eq (EventuallyEq.symm a),
        fun c => ((h2 c).const_mul (κ : ℂ)).ae_eq (EventuallyEq.symm (b c)), fun c => ?_⟩
      exact ((h3 c).const_mul (κ : ℂ)).congr (EventuallyEq.symm a) (EventuallyEq.symm (b c))
    exact sq_sub_proj_grad (ν := μ.prod ν) D.poinc (mF l) (fun b => mG b l) (ae_mono le2 sl')
  have coefs : ∑ l, ∑ j, ∑ β, sq ν (dcoef μ (D.f j) (D.χ β) (F l))
      = ∑ j, ∑ β, ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ a,
          ‖out U n (two (orbQ σ₁ (D.f j)) (orbQ σ₂ (D.χ β)) (Ψ a).toL2)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    have one : ∀ (σ₁ σ₂ : Fin 2) (a : Fin r),
        ‖out U n (two (orbQ σ₁ (D.f j)) (orbQ σ₂ (D.χ β)) (Ψ a).toL2)‖ ^ 2
          = ∑ t : Spin n, sq ν (dcoef μ (D.f j) (D.χ β)
              (F (a, Fin.cons σ₁ (Fin.cons σ₂ t)))) := by
      intro σ₁ σ₂ a
      refine norm_sq_out_two hU σ₁ σ₂ (D.f j) (D.χ β) (Ψ a).toL2
        (fun t => F (a, Fin.cons σ₁ (Fin.cons σ₂ t))) κ (fun t => ?_) hκ
      set σ : Spin (n + 2) := Fin.cons σ₁ (Fin.cons σ₂ t) with hσ
      have h1 : wf (Ψ a).toL2 σ =ᵐ[volume] (Ψ a).ψ σ := ((Ψ a).ψ_memLp σ).coeFn_toLp
      have h2 := (mp_eT n).quasiMeasurePreserving.ae h1
      refine ae_mono le ?_
      filter_upwards [h2, hF (a, σ)] with w x y
      rw [y]
      exact congrArg (fun z => (κ : ℂ) * z) x
    simp only [one]
    rw [Fintype.sum_prod_type]
    simp only [sum_spin (n := n)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.sum_comm]
  rw [e1]
  refine T.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by rw [coefs]))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => poin l

end Results.Wall.PolyApx
