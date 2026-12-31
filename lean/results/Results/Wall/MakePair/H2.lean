import Results.Wall.MakePair.Geom
import Results.Wall.Slices.Weak

/-! Package A39: an `H²` function in the pair coordinates, and the Laplacian there. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn HasWeakPartial)
open Results.Wall.SlicesAux (WeakD memLp_fderiv_apply memLp_testFn)

noncomputable section

namespace Results.Wall.MakePairAux

variable {n m : ℕ}

/-- A weak partial derivative is a weak directional derivative. -/
theorem wd_of_partial {f g : Pos m → ℂ} {j : Fin m} {a : Fin 3} (h : HasWeakPartial f g j a) :
    WeakD volume f g (Pi.single j (EuclideanSpace.single a 1)) := fun φ h1 h2 => h φ ⟨h1, h2⟩

/-- The converse. -/
theorem partial_of_wd {f g : Pos m → ℂ} {j : Fin m} {a : Fin 3}
    (h : WeakD volume f g (Pi.single j (EuclideanSpace.single a 1))) : HasWeakPartial f g j a :=
  fun φ hφ => h φ hφ.1 hφ.2

/-- Weak derivatives are linear in the direction. -/
theorem wd_sum_dir {f : Pos m → ℂ} {ι : Type*} (t : Finset ι) (c : ι → ℝ) (v : ι → Pos m)
    (g : ι → Pos m → ℂ) (hf : MemLp f 2 volume) (hg : ∀ k ∈ t, MemLp (g k) 2 volume)
    (h : ∀ k ∈ t, WeakD volume f (g k) (v k)) :
    WeakD volume f (fun x => ∑ k ∈ t, (c k : ℂ) * g k x) (∑ k ∈ t, c k • v k) := by
  intro φ h1 h2
  have i1 : ∀ k ∈ t, Integrable fun x => (c k : ℂ) * (f x * fderiv ℝ φ x (v k)) := fun k _ =>
    (hf.integrable_mul (memLp_fderiv_apply h1 h2 _)).const_mul _
  have i2 : ∀ k ∈ t, Integrable fun x => (c k : ℂ) * (g k x * φ x) := fun k hk =>
    ((hg k hk).integrable_mul (memLp_testFn h1 h2)).const_mul _
  have e1 : ∀ x, f x * fderiv ℝ φ x (∑ k ∈ t, c k • v k)
      = ∑ k ∈ t, (c k : ℂ) * (f x * fderiv ℝ φ x (v k)) := by
    intro x
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Complex.real_smul]
    ring
  have e2 : ∀ x, (∑ k ∈ t, (c k : ℂ) * g k x) * φ x = ∑ k ∈ t, (c k : ℂ) * (g k x * φ x) := by
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  simp only [e1, e2]
  rw [integral_finsetSum t i1, integral_finsetSum t i2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, integral_const_mul, h k hk φ h1 h2, mul_neg]

/-- A constant factor passes through a weak derivative. -/
theorem wd_const {f g : Pos m → ℂ} {v : Pos m} (h : WeakD volume f g v) (c : ℂ) :
    WeakD volume (fun x => c * f x) (fun x => c * g x) v := h.const_mul c

/-! ### The matrix of `toPair` -/

/-- `toPair (e_j v) = Σ_k M_{kj} e_k v`. -/
def mm (k j : Fin (n + 2)) : ℝ :=
  Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (1 / 2) (Fin.cases (-(1 / 2)) fun _ => 0) k)
    (fun j' => Fin.cases
      (Fin.cases 1 (Fin.cases 1 fun _ => 0) k)
      (fun j'' => if k = j''.succ.succ then 1 else 0) j') j

/-- `mm` in the column of `x`. -/
theorem sum_mm_zero {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Fin (n + 2) → M) :
    ∑ k, mm k 0 • f k = (1 / 2 : ℝ) • f 0 - (1 / 2 : ℝ) • f 1 := by
  have a : mm (n := n) 0 0 = 1 / 2 := rfl
  have b : mm (n := n) (Fin.succ 0) 0 = -(1 / 2) := rfl
  have c : ∀ i : Fin n, mm i.succ.succ 0 = 0 := fun _ => rfl
  rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
  simp only [a, b, c, zero_smul, Finset.sum_const_zero, add_zero, neg_smul, sub_eq_add_neg]
  rfl

/-- `mm` in the column of `c`. -/
theorem sum_mm_one {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Fin (n + 2) → M) :
    ∑ k, mm k 1 • f k = f 0 + f 1 := by
  have a : mm (n := n) 0 1 = 1 := rfl
  have b : mm (n := n) (Fin.succ 0) 1 = 1 := rfl
  have c : ∀ i : Fin n, mm i.succ.succ 1 = 0 := fun _ => rfl
  rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
  simp only [a, b, c, zero_smul, Finset.sum_const_zero, add_zero, one_smul]
  rfl

/-- `mm` in the column of a spectator. -/
theorem sum_mm_two {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Fin (n + 2) → M) (j : Fin n) :
    ∑ k, mm k j.succ.succ • f k = f j.succ.succ := by
  rw [Finset.sum_eq_single j.succ.succ]
  · simp [mm]
  · intro k _ hk
    simp [mm, hk]
  · simp

/-- The image of a basis direction. -/
theorem toPair_single (j : Fin (n + 2)) (v : E3) :
    toPair (Pi.single j v) = ∑ k, mm k j • (Pi.single k v : Pos (n + 2)) := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by
    exact Fin.succ_ne_zero (0 : Fin (n + 1))
  have h0 : ∀ i : Fin n, (i.succ.succ : Fin (n + 2)) ≠ 0 := fun i => Fin.succ_ne_zero _
  have h1 : ∀ i : Fin n, (i.succ.succ : Fin (n + 2)) ≠ 1 := fun i h =>
    Fin.succ_ne_zero i (Fin.succ_injective _ h)
  have es : (Fin.succ 0 : Fin (n + 2)) = 1 := rfl
  refine Fin.cases ?_ (fun j' => ?_) j
  · rw [sum_mm_zero]
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [toPair, h10.symm]
    refine Fin.cases ?_ (fun i'' => ?_) i'
    · simp [toPair, es, h10]
    · simp [toPair, h0, h1]
  refine Fin.cases ?_ (fun j'' => ?_) j'
  · rw [es, sum_mm_one]
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [toPair, Pi.single_apply, h10.symm]
    refine Fin.cases ?_ (fun i'' => ?_) i'
    · simp [toPair, es, Pi.single_apply, h10]
    · simp [toPair, h0, h1]
  · rw [sum_mm_two]
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [toPair, Pi.single_apply, (h0 j'').symm, (h1 j'').symm]
    refine Fin.cases ?_ (fun i'' => ?_) i'
    · simp [toPair, es, Pi.single_apply, (h1 j'').symm, (h0 j'').symm]
    · simp [toPair, Pi.single_apply]

/-! ### The composite -/

/-- The weak derivative of `c f ∘ toPair` in the direction `(j, b)`. -/
theorem wd_pair {f : Pos (n + 2) → ℂ} {g : Fin (n + 2) → Pos (n + 2) → ℂ} {b : Fin 3} (c : ℂ)
    (hf : MemLp f 2 volume) (hg : ∀ k, MemLp (g k) 2 volume)
    (h : ∀ k, HasWeakPartial f (g k) k b) (j : Fin (n + 2)) :
    HasWeakPartial (fun z => c * f (toPair z))
      (fun z => c * ∑ k, (mm k j : ℂ) * g k (toPair z)) j b := by
  have W := wd_sum_dir Finset.univ (fun k => mm k j)
    (fun k => Pi.single k (EuclideanSpace.single b 1)) g hf (fun k _ => hg k)
    (fun k _ => wd_of_partial (h k))
  have W2 := W.comp_equiv (pairL n) (mp_pairL n)
  have e : (pairL n).symm (∑ k, mm k j • (Pi.single k (EuclideanSpace.single b 1) : Pos (n + 2)))
      = Pi.single j (EuclideanSpace.single b 1) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, pairL_apply, toPair_single]
  rw [e] at W2
  exact partial_of_wd (wd_const W2 c)

/-- A function of `L²` in the pair coordinates. -/
theorem memLp_pair {f : Pos (n + 2) → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun z => f (toPair z)) 2 volume :=
  hf.comp_measurePreserving (mp_pairL n)

/-- A linear combination of `L²` functions in the pair coordinates. -/
theorem memLp_comb {ι : Type*} (t : Finset ι) (d : ι → ℂ) {g : ι → Pos (n + 2) → ℂ}
    (hg : ∀ k ∈ t, MemLp (g k) 2 volume) :
    MemLp (fun z => ∑ k ∈ t, d k * g k (toPair z)) 2 volume :=
  memLp_finsetSum t fun k hk => (memLp_pair (hg k hk)).const_mul _

/-- `c H ∘ toPair` as an `H²` function. -/
def pairH2 (c : ℂ) (H : H2Fun (n + 2)) : H2Fun (n + 2) where
  u z := c * H.u (toPair z)
  d j b z := c * ∑ k, (mm k j : ℂ) * H.d k b (toPair z)
  dd j a k b z := c * ∑ l, (mm l k : ℂ) * ∑ i, (mm i j : ℂ) * H.dd i a l b (toPair z)
  u_memLp := (memLp_pair H.u_memLp).const_mul _
  d_memLp j b := (memLp_comb _ _ fun k _ => H.d_memLp k b).const_mul _
  dd_memLp j a k b := by
    refine MemLp.const_mul ?_ c
    refine memLp_finsetSum _ fun l _ => MemLp.const_mul ?_ _
    exact memLp_comb _ _ fun i _ => H.dd_memLp i a l b
  weak j b := wd_pair c H.u_memLp (fun k => H.d_memLp k b) (fun k => H.weak k b) j
  weak2 j a k b := by
    have hg : ∀ l, MemLp (fun x => ∑ i, (mm i j : ℂ) * H.dd i a l b x) 2 volume := fun l =>
      memLp_finsetSum _ fun i _ => (H.dd_memLp i a l b).const_mul _
    have hf : MemLp (fun x => ∑ i, (mm i j : ℂ) * H.d i a x) 2 volume :=
      memLp_finsetSum _ fun i _ => (H.d_memLp i a).const_mul _
    have h : ∀ l, HasWeakPartial (fun x => ∑ i, (mm i j : ℂ) * H.d i a x)
        (fun x => ∑ i, (mm i j : ℂ) * H.dd i a l b x) l b := by
      intro l φ hφ
      have i1 : ∀ i ∈ Finset.univ, Integrable fun x =>
          (mm i j : ℂ) * (H.d i a x * D69N.partialDeriv φ l b x) := fun i _ =>
        ((H.d_memLp i a).integrable_mul (memLp_fderiv_apply hφ.1 hφ.2 _)).const_mul _
      have i2 : ∀ i ∈ Finset.univ, Integrable fun x =>
          (mm i j : ℂ) * (H.dd i a l b x * φ x) := fun i _ =>
        ((H.dd_memLp i a l b).integrable_mul (memLp_testFn hφ.1 hφ.2)).const_mul _
      simp only [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ i1, integral_finsetSum _ i2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_const_mul, H.weak2 i a l b φ hφ, mul_neg]
    exact wd_pair c hf hg h k

/-- The Laplacians of the pair coordinates: `Δ_x + Δ_c/4 + Σ Δ_y/2 = Σ Δ_i/2`. -/
theorem laplace_pair (c : ℂ) (H : H2Fun (n + 2)) (z : Pos (n + 2)) :
    -(∑ i, (pairH2 c H).dd 0 i 0 i z) - (1 / 4 : ℂ) * (∑ i, (pairH2 c H).dd 1 i 1 i z)
      - (1 / 2 : ℂ) * (∑ j : Fin n, ∑ i, (pairH2 c H).dd j.succ.succ i j.succ.succ i z)
    = c * (-(1 / 2 : ℂ) * ∑ j, ∑ b, H.dd j b j b (toPair z)) := by
  have s0 : ∀ f : Fin (n + 2) → ℂ, ∑ k, (mm k 0 : ℂ) * f k
      = (1 / 2 : ℂ) * f 0 - (1 / 2 : ℂ) * f 1 := by
    intro f
    have h := sum_mm_zero (n := n) f
    simp only [Complex.real_smul] at h
    rw [h]
    push_cast
    ring
  have s1 : ∀ f : Fin (n + 2) → ℂ, ∑ k, (mm k 1 : ℂ) * f k = f 0 + f 1 := by
    intro f
    have h := sum_mm_one (n := n) f
    simpa only [Complex.real_smul] using h
  have s2 : ∀ (f : Fin (n + 2) → ℂ) (j : Fin n),
      ∑ k, (mm k j.succ.succ : ℂ) * f k = f j.succ.succ := by
    intro f j
    have h := sum_mm_two f j
    simpa only [Complex.real_smul] using h
  have e : ∑ j, ∑ b, H.dd j b j b (toPair z)
      = (∑ b, H.dd 0 b 0 b (toPair z)) + (∑ b, H.dd 1 b 1 b (toPair z))
        + ∑ j : Fin n, ∑ b, H.dd j.succ.succ b j.succ.succ b (toPair z) := by
    rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
    exact (add_assoc _ _ _).symm
  rw [e]
  simp only [pairH2, s0, s1, s2]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end Results.Wall.MakePairAux
