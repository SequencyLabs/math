import Results.Wall.Defs
import D69N.Route.Tensor

/-! Package A26, part 1: the trial state.  A one-electron function `b` supported in an open set
`U` is added to a state `w` of `n` electrons none of which is in `U`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn H1State AntisymL2 L2Spin HasWeakPartial IsTestFunction partialDeriv)

noncomputable section

namespace Results.Wall.Insertion

/-- The data of an insertion: `b` is supported in `U`, and `w` has no electron in `U`. -/
structure Data (n : ℕ) where
  U : Set E3
  isOpen : IsOpen U
  b : E3 → ℂ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  supp : tsupport b ⊆ U
  w : H1State n
  vanish : ∀ s x, (∃ i, x i ∈ U) → w.ψ s x = 0

variable {n : ℕ} (d : Data n)

/-- `b` with spin `0`. -/
def Data.β (σ : Fin 2) : E3 → ℂ := if σ = 0 then d.b else 0

/-- The derivative of `β σ` in the direction of the `a`-th axis. -/
def Data.dβ (σ : Fin 2) (a : Fin 3) (y : E3) : ℂ :=
  fderiv ℝ (d.β σ) y (EuclideanSpace.single a 1)

/-- `β σ` is smooth. -/
theorem β_smooth (σ : Fin 2) : ContDiff ℝ ∞ (d.β σ) := by
  unfold Data.β
  split
  exacts [d.smooth, contDiff_const]

/-- `β σ` has compact support. -/
theorem β_compact (σ : Fin 2) : HasCompactSupport (d.β σ) := by
  unfold Data.β
  split
  exacts [d.compact, HasCompactSupport.zero]

/-- Where `β σ` or its derivative is not zero, the point is in `U`. -/
theorem mem_U_of_β {σ : Fin 2} {y : E3} (h : y ∈ tsupport (d.β σ)) : y ∈ d.U := by
  unfold Data.β at h
  split at h
  · exact d.supp h
  · simp [tsupport] at h

/-- `β σ` vanishes outside `U`. -/
theorem β_zero {σ : Fin 2} {y : E3} (h : y ∉ d.U) : d.β σ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hy => h (mem_U_of_β d hy)

/-- The derivative of `β σ` vanishes outside `U`. -/
theorem dβ_zero {σ : Fin 2} {a : Fin 3} {y : E3} (h : y ∉ d.U) : d.dβ σ a y = 0 := by
  have : fderiv ℝ (d.β σ) y = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => h (mem_U_of_β d (tsupport_fderiv_subset ℝ hy))
  simp [Data.dβ, this]

/-- The index equivalence that splits off the first electron. -/
def split1 (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (add_comm 1 n))

/-- The first block is the first electron. -/
theorem split1_inl (i : Fin 1) : split1 n (Sum.inl i) = 0 := by
  ext
  simp [split1]

/-- The second block are the other electrons. -/
theorem split1_inr (j : Fin n) : split1 n (Sum.inr j) = j.succ := by
  ext
  simp [split1]

/-- A test function of one point of `ℝ³` as a test function of one electron. -/
theorem isTest_one {f : E3 → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsTestFunction (N := 1) fun y => f (y 0) :=
  ⟨hf.comp (contDiff_apply ℝ (fun _ : Fin 1 => E3) 0),
    hc.comp_homeomorph (Homeomorph.funUnique (Fin 1) E3)⟩

/-- The partial derivative of such a function. -/
theorem partialDeriv_one {f : E3 → ℂ} (hf : ContDiff ℝ ∞ f) (a : Fin 3) (y : Pos 1) :
    partialDeriv (fun y : Pos 1 => f (y 0)) 0 a y
      = fderiv ℝ f (y 0) (EuclideanSpace.single a 1) := by
  have h : HasFDerivAt (fun y : Pos 1 => f (y 0))
      ((fderiv ℝ f (y 0)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0))
      y :=
    ((hf.differentiable (by simp) (y 0)).hasFDerivAt).comp y (hasFDerivAt_apply 0 y)
  rw [partialDeriv, h.fderiv]
  simp

/-- `β σ` as a function of one electron, in `H¹`. -/
def Data.B (σ : Fin 2) : D69N.H1Fun 1 :=
  D69N.H1Fun.ofTest (fun y => d.β σ (y 0)) (isTest_one (β_smooth d σ) (β_compact d σ))

/-- A spin component of `w` in `H¹`. -/
def Data.Wc (t : Spin n) : D69N.H1Fun n where
  ψ := d.w.ψ t
  grad j a := d.w.grad j a t
  ψ_memLp := d.w.ψ_memLp t
  grad_memLp j a := d.w.grad_memLp j a t
  weak j a := d.w.weak j a t

/-- The product `β σ ⊗ w(·, t)`. -/
def Data.P (σ : Fin 2) (t : Spin n) : D69N.H1Fun (n + 1) :=
  D69N.H1Fun.tens (split1 n) (d.B σ) (d.Wc t)

/-- The term in which electron `i` is in `b`. -/
def Data.T (i : Fin (n + 1)) (s : Spin (n + 1)) (x : Pos (n + 1)) : ℂ :=
  d.β (s i) (x i) * d.w.ψ (s ∘ i.succAbove) (x ∘ i.succAbove)

/-- The derivative of that term with respect to coordinate `a` of electron `k`. -/
def Data.DT (i : Fin (n + 1)) (k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1))
    (x : Pos (n + 1)) : ℂ :=
  Fin.insertNth (α := fun _ => ℂ) i
    (d.dβ (s i) a (x i) * d.w.ψ (s ∘ i.succAbove) (x ∘ i.succAbove))
    (fun j => d.β (s i) (x i) * d.w.grad j a (s ∘ i.succAbove) (x ∘ i.succAbove)) k

/-- The derivative with respect to the electron in `b`. -/
theorem DT_self (i : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) (x : Pos (n + 1)) :
    d.DT i i a s x = d.dβ (s i) a (x i) * d.w.ψ (s ∘ i.succAbove) (x ∘ i.succAbove) := by
  simp [Data.DT]

/-- The derivative with respect to another electron. -/
theorem DT_succAbove (i : Fin (n + 1)) (j : Fin n) (a : Fin 3) (s : Spin (n + 1))
    (x : Pos (n + 1)) :
    d.DT i (i.succAbove j) a s x
      = d.β (s i) (x i) * d.w.grad j a (s ∘ i.succAbove) (x ∘ i.succAbove) := by
  simp [Data.DT]

/-- The product at the permuted point. -/
theorem P_comp (i : Fin (n + 1)) (s : Spin (n + 1)) (x : Pos (n + 1)) :
    (d.P (s i) (s ∘ i.succAbove)).ψ (x ∘ i.cycleRange.symm) = d.T i s x := by
  have h1 : D69N.resL (split1 n) (x ∘ i.cycleRange.symm) = fun _ => x i := by
    funext m
    simp [D69N.resL, split1_inl]
  have h2 : D69N.resR (split1 n) (x ∘ i.cycleRange.symm) = x ∘ i.succAbove := by
    funext j
    simp [D69N.resR, split1_inr, Fin.cycleRange_symm_succ]
  simp only [Data.P, D69N.H1Fun.tens, D69N.tens, h1, h2]
  rfl

/-- The gradient of the product at the permuted point. -/
theorem P_grad_comp (i m : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) (x : Pos (n + 1)) :
    (d.P (s i) (s ∘ i.succAbove)).grad m a (x ∘ i.cycleRange.symm)
      = d.DT i (i.cycleRange.symm m) a s x := by
  have h1 : D69N.resL (split1 n) (x ∘ i.cycleRange.symm) = fun _ => x i := by
    funext m
    simp [D69N.resL, split1_inl]
  have h2 : D69N.resR (split1 n) (x ∘ i.cycleRange.symm) = x ∘ i.succAbove := by
    funext j
    simp [D69N.resR, split1_inr, Fin.cycleRange_symm_succ]
  refine Fin.cases ?_ (fun j => ?_) m
  · rw [Fin.cycleRange_symm_zero, DT_self, ← split1_inl (n := n) 0]
    unfold Data.P
    rw [D69N.H1Fun.tens_grad_left]
    simp only [D69N.tens, h1, h2]
    change partialDeriv (fun y : Pos 1 => d.β (s i) (y 0)) 0 a (fun _ => x i) * _ = _
    rw [partialDeriv_one (β_smooth d _)]
    rfl
  · rw [Fin.cycleRange_symm_succ, DT_succAbove, ← split1_inr (n := n) j]
    unfold Data.P
    rw [D69N.H1Fun.tens_grad_right]
    simp only [D69N.tens, h1, h2]
    rfl

/-- The term is in `L²`. -/
theorem memLp_T (i : Fin (n + 1)) (s : Spin (n + 1)) : MemLp (d.T i s) 2 volume := by
  have h := (d.P (s i) (s ∘ i.succAbove)).ψ_memLp.comp_measurePreserving
    (D69N.measurePreserving_comp_perm i.cycleRange.symm)
  have e : (d.P (s i) (s ∘ i.succAbove)).ψ ∘ (fun x => x ∘ i.cycleRange.symm) = d.T i s :=
    funext fun x => P_comp d i s x
  rwa [e] at h

/-- The derivatives of the term are in `L²`. -/
theorem memLp_DT (i k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) :
    MemLp (d.DT i k a s) 2 volume := by
  have h := ((d.P (s i) (s ∘ i.succAbove)).grad_memLp (i.cycleRange k) a).comp_measurePreserving
    (D69N.measurePreserving_comp_perm i.cycleRange.symm)
  have e : (d.P (s i) (s ∘ i.succAbove)).grad (i.cycleRange k) a
      ∘ (fun x => x ∘ i.cycleRange.symm) = d.DT i k a s := by
    funext x
    have h1 := P_grad_comp d i (i.cycleRange k) a s x
    rwa [Equiv.symm_apply_apply] at h1
  rwa [e] at h

/-- The derivatives are weak derivatives. -/
theorem weak_T (i k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) :
    HasWeakPartial (d.T i s) (d.DT i k a s) k a := by
  have h := D69N.HasWeakPartial.comp_perm i.cycleRange.symm
    ((d.P (s i) (s ∘ i.succAbove)).weak (i.cycleRange k) a)
  rw [Equiv.symm_apply_apply] at h
  have e1 : (fun x => (d.P (s i) (s ∘ i.succAbove)).ψ (x ∘ i.cycleRange.symm)) = d.T i s :=
    funext fun x => P_comp d i s x
  have e2 : (fun x => (d.P (s i) (s ∘ i.succAbove)).grad (i.cycleRange k) a
      (x ∘ i.cycleRange.symm)) = d.DT i k a s := by
    funext x
    have h1 := P_grad_comp d i (i.cycleRange k) a s x
    rwa [Equiv.symm_apply_apply] at h1
  rwa [e1, e2] at h

/-! ### The antisymmetric sum -/

/-- `(n + 1)^{-1/2}`. -/
def cst (n : ℕ) : ℂ := ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ)

/-- The wavefunction of the trial state. -/
def Data.Ψ (s : Spin (n + 1)) (x : Pos (n + 1)) : ℂ :=
  cst n * ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * d.T i s x

/-- Its gradient. -/
def Data.G (k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) (x : Pos (n + 1)) : ℂ :=
  cst n * ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * d.DT i k a s x

/-- The trial wavefunction is in `L²`. -/
theorem memLp_Ψ (s : Spin (n + 1)) : MemLp (d.Ψ s) 2 volume :=
  (memLp_finsetSum _ fun i _ => (memLp_T d i s).const_mul _).const_mul _

/-- Its gradient is in `L²`. -/
theorem memLp_G (k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) : MemLp (d.G k a s) 2 volume :=
  (memLp_finsetSum _ fun i _ => (memLp_DT d i k a s).const_mul _).const_mul _

/-- Weak derivatives of finite linear combinations of `L²` functions. -/
theorem weak_sum {N : ℕ} {ι : Type*} (t : Finset ι) (c : ι → ℂ) (f g : ι → Pos N → ℂ)
    (k : Fin N) (a : Fin 3) (hf : ∀ i, MemLp (f i) 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (h : ∀ i, HasWeakPartial (f i) (g i) k a) :
    HasWeakPartial (fun x => ∑ i ∈ t, c i * f i x) (fun x => ∑ i ∈ t, c i * g i x) k a := by
  intro φ hφ
  have i1 : ∀ i ∈ t, Integrable fun x => c i * (f i x * partialDeriv φ k a x) := fun i _ =>
    ((hf i).integrable_mul (hφ.partialDeriv k a).memLp_two).const_mul _
  have i2 : ∀ i ∈ t, Integrable fun x => c i * (g i x * φ x) := fun i _ =>
    ((hg i).integrable_mul hφ.memLp_two).const_mul _
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, h i φ hφ, mul_neg]

/-- `G` is the weak gradient. -/
theorem weak_Ψ (k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) :
    HasWeakPartial (d.Ψ s) (d.G k a s) k a := by
  have h := weak_sum Finset.univ (fun i : Fin (n + 1) => cst n * (-1 : ℂ) ^ (i : ℕ))
    (fun i => d.T i s) (fun i => d.DT i k a s) k a (fun i => memLp_T d i s)
    (fun i => memLp_DT d i k a s) (fun i => weak_T d i k a s)
  simp only [mul_assoc, ← Finset.mul_sum] at h
  exact h

/-- How a term transforms when the electrons are permuted. -/
theorem T_perm (π : Equiv.Perm (Fin (n + 1))) (s : Spin (n + 1)) (x : Pos (n + 1))
    (i : Fin (n + 1)) :
    (-1 : ℂ) ^ (i : ℕ) * d.T i (s ∘ π) (x ∘ π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * ((-1 : ℂ) ^ ((π i : Fin (n + 1)) : ℕ) * d.T (π i) s x) := by
  set j := π i with hj
  set ρ : Equiv.Perm (Fin (n + 1)) := i.cycleRange.symm.trans (π.trans j.cycleRange) with hρ
  have h0 : ρ 0 = 0 := by
    simp [hρ, Fin.cycleRange_symm_zero, ← hj, Fin.cycleRange_self]
  obtain ⟨⟨p, τ⟩, hτ⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
  have hp : p = 0 := by
    have := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => f 0) hτ
    simpa [h0, Equiv.Perm.decomposeFin_symm_apply_zero] using this
  subst hp
  have hsucc : ∀ k : Fin n, π (i.succAbove k) = j.succAbove (τ k) := by
    intro k
    have h1 : ρ k.succ = (τ k).succ := by
      rw [← hτ, Equiv.Perm.decomposeFin_symm_apply_succ]
      simp
    have h2 : j.cycleRange (π (i.succAbove k)) = (τ k).succ := by
      rw [← h1]
      simp [hρ, Fin.cycleRange_symm_succ]
    calc π (i.succAbove k) = j.cycleRange.symm (j.cycleRange (π (i.succAbove k))) := by simp
      _ = j.succAbove (τ k) := by rw [h2, Fin.cycleRange_symm_succ]
  have hsign : (Equiv.Perm.sign τ : ℤˣ)
      = (-1) ^ (j : ℕ) * Equiv.Perm.sign π * (-1) ^ (i : ℕ) := by
    have h1 : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by
      rw [← hτ, Equiv.Perm.decomposeFin.symm_sign]
      simp
    have h2 : ρ = j.cycleRange * π * i.cycleRange⁻¹ := by
      apply Equiv.ext
      intro m
      rfl
    rw [← h1, h2, map_mul, map_mul, map_inv, Fin.sign_cycleRange, Fin.sign_cycleRange,
      ← inv_pow, inv_neg_one]
  have hx : (x ∘ π) ∘ i.succAbove = (x ∘ j.succAbove) ∘ τ := by
    funext k
    simp [hsucc]
  have hs : (s ∘ π) ∘ i.succAbove = (s ∘ j.succAbove) ∘ τ := by
    funext k
    simp [hsucc]
  have hsq : ∀ m : ℕ, ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow]
    simp
  have hc : ((Equiv.Perm.sign τ : ℤ) : ℂ)
      = (-1) ^ (j : ℕ) * ((Equiv.Perm.sign π : ℤ) : ℂ) * (-1) ^ (i : ℕ) := by
    rw [hsign]
    push_cast
    ring
  unfold Data.T
  rw [hx, hs, d.w.antisymm τ, hc]
  simp only [Function.comp_apply, ← hj]
  linear_combination ((Equiv.Perm.sign π : ℤ) : ℂ) * (-1) ^ (j : ℕ)
    * d.β (s j) (x j) * d.w.ψ (s ∘ j.succAbove) (x ∘ j.succAbove) * hsq i

/-- The trial wavefunction is antisymmetric. -/
theorem antisymm_Ψ (π : Equiv.Perm (Fin (n + 1))) (s : Spin (n + 1)) (x : Pos (n + 1)) :
    d.Ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * d.Ψ s x := by
  unfold Data.Ψ
  rw [mul_left_comm]
  congr 1
  simp only [T_perm d π s x, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp π fun i => (-1 : ℂ) ^ (i : ℕ) * d.T i s x

/-- The trial state. -/
def Data.state : H1State (n + 1) :=
  D69N.H1State.mk' d.Ψ d.G (memLp_Ψ d) (fun k a s => memLp_G d k a s)
    (fun k a s => weak_Ψ d k a s) (antisymm_Ψ d)

/-- The wavefunction of the trial state. -/
theorem state_ψ : d.state.ψ = d.Ψ := rfl

/-- The gradient of the trial state. -/
theorem state_grad : d.state.grad = d.G := rfl

/-! ### The terms have disjoint supports -/

/-- A sum with at most one nonzero term. -/
theorem norm_sq_sum_single {ι : Type*} [Fintype ι] (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (f : ι → ℂ)
    (h : ∀ i j, i ≠ j → f i = 0 ∨ f j = 0) :
    ‖∑ i, c i * f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  classical
  by_cases h0 : ∀ i, f i = 0
  · simp [h0]
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hz : ∀ j, j ≠ i → f j = 0 := fun j hj => (h j i hj).resolve_right hi
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero]) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj]; simp) (by simp), norm_mul, hc, one_mul]

/-- The square of the normalising constant. -/
theorem norm_cst_sq (n : ℕ) : ‖cst n‖ ^ 2 = ((n : ℝ) + 1)⁻¹ := by
  rw [cst, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]

/-- Another electron than `i`, in the labelling without `i`. -/
theorem exists_comp_succAbove {i m : Fin (n + 1)} (h : m ≠ i) (x : Pos (n + 1)) :
    ∃ k, (x ∘ i.succAbove) k = x m := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
  exact ⟨k, by simp [hk]⟩

/-- `w` vanishes at the points that miss electron `i` if another electron is in `U`. -/
theorem w_zero_of {i m : Fin (n + 1)} (h : m ≠ i) {x : Pos (n + 1)} (hm : x m ∈ d.U)
    (t : Spin n) : d.w.ψ t (x ∘ i.succAbove) = 0 := by
  obtain ⟨k, hk⟩ := exists_comp_succAbove h x
  exact d.vanish _ _ ⟨k, hk ▸ hm⟩

/-- The density of the trial state is a sum without cross terms. -/
theorem norm_Ψ_sq (s : Spin (n + 1)) (x : Pos (n + 1)) :
    ‖d.Ψ s x‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ∑ i, ‖d.T i s x‖ ^ 2 := by
  unfold Data.Ψ
  rw [norm_mul, mul_pow, norm_cst_sq, norm_sq_sum_single _ (by simp)]
  intro i j hij
  by_cases hi : x i ∈ d.U
  · right
    rw [Data.T, w_zero_of d hij hi, mul_zero]
  · left
    rw [Data.T, β_zero d hi, zero_mul]

/-- The gradient of `w` vanishes where `w` does. -/
theorem grad_vanish (j : Fin n) (a : Fin 3) (t : Spin n) :
    ∀ᵐ x, (∃ i, x i ∈ d.U) → d.w.grad j a t x = 0 := by
  have hO : IsOpen {x : Pos n | ∃ i, x i ∈ d.U} := by
    have : {x : Pos n | ∃ i, x i ∈ d.U} = ⋃ i, (fun x : Pos n => x i) ⁻¹' d.U := by
      ext x
      simp
    rw [this]
    exact isOpen_iUnion fun i => d.isOpen.preimage (continuous_apply i)
  refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((d.w.grad_memLp j a t).locallyIntegrable (by norm_num)).locallyIntegrableOn _) ?_
  intro g hg hc hs
  have hφ : IsTestFunction (fun x => (g x : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp hg, hc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)⟩
  have h := d.w.weak j a t _ hφ
  have hsub : tsupport (fun x => (g x : ℂ)) ⊆ tsupport g :=
    closure_mono fun x hx => by
      simpa using hx
  have h0 : ∫ x, d.w.ψ t x * partialDeriv (fun x => (g x : ℂ)) j a x = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ {x : Pos n | ∃ i, x i ∈ d.U}
    · simp [d.vanish t x hx]
    · have : fderiv ℝ (fun x => (g x : ℂ)) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hy =>
          hx (hs (hsub (tsupport_fderiv_subset ℝ hy)))
      simp [partialDeriv, this]
  rw [h0, eq_comm, neg_eq_zero] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Complex.real_smul]
    ring)

/-- Forgetting one electron maps null sets to null sets. -/
theorem qmp_succAbove (i : Fin (n + 1)) :
    MeasureTheory.QuasiMeasurePreserving (fun x : Pos (n + 1) => x ∘ i.succAbove)
      volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) i)
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E3))
    (ν := (volume : Measure (Pos n)))).comp h.quasiMeasurePreserving

/-- The same for the gradient. -/
theorem norm_G_sq (k : Fin (n + 1)) (a : Fin 3) (s : Spin (n + 1)) :
    ∀ᵐ x, ‖d.G k a s x‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ∑ i, ‖d.DT i k a s x‖ ^ 2 := by
  have h : ∀ᵐ x : Pos (n + 1), ∀ (i : Fin (n + 1)) (j : Fin n),
      (∃ m, (x ∘ i.succAbove) m ∈ d.U) →
        d.w.grad j a (s ∘ i.succAbove) (x ∘ i.succAbove) = 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (qmp_succAbove i).ae (grad_vanish d j a (s ∘ i.succAbove))
  filter_upwards [h] with x hx
  unfold Data.G
  rw [norm_mul, mul_pow, norm_cst_sq, norm_sq_sum_single _ (by simp)]
  intro i j hij
  have key : ∀ i j : Fin (n + 1), i ≠ j → x i ∈ d.U → d.DT j k a s x = 0 := by
    intro i j hij hi
    obtain ⟨m, hm⟩ := exists_comp_succAbove hij x
    rcases eq_or_ne k j with rfl | hk
    · rw [DT_self, w_zero_of d hij hi, mul_zero]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [DT_succAbove, hx j l ⟨m, hm ▸ hi⟩, mul_zero]
  have out : ∀ i : Fin (n + 1), x i ∉ d.U → d.DT i k a s x = 0 := by
    intro i hi
    rcases eq_or_ne k i with rfl | hk
    · rw [DT_self, dβ_zero d hi, zero_mul]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [DT_succAbove, β_zero d hi, zero_mul]
  by_cases hi : x i ∈ d.U
  · exact Or.inr (key i j hij hi)
  · exact Or.inl (out i hi)

end Results.Wall.Insertion
