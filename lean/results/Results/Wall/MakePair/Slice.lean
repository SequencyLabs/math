import Results.Wall.MakePair.H2
import D69N.StatementSanity0
import D69N.Foundations.CoulombWeak

/-! Package A39: the slice of a `ZState` at `(x, c)` is an `H¹` state of the spectators. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn H1State HasWeakPartial)
open Results.Wall.SlicesAux (WeakD ae_memLp_prod_left)

noncomputable section

namespace Results.Wall.MakePairAux

variable {n r : ℕ}

/-- `(y, (x, c)) ↦ (x, c, y)`. -/
def eS2 (n : ℕ) : (Pos n × (E3 × E3)) ≃L[ℝ] Pos (n + 2) :=
  (ContinuousLinearEquiv.prodComm ℝ (Pos n) (E3 × E3)).trans (e2 n)

/-- `eS2` preserves the measure. -/
theorem mp_eS2 (n : ℕ) : MeasurePreserving (eS2 n) (volume.prod volume) volume :=
  (mp_e2 n).comp Measure.measurePreserving_swap

/-- The direction of a spectator. -/
theorem eS2_symm (j : Fin n) (v : E3) :
    (eS2 n).symm (Pi.single j.succ.succ v : Pos (n + 2)) = (Pi.single j v, 0) := by
  have e : eS2 n (Pi.single j v, 0) = (Pi.single j.succ.succ v : Pos (n + 2)) := by
    change (Fin.cons (0 : E3) (Fin.cons (0 : E3) (Pi.single j v : Pos n)) : Pos (n + 2))
      = Pi.single j.succ.succ v
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [(Fin.succ_ne_zero j.succ).symm]
    refine Fin.cases ?_ (fun i'' => ?_) i'
    · have h : (Fin.succ 0 : Fin (n + 2)) ≠ j.succ.succ := fun h =>
        Fin.succ_ne_zero j (Fin.succ_injective _ h).symm
      simp only [Fin.cons_succ, Fin.cons_zero]
      rw [Pi.single_eq_of_ne h]
    · simp [Pi.single_apply]
  rw [← e, ContinuousLinearEquiv.symm_apply_apply]

/-- Almost every section of an `L²` function of `(x, c, y)` is in `L²`. -/
theorem ae_memLp_sec {f : Pos (n + 2) → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ p : E3 × E3, MemLp (fun y : Pos n => f (Fin.cons p.1 (Fin.cons p.2 y))) 2 volume :=
  ae_memLp_prod_left (hf.comp_measurePreserving (mp_eS2 n))

/-- Derivatives in a spectator pass to almost every section. -/
theorem ae_partial_sec {f g : Pos (n + 2) → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {j : Fin n} {a : Fin 3} (h : HasWeakPartial f g j.succ.succ a) :
    ∀ᵐ p : E3 × E3, HasWeakPartial (fun y : Pos n => f (Fin.cons p.1 (Fin.cons p.2 y)))
      (fun y => g (Fin.cons p.1 (Fin.cons p.2 y))) j a := by
  have W := (wd_of_partial h).comp_equiv (eS2 n) (mp_eS2 n)
  rw [eS2_symm] at W
  have := W.sect (hf.comp_measurePreserving (mp_eS2 n)) (hg.comp_measurePreserving (mp_eS2 n))
  exact this.mono fun p hp => partial_of_wd hp

/-- The slices of a `ZState` are `H¹` states, for almost every `(x, c)`. -/
theorem ae_zslice (w : ZState r n) : ∀ᵐ p : E3 × E3, ∀ (i : Fin r) (σ₁ σ₂ : Fin 2),
    ∃ Ξ : H1State n,
      (∀ s, ∀ᵐ y, Ξ.ψ s y
        = w.w (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y))) ∧
      ∀ j a s, ∀ᵐ y, Ξ.grad j a s y
        = w.g j.succ a (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y)) := by
  have h1 : ∀ᵐ p : E3 × E3, ∀ l : Lab r n,
      MemLp (fun y : Pos n => w.w l (Fin.cons p.1 (Fin.cons p.2 y))) 2 volume :=
    ae_all_iff.2 fun l => ae_memLp_sec (w.w_memLp l)
  have h2 : ∀ᵐ p : E3 × E3, ∀ (j : Fin n) (a : Fin 3) (l : Lab r n),
      MemLp (fun y : Pos n => w.g j.succ a l (Fin.cons p.1 (Fin.cons p.2 y))) 2 volume :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun l =>
      ae_memLp_sec (w.g_memLp j.succ a l)
  have h3 : ∀ᵐ p : E3 × E3, ∀ (j : Fin n) (a : Fin 3) (l : Lab r n),
      HasWeakPartial (fun y : Pos n => w.w l (Fin.cons p.1 (Fin.cons p.2 y)))
        (fun y => w.g j.succ a l (Fin.cons p.1 (Fin.cons p.2 y))) j a :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun l =>
      ae_partial_sec (w.w_memLp l) (w.g_memLp j.succ a l) (w.weak j.succ a l)
  have h4 : ∀ᵐ p : E3 × E3, ∀ (π : Equiv.Perm (Fin n)) (i : Fin r) (σ₁ σ₂ : Fin 2)
      (s : Spin n), ∀ᵐ y : Pos n,
      w.w (i, Fin.cons σ₁ (Fin.cons σ₂ (s ∘ π))) (Fin.cons p.1 (Fin.cons p.2 (y ∘ π)))
        = ((Equiv.Perm.sign π : ℤ) : ℂ)
          * w.w (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y)) := by
    refine ae_all_iff.2 fun π => ae_all_iff.2 fun i => ae_all_iff.2 fun σ₁ =>
      ae_all_iff.2 fun σ₂ => ae_all_iff.2 fun s => ?_
    have e : ∀ {α : Type} (b c : α) (f : Fin n → α),
        (Fin.cons b (Fin.cons c f) : Fin (n + 2) → α) ∘ liftP π
          = Fin.cons b (Fin.cons c (f ∘ π)) := by
      intro α b c f
      funext k
      refine Fin.cases ?_ (fun k' => ?_) k
      · simp [liftP]
      refine Fin.cases ?_ (fun k'' => ?_) k'
      · simp [liftP]
      · simp [liftP]
    refine (ae_cons2 (w.anti π i (Fin.cons σ₁ (Fin.cons σ₂ s)))).mono fun p hp => ?_
    refine hp.mono fun y hy => ?_
    rwa [e σ₁ σ₂ s, e p.1 p.2 y] at hy
  filter_upwards [h1, h2, h3, h4] with p m1 m2 m3 m4
  intro i σ₁ σ₂
  set f : Wavefn n := fun s y =>
    w.w (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y)) with hf
  set d : Fin n → Fin 3 → Wavefn n := fun j a s y =>
    w.g j.succ a (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y)) with hd
  have m : ∀ s, MemLp (f s) 2 volume := fun s => m1 _
  have md : ∀ j a s, MemLp (d j a s) 2 volume := fun j a s => m2 j a _
  have wk : ∀ j a s, HasWeakPartial (f s) (d j a s) j a := fun j a s => m3 j a _
  obtain ⟨Ξ, e1, e2⟩ := D69N.exists_h1State_of_ae_antisymm f d m md wk
    (fun π s => m4 π i σ₁ σ₂ s)
    (fun s => D69N.S5_holds n (f s) (fun j a => d j a s) (m s) (fun j a => md j a s)
      fun j a => wk j a s)
  refine ⟨Ξ, e1, fun j a s => Eventually.of_forall fun y => ?_⟩
  rw [e2]

end Results.Wall.MakePairAux
