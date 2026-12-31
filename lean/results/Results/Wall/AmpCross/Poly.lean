import Results.Wall.Defs

/-! Homogeneous polynomials on `ℝ³`: interpolation at finitely many unit vectors (package A53). -/

set_option autoImplicit false

open Metric

namespace Results.Wall.AmpCross

open D69N (E3)

variable {k : ℕ}

/-- The monomial `v ↦ ∏ v_{j l}`. -/
def mono (j : Fin k → Fin 3) (v : E3) : ℂ := ∏ l, ((v (j l) : ℝ) : ℂ)

/-- Homogeneous polynomials of degree `k`, as functions on `ℝ³`. -/
def Hom (k : ℕ) : Submodule ℂ (E3 → ℂ) := Submodule.span ℂ (Set.range (mono (k := k)))

instance (k : ℕ) : FiniteDimensional ℂ (Hom k) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Homogeneity. -/
theorem Hom.smul_eq {p : E3 → ℂ} (hp : p ∈ Hom k) (t : ℝ) (v : E3) :
    p (t • v) = (t : ℂ) ^ k * p v := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    simp only [mono, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [Finset.prod_mul_distrib]
    simp
  | zero => simp
  | add p q _ _ hp hq => simp only [Pi.add_apply, hp, hq]; ring
  | smul a p _ hp => simp only [Pi.smul_apply, smul_eq_mul, hp]; ring

/-- Elements of `Hom k` are continuous. -/
theorem Hom.continuous {p : E3 → ℂ} (hp : p ∈ Hom k) : Continuous p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    unfold mono
    fun_prop
  | zero => exact continuous_const
  | add p q _ _ hp hq => exact hp.add hq
  | smul a p _ hp => exact hp.const_smul a

/-- Translates of elements of `Hom k` are polynomials of degree `< m` if `k < m`. -/
theorem Hom.isPoly {p : E3 → ℂ} (hp : p ∈ Hom k) {m : ℕ} (hk : k < m) (y : E3) :
    IsPoly m fun x => p (x - y) := by
  have key : ∃ q : MvPolynomial (Fin 3) ℂ, q.totalDegree ≤ k ∧
      ∀ x : E3, p (x - y) = q.eval fun i => (x i : ℂ) := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨j, rfl⟩ := hp
      refine ⟨∏ l, (MvPolynomial.X (j l) - MvPolynomial.C (y (j l) : ℂ)), ?_, fun x => ?_⟩
      · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
        refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
      · simp [mono, map_prod]
    | zero => exact ⟨0, by simp, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨a, ha, ha'⟩ := hp
      obtain ⟨b, hb, hb'⟩ := hq
      refine ⟨a + b, (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb), fun x => ?_⟩
      simp [ha', hb']
    | smul c p _ hp =>
      obtain ⟨a, ha, ha'⟩ := hp
      refine ⟨c • a, (MvPolynomial.totalDegree_smul_le _ _).trans ha, fun x => ?_⟩
      simp [ha', MvPolynomial.smul_eval]
  obtain ⟨q, hq, h⟩ := key
  exact ⟨q, hq.trans_lt hk, h⟩

/-- The diagonal of a multilinear form is a homogeneous polynomial. -/
theorem diag_mem (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => E3) ℂ) :
    (fun v => T fun _ => v) ∈ Hom k := by
  have h : (fun v => T fun _ => v)
      = ∑ j : Fin k → Fin 3, T (fun l => EuclideanSpace.single (j l) 1) • mono j := by
    funext v
    have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
      simp
    have h1 : (T fun _ => v)
        = T fun _ : Fin k => ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
      rw [← hv]
    rw [h1, T.map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T.map_smul_univ]
    simp [mono, mul_comm]
  rw [h]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Every `v` is `‖v‖` times a unit vector. -/
theorem exists_unit (v : E3) : ∃ u : E3, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  by_cases hv : v = 0
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hv]⟩
  · have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
    · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Interpolation: finitely many unit vectors determine a homogeneous polynomial. -/
theorem exists_interp (k : ℕ) : ∃ (s : Finset E3) (lam : E3 → E3 → ℂ), (∀ e ∈ s, ‖e‖ = 1) ∧
    (∀ e, lam e ∈ Hom k) ∧ ∀ p ∈ Hom k, ∀ v, p v = ∑ e ∈ s, lam e v * p e := by
  classical
  let ev : E3 → (Hom k →ₗ[ℂ] ℂ) := fun e => (LinearMap.proj e).comp (Hom k).subtype
  let K : Finset E3 → Submodule ℂ (Hom k) := fun s => ⨅ e ∈ s, LinearMap.ker (ev e)
  obtain ⟨_, ⟨s, hs, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℂ (Hom k))).has_min
    {W | ∃ s : Finset E3, (∀ e ∈ s, ‖e‖ = 1) ∧ W = K s} ⟨_, ∅, by simp, rfl⟩
  have hbot : ∀ p : Hom k, p ∈ K s → p = 0 := by
    intro p hp
    have hz : ∀ e : E3, ‖e‖ = 1 → (p : E3 → ℂ) e = 0 := by
      intro e he
      by_contra hne
      have hle : K (insert e s) ≤ K s :=
        biInf_mono fun x hx => Finset.mem_insert_of_mem hx
      have hmem : K (insert e s) ∈ {W | ∃ s : Finset E3, (∀ e ∈ s, ‖e‖ = 1) ∧ W = K s} :=
        ⟨insert e s, by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          exacts [he, hs x hx], rfl⟩
      have heq : K (insert e s) = K s := by
        rcases hle.lt_or_eq with h | h
        exacts [absurd h (hmin _ hmem), h]
      have hp' : p ∈ K (insert e s) := by rw [heq]; exact hp
      simp only [K, Submodule.mem_iInf] at hp'
      exact hne (hp' e (Finset.mem_insert_self _ _))
    apply Subtype.ext
    funext v
    obtain ⟨u, hu, hv⟩ := exists_unit v
    rw [hv, Hom.smul_eq p.2, hz u hu]
    simp
  let res : Hom k →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun e => ev e
  have hker : LinearMap.ker res = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    refine hbot p ?_
    simp only [K, Submodule.mem_iInf]
    intro e he
    exact congrFun hp ⟨e, he⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective res hker
  refine ⟨s, fun e => if h : e ∈ s then (L (Pi.single ⟨e, h⟩ 1) : E3 → ℂ) else 0, hs,
    fun e => ?_, fun p hp v => ?_⟩
  · dsimp only
    split_ifs
    exacts [Subtype.prop _, Submodule.zero_mem _]
  · have h1 : (⟨p, hp⟩ : Hom k) = L (res ⟨p, hp⟩) :=
      (LinearMap.congr_fun hL ⟨p, hp⟩).symm
    have h2 : res ⟨p, hp⟩ = ∑ e : s, p e • Pi.single e (1 : ℂ) := by
      conv_lhs => rw [pi_eq_sum_univ' (res ⟨p, hp⟩)]
      rfl
    rw [h2, map_sum] at h1
    have h3 := congrFun (congrArg Subtype.val h1) v
    simp only [map_smul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at h3
    rw [h3, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only
    rw [dif_pos e.2, mul_comm]

end Results.Wall.AmpCross
