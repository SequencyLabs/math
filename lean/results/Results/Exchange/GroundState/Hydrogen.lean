import Results.Exchange.Localise

/-! Package B5: the product `U` of the hydrogen functions in `H¹`: equation, norm and tail. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.GS

variable {n : ℕ}

/-- The potential `n/2 - ∑_i 1/|x_i - C i|` of `n` separate hydrogen atoms. -/
def atomsPot (C : Fin n → E3) (x : Pos n) : ℝ := n / 2 - ∑ i, 1 / ‖x i - C i‖

/-- The equation `(-½Δ + n/2 - ∑_i 1/r_i) U = 0` of the product `U` (from package B4). -/
theorem atoms (hn : n = 2 ∨ n = 3) (C : Fin n → E3) : ∃ u : H1Fun n,
    (∀ x, u.ψ x = (Uprod C x : ℂ)) ∧ WeakEq (atomsPot C) u fun _ => 0 := by
  obtain ⟨u, hu, _, hw, _⟩ := Loc.atoms hn C
  have e : Loc.atomsPot C = atomsPot C := by
    funext x
    rw [Loc.atomsPot_eq, atomsPot]
    ring
  exact ⟨u, hu, e ▸ hw⟩

/-! ## Norm and tail of `U` -/

/-- The hydrogen function is positive. -/
theorem hyd_pos' (z : E3) : 0 < hyd z := by
  unfold hyd
  have := Real.pi_pos
  positivity

/-- The hydrogen function is at most `1`. -/
theorem hyd_le_one (z : E3) : hyd z ≤ 1 := by
  unfold hyd
  have h1 : Real.exp (-‖z‖) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg z))
  have h2 : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  exact (div_le_one (by linarith)).2 (h1.trans h2)

/-- `U > 0`. -/
theorem Uprod_pos (C : Fin n → E3) (x : Pos n) : 0 < Uprod C x :=
  Finset.prod_pos fun _ _ => hyd_pos' _

/-- `U ≤ 1`. -/
theorem Uprod_le_one (C : Fin n → E3) (x : Pos n) : Uprod C x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (hyd_pos' _).le) fun _ _ => hyd_le_one _

/-- `U` is measurable. -/
theorem measurable_Uprod (C : Fin n → E3) : Measurable (Uprod C) := by
  unfold Uprod hyd
  fun_prop

/-- The density of one atom is integrable. -/
theorem integrable_hyd_sq_sub (c : E3) : Integrable fun z : E3 => hyd (z - c) ^ 2 := by
  have h : Integrable fun z : E3 => hyd z ^ 2 := by
    by_contra hn
    have h1 := integral_hyd_sq
    rw [integral_undef hn] at h1
    exact zero_ne_one h1
  exact h.comp_sub_right c

/-- The density of one atom has mass `1`. -/
theorem integral_hyd_sq_sub (c : E3) : ∫ z : E3, hyd (z - c) ^ 2 = 1 := by
  rw [integral_sub_right_eq_self (fun z : E3 => hyd z ^ 2)]
  exact integral_hyd_sq

/-- The mass of one atomic function outside the ball of radius `R`. -/
def tail (R : ℝ) : ℝ := ∫ z : E3, {z : E3 | R < ‖z‖}.indicator (fun z => hyd z ^ 2) z

/-- The atomic tail tends to `0`. -/
theorem tendsto_tail : Tendsto tail atTop (𝓝 0) := by
  have hI : Integrable fun z : E3 => hyd z ^ 2 := by
    simpa only [sub_zero] using integrable_hyd_sq_sub 0
  have hm : ∀ R : ℝ, MeasurableSet {z : E3 | R < ‖z‖} := fun R =>
    measurableSet_lt measurable_const measurable_norm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure E3))
    (l := atTop) (F := fun R z => {z : E3 | R < ‖z‖}.indicator (fun z => hyd z ^ 2) z)
    (f := fun _ => 0) (fun z => hyd z ^ 2)
    (.of_forall fun R => hI.aestronglyMeasurable.indicator (hm R))
    (.of_forall fun R => .of_forall fun z => by
      refine (norm_indicator_le_norm_self _ _).trans_eq ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]) hI
    (.of_forall fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖z‖] with R hR
      rw [Set.indicator_of_notMem]
      simpa using hR)
  simp only [integral_const, smul_zero] at h
  exact h

/-- Integrals of a product of functions of the single electrons. -/
theorem integral_pos_prod (F : Fin n → E3 → ℝ) :
    ∫ x : Pos n, ∏ i, F i (x i) = ∏ i, ∫ y, F i y :=
  integral_fintype_prod_volume_eq_prod F

/-- `U` is normalised. -/
theorem integral_Uprod_sq (C : Fin n → E3) : ∫ x, Uprod C x ^ 2 = 1 := by
  simp only [Uprod, ← Finset.prod_pow]
  rw [integral_pos_prod fun i y => hyd (y - C i) ^ 2]
  exact Finset.prod_eq_one fun i _ => integral_hyd_sq_sub (C i)

/-- `U²` is integrable. -/
theorem integrable_Uprod_sq (C : Fin n → E3) : Integrable fun x => Uprod C x ^ 2 := by
  simp only [Uprod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (𝕜 := ℝ) (f := fun i y => hyd (y - C i) ^ 2)
    fun i => integrable_hyd_sq_sub (C i)

/-- The configurations with electron `i` farther than `R` from its nucleus. -/
def farSet (C : Fin n → E3) (R : ℝ) (i : Fin n) : Set (Pos n) := {x | R < ‖x i - C i‖}

/-- `farSet` is measurable. -/
theorem measurableSet_farSet (C : Fin n → E3) (R : ℝ) (i : Fin n) :
    MeasurableSet (farSet C R i) :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The mass of `U²` where one electron is far is the atomic tail. -/
theorem integral_Uprod_sq_far (C : Fin n → E3) (R : ℝ) (i : Fin n) :
    ∫ x, (farSet C R i).indicator (fun x => Uprod C x ^ 2) x = tail R := by
  classical
  let F : Fin n → E3 → ℝ := fun j y =>
    if j = i then {z : E3 | R < ‖z‖}.indicator (fun z => hyd z ^ 2) (y - C i)
    else hyd (y - C j) ^ 2
  have e : ∀ x : Pos n, (farSet C R i).indicator (fun x => Uprod C x ^ 2) x = ∏ j, F j (x j) := by
    intro x
    by_cases hx : R < ‖x i - C i‖
    · rw [Set.indicator_of_mem (show x ∈ farSet C R i from hx), Uprod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        simp only [F, ite_true]
        rw [Set.indicator_of_mem (show x j - C j ∈ {z : E3 | R < ‖z‖} from hx)]
      · simp only [F, ite_eq_right hj]
    · rw [Set.indicator_of_notMem (show x ∉ farSet C R i from hx)]
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      simp only [F, ite_true]
      exact Set.indicator_of_notMem (show x i - C i ∉ {z : E3 | R < ‖z‖} from hx) _
  simp only [e]
  rw [integral_pos_prod, Finset.prod_eq_single i]
  · simp only [F, ite_true]
    exact integral_sub_right_eq_self
      (fun z : E3 => {z : E3 | R < ‖z‖}.indicator (fun z => hyd z ^ 2) z) (C i)
  · intro j _ hj
    simp only [F, ite_eq_right hj]
    exact integral_hyd_sq_sub (C j)
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The mass of `U²` outside `{r_i ≤ R}` is at most `n` times the atomic tail. -/
theorem integral_Uprod_sq_outside (C : Fin n → E3) (R : ℝ) :
    ∫ x, {x : Pos n | ∀ i, ‖x i - C i‖ ≤ R}ᶜ.indicator (fun x => Uprod C x ^ 2) x
      ≤ n * tail R := by
  have hI := integrable_Uprod_sq C
  have h1 : ∀ i, Integrable ((farSet C R i).indicator fun x => Uprod C x ^ 2) := fun i =>
    hI.indicator (measurableSet_farSet C R i)
  have hm : MeasurableSet {x : Pos n | ∀ i, ‖x i - C i‖ ≤ R} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  calc _ ≤ ∫ x, ∑ i, (farSet C R i).indicator (fun x => Uprod C x ^ 2) x := by
        refine integral_mono (hI.indicator hm.compl) (integrable_finsetSum _ fun i _ => h1 i)
          fun x => ?_
        have h0 : ∀ i, 0 ≤ (farSet C R i).indicator (fun x => Uprod C x ^ 2) x := fun i =>
          Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
        by_cases hx : x ∈ {x : Pos n | ∀ i, ‖x i - C i‖ ≤ R}ᶜ
        swap
        · refine (Set.indicator_of_notMem hx fun x => Uprod C x ^ 2).trans_le ?_
          exact Finset.sum_nonneg fun i _ => h0 i
        refine (Set.indicator_of_mem hx fun x => Uprod C x ^ 2).trans_le ?_
        have hx' : ¬∀ i, ‖x i - C i‖ ≤ R := hx
        obtain ⟨i, hi⟩ := not_forall.1 hx'
        refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i))
        exact (Set.indicator_of_mem (show x ∈ farSet C R i from not_le.1 hi)
          fun x => Uprod C x ^ 2).symm
    _ = n * tail R := by
        rw [integral_finsetSum _ fun i _ => h1 i]
        simp [integral_Uprod_sq_far]

end Results.Exchange.GS
