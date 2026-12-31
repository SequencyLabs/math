import Results.Wall.ListBound
import Results.Wall.ListAverage.Average

/-! Package A22: the average over the tests (`list_average`).  Each site exponential is at most
`e^{3t²}` times the average of the exponentials of one test or none
(`ListAverageAux.average`); Lemma 15.1 (`list_bound`) applies to each choice. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- (15.4) for `e^{tM}`. -/
theorem list_average : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3),
    (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) → ∀ w : Fin m → Fin k → ℝ, IsWeight w →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ (N K r : ℕ) (u : Fin K → Fin N → Orbital),
        (∀ i, Orthonormal ℂ (u i)) → ∀ rs : Fin K → ℕ, (∀ i, rs i ≤ r) → ∀ x : ℝ, 1 ≤ r →
          (m : ℝ) ≤ x → (r : ℝ) ≤ x → ∀ f ∈ listSpace u rs,
            (inner ℂ f (expOp t (siteOp T p w) N f) : ℂ).re
              ≤ Real.exp (C₄ * x * t ^ 2) * (K * rk r x) * ‖f‖ ^ 2 := by
  refine ⟨3, by norm_num, ?_⟩
  intro ρ k m T p hp w hw t t0 t1 N K r u hu rs hrs x hr hm hx f hf
  set D : Fin m → Fin k → (Sec N →L[ℂ] Sec N) := fun j α => (T α).op (p j) N with hDdef
  have hsa : ∀ j α, IsSelfAdjoint (D j α) := fun j α => (T α).op_sa (p j) N
  have hn : ∀ j α, ‖D j α‖ ≤ 1 := fun j α => (T α).norm_op_le (p j) N
  have hc : ∀ i j, i ≠ j → ∀ α β, Commute (D i α) (D j β) := fun i j h α β => by
    have hρ : 0 < ρ := (T α).rho_pos
    have hd : Disjoint (win ρ (p i)) (win ρ (p j)) := by
      refine Metric.ball_disjoint_ball ?_
      rw [dist_eq_norm]
      linarith [hp i j h]
    exact LocalIn.commute measurableSet_ball measurableSet_ball hd ((T α).op_local (p i))
      ((T β).op_local (p j)) N
  have havg := ListAverageAux.average D hsa hn hc w hw.1 hw.2 t0 t1
  have hreal : ∀ X : Sec N →L[ℂ] Sec N, (t : ℂ) • X = t • X := fun X => Complex.coe_smul t X
  have hL : expOp t (siteOp T p w) N = NormedSpace.exp (t • ∑ j, ∑ α, w j α • D j α) := by
    simp only [expOp, siteOp, hreal, hDdef, Complex.coe_smul]
    rfl
  have hterm : ∀ β : Fin m → Option (Fin k),
      (inner ℂ f (NormedSpace.exp (t • ∑ j, (β j).elim 0 (D j)) f) : ℂ).re
        ≤ K * rk r x * ‖f‖ ^ 2 := fun β => by
    set S := Finset.univ.filter fun j => (β j).isSome with hS
    set e := S.orderEmbOfFin rfl with he
    have hmem : ∀ i, (β (e i)).isSome := fun i =>
      (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl i)).2
    have hcard : (S.card : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)) hm
    have hsum : ∑ j, (β j).elim 0 (D j)
        = ∑ i, (T ((β (e i)).get (hmem i))).op (p (e i)) N := by
      have h1 : ∑ j, (β j).elim 0 (D j) = ∑ j ∈ S, (β j).elim 0 (D j) := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
        have : β j = none := by simpa [hS] using hj
        rw [this]
        rfl
      have h2 : ∑ j ∈ S, (β j).elim 0 (D j) = ∑ i, (β (e i)).elim 0 (D (e i)) := by
        conv_lhs => rw [← S.image_orderEmbOfFin_univ rfl]
        exact Finset.sum_image fun a _ b _ h => e.injective h
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 (hmem i)
      simp [hα, hDdef]
    have h := list_bound (fun i => T ((β (e i)).get (hmem i))) (p := fun i => p (e i))
      (fun i j h => hp _ _ fun h' => h (e.injective h')) t0 t1 u hu rs hrs hr hcard hx hf
    have hE : expOp t (fun n => ∑ i, (T ((β (e i)).get (hmem i))).op (p (e i)) n) N
        = NormedSpace.exp (t • ∑ j, (β j).elim 0 (D j)) := by
      simp only [expOp, hreal, hsum]
    rwa [hE] at h
  have hmono : ∀ X Y : Sec N →L[ℂ] Sec N, X ≤ Y →
      (inner ℂ f (X f) : ℂ).re ≤ (inner ℂ f (Y f) : ℂ).re := fun X Y h => by
    have h' := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_right f
    simp only [sub_apply, inner_sub_right, map_sub, sub_nonneg] at h'
    exact h'
  have hmu : ∀ (j : Fin m) b, 0 ≤ ListAverageAux.mu (w j) b := fun j b => by
    cases b with
    | none => exact sub_nonneg.2 (hw.2 j)
    | some α => exact hw.1 j α
  have hmusum : ∑ β : Fin m → Option (Fin k), ∏ j, ListAverageAux.mu (w j) (β j) = 1 := by
    rw [← Fintype.prod_sum fun j b => ListAverageAux.mu (w j) b]
    refine Finset.prod_eq_one fun j _ => ?_
    simp [Fintype.sum_option, ListAverageAux.mu]
  have hB : 0 ≤ (K : ℝ) * rk r x := by
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg r) hx
    unfold rk
    positivity
  rw [hL]
  refine (hmono _ _ havg).trans ?_
  have happ : ∀ (c : ℝ) (μ : (Fin m → Option (Fin k)) → ℝ)
      (E : (Fin m → Option (Fin k)) → (Sec N →L[ℂ] Sec N)),
      (inner ℂ f ((c • ∑ β, μ β • E β) f) : ℂ).re
        = c * ∑ β, μ β * (inner ℂ f (E β f) : ℂ).re := fun c μ E => by
    have h1 : ∀ (c : ℝ) (X : Sec N →L[ℂ] Sec N), c • X = (c : ℂ) • X := fun c X =>
      (Complex.coe_smul c X).symm
    simp only [h1, smul_apply, sum_apply, inner_smul_right, inner_sum, Complex.re_ofReal_mul,
      Complex.re_sum]
  refine (le_of_eq (happ _ _ _)).trans ?_
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ ?_ (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (sq_nonneg t)
  · refine (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hterm β)
      (Finset.prod_nonneg fun j _ => hmu j (β j))).trans_eq ?_
    rw [← Finset.sum_mul, hmusum, one_mul]
  · refine Finset.sum_nonneg fun β _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hmu j (β j)) ?_
    have hsum : IsSelfAdjoint (∑ j, (β j).elim 0 (D j)) := isSelfAdjoint_sum _ fun j _ => by
      cases β j with
      | none => exact IsSelfAdjoint.zero _
      | some α => exact hsa j α
    refine le_trans (le_of_eq ?_) (hmono 0 _ (ListAverageAux.exp_smul_nonneg hsum t))
    simp

end Results.Wall
