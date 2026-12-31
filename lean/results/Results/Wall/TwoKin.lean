import Results.Wall.ConjField
import Results.Wall.TwoKin.Kin

/-! Package A14: the second-order bound for the kinetic energy. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open TwoKinAux

/-- `e^{±tM}` preserves `H¹`, and the kinetic energy changes in second order only. -/
theorem two_kin {ρ : ℝ} {k : ℕ} (T : Fin k → Test ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) (p : Fin m → E3), (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) →
      ∀ w : Fin m → Fin k → ℝ, IsWeight w → ∀ (n : ℕ) (Φ : H1State n) (t : ℝ), |t| ≤ 1 →
        ∃ Φp Φm : H1State n, Φp.toL2 = expOp t (siteOp T p w) n Φ.toL2 ∧
          Φm.toL2 = expOp (-t) (siteOp T p w) n Φ.toL2 ∧
          |(∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (Φp.grad j a s x) * Φm.grad j a s x : ℂ).re
              - Φ.kinetic| ≤ C * t ^ 2 * (Φ.kinetic + n * Φ.normSq) := by
  obtain ⟨q, e, he⟩ := exists_basis T
  choose e' h1 h2 h3 h4 using he.smooth
  set f : Fin q → Fin 2 → E3 → ℂ := fun i σ x => e' i x σ with hf
  have fs : ∀ i σ, ContDiff ℝ ∞ (f i σ) := fun i σ =>
    ((EuclideanSpace.proj (𝕜 := ℂ) σ).restrictScalars ℝ).contDiff.comp (h1 i)
  have fk : ∀ i σ, HasCompactSupport (f i σ) := fun i σ =>
    (h2 i).comp_left (g := fun v : EuclideanSpace ℂ (Fin 2) => v σ) rfl
  have ft : ∀ i σ, tsupport (f i σ) ⊆ win ρ 0 := fun i σ =>
    (tsupport_comp_subset (g := fun v : EuclideanSpace ℂ (Fin 2) => v σ) rfl (e' i)).trans (h3 i)
  set d : Fin 3 → Fin q → ℝ := fun a i => ∑ σ, ∫ x, ‖dv a (f i σ) x‖ ^ 2 with hd
  have d0 : ∀ a i, 0 ≤ d a i := fun a i =>
    Finset.sum_nonneg fun σ _ => integral_nonneg fun x => sq_nonneg _
  set D0 : ℝ := ∑ a, ∑ i, d a i with hD0
  have D00 : 0 ≤ D0 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => d0 a i
  refine ⟨1 + 1200 * q * D0, by positivity, ?_⟩
  intro m p hp w hw n Φ t ht
  cases n with
  | zero =>
    have M0 : siteOp T p w 0 = 0 := by
      simp [siteOp, Test.op, filtT, filtS]
    have E0 : ∀ τ : ℝ, expOp τ (siteOp T p w) 0 Φ.toL2 = Φ.toL2 := by
      intro τ
      simp [expOp, M0, NormedSpace.exp_zero]
    refine ⟨Φ, Φ, (E0 t).symm, (E0 (-t)).symm, ?_⟩
    have k0 : Φ.kinetic = 0 := by simp [H1State.kinetic]
    simp [k0]
  | succ n =>
    obtain ⟨G, hG, gG, wG⟩ := exists_grad_fld Φ
    set Ψ := Φ.toL2 with hΨ
    set ε : Fin m × Fin q → Fin 2 → E3 → ℂ := fun l σ x => f l.2 σ (x - p l.1) with hε
    have es : ∀ l σ, ContDiff ℝ ∞ (ε l σ) := fun l σ =>
      (fs l.2 σ).comp (contDiff_id.sub contDiff_const)
    have ek : ∀ l σ, HasCompactSupport (ε l σ) := fun l σ =>
      (fk l.2 σ).comp_homeomorph (Homeomorph.subRight (p l.1))
    have edv : ∀ a l σ x, dv a (ε l σ) x = dv a (f l.2 σ) (x - p l.1) := by
      intro a l σ x
      simp only [dv, hε, fderiv_comp_sub]
    set b : ℝ → Fin m → Fin q → Sec n := fun τ j i => rotB T e p w τ j i n Ψ with hb
    set D : ℝ → Fin 3 → E3 → Fin 2 → Sec n := fun τ a x σ =>
      ∑ j, ∑ i, dv a (ε (j, i) σ) x • b τ j i with hD
    set H : ℝ → Fin 3 → E3 → Fin 2 → Sec n := fun τ a x σ =>
      expOp τ (siteOp T p w) n (G a x σ + D τ a x σ) with hH
    have mD : ∀ τ a σ, MemLp (fun x => D τ a x σ) 2 volume := fun τ a σ =>
      memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun i _ =>
        memLp_smul_vec (continuous_dv a (es (j, i) σ)) (compact_dv a (ek (j, i) σ)) (b τ j i)
    have mH : ∀ τ a σ, MemLp (fun x => H τ a x σ) 2 volume := fun τ a σ =>
      (expOp τ (siteOp T p w) n).comp_memLp' ((hG a σ).add (mD τ a σ))
    -- the field of the rotated vector
    have rot : ∀ (τ : ℝ) (σ : Fin 2), ∀ᵐ x, fld (expOp τ (siteOp T p w) (n + 1) Ψ) x σ
        = expOp τ (siteOp T p w) n (fld Ψ x σ + ∑ l : Fin m × Fin q, ε l σ x • b τ l.1 l.2) := by
      intro τ σ
      have ea : ∀ᵐ x : E3, ∀ j i, (shiftOrb (p j) (e i)) x σ = ε (j, i) σ x := by
        refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
        filter_upwards [shiftOrb_ae (p j) (e i),
          (measurePreserving_sub_right volume (p j)).quasiMeasurePreserving.ae_eq_comp (h4 i)]
          with x a1 a2
        rw [a1]
        exact congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v σ) a2
      filter_upwards [conj_fld he hp hw τ Ψ σ, ea] with x hx hx'
      have s : ∑ l : Fin m × Fin q, ε l σ x • b τ l.1 l.2
          = ∑ j, ∑ i, ((shiftOrb (p j) (e i)) x σ) • rotB T e p w τ j i n Ψ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hx' j i]
      rw [s, ← hx]
      exact (exp_cancel (siteOp T p w n) τ _).symm
    have state : ∀ τ : ℝ, ∃ P : H1State (n + 1),
        P.toL2 = expOp τ (siteOp T p w) (n + 1) Ψ ∧ ∀ a, IsGrad P a (H τ a) := by
      intro τ
      have weak : ∀ a σ (η : E3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          ∫ x, ((fderiv ℝ η x (EuclideanSpace.single a 1) : ℝ) : ℂ)
              • fld (expOp τ (siteOp T p w) (n + 1) Ψ) x σ
            = -∫ x, ((η x : ℝ) : ℂ) • H τ a x σ := by
        intro a σ η c1 c2
        have key := weak_deriv (H := Sec n) a (v := fun x => fld Ψ x σ) (g := fun x => G a x σ)
          (F := fun x => fld (expOp τ (siteOp T p w) (n + 1) Ψ) x σ)
          ((isFld_fld Ψ).memLp σ) (hG a σ) (ε := fun l => ε l σ) (fun l => es l σ)
          (fun l => ek l σ) (fun l => b τ l.1 l.2) (expOp τ (siteOp T p w) n) (rot τ σ)
          (wG a σ) η c1 c2
        refine key.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_)))
        simp only [hH, hD, Fintype.sum_prod_type]
      obtain ⟨P, hP1, hP2⟩ := h1_of_grad_fld (expOp τ (siteOp T p w) (n + 1) Ψ) (H τ)
        (mH τ) weak
      exact ⟨P, hP1, fun a σ s => hP2 a σ s⟩
    obtain ⟨Φp, p1, p2⟩ := state t
    obtain ⟨Φm, m1, m2⟩ := state (-t)
    refine ⟨Φp, Φm, p1, m1, ?_⟩
    have gΦ : ∀ a, IsGrad Φ a (G a) := fun a σ s => gG a σ s
    have Q : (∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (Φp.grad j a s x) * Φm.grad j a s x : ℂ).re
        = ∑ a, ∑ σ, ∫ x, (⟪G a x σ + D t a x σ, G a x σ + D (-t) a x σ⟫_ℂ).re := by
      rw [mixed_field Φp Φm (mH t) (mH (-t)) p2 m2]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ =>
        integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact congrArg Complex.re (inner_exp (siteOp_sa T p w n) t _ _)
    have K : Φ.kinetic = ∑ a, ∑ σ, ∫ x, ‖G a x σ‖ ^ 2 := kinetic_field Φ hG gΦ
    -- the bounds of the correction
    set N : Fin m → ℝ := fun j => ∑ l, ‖ann (shiftOrb (p j) (e l)) Ψ‖ ^ 2 with hN
    set N0 : ℝ := ((n : ℝ) + 1) * Φ.normSq with hN0
    have NN : ∑ j, N j ≤ N0 := by
      have h := sum_modes_le he hp Ψ
      rwa [hΨ, H1State.norm_toL2_sq] at h
    have dis : ∀ (a : Fin 3) (x : E3) (j j' : Fin m) (i i' : Fin q) (σ σ' : Fin 2),
        dv a (ε (j, i) σ) x ≠ 0 → dv a (ε (j', i') σ') x ≠ 0 → j = j' := by
      intro a x j j' i i' σ σ' c c'
      have near : ∀ (j : Fin m) (i : Fin q) (σ : Fin 2), dv a (ε (j, i) σ) x ≠ 0 →
          ‖x - p j‖ < 4 * ρ := by
        intro j i σ c
        rw [edv] at c
        have h : x - p j ∈ tsupport (f i σ) := by
          refine support_fderiv_subset ℝ (fun z => c ?_)
          simp only [dv, z, zero_apply]
        have := ft i σ h
        rwa [win, Metric.mem_ball, dist_zero_right] at this
      by_contra hne
      have a1 := near j i σ c
      have a2 := near j' i' σ' c'
      have a3 := hp j j' hne
      have a4 : ‖p j - p j'‖ ≤ ‖x - p j'‖ + ‖x - p j‖ := by
        have : p j - p j' = (x - p j') - (x - p j) := by abel
        rw [this]
        exact norm_sub_le _ _
      linarith [norm_nonneg (x - p j)]
    have site : ∀ (a : Fin 3) (β : Fin m → Fin q → Sec n) (c : ℝ), 0 ≤ c →
        (∀ j i, ‖β j i‖ ^ 2 ≤ c * N j) →
        ∑ σ, ∫ x, ‖∑ j, ∑ i, dv a (ε (j, i) σ) x • β j i‖ ^ 2
          ≤ (∑ i, d a i) * (q * c * N0) := by
      intro a β c c0 hβ
      have h := integral_sites_le (H := Sec n) (fun j i σ => dv a (ε (j, i) σ))
        (fun j i σ => continuous_dv a (es (j, i) σ)) (fun j i σ => compact_dv a (ek (j, i) σ))
        (dis a) β (d a) (fun j i => by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [edv]
          exact integral_sub_right_eq_self (fun x => ‖dv a (f i σ) x‖ ^ 2) (p j))
        (fun j => q * c * N j) (fun j => by
          refine (Finset.sum_le_sum fun i _ => hβ j i).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
        (d0 a)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => d0 a i))
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left NN (mul_nonneg (Nat.cast_nonneg _) c0)
    have first : ∀ τ : ℝ, |τ| ≤ 1 → ∀ a, ∑ σ, ∫ x, ‖D τ a x σ‖ ^ 2
        ≤ (∑ i, d a i) * (q * (20 * τ) ^ 2 * N0) := fun τ hτ a =>
      site a (b τ) _ (sq_nonneg _) fun j i => (rotB_le he hp hw hτ Ψ j i).1
    have second : ∀ a, ∑ σ, ∫ x, ‖D t a x σ + D (-t) a x σ‖ ^ 2
        ≤ (∑ i, d a i) * (q * (40 * t ^ 2) ^ 2 * N0) := by
      intro a
      have h := site a (fun j i => b t j i + b (-t) j i) _ (sq_nonneg (40 * t ^ 2))
        fun j i => (rotB_le he hp hw ht Ψ j i).2
      simpa only [hD, smul_add, Finset.sum_add_distrib] using h
    have zero : t ^ 2 = 0 → ∀ a x σ, D t a x σ + D (-t) a x σ = 0 := by
      intro h a x σ
      have t0 : t = 0 := pow_eq_zero_iff two_ne_zero |>.1 h
      have z : ∀ j i, b t j i + b (-t) j i = 0 := by
        intro j i
        have h := (rotB_le he hp hw ht Ψ j i).2
        have c : (40 * t ^ 2) ^ 2 = 0 := by rw [t0]; ring
        rw [c, zero_mul] at h
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
      simp only [hD, ← Finset.sum_add_distrib, ← smul_add, z, smul_zero, Finset.sum_const_zero]
    have each : ∀ a, |∑ σ, ((∫ x, (⟪G a x σ + D t a x σ, G a x σ + D (-t) a x σ⟫_ℂ).re)
          - ∫ x, ‖G a x σ‖ ^ 2)|
        ≤ t ^ 2 / 2 * (∑ σ, ∫ x, ‖G a x σ‖ ^ 2) + 1200 * t ^ 2 * q * N0 * ∑ i, d a i := by
      intro a
      have h := fun σ => integral_cross_le (H := Sec n) (hG a σ) (mD t a σ) (mD (-t) a σ)
        (sq_nonneg t) (fun h x => zero h a x σ)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => h σ).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      have s2 := second a
      have f1 := first t ht a
      have f2 := first (-t) (by rwa [abs_neg]) a
      have s3 : (∑ σ, ∫ x, ‖D t a x σ + D (-t) a x σ‖ ^ 2) / t ^ 2
          ≤ (∑ i, d a i) * (q * 1600 * t ^ 2 * N0) := by
        rcases eq_or_ne t 0 with t0 | t0
        · have z : t ^ 2 = 0 := by rw [t0]; ring
          rw [z]
          simp
        · rw [div_le_iff₀ (by positivity)]
          exact s2.trans_eq (by ring)
      have f2' : ∑ σ, ∫ x, ‖D (-t) a x σ‖ ^ 2 ≤ (∑ i, d a i) * (q * (20 * t) ^ 2 * N0) :=
        f2.trans_eq (by ring)
      linarith
    have N00 : 0 ≤ N0 := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _)
    have K0 : 0 ≤ Φ.kinetic := by
      rw [K]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun σ _ =>
        integral_nonneg fun x => sq_nonneg _
    have total : |(∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (Φp.grad j a s x) * Φm.grad j a s x : ℂ).re
          - Φ.kinetic| ≤ t ^ 2 / 2 * Φ.kinetic + 1200 * t ^ 2 * q * N0 * D0 := by
      rw [Q]
      nth_rw 1 [K]
      rw [← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun a _ => each a).trans_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← K]
    have cast : (((n + 1 : ℕ)) : ℝ) * Φ.normSq = N0 := by
      rw [hN0, Nat.cast_add_one]
    rw [cast]
    refine total.trans ?_
    have t2 := sq_nonneg t
    have qD : 0 ≤ (q : ℝ) * D0 := mul_nonneg (Nat.cast_nonneg _) D00
    nlinarith [mul_nonneg t2 N00, mul_nonneg t2 K0, mul_nonneg qD (mul_nonneg t2 K0)]

end Results.Wall
