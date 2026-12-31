import Results.Wall.TwoCharge.Energy
import Results.Wall.TwoCharge.Ops
import Results.Wall.TwoCharge.Fubini
import Results.Wall.Locality

/-! The second order bound for functions supported in a bounded set of configurations. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ContDiff Convolution RealInnerProductSpace
open D69N (E3 Pos Spin Molecule AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.TwoCharge

variable {ρ : ℝ} {n : ℕ}

/-! ### Exponentials -/

theorem expOp_def (t : ℝ) (M : Op) (n : ℕ) :
    expOp t M n = NormedSpace.exp ((t : ℂ) • M n) := rfl

theorem exp_add_comm (A B : Sec n →L[ℂ] Sec n) (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  let _ : NormedAlgebra ℚ (Sec n →L[ℂ] Sec n) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_add_of_commute h

theorem exp_neg_mul (A : Sec n →L[ℂ] Sec n) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← exp_add_comm _ _ (Commute.refl A).neg_left, neg_add_cancel, NormedSpace.exp_zero]

theorem exp_mul_neg (A : Sec n →L[ℂ] Sec n) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← exp_add_comm _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_neg_apply (A : Sec n →L[ℂ] Sec n) (v : Sec n) :
    NormedSpace.exp (-A) (NormedSpace.exp A v) = v := by
  have := congrArg (fun L : Sec n →L[ℂ] Sec n => L v) (exp_neg_mul A)
  exact this

theorem exp_apply_neg (A : Sec n →L[ℂ] Sec n) (v : Sec n) :
    NormedSpace.exp A (NormedSpace.exp (-A) v) = v := by
  have := congrArg (fun L : Sec n →L[ℂ] Sec n => L v) (exp_mul_neg A)
  exact this

theorem apply_comm {A B : Sec n →L[ℂ] Sec n} (h : Commute A B) (v : Sec n) :
    A (B v) = B (A v) := by
  have := congrArg (fun L : Sec n →L[ℂ] Sec n => L v) h.eq
  simpa using this

/-- `⟨e^{tM} u, e^{-tM} v⟩ = ⟨u, v⟩` for self-adjoint `M`. -/
theorem inner_exp_exp {A : Sec n →L[ℂ] Sec n} (hA : IsSelfAdjoint A) (u v : Sec n) :
    inner ℂ (NormedSpace.exp A u) (NormedSpace.exp (-A) v) = inner ℂ u v := by
  have h : ContinuousLinearMap.adjoint (NormedSpace.exp A) = NormedSpace.exp A := by
    rw [← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp, hA.star_eq]
  rw [← ContinuousLinearMap.adjoint_inner_right, h]
  rw [exp_apply_neg]

/-! ### Symmetric functions that do not see the motions inside a window -/

/-- `F` depends only on which electrons are in `U` and on the positions of the others. -/
def Blind₀ (U : Set E3) (F : Pos n → ℝ) : Prop :=
  ∀ x x' : Pos n, (∀ i, x i ∈ U ↔ x' i ∈ U) → (∀ i, x i ∉ U → x' i = x i) → F x = F x'

theorem blind_sum {U : Set E3} {h : E3 → ℝ} {c : ℝ} (hc : ∀ y ∈ U, h y = c) :
    Blind₀ (n := n) U (fun x => ∑ i, h (x i)) := by
  intro x x' h1 h2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x i ∈ U
  · rw [hc _ hi, hc _ ((h1 i).1 hi)]
  · rw [h2 i hi]

theorem comm_mo {U : Set E3} (hU : MeasurableSet U) {M : Op} (h : LocalIn U M)
    {F : Pos n → ℝ} (hF : Good F) (hb : Blind₀ U F) : Commute (M n) (mo F) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine h.comm_mul hU (Complex.measurable_ofReal.comp hF.meas) (C := C) (fun x => ?_)
    (fun π x => ?_) (fun x x' h1 h2 => ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC x
  · rw [hF.symm]
  · rw [hb x x' h1 h2]

/-! ### The windows -/

theorem win_disjoint (hρ : 0 < ρ) (W : Wins ρ) {i j : Fin W.m} (hij : i ≠ j) :
    Disjoint (win ρ (W.p i)) (win ρ (W.p j)) := by
  refine ball_disjoint_ball ?_
  rw [dist_eq_norm]
  linarith [W.sep i j hij]

theorem commute_M (hρ : 0 < ρ) (W : Wins ρ) {i j : Fin W.m} (hij : i ≠ j) (n : ℕ) :
    Commute (W.M i n) (W.M j n) :=
  (W.loc i).commute measurableSet_ball measurableSet_ball (win_disjoint hρ W hij) (W.loc j) n

/-- The exponential of the sum splits off one window. -/
theorem exp_split (hρ : 0 < ρ) (W : Wins ρ) (j : Fin W.m) (c : ℂ) {F : Sec n →L[ℂ] Sec n}
    (hF : ∀ i, i ≠ j → Commute (W.M i n) F) (v : Sec n) :
    NormedSpace.exp (-(c • W.tot n)) (F (NormedSpace.exp (c • W.tot n) v))
      = NormedSpace.exp (-(c • W.M j n)) (F (NormedSpace.exp (c • W.M j n) v)) := by
  classical
  set A : Sec n →L[ℂ] Sec n := c • W.M j n with hA
  set B : Sec n →L[ℂ] Sec n := c • ∑ i ∈ Finset.univ.erase j, W.M i n with hB
  have htot : c • W.tot n = A + B := by
    rw [hA, hB, ← smul_add, Finset.add_sum_erase _ (fun i => W.M i n) (Finset.mem_univ j)]
    rfl
  have hAB : Commute A B := by
    refine Commute.smul_left (Commute.smul_right ?_ c) c
    exact Commute.sum_right _ _ _ fun i hi =>
      commute_M hρ W (Finset.ne_of_mem_erase hi).symm n
  have hBF : Commute B F := by
    refine Commute.smul_left ?_ c
    exact Commute.sum_left _ _ _ fun i hi => hF i (Finset.ne_of_mem_erase hi)
  have e1 : NormedSpace.exp (c • W.tot n) = NormedSpace.exp B * NormedSpace.exp A := by
    rw [htot, add_comm, exp_add_comm _ _ hAB.symm]
  have e2 : NormedSpace.exp (-(c • W.tot n)) = NormedSpace.exp (-A) * NormedSpace.exp (-B) := by
    rw [htot, neg_add, exp_add_comm _ _ hAB.neg_left.neg_right]
  rw [e1, e2, mul_apply_eq_comp, mul_apply_eq_comp]
  congr 1
  have h1 : Commute (NormedSpace.exp B) F := hBF.exp_left
  rw [← apply_comm h1, exp_neg_apply]

/-! ### The charges of one window -/

variable (σ : Smear) (mol : Molecule)

/-- The smeared charge of the electrons in the window `j`. -/
def Fw (W : Wins ρ) (j : Fin W.m) (z : E3) : Sec n →L[ℂ] Sec n := mo (fw σ (win ρ (W.p j)) z)

/-- The number of electrons in the window `j`. -/
def Nw (W : Wins ρ) (j : Fin W.m) : Sec n →L[ℂ] Sec n :=
  mo (fun x => cnt (win ρ (W.p j)) x)

/-- The change of the charge in the window `j` under the rotation. -/
def rw1 (W : Wins ρ) (j : Fin W.m) (ψ : Sec n) (t : ℝ) (z : E3) : Sec n :=
  NormedSpace.exp (-((t : ℂ) • W.M j n)) (Fw σ W j z (NormedSpace.exp ((t : ℂ) • W.M j n) ψ))
    - Fw σ W j z ψ

theorem fw_zero {p z : E3} {r : ℝ} (hz : z ∉ closedBall p (r + σ.η / 2)) (x : Pos n) :
    fw σ (ball p r) z x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : x i ∈ ball p r
  · rw [indicator_of_mem hi]
    refine σ.zero _ ?_
    rw [mem_closedBall, not_le] at hz
    rw [mem_ball] at hi
    have := dist_triangle z (x i) p
    rw [← dist_eq_norm]
    linarith
  · exact indicator_of_notMem hi _

theorem Fw_zero (W : Wins ρ) (j : Fin W.m) {z : E3}
    (hz : z ∉ closedBall (W.p j) (4 * ρ + σ.η / 2)) (v : Sec n) : Fw σ W j z v = 0 := by
  unfold Fw win
  rw [show fw σ (ball (W.p j) (4 * ρ)) z = fun _ : Pos n => (0 : ℝ) from
    funext fun x => fw_zero σ hz x, mo_zero]

theorem continuous_Fw (W : Wins ρ) (j : Fin W.m) (v : Sec n) :
    Continuous fun z => Fw σ W j z v :=
  continuous_fw σ measurableSet_ball v

theorem charge_Fw (W : Wins ρ) (j : Fin W.m) (v : Sec n) : Charge fun z => Fw σ W j z v := by
  refine ⟨continuous_Fw σ W j v, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (W.p j) (4 * ρ + σ.η / 2)) fun z hz => ?_⟩
  by_contra h
  exact hz (Fw_zero σ W j h v)

/-- Integrating the charge of the electrons in `U` over space counts them. -/
theorem integral_fw (U : Set E3) (x : Pos n) : ∫ z, fw σ U z x = cnt U x := by
  have h1 : ∀ i : Fin n, (fun z => U.indicator (fun y => σ.ς (z - y)) (x i))
      = fun z => U.indicator (fun _ => (1 : ℝ)) (x i) * σ.ς (z - x i) := by
    intro i
    funext z
    by_cases h : x i ∈ U
    · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  unfold fw cnt
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, integral_const_mul, integral_sub_right_eq_self σ.ς (x i), σ.int, mul_one]
  · intro i _
    rw [h1]
    exact ((sm_integrable σ).comp_sub_right (x i)).const_mul _

theorem measurable_fw {U : Set E3} (hU : MeasurableSet U) :
    Measurable fun p : E3 × Pos n => fw σ U p.1 p.2 := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h2 : Measurable fun p : E3 × Pos n => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have h3 : (fun p : E3 × Pos n => U.indicator (fun y => σ.ς (p.1 - y)) (p.2 i))
      = ((fun p : E3 × Pos n => p.2 i) ⁻¹' U).indicator (fun p => σ.ς (p.1 - p.2 i)) := by
    funext p
    rfl
  rw [h3]
  exact (σ.smooth.continuous.measurable.comp (measurable_fst.sub h2)).indicator (h2 hU)

theorem fw_nonneg (U : Set E3) (z : E3) (x : Pos n) : 0 ≤ fw σ U z x :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => sm_nonneg σ _) _

theorem integrable_fw (U : Set E3) (x : Pos n) : Integrable fun z => fw σ U z x := by
  refine integrable_finsetSum _ fun i _ => ?_
  by_cases h : x i ∈ U
  · simp only [indicator_of_mem h]
    exact (sm_integrable σ).comp_sub_right (x i)
  · simp only [indicator_of_notMem h]
    exact integrable_zero _ _ _

/-- `∫ F_j(z) v dz = n_j v`, because the smearing function has integral one. -/
theorem integral_Fw (W : Wins ρ) (j : Fin W.m) (v : Sec n) :
    ∫ z, Fw σ W j z v = Nw W j v := by
  refine ext_inner_left ℂ fun u => ?_
  have hi : Integrable fun z => Fw σ W j z v :=
    (continuous_Fw σ W j v).integrable_of_hasCompactSupport (charge_Fw σ W j v).2
  rw [← integral_inner hi]
  have hUm : MeasurableSet (win ρ (W.p j)) := measurableSet_ball
  have e : (fun z => inner ℂ u (Fw σ W j z v))
      = fun z => ∑ s, ∫ x, (fw σ (win ρ (W.p j)) z x : ℂ) * (conj (cf u s x) * cf v s x) := by
    funext z
    exact inner_mo (good_fw σ hUm z) u v
  obtain ⟨C, hC⟩ := (good_cnt (n := n) hUm).bdd
  have hF := fun s : Spin n => integral_mass_mul (fw σ (win ρ (W.p j))) (measurable_fw σ hUm)
    (fw_nonneg σ _) (integrable_fw σ _) (integral_fw σ _) (good_cnt hUm).meas hC
    (integrable_conj_mul u v s)
  unfold Nw
  rw [e, inner_mo (good_cnt hUm), integral_finsetSum _ fun s _ => (hF s).1]
  exact Finset.sum_congr rfl fun s _ => (hF s).2

theorem norm_Fw_le {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ x, |σ.ς x| ≤ S) (W : Wins ρ) (j : Fin W.m)
    (z : E3) (v : Sec n) : ‖Fw σ W j z v‖ ≤ S * ‖Nw W j v‖ := by
  refine norm_mo_le_mo (good_fw σ measurableSet_ball z) (good_cnt measurableSet_ball) hS0
    (fun x => ?_) v
  have h0 : 0 ≤ cnt (win ρ (W.p j)) x :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  change |fw σ (win ρ (W.p j)) z x| ≤ S * |cnt (win ρ (W.p j)) x|
  rw [abs_of_nonneg h0]
  unfold fw cnt
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : x i ∈ win ρ (W.p j)
  · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
    exact hS _
  · rw [indicator_of_notMem h, indicator_of_notMem h, abs_zero, mul_zero]

theorem commute_M_Nw (W : Wins ρ) (j : Fin W.m) :
    Commute (W.M j n) (Nw W j) := by
  refine comm_mo measurableSet_ball (W.loc j) (good_cnt measurableSet_ball) ?_
  exact blind_sum (c := 1) fun y hy => indicator_of_mem hy _

theorem continuous_rw1 (W : Wins ρ) (j : Fin W.m) (ψ : Sec n) (t : ℝ) :
    Continuous (rw1 σ W j ψ t) :=
  ((NormedSpace.exp (-((t : ℂ) • W.M j n))).continuous.comp (continuous_Fw σ W j _)).sub
    (continuous_Fw σ W j _)

theorem rw1_zero (W : Wins ρ) (j : Fin W.m) (ψ : Sec n) (t : ℝ) {z : E3}
    (hz : z ∉ closedBall (W.p j) (4 * ρ + σ.η / 2)) : rw1 σ W j ψ t z = 0 := by
  unfold rw1
  rw [Fw_zero σ W j hz, Fw_zero σ W j hz, map_zero, sub_zero]

theorem charge_rw1 (W : Wins ρ) (j : Fin W.m) (ψ : Sec n) (t : ℝ) : Charge (rw1 σ W j ψ t) := by
  refine ⟨continuous_rw1 σ W j ψ t, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (W.p j) (4 * ρ + σ.η / 2)) fun z hz => ?_⟩
  by_contra h
  exact hz (rw1_zero σ W j ψ t h)

/-- The change of the charge has total zero. -/
theorem integral_rw1 (W : Wins ρ) (j : Fin W.m) (ψ : Sec n) (t : ℝ) :
    ∫ z, rw1 σ W j ψ t z = 0 := by
  set E := NormedSpace.exp ((t : ℂ) • W.M j n) with hE
  set E' := NormedSpace.exp (-((t : ℂ) • W.M j n)) with hE'
  have i1 : ∀ v : Sec n, Integrable fun z => Fw σ W j z v := fun v =>
    (continuous_Fw σ W j v).integrable_of_hasCompactSupport (charge_Fw σ W j v).2
  have i2 : Integrable fun z => E' (Fw σ W j z (E ψ)) := E'.integrable_comp (i1 _)
  unfold rw1
  rw [← hE, ← hE', integral_sub i2 (i1 ψ), E'.integral_comp_comm (i1 _), integral_Fw,
    integral_Fw, sub_eq_zero]
  have h : Commute E (Nw W j) := ((commute_M_Nw W j).smul_left _).exp_left
  rw [← apply_comm h, hE, hE', exp_neg_apply]

/-- The rotated charge is the charge plus the changes in the windows. -/
theorem conj_Qc (hρ : 0 < ρ) (W : Wins ρ) (ψ : Sec n) (t : ℝ) (z : E3) :
    NormedSpace.exp (-((t : ℂ) • W.tot n))
        (Qc σ mol (NormedSpace.exp ((t : ℂ) • W.tot n) ψ) z)
      = Qc σ mol ψ z + ∑ j, rw1 σ W j ψ t z := by
  set fo : Pos n → ℝ := fun x => qf σ mol z x - ∑ j, fw σ (win ρ (W.p j)) z x with hfo
  have hg : ∀ j, Good (fw σ (win ρ (W.p j)) z : Pos n → ℝ) := fun j =>
    good_fw σ measurableSet_ball z
  have hsum : Good (fun x : Pos n => ∑ j, fw σ (win ρ (W.p j)) z x) :=
    Good.sum fun j _ => hg j
  have hfog : Good fo := (good_qf σ mol z).sub hsum
  have split : ∀ v : Sec n, Qc σ mol v z = (∑ j, Fw σ W j z v) + mo fo v := by
    intro v
    have e : (qf σ mol z : Pos n → ℝ)
        = fun x => (∑ j, fw σ (win ρ (W.p j)) z x) + fo x := by
      funext x
      simp only [hfo]
      ring
    unfold Qc
    rw [e, mo_add hsum hfog, mo_sum fun j _ => hg j]
    rfl
  -- the rest does not see any window
  have hrest : ∀ i, Commute (W.M i n) (mo fo) := by
    intro i
    refine comm_mo measurableSet_ball (W.loc i) hfog ?_
    have e : fo = fun x => (∑ k, (σ.ς (z - x k)
          - ∑ j, (win ρ (W.p j)).indicator (fun y => σ.ς (z - y)) (x k))) - nu σ mol z := by
      funext x
      simp only [hfo, qf, fw, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      ring
    have h : Blind₀ (n := n) (win ρ (W.p i)) (fun x => ∑ k, (σ.ς (z - x k)
        - ∑ j, (win ρ (W.p j)).indicator (fun y => σ.ς (z - y)) (x k))) := by
      refine blind_sum (h := fun y => σ.ς (z - y)
        - ∑ j, (win ρ (W.p j)).indicator (fun y => σ.ς (z - y)) y) (c := 0) fun y hy => ?_
      rw [Finset.sum_eq_single i, indicator_of_mem hy, sub_self]
      · intro j _ hj
        exact indicator_of_notMem
          (Set.disjoint_left.1 (win_disjoint hρ W hj.symm) hy) _
      · exact fun h => absurd (Finset.mem_univ i) h
    intro x x' h1 h2
    have h3 := h x x' h1 h2
    rw [e]
    dsimp only at h3 ⊢
    rw [h3]
  have htot : Commute (W.tot n) (mo fo) := Commute.sum_left _ _ _ fun i _ => hrest i
  have hother : ∀ j i, i ≠ j → Commute (W.M i n) (Fw σ W j z) := by
    intro j i hij
    refine comm_mo measurableSet_ball (W.loc i) (hg j) ?_
    refine blind_sum (c := 0) fun y hy => ?_
    exact indicator_of_notMem (Set.disjoint_left.1 (win_disjoint hρ W hij) hy) _
  have h1 : NormedSpace.exp (-((t : ℂ) • W.tot n))
      (mo fo (NormedSpace.exp ((t : ℂ) • W.tot n) ψ)) = mo fo ψ := by
    have h : Commute (NormedSpace.exp ((t : ℂ) • W.tot n)) (mo fo) :=
      (htot.smul_left _).exp_left
    rw [← apply_comm h, exp_neg_apply]
  rw [split, split, map_add, map_sum, h1]
  have h2 : ∀ j, NormedSpace.exp (-((t : ℂ) • W.tot n))
      (Fw σ W j z (NormedSpace.exp ((t : ℂ) • W.tot n) ψ))
      = rw1 σ W j ψ t z + Fw σ W j z ψ := by
    intro j
    rw [exp_split hρ W j (t : ℂ) (hother j)]
    unfold rw1
    rw [sub_add_cancel]
  simp only [h2, Finset.sum_add_distrib]
  abel

/-- The restriction to a large box commutes with the window operators. -/
theorem commute_box (W : Wins ρ) (R : ℝ) (hR : ∀ j, ‖W.p j‖ + 4 * ρ ≤ R) (j : Fin W.m) :
    Commute (W.M j n) (mo (box R)) := by
  refine comm_mo measurableSet_ball (W.loc j) (good_box R) ?_
  intro x x' h1 h2
  have hin : ∀ y ∈ win ρ (W.p j), ‖y‖ ≤ R := by
    intro y hy
    rw [win, mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y (W.p j)
    linarith [hR j]
  have h3 : (∀ i, ‖x i‖ ≤ R) ↔ ∀ i, ‖x' i‖ ≤ R := by
    refine forall_congr' fun i => ?_
    by_cases hi : x i ∈ win ρ (W.p j)
    · exact ⟨fun _ => hin _ ((h1 i).1 hi), fun _ => hin _ hi⟩
    · rw [h2 i hi]
  unfold box
  by_cases hx : x ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ R}
  · rw [indicator_of_mem hx, indicator_of_mem (show x' ∈ {x : Pos n | ∀ i, ‖x i‖ ≤ R}
      from h3.1 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x' ∉ {x : Pos n | ∀ i, ‖x i‖ ≤ R}
      from fun h => hx (h3.2 h))]

/-- **The second order bound** for functions supported in a bounded set of configurations. -/
theorem core (hρ : 0 < ρ) (hσ : σ.η ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mol : Molecule) (n : ℕ) (W : Wins ρ) (ψ : Sec n) (R : ℝ),
      mo (box R) ψ = ψ → (∀ j, ‖W.p j‖ + 4 * ρ ≤ R) → ∀ t : ℝ, |t| ≤ 1 →
        |(inner ℂ (expOp t W.tot n ψ) (mo (dd σ mol) (expOp (-t) W.tot n ψ))).re
            - (inner ℂ ψ (mo (dd σ mol) ψ)).re|
          ≤ C * t ^ 2 * ((inner ℂ ψ (mo (dd σ mol) ψ)).re + ∑ j, ‖Nw W j ψ‖ ^ 2) := by
  obtain ⟨S, hS0, hS⟩ := sm_bdd σ
  set V : ℝ := volume.real (closedBall (0 : E3) (5 * ρ)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set K : ℝ := 128 * Real.pi * (5 * ρ) ^ 2 * S ^ 2 * V with hK
  have hK0 : 0 ≤ K := by
    have := Real.pi_pos
    rw [hK]; positivity
  refine ⟨max 1 (136 * K), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro mol n W ψ R hψ hR t ht
  -- the functions stay in the box
  have hbox : ∀ j, Commute (W.M j n) (mo (box R)) := commute_box W R hR
  have hboxE : ∀ c : ℂ, mo (box R) (NormedSpace.exp (c • W.tot n) ψ)
      = NormedSpace.exp (c • W.tot n) ψ := by
    intro c
    have h : Commute (NormedSpace.exp (c • W.tot n)) (mo (box R)) :=
      ((Commute.sum_left _ _ _ fun j _ => hbox j).smul_left _).exp_left
    rw [← apply_comm h, hψ]
  set D : ℝ := (inner ℂ ψ (mo (dd σ mol) ψ)).re with hD
  set Ns : ℝ := ∑ j, ‖Nw W j ψ‖ ^ 2 with hNs
  have hNs0 : 0 ≤ Ns := Finset.sum_nonneg fun _ _ => by positivity
  set q0 : E3 → Sec n := Qc σ mol ψ with hq0
  have hq0c : Charge q0 := charge_Qc σ mol hψ
  have hD0 : en q0 q0 = D := en_Qc σ mol hψ hψ
  have hDn : 0 ≤ D := hD0 ▸ en_nonneg hq0c
  have htot : IsSelfAdjoint ((t : ℂ) • W.tot n) := by
    have h1 : IsSelfAdjoint (W.tot n) := by
      unfold Wins.tot
      exact isSelfAdjoint_sum _ fun j _ => W.sa j n
    have h2 : IsSelfAdjoint (t : ℂ) := Complex.conj_ofReal t
    exact h2.smul h1
  have hneg : (((-t : ℝ) : ℂ) • W.tot n) = -((t : ℂ) • W.tot n) := by
    rw [Complex.ofReal_neg, neg_smul]
  rw [expOp_def, expOp_def, hneg]
  -- the two changes of the charge
  set rp : Fin W.m → E3 → Sec n := fun j => rw1 σ W j ψ t with hrp
  set rm : Fin W.m → E3 → Sec n := fun j => rw1 σ W j ψ (-t) with hrm
  have hrpc : ∀ j, Charge (rp j) := fun j => charge_rw1 σ W j ψ t
  have hrmc : ∀ j, Charge (rm j) := fun j => charge_rw1 σ W j ψ (-t)
  set Rp : E3 → Sec n := ∑ j, rp j with hRp
  set Rm : E3 → Sec n := ∑ j, rm j with hRm
  have hRpc : Charge Rp := Charge.sum hrpc
  have hRmc : Charge Rm := Charge.sum hrmc
  have hmain : (inner ℂ (NormedSpace.exp ((t : ℂ) • W.tot n) ψ)
        (mo (dd σ mol) (NormedSpace.exp (-((t : ℂ) • W.tot n)) ψ))).re
      = en (q0 + Rp) (q0 + Rm) := by
    have ha := hboxE (t : ℂ)
    have hb := hboxE (((-t : ℝ) : ℂ))
    rw [hneg] at hb
    rw [← en_Qc σ mol ha hb]
    have hp : ∀ z, Qc σ mol (NormedSpace.exp ((t : ℂ) • W.tot n) ψ) z
        = NormedSpace.exp ((t : ℂ) • W.tot n) ((q0 + Rp) z) := by
      intro z
      have h := conj_Qc σ mol hρ W ψ t z
      have h' := congrArg (fun v : Sec n => NormedSpace.exp ((t : ℂ) • W.tot n) v) h
      rw [exp_apply_neg] at h'
      rw [h', Pi.add_apply, hRp, Finset.sum_apply]
    have hm : ∀ z, Qc σ mol (NormedSpace.exp (-((t : ℂ) • W.tot n)) ψ) z
        = NormedSpace.exp (-((t : ℂ) • W.tot n)) ((q0 + Rm) z) := by
      intro z
      have h := conj_Qc σ mol hρ W ψ (-t) z
      rw [hneg, neg_neg] at h
      have h' := congrArg (fun v : Sec n => NormedSpace.exp (-((t : ℂ) • W.tot n)) v) h
      rw [exp_neg_apply] at h'
      rw [h', Pi.add_apply, hRm, Finset.sum_apply]
    rw [show Qc σ mol (NormedSpace.exp ((t : ℂ) • W.tot n) ψ)
        = fun z => NormedSpace.exp ((t : ℂ) • W.tot n) ((q0 + Rp) z) from funext hp,
      show Qc σ mol (NormedSpace.exp (-((t : ℂ) • W.tot n)) ψ)
        = fun z => NormedSpace.exp (-((t : ℂ) • W.tot n)) ((q0 + Rm) z) from funext hm]
    exact en_unitary ((NormedSpace.exp ((t : ℂ) • W.tot n)).restrictScalars ℝ)
      ((NormedSpace.exp (-((t : ℂ) • W.tot n))).restrictScalars ℝ)
      (fun u v => congrArg Complex.re (inner_exp_exp htot u v)) (hq0c.add hRmc)
  -- the bounds for the changes
  have hN : ∀ j, ‖W.M j n‖ ≤ 1 := fun j => W.norm j n
  have hb1 : ∀ (s : ℝ), |s| ≤ 1 → ∀ j z,
      ‖rw1 σ W j ψ s z‖ ≤ 8 * |s| * S * ‖Nw W j ψ‖ := by
    intro s hs j z
    have h := (conj_bounds (hN j) (commute_M_Nw W j) hS0 (norm_Fw_le σ hS0 hS W j z) hs ψ).1
    have e : (((-s : ℝ) : ℂ) • W.M j n) = -((s : ℂ) • W.M j n) := by
      rw [Complex.ofReal_neg, neg_smul]
    rwa [e] at h
  have hb2 : ∀ j z, ‖(rp j + rm j) z‖ ≤ 12 * t ^ 2 * S * ‖Nw W j ψ‖ := by
    intro j z
    have h := (conj_bounds (hN j) (commute_M_Nw W j) hS0 (norm_Fw_le σ hS0 hS W j z) ht ψ).2
    have e : (((-t : ℝ) : ℂ) • W.M j n) = -((t : ℂ) • W.M j n) := by
      rw [Complex.ofReal_neg, neg_smul]
    rw [e] at h
    have e2 : rm j z = NormedSpace.exp ((t : ℂ) • W.M j n)
        (Fw σ W j z (NormedSpace.exp (-((t : ℂ) • W.M j n)) ψ)) - Fw σ W j z ψ := by
      simp only [hrm, rw1, e, neg_neg]
    rw [Pi.add_apply, e2]
    exact h
  -- the key estimate applied to a family of charges of total zero
  have key : ∀ (q : Fin W.m → E3 → Sec n) (B : ℝ), 0 ≤ B → (∀ j, Continuous (q j)) →
      (∀ j z, z ∉ closedBall (W.p j) (4 * ρ + σ.η / 2) → q j z = 0) →
      (∀ j, ∫ z, q j z = 0) → (∀ j z, ‖q j z‖ ≤ B * S * ‖Nw W j ψ‖) →
        en (∑ j, q j) (∑ j, q j) ≤ K * B ^ 2 * Ns := by
    intro q B hB hqc hqz hq0' hqb
    have hab : 4 * ρ + σ.η / 2 < 5 * ρ := by linarith
    have hsupp : ∀ j x, q j x ≠ 0 → x ∈ closedBall (W.p j) (4 * ρ + σ.η / 2) := by
      intro j x hx
      by_contra h
      exact hx (hqz j x h)
    have hdisj : Pairwise (Function.onFun Disjoint fun j => closedBall (W.p j) (5 * ρ)) := by
      intro i j hij
      refine closedBall_disjoint_closedBall ?_
      rw [dist_eq_norm]
      linarith [W.sep i j hij]
    have h := en_key hqc W.p hab (by positivity) hsupp hdisj hq0'
    refine h.trans ?_
    have h2 : ∀ j, ∫ x, ‖q j x‖ ^ 2 ≤ (B * S * ‖Nw W j ψ‖) ^ 2 * V := by
      intro j
      have h3 : ∫ x, ‖q j x‖ ^ 2
          ≤ ∫ x, (closedBall (W.p j) (5 * ρ)).indicator
              (fun _ => (B * S * ‖Nw W j ψ‖) ^ 2) x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
            measurableSet_closedBall) (ae_of_all _ fun x => ?_)
        dsimp only
        by_cases hx : x ∈ closedBall (W.p j) (5 * ρ)
        · rw [indicator_of_mem hx]
          exact pow_le_pow_left₀ (norm_nonneg _) (hqb j x) 2
        · rw [indicator_of_notMem hx, hqz j x fun h => hx
            (closedBall_subset_closedBall hab.le h), norm_zero, zero_pow two_ne_zero]
      refine h3.trans (le_of_eq ?_)
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm, hV,
        Measure.addHaar_real_closedBall_center]
    have hπ := Real.pi_pos
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2 j)
      (by positivity)).trans (le_of_eq ?_)
    rw [hK, hNs, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hRpb : en Rp Rp ≤ 64 * K * t ^ 2 * Ns := by
    have h := key rp (8 * |t|) (by positivity) (fun j => (hrpc j).1)
      (fun j z hz => rw1_zero σ W j ψ t hz) (fun j => integral_rw1 σ W j ψ t)
      (fun j z => hb1 t ht j z)
    refine h.trans_eq ?_
    rw [mul_pow, sq_abs]
    ring
  have hRmb : en Rm Rm ≤ 64 * K * t ^ 2 * Ns := by
    have h := key rm (8 * |t|) (by positivity) (fun j => (hrmc j).1)
      (fun j z hz => rw1_zero σ W j ψ (-t) hz) (fun j => integral_rw1 σ W j ψ (-t))
      (fun j z => by
        have := hb1 (-t) (by rwa [abs_neg]) j z
        rwa [abs_neg] at this)
    refine h.trans_eq ?_
    rw [mul_pow, sq_abs]
    ring
  have hSb : en (Rp + Rm) (Rp + Rm) ≤ 144 * K * t ^ 4 * Ns := by
    have h := key (fun j => rp j + rm j) (12 * t ^ 2) (by positivity)
      (fun j => (hrpc j).1.add (hrmc j).1)
      (fun j z hz => by
        rw [Pi.add_apply]
        simp only [hrp, hrm, rw1_zero σ W j ψ _ hz, add_zero])
      (fun j => by
        have i1 : Integrable (rp j) := (hrpc j).1.integrable_of_hasCompactSupport (hrpc j).2
        have i2 : Integrable (rm j) := (hrmc j).1.integrable_of_hasCompactSupport (hrmc j).2
        simp only [Pi.add_apply]
        rw [integral_add i1 i2]
        simp only [hrp, hrm, integral_rw1, add_zero])
      (fun j z => hb2 j z)
    rw [Finset.sum_add_distrib] at h
    refine h.trans_eq ?_
    ring
  -- conclusion
  have hfin : |en (q0 + Rp) (q0 + Rm) - D| ≤ max 1 (136 * K) * t ^ 2 * (D + Ns) := by
    have hexp : en (q0 + Rp) (q0 + Rm) = D + en q0 (Rp + Rm) + en Rp Rm := by
      rw [en_add_left hq0c hRpc (hq0c.add hRmc), en_add_right hq0c hq0c hRmc,
        en_add_right hRpc hq0c hRmc, en_add_right hq0c hRpc hRmc, en_symm hRpc hq0c, hD0]
      ring
    have h1 : |en Rp Rm| ≤ 64 * K * t ^ 2 * Ns := by
      have := en_cs hRpc hRmc one_pos
      rw [one_mul, div_one] at this
      linarith
    have h2 : |en q0 (Rp + Rm)| ≤ t ^ 2 * D / 2 + 72 * K * t ^ 2 * Ns := by
      rcases eq_or_ne t 0 with h0 | h0
      · have hz : Rp + Rm = 0 := by
          have : ∀ j, rp j = 0 ∧ rm j = 0 := by
            intro j
            constructor <;> funext z <;>
              simp [hrp, hrm, rw1, h0, NormedSpace.exp_zero]
          simp [hRp, hRm, this]
        rw [hz]
        have : en q0 (0 : E3 → Sec n) = 0 := by
          unfold en pot
          rw [convolution_zero]
          simp
        rw [this, abs_zero, h0]
        simp
      have ht2 : 0 < t ^ 2 := by positivity
      have h := en_cs hq0c (hRpc.add hRmc) ht2
      rw [hD0] at h
      have h3 : en (Rp + Rm) (Rp + Rm) / t ^ 2 ≤ 144 * K * t ^ 2 * Ns := by
        rw [div_le_iff₀ ht2]
        refine hSb.trans_eq ?_
        ring
      linarith
    have h3 : |en (q0 + Rp) (q0 + Rm) - D| ≤ t ^ 2 * D / 2 + 136 * K * t ^ 2 * Ns := by
      rw [hexp, show D + en q0 (Rp + Rm) + en Rp Rm - D = en q0 (Rp + Rm) + en Rp Rm by ring]
      exact (abs_add_le _ _).trans (by linarith)
    refine h3.trans ?_
    have m1 : (1 : ℝ) ≤ max 1 (136 * K) := le_max_left _ _
    have m2 : 136 * K ≤ max 1 (136 * K) := le_max_right _ _
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have e1 : t ^ 2 * D / 2 ≤ max 1 (136 * K) * t ^ 2 * D := by
      have h4 : 1 * (t ^ 2 * D) ≤ max 1 (136 * K) * (t ^ 2 * D) :=
        mul_le_mul_of_nonneg_right m1 (mul_nonneg t2 hDn)
      nlinarith [mul_nonneg t2 hDn]
    have e2 : 136 * K * t ^ 2 * Ns ≤ max 1 (136 * K) * t ^ 2 * Ns :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m2 t2) hNs0
    rw [mul_add]
    exact add_le_add e1 e2
  rw [hmain]
  exact hfin

end Results.Wall.TwoCharge
