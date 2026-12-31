import Results.Wall.Insertion.Energy

/-! Package A26, part 5: the energy of the trial state for an admissible Hamiltonian. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin HasWeakPartial IsTestFunction
  IsFormWeight nuclearRepulsion)

noncomputable section

namespace Results.Wall.Insertion

variable {n : ℕ}

/-! ### The potential -/

/-- The repulsion splits into that of the first electron and that of the others. -/
theorem sum_lt_succ (F : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ i, ∑ j with i < j, F i j
      = (∑ j : Fin n, F 0 j.succ) + ∑ i : Fin n, ∑ j with i < j, F i.succ j.succ := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [Fin.succ_pos]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_lt_succ_iff]

/-- The repulsion is symmetric in the electrons. -/
theorem sum_lt_perm {m : ℕ} (F : Fin m → Fin m → ℝ) (hF : ∀ i j, F i j = F j i)
    (π : Equiv.Perm (Fin m)) :
    ∑ i, ∑ j with i < j, F (π i) (π j) = ∑ i, ∑ j with i < j, F i j := by
  have key : ∀ G : Fin m → Fin m → ℝ, (∀ i j, G i j = G j i) →
      2 * ∑ i, ∑ j with i < j, G i j = ∑ i, ∑ j, if i ≠ j then G i j else 0 := by
    intro G hG
    have h1 : ∑ i, ∑ j with i < j, G i j = ∑ i, ∑ j, if j < i then G i j else 0 := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hG]
    rw [two_mul]
    nth_rewrite 2 [h1]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h]
  have h2 := key (fun i j => F (π i) (π j)) fun i j => hF _ _
  have h3 := key F hF
  have h4 : (∑ i, ∑ j, if i ≠ j then F (π i) (π j) else 0)
      = ∑ i, ∑ j, if i ≠ j then F i j else 0 := by
    rw [← Equiv.sum_comp π fun i => ∑ j, if i ≠ j then F i j else 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp π fun j => if π i ≠ j then F (π i) j else 0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ne_eq, π.injective.eq_iff]
  linarith

/-- The potential of an admissible Hamiltonian, written out. -/
theorem ham_V {P : Par} (A : Adm P) (m : ℕ) (x : Pos m) :
    (A.ham m).V x = -(∑ i, npot cou A.mol (x i)) + (∑ i, ∑ j with i < j, A.G (x i) (x j))
      + nuclearRepulsion A.mol + A.extra.elim 0 fun e => ∑ i, P.σ.g (x i - e) :=
  rfl

/-- The potential of an admissible Hamiltonian is symmetric. -/
theorem V_perm {P : Par} (A : Adm P) (m : ℕ) (π : Equiv.Perm (Fin m)) (x : Pos m) :
    (A.ham m).V (x ∘ π) = (A.ham m).V x := by
  have h1 : ∑ i, npot cou A.mol ((x ∘ π) i) = ∑ i, npot cou A.mol (x i) := by
    simp only [Function.comp_apply]
    exact Equiv.sum_comp π fun i => npot cou A.mol (x i)
  have h2 : ∑ i, ∑ j with i < j, A.G ((x ∘ π) i) ((x ∘ π) j)
      = ∑ i, ∑ j with i < j, A.G (x i) (x j) := by
    simp only [Function.comp_apply]
    exact sum_lt_perm (fun i j => A.G (x i) (x j)) (fun _ _ => A.G_symm _ _) π
  have h3 : (A.extra.elim 0 fun e => ∑ i, P.σ.g ((x ∘ π) i - e))
      = A.extra.elim 0 fun e => ∑ i, P.σ.g (x i - e) :=
    congrArg (fun F : E3 → ℝ => A.extra.elim 0 F)
      (funext fun e => Equiv.sum_comp π fun i => P.σ.g (x i - e))
  rw [ham_V, ham_V, h1, h2, h3]

/-- The new electron at `y` costs at most the potential of `A_y` and the short repulsion. -/
theorem V_cons_le {P : Par} (A : Adm P) (y : E3) (x : Pos n) (hx : ∀ j, x j ≠ y)
    (hR : ∀ m, y ≠ A.mol.pos m) :
    (A.ham (n + 1)).V (Fin.cons y x)
      ≤ (A.hamAt y n).V x + (∑ j, ‖P.σ.g0 (y - x j)‖) + P.σ.g 0 := by
  rw [Hole.hamAt_V, ham_V, ham_V]
  unfold Hole.exc
  have h1 : ∑ i, npot cou A.mol ((Fin.cons y x : Pos (n + 1)) i)
      = npot cou A.mol y + ∑ i, npot cou A.mol (x i) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have h2 := sum_lt_succ (n := n)
    (fun i j => A.G ((Fin.cons y x : Pos (n + 1)) i) ((Fin.cons y x : Pos (n + 1)) j))
  simp only [Fin.cons_zero, Fin.cons_succ] at h2
  have h3 : npot P.σ.g A.mol y ≤ npot cou A.mol y :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (P.σ.g_le (sub_ne_zero.2 (hR m))) (Nat.cast_nonneg _)
  have h4 : ∑ j, A.G y (x j) ≤ (∑ j, P.σ.g (y - x j)) + ∑ j, ‖P.σ.g0 (y - x j)‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := A.G_le y (x j) (hx j).symm
    have h' : P.σ.g0 (y - x j) ≤ ‖P.σ.g0 (y - x j)‖ := Real.le_norm_self _
    unfold Smear.g0 cou at *
    linarith
  have h5 : (A.extra.elim 0 fun e => ∑ i, P.σ.g ((Fin.cons y x : Pos (n + 1)) i - e))
      ≤ (A.extra.elim 0 fun e => ∑ i, P.σ.g (x i - e))
        + (A.extra.elim 0 fun e => P.σ.gg (y - e)) + P.σ.g 0 := by
    cases A.extra with
    | none => simpa using (P.σ.g_bounds 0).1
    | some e =>
      simp only [Option.elim_some]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have a := (P.σ.g_bounds (y - e)).2
      have b := (P.σ.gg_bounds (y - e)).1
      linarith
  rw [h1, h2]
  linarith

/-! ### Integrability -/

/-- The potential part of the energy of a nice Hamiltonian is integrable. -/
theorem integrable_V {m : ℕ} {h : Ham m} (hh : h.Nice) (Φ : H1State m) (s : Spin m) :
    Integrable fun x => h.V x * ‖Φ.ψ s x‖ ^ 2 := by
  obtain ⟨w₁, w₂, h1, h2, hV⟩ := hh.split
  refine ((h1.integrable Φ s).sub (h2.integrable Φ s)).congr ?_
  filter_upwards [hV] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

/-- The potential of a nice Hamiltonian is measurable. -/
theorem measurable_V {m : ℕ} {h : Ham m} (hh : h.Nice) : AEStronglyMeasurable h.V volume := by
  obtain ⟨w₁, w₂, h1, h2, hV⟩ := hh.split
  exact (h1.measurable.sub h2.measurable).aestronglyMeasurable.congr (EventuallyEq.symm hV)

/-- The smeared potential of the nuclei is continuous. -/
theorem continuous_npot (σ : Smear) (mol : Molecule) : Continuous (npot σ.g mol) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    (σ.g_smooth.continuous.comp (continuous_id.sub continuous_const))

/-- The smeared potential of the nuclei is bounded. -/
theorem npot_le (σ : Smear) (mol : Molecule) (z : E3) :
    npot σ.g mol z ≤ ∑ m, (mol.charge m : ℝ) * σ.g 0 :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (σ.g_bounds _).2 (Nat.cast_nonneg _)

/-- The constant for the extra charge is continuous in the place. -/
theorem continuous_exc {P : Par} (A : Adm P) : Continuous (Hole.exc A) := by
  obtain ⟨L, hL, -⟩ := Hole.exc_lap A
  exact hL.1.continuous

/-- It is at most `g(0)`. -/
theorem exc_le {P : Par} (A : Adm P) (z : E3) : Hole.exc A z ≤ P.σ.g 0 := by
  unfold Hole.exc
  cases A.extra with
  | none => exact (P.σ.g_bounds 0).1
  | some e => exact (P.σ.gg_bounds _).2

/-- The number of electrons in a ball times `|w|²` is integrable. -/
theorem integrable_ind (w : H1State n) (s : Spin n) (V : Set E3) (hV : MeasurableSet V)
    (j : Fin n) :
    Integrable fun x : Pos n => V.indicator (fun _ => (1 : ℝ)) (x j) * ‖w.ψ s x‖ ^ 2 := by
  refine Integrable.bdd_mul (c := 1)
    ((memLp_two_iff_integrable_sq_norm (w.ψ_memLp s).aestronglyMeasurable).1 (w.ψ_memLp s))
    ((measurable_const.indicator hV).comp (measurable_pi_apply j)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  refine (norm_indicator_le_norm_self _ _).trans ?_
  simp

/-! ### The estimate -/

variable (d : Data n)

/-- The integral of `g0` against the new electron, for a fixed position of the others. -/
theorem integral_g0_le {P : Par} (z₀ : E3) (M2 : ℝ) (hM : ∀ y, ‖d.b y‖ ^ 2 ≤ M2)
    (hb : ∀ y, d.b y ≠ 0 → y ∈ ball z₀ 1) (a : E3) :
    Integrable (fun y => ‖P.σ.g0 (y - a)‖ * ‖d.b y‖ ^ 2) ∧
      ∫ y, ‖P.σ.g0 (y - a)‖ * ‖d.b y‖ ^ 2
        ≤ M2 * (∫ y, ‖P.σ.g0 y‖) * (ball z₀ 2).indicator (fun _ => (1 : ℝ)) a := by
  have hg : Integrable fun y => ‖P.σ.g0 (y - a)‖ := (P.σ.integrable_g0.comp_sub_right a).norm
  have hi : Integrable (fun y => ‖P.σ.g0 (y - a)‖ * ‖d.b y‖ ^ 2) := by
    refine hg.mul_bdd (c := M2) (integrable_b d).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hM y
  refine ⟨hi, ?_⟩
  by_cases ha : a ∈ ball z₀ 2
  · rw [Set.indicator_of_mem ha, mul_one]
    refine (integral_mono hi (hg.mul_const M2) fun y =>
      mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [integral_mul_const, integral_sub_right_eq_self (fun y => ‖P.σ.g0 y‖) a, mul_comm]
  · rw [Set.indicator_of_notMem ha, mul_zero]
    refine le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_))
    by_cases hy : d.b y = 0
    · simp [hy]
    · have h1 := mem_ball.1 (hb y hy)
      have h2 : 2 ≤ dist a z₀ := not_lt.1 (mt mem_ball.2 ha)
      have h3 : 1 ≤ ‖y - a‖ := by
        have := dist_triangle a y z₀
        rw [dist_comm a y, dist_eq_norm y a] at this
        linarith
      have h4 : P.σ.g0 (y - a) = 0 := by
        unfold Smear.g0
        rw [P.σ.g_eq (P.σ.η1.trans h3)]
        simp [cou]
      simp [h4]

/-- The potential energy of the trial state. -/
theorem pot_le {P : Par} (A : Adm P) (z₀ : E3) (M2 : ℝ) (hM : ∀ y, ‖d.b y‖ ^ 2 ≤ M2)
    (hb : ∀ y, d.b y ≠ 0 → y ∈ ball z₀ 1) (hb1 : ∫ y, ‖d.b y‖ ^ 2 = 1) (hw : d.w.normSq = 1) :
    avg (A.ham (n + 1)).V d.state.ψ
      ≤ (∫ y, ‖d.b y‖ ^ 2 * avg (A.hamAt y n).V d.w.ψ)
        + M2 * (∫ y, ‖P.σ.g0 y‖) * avg (cnt (ball z₀ 2)) d.w.ψ + P.σ.g 0 := by
  have hn : (A.ham (n + 1)).Nice := Adm.ham_nice A (n + 1)
  have hn0 : (A.ham n).Nice := Adm.ham_nice A n
  rw [avg_state d _ (V_perm A (n + 1)) (measurable_V hn) (fun s => integrable_V hn d.state s),
    sum_spin_cons, Fin.sum_univ_two]
  have hβ0 : d.β 0 = d.b := rfl
  have hβ1 : d.β 1 = 0 := rfl
  have h1 : ∑ s : Spin n, ∫ x, (A.ham (n + 1)).V x * ‖d.T 0 (Fin.cons 1 s) x‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun s _ => integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have e : d.T 0 (Fin.cons 1 s) x = 0 := by
      unfold Data.T
      simp [hβ1]
    simp [e]
  rw [h1, add_zero]
  -- the integrand in the split variables
  set f : Spin n → E3 × Pos n → ℝ := fun s p => ‖d.b p.1‖ ^ 2 * ‖d.w.ψ s p.2‖ ^ 2 with hf
  have hwi : ∀ s, Integrable fun x => ‖d.w.ψ s x‖ ^ 2 := fun s =>
    (memLp_two_iff_integrable_sq_norm (d.w.ψ_memLp s).aestronglyMeasurable).1 (d.w.ψ_memLp s)
  have hfi : ∀ s, Integrable (f s) (volume.prod volume) := fun s =>
    (integrable_b d).mul_prod (hwi s)
  have hf0 : ∀ s p, 0 ≤ f s p := fun s p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnorm : ∀ s y x, ‖d.T 0 (Fin.cons 0 s) (Fin.cons y x)‖ ^ 2 = f s (y, x) := by
    intro s y x
    rw [T_zero_cons, hβ0, norm_mul, mul_pow]
  have hL : ∀ s, Integrable (fun p => (A.ham (n + 1)).V (Fin.cons p.1 p.2) * f s p)
      (volume.prod volume) := by
    intro s
    have h : Integrable fun x => (A.ham (n + 1)).V x * ‖d.T 0 (Fin.cons 0 s) x‖ ^ 2 := by
      have hi := integrable_V hn d.state (Fin.cons 0 s)
      refine (hi.norm.const_mul ((n : ℝ) + 1)).mono'
        ((measurable_V hn).mul ((memLp_T d 0 _).aestronglyMeasurable.norm.pow 2))
        (Eventually.of_forall fun x => ?_)
      have h : ‖d.T 0 (Fin.cons 0 s) x‖ ^ 2
          ≤ ((n : ℝ) + 1) * ‖d.state.ψ (Fin.cons 0 s) x‖ ^ 2 := by
        rw [state_ψ, norm_Ψ_sq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        exact Finset.single_le_sum (f := fun i => ‖d.T i (Fin.cons 0 s) x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (sq_nonneg _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    refine ((mp_cons n).integrable_comp_of_integrable h).congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, hnorm]
  have hAt : ∀ s, Integrable (fun p => (A.hamAt p.1 n).V p.2 * f s p) (volume.prod volume) := by
    intro s
    have i1 : Integrable (fun p : E3 × Pos n => (A.ham n).V p.2 * f s p) (volume.prod volume) := by
      refine ((integrable_b d).mul_prod (integrable_V hn0 d.w s)).congr
        (Eventually.of_forall fun p => ?_)
      simp only [hf]
      ring
    have i2 : Integrable (fun p : E3 × Pos n => (∑ i, P.σ.g (p.1 - p.2 i)) * f s p)
        (volume.prod volume) := by
      refine (hfi s).bdd_mul (c := ∑ _i : Fin n, P.σ.g 0) ?_ (Eventually.of_forall fun p => ?_)
      · exact (continuous_finsetSum _ fun i _ => P.σ.g_smooth.continuous.comp
          (continuous_fst.sub ((continuous_apply i).comp continuous_snd))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => (P.σ.g_bounds _).1)]
        exact Finset.sum_le_sum fun i _ => (P.σ.g_bounds _).2
    have i3 : Integrable (fun p : E3 × Pos n =>
        (Hole.exc A p.1 - npot P.σ.g A.mol p.1) * f s p) (volume.prod volume) := by
      refine (hfi s).bdd_mul (c := P.σ.g 0 + ∑ m, (A.mol.charge m : ℝ) * P.σ.g 0) ?_
        (Eventually.of_forall fun p => ?_)
      · exact (((continuous_exc A).sub (continuous_npot P.σ A.mol)).comp
          continuous_fst).aestronglyMeasurable
      · have a := Hole.exc_nonneg A p.1
        have b := exc_le A p.1
        have c := Hole.npot_g_nonneg P.σ A.mol p.1
        have e := npot_le P.σ A.mol p.1
        have g := (P.σ.g_bounds 0).1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    refine ((i1.add i2).add i3).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, Hole.hamAt_V]
    ring
  have hg0 : ∀ (s : Spin n) (j : Fin n),
      Integrable (fun p : E3 × Pos n => ‖P.σ.g0 (p.1 - p.2 j)‖ * f s p) (volume.prod volume) ∧
      ∫ p : E3 × Pos n, ‖P.σ.g0 (p.1 - p.2 j)‖ * f s p ∂(volume.prod volume)
        ≤ M2 * (∫ y, ‖P.σ.g0 y‖)
          * ∫ x, (ball z₀ 2).indicator (fun _ => (1 : ℝ)) (x j) * ‖d.w.ψ s x‖ ^ 2 := by
    intro s j
    have hmeas : AEStronglyMeasurable (fun p : E3 × Pos n => ‖P.σ.g0 (p.1 - p.2 j)‖ * f s p)
        (volume.prod volume) := by
      have hm : Measurable P.σ.g0 :=
        (measurable_const.div measurable_norm).sub P.σ.g_smooth.continuous.measurable
      exact ((hm.comp (measurable_fst.sub ((measurable_pi_apply j).comp
        measurable_snd))).norm.aestronglyMeasurable).mul (hfi s).aestronglyMeasurable
    have hin : ∀ x : Pos n, ∫ y, ‖P.σ.g0 (y - x j)‖ * f s (y, x)
        = (∫ y, ‖P.σ.g0 (y - x j)‖ * ‖d.b y‖ ^ 2) * ‖d.w.ψ s x‖ ^ 2 := by
      intro x
      rw [← integral_mul_const]
      simp only [hf, mul_assoc]
    have hle : ∀ x : Pos n, ∫ y, ‖P.σ.g0 (y - x j)‖ * f s (y, x)
        ≤ M2 * (∫ y, ‖P.σ.g0 y‖)
          * ((ball z₀ 2).indicator (fun _ => (1 : ℝ)) (x j) * ‖d.w.ψ s x‖ ^ 2) := by
      intro x
      rw [hin, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (integral_g0_le (P := P) d z₀ M2 hM hb (x j)).2 (sq_nonneg _)
    have hir : Integrable fun x : Pos n => M2 * (∫ y, ‖P.σ.g0 y‖)
        * ((ball z₀ 2).indicator (fun _ => (1 : ℝ)) (x j) * ‖d.w.ψ s x‖ ^ 2) :=
      (integrable_ind d.w s _ measurableSet_ball j).const_mul _
    have hi : Integrable (fun p : E3 × Pos n => ‖P.σ.g0 (p.1 - p.2 j)‖ * f s p)
        (volume.prod volume) := by
      refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
      · refine ((integral_g0_le (P := P) d z₀ M2 hM hb (x j)).1.mul_const (‖d.w.ψ s x‖ ^ 2)).congr
          (Eventually.of_forall fun y => ?_)
        simp only [hf, mul_assoc]
      · have e : ∀ (y : E3) (x : Pos n), ‖‖P.σ.g0 (y - x j)‖ * f s (y, x)‖
            = ‖P.σ.g0 (y - x j)‖ * f s (y, x) := fun y x =>
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hf0 _ _))
        simp only [e]
        refine hir.mono' ?_ (Eventually.of_forall fun x => ?_)
        · have h := hmeas.norm.prod_swap.integral_prod_right'
          simpa only [Prod.swap_prod_mk, e] using h
        · rw [Real.norm_of_nonneg (integral_nonneg fun y =>
            mul_nonneg (norm_nonneg _) (hf0 _ _))]
          exact hle x
    refine ⟨hi, ?_⟩
    rw [integral_prod_symm _ hi, ← integral_const_mul]
    exact integral_mono hi.integral_prod_right hir hle
  have hsplit : ∀ s : Spin n, ∫ x, (A.ham (n + 1)).V x * ‖d.T 0 (Fin.cons 0 s) x‖ ^ 2
      ≤ (∫ p, (A.hamAt p.1 n).V p.2 * f s p ∂(volume.prod volume))
        + (∑ j, M2 * (∫ y, ‖P.σ.g0 y‖)
            * ∫ x, (ball z₀ 2).indicator (fun _ => (1 : ℝ)) (x j) * ‖d.w.ψ s x‖ ^ 2)
        + P.σ.g 0 * ∫ x, ‖d.w.ψ s x‖ ^ 2 := by
    intro s
    have ig : Integrable (fun p : E3 × Pos n => ∑ j, ‖P.σ.g0 (p.1 - p.2 j)‖ * f s p)
        (volume.prod volume) := integrable_finsetSum _ fun j _ => (hg0 s j).1
    have ic : Integrable (fun p : E3 × Pos n => P.σ.g 0 * f s p) (volume.prod volume) :=
      (hfi s).const_mul _
    have iAg : Integrable (fun p : E3 × Pos n => (A.hamAt p.1 n).V p.2 * f s p
        + ∑ j, ‖P.σ.g0 (p.1 - p.2 j)‖ * f s p) (volume.prod volume) := (hAt s).add ig
    have hff : ∫ p, f s p ∂(volume.prod volume) = ∫ x, ‖d.w.ψ s x‖ ^ 2 := by
      rw [integral_prod_mul (fun y => ‖d.b y‖ ^ 2) fun x => ‖d.w.ψ s x‖ ^ 2, hb1, one_mul]
    have hae1 : ∀ᵐ p : E3 × Pos n ∂(volume.prod volume), ∀ m, p.1 ≠ A.mol.pos m := by
      refine Measure.quasiMeasurePreserving_fst.ae (p := fun y : E3 => ∀ m, y ≠ A.mol.pos m) ?_
      exact eventually_all.2 fun m => Measure.ae_ne volume _
    have hae2 : ∀ᵐ p : E3 × Pos n ∂(volume.prod volume), ∀ j, p.2 j ≠ p.1 := by
      refine eventually_all.2 fun j => ?_
      have hm : MeasurableSet {p : E3 × Pos n | p.2 j ≠ p.1} :=
        (measurableSet_eq_fun (f := fun p : E3 × Pos n => p.2 j) (g := fun p => p.1)
          ((measurable_pi_apply j).comp measurable_snd) measurable_fst).compl
      exact (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun y =>
        Measure.ae_eval_ne (μ := fun _ : Fin n => (volume : Measure E3)) j y)
    have hmain : ∫ p, (A.ham (n + 1)).V (Fin.cons p.1 p.2) * f s p ∂(volume.prod volume)
        ≤ ∫ p, ((A.hamAt p.1 n).V p.2 * f s p
          + (∑ j, ‖P.σ.g0 (p.1 - p.2 j)‖ * f s p)) + P.σ.g 0 * f s p ∂(volume.prod volume) := by
      refine integral_mono_ae (hL s) (iAg.add ic) ?_
      filter_upwards [hae1, hae2] with p h1 h2
      have h := mul_le_mul_of_nonneg_right (V_cons_le A p.1 p.2 h2 h1) (hf0 s p)
      rw [add_mul, add_mul, Finset.sum_mul] at h
      exact h
    rw [integral_add iAg ic, integral_add (hAt s) ig, integral_finsetSum _ fun j _ => (hg0 s j).1,
      integral_const_mul, hff] at hmain
    rw [integral_cons]
    simp only [hnorm]
    have hsum := Finset.sum_le_sum fun (j : Fin n) (_ : j ∈ Finset.univ) => (hg0 s j).2
    linarith
  refine (Finset.sum_le_sum fun s _ => hsplit s).trans (le_of_eq ?_)
  have hmain : ∑ s : Spin n, ∫ p, (A.hamAt p.1 n).V p.2 * f s p ∂(volume.prod volume)
      = ∫ y, ‖d.b y‖ ^ 2 * avg (A.hamAt y n).V d.w.ψ := by
    have h : ∀ (s : Spin n) (y : E3), ∫ x, (A.hamAt y n).V x * f s (y, x)
        = ‖d.b y‖ ^ 2 * ∫ x, (A.hamAt y n).V x * ‖d.w.ψ s x‖ ^ 2 := by
      intro s y
      rw [← integral_const_mul]
      simp only [hf, mul_left_comm]
    have hi : ∀ s : Spin n, Integrable fun y =>
        ‖d.b y‖ ^ 2 * ∫ x, (A.hamAt y n).V x * ‖d.w.ψ s x‖ ^ 2 := fun s =>
      (hAt s).integral_prod_left.congr (Eventually.of_forall fun y => h s y)
    unfold avg
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun s _ => hi s]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_prod _ (hAt s)]
    exact integral_congr_ae (Eventually.of_forall fun y => h s y)
  have hwsum : ∑ s, ∫ x, ‖d.w.ψ s x‖ ^ 2 = 1 := hw
  have hcnt : ∑ s : Spin n, ∑ j : Fin n,
      ∫ x, (ball z₀ 2).indicator (fun _ => (1 : ℝ)) (x j) * ‖d.w.ψ s x‖ ^ 2
        = avg (cnt (ball z₀ 2)) d.w.ψ := by
    unfold avg cnt
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_finsetSum _ fun j _ => integrable_ind d.w s _ measurableSet_ball j]
    simp only [Finset.sum_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmain, ← Finset.mul_sum, hwsum, mul_one,
    ← hcnt]
  simp only [Finset.mul_sum]

/-- The energy of the trial state. -/
theorem en_state_le {P : Par} (A : Adm P) (z₀ : E3) (M2 : ℝ) (hM : ∀ y, ‖d.b y‖ ^ 2 ≤ M2)
    (hb : ∀ y, d.b y ≠ 0 → y ∈ ball z₀ 1) (hU : d.U ⊆ ball z₀ 1)
    (hb1 : ∫ y, ‖d.b y‖ ^ 2 = 1) (hw : d.w.normSq = 1) (N : ℕ)
    (hN : {j | (win P.ρ (A.W.p j) ∩ ball z₀ 1).Nonempty}.ncard ≤ N) :
    Integrable (fun y => ‖d.b y‖ ^ 2 * (A.hamAt y n).en d.w) ∧
    (A.ham (n + 1)).en d.state
      ≤ (∫ y, ‖d.b y‖ ^ 2 * (A.hamAt y n).en d.w) + (∑ a, ∫ y, ‖d.dβ 0 a y‖ ^ 2) / 2
        + M2 * (∫ y, ‖P.σ.g0 y‖) * avg (cnt (ball z₀ 2)) d.w.ψ + P.σ.g 0 + 2 * N := by
  have hα0 : ∀ x, 0 ≤ A.α x := fun x => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (A.α_ge x)
  have hkin := kin_state d A.α_smooth.continuous.measurable hα0 A.α_le hb1 hw
  have hpot := pot_le d A z₀ M2 hM hb hb1 hw
  -- the operator part
  have hop : (inner ℂ d.state.toL2 ((A.ham (n + 1)).B d.state.toL2) : ℂ).re
      ≤ (inner ℂ d.w.toL2 (((A.γ : ℂ) • A.W.tot n) d.w.toL2) : ℂ).re + 2 * N := by
    have hN' : {j | ¬ Disjoint (win P.ρ (A.W.p j)) d.U}.ncard ≤ N := by
      refine le_trans (Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)) hN
      obtain ⟨y, h1, h2⟩ := Set.not_disjoint_iff.1 hj
      exact ⟨y, h1, hU h2⟩
    have h := re_inner_tot_le d hb1 hw A.W N hN'
    have e : ∀ (m : ℕ) (x : Sec m), (inner ℂ x (((A.γ : ℂ) • A.W.tot m) x) : ℂ).re
        = A.γ * (inner ℂ x (A.W.tot m x) : ℂ).re := by
      intro m x
      rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul]
    change (inner ℂ d.state.toL2 (((A.γ : ℂ) • A.W.tot (n + 1)) d.state.toL2) : ℂ).re ≤ _
    have e1 := e (n + 1) d.state.toL2
    have e2 := e n d.w.toL2
    have h' := mul_le_mul_of_nonneg_left h A.γ0
    have h'' : A.γ * (2 * (N : ℝ)) ≤ 2 * N :=
      mul_le_of_le_one_left (by positivity) A.γ1
    rw [mul_add] at h'
    exact e1.le.trans (h'.trans (add_le_add e2.ge h''))
  -- the energy with the electron at `y`
  have hn0 : (A.ham n).Nice := Adm.ham_nice A n
  set c : ℝ := Hole.kin A.α d.w
    + (inner ℂ d.w.toL2 (((A.γ : ℂ) • A.W.tot n) d.w.toL2) : ℂ).re with hc
  have hen : ∀ y, (A.hamAt y n).en d.w = c + avg (A.hamAt y n).V d.w.ψ := by
    intro y
    rw [Hole.en_eq, hc]
    change Hole.kin A.α d.w + avg (A.hamAt y n).V d.w.ψ
      + (inner ℂ d.w.toL2 (((A.γ : ℂ) • A.W.tot n) d.w.toL2) : ℂ).re = _
    ring
  have hi1 : Integrable fun y => ‖d.b y‖ ^ 2 * avg (A.hamAt y n).V d.w.ψ := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖avg (A.hamAt y n).V d.w.ψ‖ ≤ C := by
      refine ⟨‖avg (A.ham n).V d.w.ψ‖
        + (∑ _i : Fin n, P.σ.g 0) + (∑ m, (A.mol.charge m : ℝ) * P.σ.g 0) + P.σ.g 0, fun y => ?_⟩
      have hnorm : ∑ s, ∫ x, ‖d.w.ψ s x‖ ^ 2 = 1 := hw
      have hwi : ∀ s, Integrable fun x => ‖d.w.ψ s x‖ ^ 2 := fun s =>
        (memLp_two_iff_integrable_sq_norm (d.w.ψ_memLp s).aestronglyMeasurable).1 (d.w.ψ_memLp s)
      set K : ℝ := (∑ _i : Fin n, P.σ.g 0) + (∑ m, (A.mol.charge m : ℝ) * P.σ.g 0) + P.σ.g 0
        with hK
      have hD : ∀ x : Pos n, |(A.hamAt y n).V x - (A.ham n).V x| ≤ K := by
        intro x
        have a1 : 0 ≤ ∑ i, P.σ.g (y - x i) := Finset.sum_nonneg fun i _ => (P.σ.g_bounds _).1
        have a2 : ∑ i, P.σ.g (y - x i) ≤ ∑ _i : Fin n, P.σ.g 0 :=
          Finset.sum_le_sum fun i _ => (P.σ.g_bounds _).2
        have a3 := Hole.npot_g_nonneg P.σ A.mol y
        have a4 := npot_le P.σ A.mol y
        have a5 := Hole.exc_nonneg A y
        have a6 := exc_le A y
        rw [Hole.hamAt_V, abs_le, hK]
        constructor <;> linarith
      have hi : ∀ s, Integrable fun x => (A.hamAt y n).V x * ‖d.w.ψ s x‖ ^ 2 := fun s =>
        integrable_V (Adm.hamAt_nice A y n) d.w s
      have hdiff : ‖avg (A.hamAt y n).V d.w.ψ - avg (A.ham n).V d.w.ψ‖ ≤ K := by
        unfold avg
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have h : ∀ s, ‖(∫ x, (A.hamAt y n).V x * ‖d.w.ψ s x‖ ^ 2)
            - ∫ x, (A.ham n).V x * ‖d.w.ψ s x‖ ^ 2‖ ≤ K * ∫ x, ‖d.w.ψ s x‖ ^ 2 := by
          intro s
          rw [← integral_sub (hi s) (integrable_V hn0 d.w s), ← integral_const_mul]
          refine norm_integral_le_of_norm_le ((hwi s).const_mul _)
            (Eventually.of_forall fun x => ?_)
          rw [← sub_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖d.w.ψ s x‖)]
          exact mul_le_mul_of_nonneg_right (hD x) (sq_nonneg _)
        refine (Finset.sum_le_sum fun s _ => h s).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, hnorm, mul_one]
      have htri := norm_le_norm_add_norm_sub' (avg (A.hamAt y n).V d.w.ψ)
        (avg (A.ham n).V d.w.ψ)
      rw [hK] at hdiff
      linarith
    refine (integrable_b d).mul_bdd (c := C) ?_ (Eventually.of_forall hC)
    have hcont : Continuous fun y => (A.hamAt y n).en d.w := by
      obtain ⟨C', -, h⟩ := Adm.laplacian_hamAt P
      exact ((h A n d.w).1).continuous
    have e : (fun y => avg (A.hamAt y n).V d.w.ψ) = fun y => (A.hamAt y n).en d.w - c := by
      funext y
      rw [hen]
      ring
    rw [e]
    exact (hcont.sub continuous_const).aestronglyMeasurable
  have hi2 : Integrable fun y => ‖d.b y‖ ^ 2 * (A.hamAt y n).en d.w := by
    refine (((integrable_b d).mul_const c).add hi1).congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Pi.add_apply, hen]
    ring
  have hint : ∫ y, ‖d.b y‖ ^ 2 * (A.hamAt y n).en d.w
      = c + ∫ y, ‖d.b y‖ ^ 2 * avg (A.hamAt y n).V d.w.ψ := by
    have e : (fun y => ‖d.b y‖ ^ 2 * (A.hamAt y n).en d.w)
        = fun y => ‖d.b y‖ ^ 2 * c + ‖d.b y‖ ^ 2 * avg (A.hamAt y n).V d.w.ψ := by
      funext y
      simp only [hen]
      ring
    rw [e, integral_add ((integrable_b d).mul_const c) hi1, integral_mul_const, hb1, one_mul]
  refine ⟨hi2, ?_⟩
  rw [hint, Hole.en_eq, hc]
  change Hole.kin A.α d.state + avg (A.ham (n + 1)).V d.state.ψ
    + (inner ℂ d.state.toL2 ((A.ham (n + 1)).B d.state.toL2) : ℂ).re ≤ _
  linarith

end Results.Wall.Insertion
