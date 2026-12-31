import Results.Wall.PairLower.Comm

/-! The two regions where the commutator lives, and the fixed cut-off in `x` and `c`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PL

variable {ρ R C₁ K₀ ε s δ B : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- A step with a larger bound. -/
theorem Step.mono {φ : ℝ → ℝ} {B B' : ℝ} (h : Step φ B) (hB : B ≤ B') : Step φ B' :=
  ⟨h.smooth, h.nn, h.le, fun t => (h.d1 t).trans hB, fun t => (h.d2 t).trans hB⟩

/-- The inner region. -/
def regI (ρ s δ : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {z | 0 < ell ρ z ∧ s ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ 2 * s ∧ ‖z 0‖ ≤ 3 * δ / 4 * ell ρ z}

/-- The outer region. -/
def regO (ρ s δ : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {z | 0 < ell ρ z ∧ s ≤ ‖z 0‖ ∧ δ / 2 * ell ρ z ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ 3 * δ / 4 * ell ρ z}

/-- The inner region is measurable. -/
theorem meas_regI (ρ0 : 0 < ρ) (s δ : ℝ) : MeasurableSet (regI ρ s δ n) := by
  have l : Measurable fun z : Pos (n + 2) => ell ρ z := (Wts.ell_cd ρ0).continuous.measurable
  have x : Measurable fun z : Pos (n + 2) => ‖z 0‖ := (measurable_pi_apply 0).norm
  have m1 : MeasurableSet {z : Pos (n + 2) | 0 < ell ρ z} := measurableSet_lt measurable_const l
  have m2 : MeasurableSet {z : Pos (n + 2) | s ≤ ‖z 0‖} := measurableSet_le measurable_const x
  have m3 : MeasurableSet {z : Pos (n + 2) | ‖z 0‖ ≤ 2 * s} := measurableSet_le x measurable_const
  have m4 : MeasurableSet {z : Pos (n + 2) | ‖z 0‖ ≤ 3 * δ / 4 * ell ρ z} :=
    measurableSet_le x (l.const_mul _)
  exact m1.inter (m2.inter (m3.inter m4))

/-- The outer region is measurable. -/
theorem meas_regO (ρ0 : 0 < ρ) (s δ : ℝ) : MeasurableSet (regO ρ s δ n) := by
  have l : Measurable fun z : Pos (n + 2) => ell ρ z := (Wts.ell_cd ρ0).continuous.measurable
  have x : Measurable fun z : Pos (n + 2) => ‖z 0‖ := (measurable_pi_apply 0).norm
  have m1 : MeasurableSet {z : Pos (n + 2) | 0 < ell ρ z} := measurableSet_lt measurable_const l
  have m2 : MeasurableSet {z : Pos (n + 2) | s ≤ ‖z 0‖} := measurableSet_le measurable_const x
  have m3 : MeasurableSet {z : Pos (n + 2) | δ / 2 * ell ρ z ≤ ‖z 0‖} :=
    measurableSet_le (l.const_mul _) x
  have m4 : MeasurableSet {z : Pos (n + 2) | ‖z 0‖ ≤ 3 * δ / 4 * ell ρ z} :=
    measurableSet_le x (l.const_mul _)
  exact m1.inter (m2.inter (m3.inter m4))

/-- The commutator of `θ` vanishes outside the two regions. -/
theorem theta_comm_zero (A : PairSys ρ R C₁ K₀ ε u) (hs : 0 < s) (hδ : 0 < δ)
    (H : CutHyp th1 (th2 δ) B ρ s (3 * δ / 4)) (l : Lab r n) (z : Pos (n + 2))
    (hI : z ∉ regI ρ s δ n) (hO : z ∉ regO ρ s δ n) :
    comm A (cutC th1 (th2 δ) ρ s (3 * δ / 4)) l z = 0 := by
  by_cases hz : z ∈ Tset ρ s (3 * δ / 4) n
  swap
  · exact comm_zero_far A H l hz
  have hU := T_sub_U H hz
  have A' := At.of_U H hU
  have hr : rad z = ‖z 0‖ := rfl
  have cases : rad z < s ∨ (2 * s < rad z ∧ qr ρ z < δ / 2) := by
    by_cases h1 : rad z < s
    · exact Or.inl h1
    refine Or.inr ?_
    have h1' : s ≤ ‖z 0‖ := le_of_not_gt h1
    have h2 : 2 * s < ‖z 0‖ := by
      by_contra h2
      exact hI ⟨A'.l0, h1', le_of_not_gt h2, hz.2⟩
    have h3 : ‖z 0‖ < δ / 2 * ell ρ z := by
      by_contra h3
      exact hO ⟨A'.l0, h1', le_of_not_gt h3, hz.2⟩
    refine ⟨h2, ?_⟩
    rw [qr, ← div_eq_mul_inv, div_lt_iff₀ A'.l0, hr]
    exact h3
  have zero : h1 th1 (th2 δ) ρ s z = 0 ∧ h2 th1 (th2 δ) ρ s z = 0 ∧
      dh1 th1 (th2 δ) ρ s z = 0 ∧ a2 th1 (th2 δ) ρ s z = 0 := by
    rcases cases with h | ⟨h, hq⟩
    · have t : rad z / s < 1 := (div_lt_one hs).2 h
      have v : th1 (rad z / s) = 0 := th1_zero t.le
      obtain ⟨d1, d2⟩ := deriv_zero_left (φ := th1) (c := 0) (fun _ h => th1_zero h) t
      simp [PL.h1, PL.h2, dh1, a2, v, d1, d2]
    · have t : 2 < rad z / s := (lt_div_iff₀ hs).2 h
      obtain ⟨d1, d2⟩ := deriv_zero_right (φ := th1) (c := 1) (fun _ h => th1_one h) t
      obtain ⟨e1, e2⟩ := deriv_zero_left (φ := th2 δ) (c := 1)
        (fun _ h => th2_one hδ h) hq
      simp [PL.h1, PL.h2, dh1, a2, d1, d2, e1, e2]
  obtain ⟨z1, z2, z3, z4⟩ := zero
  rw [comm_eq A H l hU, z1, z2, z3, z4]
  simp

/-- A cut-off in `x` and `c`: one for `|x| ≤ ρ`, `|c| ≤ 2ρ`. -/
def fix (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  Real.smoothTransition ((4 * ρ ^ 2 - ‖z 0‖ ^ 2) / (3 * ρ ^ 2))
    * Real.smoothTransition ((9 * ρ ^ 2 - ‖z 1‖ ^ 2) / (5 * ρ ^ 2))

/-- A radial cut-off in one variable. -/
def bmp (a b : ℝ) (x : E3) : ℝ := Real.smoothTransition ((a - ‖x‖ ^ 2) / b)

/-- It is smooth. -/
theorem bmp_smooth (a b : ℝ) : ContDiff ℝ ∞ (bmp a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- It vanishes outside the ball. -/
theorem bmp_zero {a b : ℝ} (hb : 0 < b) {x : E3} (h : a ≤ ‖x‖ ^ 2) : bmp a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)

/-- It has compact support. -/
theorem bmp_compact {a b : ℝ} (hb : 0 < b) : HasCompactSupport (bmp a b) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (|a| + 1)) fun x hx => ?_
  refine bmp_zero hb ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  have h1 := le_abs_self a
  have h2 := abs_nonneg a
  have h3 : |a| + 1 ≤ ‖x‖ ^ 2 :=
    hx.le.trans (le_self_pow₀ (by linarith) two_ne_zero)
  linarith

/-- The fixed cut-off as a product. -/
theorem fix_eq (ρ : ℝ) (z : Pos (n + 2)) :
    fix ρ z = bmp (4 * ρ ^ 2) (3 * ρ ^ 2) (z 0) * bmp (9 * ρ ^ 2) (5 * ρ ^ 2) (z 1) := rfl

/-- The fixed cut-off is smooth with bounded derivatives. -/
theorem fix_sb (ρ0 : 0 < ρ) : SmoothBdd (fix ρ : Pos (n + 2) → ℝ) :=
  Carl.sb_mul
    (Carl.sb_clm (bmp_smooth _ _) (bmp_compact (by positivity))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 0))
    (Carl.sb_clm (bmp_smooth _ _) (bmp_compact (by positivity))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 1))

/-- It depends on `x` and `c` only. -/
theorem fix_blind (ρ : ℝ) : Blind ρ (fix ρ : Pos (n + 2) → ℝ) :=
  ⟨fun _ _ => rfl, fun z z' h => by simp only [fix, h.1, h.2.1]⟩

/-- It is nonnegative. -/
theorem fix_nn (ρ : ℝ) (z : Pos (n + 2)) : 0 ≤ fix ρ z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- It is at most one. -/
theorem fix_le (ρ : ℝ) (z : Pos (n + 2)) : fix ρ z ≤ 1 := by
  refine le_trans (mul_le_mul (Real.smoothTransition.le_one _)
    (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one) ?_
  rw [one_mul]

/-- Where it is not zero. -/
theorem fix_ne (ρ0 : 0 < ρ) {z : Pos (n + 2)} (h : fix ρ z ≠ 0) :
    ‖z 0‖ < 2 * ρ ∧ ‖z 1‖ < 3 * ρ := by
  rw [fix_eq] at h
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h
  constructor
  · refine lt_of_not_ge fun c => a (bmp_zero (by positivity) ?_)
    have := pow_le_pow_left₀ (by positivity) c 2
    linarith
  · refine lt_of_not_ge fun c => b (bmp_zero (by positivity) ?_)
    have := pow_le_pow_left₀ (by positivity) c 2
    linarith

/-- Where it is one. -/
theorem fix_one (ρ0 : 0 < ρ) {z : Pos (n + 2)} (h0 : ‖z 0‖ ≤ ρ) (h1 : ‖z 1‖ ≤ 2 * ρ) :
    fix ρ z = 1 := by
  have a := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have b := pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold fix
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith

/-- Its gradient is bounded uniformly in the number of spectators. -/
theorem fix_gradSq (ρ0 : 0 < ρ) : ∃ G, 0 ≤ G ∧ ∀ (n : ℕ) (z : Pos (n + 2)),
    gradSq (fix ρ) z ≤ G := by
  have bd : ∀ a b : ℝ, 0 < b → ∃ M, ∀ x, ‖fderiv ℝ (bmp a b) x‖ ≤ M := fun a b hb =>
    ((bmp_compact hb).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((bmp_smooth a b).continuous_fderiv (by simp))
  obtain ⟨M, hM⟩ := bd (4 * ρ ^ 2) (3 * ρ ^ 2) (by positivity)
  obtain ⟨N, hN⟩ := bd (9 * ρ ^ 2) (5 * ρ ^ 2) (by positivity)
  refine ⟨3 * M ^ 2 + 3 * N ^ 2, by positivity, fun n z => ?_⟩
  set f := bmp (4 * ρ ^ 2) (3 * ρ ^ 2) with hf
  set g := bmp (9 * ρ ^ 2) (5 * ρ ^ 2) with hg
  have df : ∀ x, DifferentiableAt ℝ f x := fun x =>
    ((bmp_smooth _ _).differentiable (by simp)) x
  have dg : ∀ x, DifferentiableAt ℝ g x := fun x =>
    ((bmp_smooth _ _).differentiable (by simp)) x
  have one : ∀ (h : E3 → ℝ), (∀ x, DifferentiableAt ℝ h x) → ∀ (i j : Fin (n + 2)) (a : Fin 3),
      DifferentiableAt ℝ (fun y : Pos (n + 2) => h (y i)) z ∧
      pd (fun y : Pos (n + 2) => h (y i)) j a z
        = if j = i then fderiv ℝ h (z i) (EuclideanSpace.single a 1) else 0 := by
    intro h dh i j a
    have b : HasFDerivAt (fun y : Pos (n + 2) => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) i) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) i).hasFDerivAt
    have c := (dh (z i)).hasFDerivAt.comp z b
    refine ⟨c.differentiableAt, ?_⟩
    rw [Wts.pd_of (F := fun y : Pos (n + 2) => h (y i)) c]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Wts.ev]
    split_ifs with hj
    · subst hj; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Ne.symm hj), map_zero]
  have pdfix : ∀ j a, pd (fix ρ) j a z
      = (if j = 0 then fderiv ℝ f (z 0) (EuclideanSpace.single a 1) else 0) * g (z 1)
        + f (z 0) * (if j = 1 then fderiv ℝ g (z 1) (EuclideanSpace.single a 1) else 0) := by
    intro j a
    change pd (fun y => f (y 0) * g (y 1)) j a z = _
    rw [Wts.pd_mul (one f df 0 j a).1 (one g dg 1 j a).1, (one f df 0 j a).2,
      (one g dg 1 j a).2]
  have val : ∀ (a b : ℝ) x, |bmp a b x| ≤ 1 := fun a b x => by
    rw [abs_of_nonneg (show 0 ≤ bmp a b x from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have comp : ∀ (h : E3 → ℝ) (M : ℝ), (∀ x, ‖fderiv ℝ h x‖ ≤ M) → ∀ x a,
      |fderiv ℝ h x (EuclideanSpace.single a 1)| ≤ M := by
    intro h M hM x a
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hM x
  have e0 : ∀ a, pd (fix ρ) 0 a z ^ 2 ≤ M ^ 2 := by
    intro a
    have h01 : (0 : Fin (n + 2)) ≠ 1 := (Fin.succ_ne_zero (0 : Fin (n + 1))).symm
    rw [pdfix, ite_eq_left rfl, ite_eq_right h01, mul_zero, add_zero, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (val _ _ _)).trans (comp f M hM _ a)
  have e1 : ∀ a, pd (fix ρ) (0 : Fin (n + 1)).succ a z ^ 2 ≤ N ^ 2 := by
    intro a
    have h10 : (0 : Fin (n + 1)).succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have h11 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
    rw [pdfix, ite_eq_right h10, ite_eq_left h11, zero_mul, zero_add, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (val _ _ _)).trans (comp g N hN _ a)
  have e2 : ∀ (k : Fin n) a, pd (fix ρ) k.succ.succ a z = 0 := by
    intro k a
    have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := fun h =>
      Fin.succ_ne_zero k (Fin.succ_injective _ (h.trans rfl))
    rw [pdfix, ite_eq_right (Fin.succ_ne_zero _), ite_eq_right h1, zero_mul, mul_zero, add_zero]
  rw [gradSq_split, Fin.sum_univ_succ (n := n)]
  have rest : ∑ k : Fin n, Wts.om k.succ * ∑ a, pd (fix ρ) k.succ.succ a z ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ => by simp [e2]
  rw [rest, add_zero]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun a _ => e0 a).trans (le_of_eq ?_)
    simp
  · refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Wts.om_le _)).trans ((Finset.sum_le_sum fun a _ => e1 a).trans (le_of_eq ?_))
    simp

end Results.Wall.PL
