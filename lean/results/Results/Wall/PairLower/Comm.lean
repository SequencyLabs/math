import Results.Wall.PairLower.Energy

/-! The equation for `θu`: the commutator of the pair operator with a cut-off, and its size. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PL

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- A sum with the weights 1, ¼, ½. -/
theorem sum_wt (G : Fin (n + 2) → ℂ) :
    ∑ j, (wt j : ℂ) * G j
      = G 0 + (1 / 4 : ℂ) * G 1 + (1 / 2 : ℂ) * ∑ j : Fin n, G j.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.mul_sum]
  have h0 : wt (0 : Fin (n + 2)) = 1 := rfl
  have h1 : wt (0 : Fin (n + 1)).succ = 1 / 4 := rfl
  have h2 : ∀ j : Fin n, wt j.succ.succ = 1 / 2 := fun j => by simp [wt]
  have e : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
  have h3 : wt (1 : Fin (n + 2)) = 1 / 4 := rfl
  simp only [h0, h2, h3, e]
  push_cast
  ring

/-- Antisymmetry in the spectators passes to functions that agree almost everywhere. -/
theorem tailAnti_congr {v w : Lab r n → Pos (n + 2) → ℂ} (h : TailAnti w)
    (e : ∀ l, v l =ᵐ[volume] w l) : TailAnti v := by
  intro π a s
  have inj : Function.Injective (liftP π) := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        induction j using Fin.cases with
        | zero => exact absurd (congrArg Fin.val hij) (by simp [liftP])
        | succ j => exact absurd (congrArg Fin.val hij) (by simp [liftP])
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd (congrArg Fin.val hij) (by simp [liftP])
        | succ j =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j => exact absurd (congrArg Fin.val hij) (by simp [liftP])
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd (congrArg Fin.val hij) (by simp [liftP])
        | succ j =>
          induction j using Fin.cases with
          | zero => exact absurd (congrArg Fin.val hij) (by simp [liftP])
          | succ j =>
            have h2 : (π i).succ.succ = (π j).succ.succ := by simpa [liftP] using hij
            rw [π.injective (Fin.succ_injective _ (Fin.succ_injective _ h2))]
  set σ : Equiv.Perm (Fin (n + 2)) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) with hσ
  have mp : MeasurePreserving (fun x : Pos (n + 2) => x ∘ liftP π) volume volume :=
    D69N.measurePreserving_comp_perm σ
  filter_upwards [h π a s, e (a, s), mp.quasiMeasurePreserving.ae_eq_comp (e (a, s ∘ liftP π))]
    with z h1 h2 h3
  simp only [Function.comp] at h3
  rw [h3, h2, h1]

/-- The terms of the commutator. -/
def comm (A : PairSys ρ R C₁ K₀ ε u) (θ : Pos (n + 2) → ℝ) (l : Lab r n) (z : Pos (n + 2)) : ℂ :=
  ∑ j, (wt j : ℂ) * ∑ a, (2 * ((pd θ j a z : ℂ) * (A.h2 l).d j a z)
    + (pd (pd θ j a) j a z : ℂ) * u l z)

/-- **The equation for `θu`.** -/
theorem op_cut (A : PairSys ρ R C₁ K₀ ε u) {θ : Pos (n + 2) → ℝ} (hθ : SmoothBdd θ)
    (hb : Blind ρ θ) (hJ : ∀ z, θ z ≠ 0 → z ∈ pairJ ρ n) :
    ∃ (W : Lab r n → H2Fun (n + 2)) (a : ZL r n), TailAnti (fun l => (W l).u) ∧
      (∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (W l).u) ∧
      (∀ l z, (W l).u z = (θ z : ℂ) * u l z) ∧
      ∀ l, ∀ᵐ z, A.op W a l z = (θ z : ℂ) * A.f l z - comm A θ l z := by
  choose W Wu _ Wdd using fun l => H2Fun.exists_mul (A.h2 l) hθ
  have Wu' : ∀ l z, (W l).u z = (θ z : ℂ) * u l z := by
    intro l z; rw [Wu, A.h2u]
  set a : ZL r n := WithLp.toLp 2 fun l => (W l).u_memLp.toLp (W l).u with ha
  set b : ZL r n := WithLp.toLp 2 fun l => (u_memLp A l).toLp (u l) with hb'
  have ea : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (W l).u := fun l =>
    (W l).u_memLp.coeFn_toLp
  have eb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] u l := fun l => (u_memLp A l).coeFn_toLp
  have Wanti : TailAnti (fun l => (W l).u) := by
    intro π m s
    filter_upwards [A.anti π m s] with z h
    rw [Wu', Wu', h, hb.1 π z]
    ring
  have D := A.remote.comm_mul (fun z => (θ z : ℂ))
    (Complex.measurable_ofReal.comp hθ.1.continuous.measurable)
    (by
      obtain ⟨C, hC⟩ := Carl.sb_bound hθ
      exact ⟨C, fun z => by rw [Complex.norm_real]; exact hC z⟩)
    ⟨fun π z => congrArg Complex.ofReal (hb.1 π z),
      fun z z' h => congrArg Complex.ofReal (hb.2 z z' h)⟩
    b a (tailAnti_congr A.anti eb) (by
      intro l
      filter_upwards [ea l, eb l] with z h1 h2
      rw [h1, Wu', h2])
  refine ⟨W, a, Wanti, ea, Wu', fun l => ?_⟩
  filter_upwards [D l, A.eq b eb l] with z hD hE
  have key : (θ z : ℂ) * (-(∑ i, (A.h2 l).dd 0 i 0 i z)
      - (1 / 4 : ℂ) * (∑ i, (A.h2 l).dd 1 i 1 i z)
      - (1 / 2 : ℂ) * (∑ j : Fin n, ∑ i, (A.h2 l).dd j.succ.succ i j.succ.succ i z)
      + ((cou (z 0) + zpot A.mol A.E (z 0) (z 1) (spec z) : ℝ) : ℂ) * u l z + A.𝔇 b l z)
      = (θ z : ℂ) * A.f l z := by
    by_cases h0 : θ z = 0
    · simp [h0]
    · rw [hE (hJ z h0)]
  have split : ∑ j, (wt j : ℂ) * ∑ i, (W l).dd j i j i z
      = (θ z : ℂ) * (∑ j, (wt j : ℂ) * ∑ i, (A.h2 l).dd j i j i z) + comm A θ l z := by
    unfold comm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm (θ z : ℂ), ← mul_add]
    refine congrArg _ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Wdd, A.h2u]
    ring
  rw [sum_wt, sum_wt] at split
  unfold PairSys.op
  rw [Wu', hD, ← key]
  linear_combination -split

variable {s Q B Bl : ℝ} {φ₁ φ₂ : ℝ → ℝ} {z : Pos (n + 2)}

/-- The commutator in terms of the four coefficients. -/
theorem comm_eq (A : PairSys ρ R C₁ K₀ ε u) (H : CutHyp φ₁ φ₂ B ρ s Q) (l : Lab r n)
    (h : z ∈ Uset ρ s Q n) :
    comm A (cutC φ₁ φ₂ ρ s Q) l z
      = 2 * ((h1 φ₁ φ₂ ρ s z : ℂ) * (∑ a, ((z 0 a / rad z : ℝ) : ℂ) * (A.h2 l).d 0 a z)
          + (h2 φ₁ φ₂ ρ s z : ℂ) * (∑ k : Fin (n + 1), (Wts.om k : ℂ)
              * ∑ a, (pd (ell ρ) k.succ a z : ℂ) * (A.h2 l).d k.succ a z))
        + ((2 / rad z * h1 φ₁ φ₂ ρ s z + dh1 φ₁ φ₂ ρ s z
            + a2 φ₁ φ₂ ρ s z * Wts.grw (ell ρ) (ell ρ) z
            + h2 φ₁ φ₂ ρ s z * Wts.lapw (ell ρ) z : ℝ) : ℂ) * u l z := by
  have At' := At.of_U H h
  have hr := At'.r0.ne'
  have split : comm A (cutC φ₁ φ₂ ρ s Q) l z
      = 2 * (∑ j, (wt j : ℂ) * ∑ a, (pd (cutC φ₁ φ₂ ρ s Q) j a z : ℂ) * (A.h2 l).d j a z)
        + ((∑ j, wt j * ∑ a, pd (pd (cutC φ₁ φ₂ ρ s Q) j a) j a z : ℝ) : ℂ) * u l z := by
    unfold comm
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
  have grad : (∑ j, (wt j : ℂ) * ∑ a, (pd (cutC φ₁ φ₂ ρ s Q) j a z : ℂ) * (A.h2 l).d j a z)
      = (h1 φ₁ φ₂ ρ s z : ℂ) * (∑ a, ((z 0 a / rad z : ℝ) : ℂ) * (A.h2 l).d 0 a z)
        + (h2 φ₁ φ₂ ρ s z : ℂ) * (∑ k : Fin (n + 1), (Wts.om k : ℂ)
            * ∑ a, (pd (ell ρ) k.succ a z : ℂ) * (A.h2 l).d k.succ a z) := by
    rw [Fin.sum_univ_succ, w0, Complex.ofReal_one, one_mul]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pd_cut_zero H h]
      push_cast; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm (h2 φ₁ φ₂ ρ s z : ℂ),
        Finset.mul_sum (s := Finset.univ) (a := (h2 _ _ _ _ z : ℂ))]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [pd_cut_succ H h]
      push_cast; ring
  have lap : (∑ j, wt j * ∑ a, pd (pd (cutC φ₁ φ₂ ρ s Q) j a) j a z)
      = 2 / rad z * h1 φ₁ φ₂ ρ s z + dh1 φ₁ φ₂ ρ s z
        + a2 φ₁ φ₂ ρ s z * Wts.grw (ell ρ) (ell ρ) z
        + h2 φ₁ φ₂ ρ s z * Wts.lapw (ell ρ) z := by
    have x : (∑ a, pd (pd (cutC φ₁ φ₂ ρ s Q) 0 a) 0 a z)
        = 2 / rad z * h1 φ₁ φ₂ ρ s z + dh1 φ₁ φ₂ ρ s z := by
      have su := sum_unit (z := z) At'.r0
      have sq : ∑ a, (z 0 a) ^ 2 = rad z ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      have s3 : ∑ a, (z 0 a) ^ 2 / rad z ^ 3 = rad z ^ 2 / rad z ^ 3 := by
        rw [← Finset.sum_div, sq]
      simp_rw [pd2_cut_zero H h]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, su, one_mul,
        Finset.sum_sub_distrib, s3, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have y : (∑ k : Fin (n + 1), wt k.succ * ∑ a, pd (pd (cutC φ₁ φ₂ ρ s Q) k.succ a) k.succ a z)
        = a2 φ₁ φ₂ ρ s z * Wts.grw (ell ρ) (ell ρ) z
          + h2 φ₁ φ₂ ρ s z * Wts.lapw (ell ρ) z := by
      unfold Wts.grw Wts.lapw
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [pd2_cut_succ H h, Finset.sum_add_distrib, ← Finset.mul_sum, ← pow_two]
      unfold Wts.om
      ring
    rw [Fin.sum_univ_succ, w0, one_mul, x, y]
    ring
  rw [split, grad, lap]

/-- Where the derivatives vanish nearby, the commutator vanishes. -/
theorem comm_zero_far (A : PairSys ρ R C₁ K₀ ε u) (H : CutHyp φ₁ φ₂ B ρ s Q) (l : Lab r n)
    (h : z ∉ Tset ρ s Q n) : comm A (cutC φ₁ φ₂ ρ s Q) l z = 0 := by
  have e := cut_ev_zero H h
  have d1 : ∀ j a, pd (cutC φ₁ φ₂ ρ s Q) j a z = 0 := fun j a => by
    rw [Wts.pd_congr e, Wts.pd_const]
  have d2 : ∀ j a, pd (pd (cutC φ₁ φ₂ ρ s Q) j a) j a z = 0 := fun j a => by
    have e2 : (pd (cutC φ₁ φ₂ ρ s Q) j a : Pos (n + 2) → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [e.eventuallyEq_nhds] with y hy
      rw [Wts.pd_congr hy, Wts.pd_const]
    rw [Wts.pd_congr e2, Wts.pd_const]
  unfold comm
  simp [d1, d2]

/-- The bounds on `ℓ` that are used, uniform in the number of spectators. -/
structure EllB (ρ Bl : ℝ) : Prop where
  nonneg : 0 ≤ Bl
  grad : ∀ (n : ℕ) (w : Pos (n + 2)), 0 < ell ρ w →
    ∑ k : Fin (n + 1), ∑ a, pd (ell ρ) k.succ a w ^ 2 ≤ Bl
  grw : ∀ (n : ℕ) (w : Pos (n + 2)), 0 < ell ρ w →
    0 ≤ Wts.grw (ell ρ) (ell ρ) w ∧ Wts.grw (ell ρ) (ell ρ) w ≤ Bl
  lap : ∀ (n : ℕ) (w : Pos (n + 2)), 0 < ell ρ w → |Wts.lapw (ell ρ) w| ≤ Bl * nn (6 * ρ) w
  loc : ∀ (n : ℕ) (w : Pos (n + 2)) (k : Fin (n + 1)) (a : Fin 3),
    Wts.ind ρ k w = 0 → pd (ell ρ) k.succ a w = 0

/-- Such a bound exists. -/
theorem exists_ellB (ρ0 : 0 < ρ) : ∃ Bl, EllB ρ Bl := by
  obtain ⟨B1, n1, b1⟩ := Wts.ell_bounds ρ0
  obtain ⟨B2, n2, b2⟩ := Wts.ell_block_bounds ρ0
  refine ⟨B1, n1, fun n w h => (b1 n w h).1,
    fun n w h => ⟨(b1 n w h).2.1, (b1 n w h).2.2.1⟩,
    fun n w h => (b1 n w h).2.2.2.1, fun n w k a h => ?_⟩
  have := (b2 n w k).1 a
  rw [h, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- Cauchy-Schwarz for the `(c, y)` part of the gradient term. -/
theorem cross_le (A : PairSys ρ R C₁ K₀ ε u) (hR : 6 * ρ ≤ R) (E : EllB ρ Bl) (l : Lab r n)
    (hl : 0 < ell ρ z) :
    ‖∑ k : Fin (n + 1), (Wts.om k : ℂ)
        * ∑ a, (pd (ell ρ) k.succ a z : ℂ) * (A.h2 l).d k.succ a z‖ ^ 2
      ≤ Bl * ∑ a, (‖(A.h2 l).d 1 a z‖ ^ 2
          + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2) := by
  have ib : ∀ k : Fin (n + 1), Wts.ind ρ k z = 0 ∨ Wts.ind ρ k z = 1 := by
    intro k
    induction k using Fin.cases with
    | zero => exact Or.inr rfl
    | succ j =>
      have e : Wts.ind ρ j.succ z
          = (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (spec z j) := rfl
      rw [e]
      by_cases h : spec z j ∈ Metric.ball (0 : E3) (6 * ρ)
      · exact Or.inr (Set.indicator_of_mem h _)
      · exact Or.inl (Set.indicator_of_notMem h _)
  set p : Fin (n + 1) × Fin 3 → ℝ := fun q => |pd (ell ρ) q.1.succ q.2 z| with hp
  set g : Fin (n + 1) × Fin 3 → ℝ :=
    fun q => Wts.ind ρ q.1 z * ‖(A.h2 l).d q.1.succ q.2 z‖ with hg
  have s1 : ‖∑ k : Fin (n + 1), (Wts.om k : ℂ)
      * ∑ a, (pd (ell ρ) k.succ a z : ℂ) * (A.h2 l).d k.succ a z‖ ≤ ∑ q, p q * g q := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Wts.om_pos k).le]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Wts.om_le k)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [hp, hg]
    rcases ib k with h | h
    · rw [E.loc n z k a h]; simp
    · rw [h, one_mul]
  have s2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p g
  have s3 : ∑ q, p q ^ 2 ≤ Bl := by
    rw [Fintype.sum_prod_type]
    simp only [hp, sq_abs]
    exact E.grad n z hl
  have s4 : ∑ q, g q ^ 2 ≤ ∑ a, (‖(A.h2 l).d 1 a z‖ ^ 2
      + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Fin.sum_univ_succ]
    refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun j _ => ?_)
    · simp only [hg]
      have : Wts.ind ρ (0 : Fin (n + 1)) z = 1 := rfl
      rw [this, one_mul]
      rfl
    · simp only [hg]
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e : Wts.ind ρ j.succ z
          = (Metric.ball (0 : E3) (6 * ρ)).indicator (fun _ => (1 : ℝ)) (spec z j) := rfl
      have le : Wts.ind ρ j.succ z ≤ indR R j z := by
        rw [e]
        exact Set.indicator_le_indicator_of_subset (Metric.ball_subset_ball hR)
          (fun _ => zero_le_one) _
      rcases ib j.succ with h | h
      · rw [h, zero_pow two_ne_zero]; exact (indR_bounds R j z).1
      · rw [h, one_pow, ← h]; exact le
  refine (pow_le_pow_left₀ (norm_nonneg _) s1 2).trans (s2.trans ?_)
  exact mul_le_mul s3 s4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) E.nonneg

/-- The constant in the bound of the commutator. -/
def kk (B Bl : ℝ) : ℝ :=
  4 * (12 * kc B ^ 2 + 4 * kc B ^ 2 * Bl + (3 * kc B + kc B * Bl) ^ 2 + (kc B * Bl) ^ 2)

/-- The size of the commutator on the support set. -/
theorem comm_le (A : PairSys ρ R C₁ K₀ ε u) (hR : 6 * ρ ≤ R) (H : CutHyp φ₁ φ₂ B ρ s Q)
    (h4 : ∀ t, 4 < t → deriv φ₁ t = 0 ∧ deriv (deriv φ₁) t = 0) (E : EllB ρ Bl) (l : Lab r n)
    (hz : z ∈ Tset ρ s Q n) :
    rad z ^ 2 * ‖comm A (cutC φ₁ φ₂ ρ s Q) l z‖ ^ 2
      ≤ kk B Bl * (dens A l z + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) := by
  have hU := T_sub_U H hz
  have A' := At.of_U H hU
  have hr := A'.r0
  obtain ⟨b1, b2, b3, b4⟩ := cut_bounds H h4 hz
  have hK : 0 ≤ kc B := by
    have := H.B0; have := sq_nonneg B; unfold kc; linarith
  have hBl := E.nonneg
  set D0 : ℝ := ∑ a, ‖(A.h2 l).d 0 a z‖ with hD0
  set G : ℝ := ∑ a, (‖(A.h2 l).d 1 a z‖ ^ 2
          + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2) with hG
  set W : ℝ := ‖∑ k : Fin (n + 1), (Wts.om k : ℂ)
        * ∑ a, (pd (ell ρ) k.succ a z : ℂ) * (A.h2 l).d k.succ a z‖ with hW
  set N : ℝ := nn R z with hN
  set U : ℝ := ‖u l z‖ with hUu
  have hN1 : 1 ≤ N := one_le_nn' R z
  have hU0 : 0 ≤ U := norm_nonneg _
  have hD00 : 0 ≤ D0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hW2 : W ^ 2 ≤ Bl * G := cross_le A hR E l A'.l0
  have lapN : |Wts.lapw (ell ρ) z| ≤ Bl * N := by
    refine (E.lap n z A'.l0).trans (mul_le_mul_of_nonneg_left ?_ hBl)
    change nn (6 * ρ) z ≤ nn R z
    unfold nn cnt
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      Set.indicator_le_indicator_of_subset (Metric.ball_subset_ball hR)
        (fun _ => zero_le_one) _)
  obtain ⟨g0, g1⟩ := E.grw n z A'.l0
  set L : ℝ := 2 / rad z * h1 φ₁ φ₂ ρ s z + dh1 φ₁ φ₂ ρ s z
            + a2 φ₁ φ₂ ρ s z * Wts.grw (ell ρ) (ell ρ) z
            + h2 φ₁ φ₂ ρ s z * Wts.lapw (ell ρ) z with hL
  have hLb : rad z * |L| ≤ (3 * kc B + kc B * Bl) / rad z + kc B * Bl * N := by
    have t1 : |2 / rad z * h1 φ₁ φ₂ ρ s z| ≤ 2 / rad z * (kc B / rad z) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_two hr.le)]
      exact mul_le_mul_of_nonneg_left b1 (div_nonneg zero_le_two hr.le)
    have t3 : |a2 φ₁ φ₂ ρ s z * Wts.grw (ell ρ) (ell ρ) z| ≤ kc B / rad z ^ 2 * Bl := by
      rw [abs_mul, abs_of_nonneg g0]
      exact mul_le_mul b4 g1 g0 (div_nonneg hK (sq_nonneg _))
    have t4 : |h2 φ₁ φ₂ ρ s z * Wts.lapw (ell ρ) z| ≤ kc B / rad z * (Bl * N) := by
      rw [abs_mul]
      exact mul_le_mul b2 lapN (abs_nonneg _) (div_nonneg hK hr.le)
    have : |L| ≤ 2 / rad z * (kc B / rad z) + kc B / rad z ^ 2 + kc B / rad z ^ 2 * Bl
        + kc B / rad z * (Bl * N) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add t1 b3)) t3)) t4)
    refine (mul_le_mul_of_nonneg_left this hr.le).trans (le_of_eq ?_)
    field_simp
    ring
  have X : ‖∑ a, ((z 0 a / rad z : ℝ) : ℂ) * (A.h2 l).d 0 a z‖ ≤ D0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_real]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr, div_le_one hr]
    exact PiLp.norm_apply_le (z 0) a
  have main : rad z * ‖comm A (cutC φ₁ φ₂ ρ s Q) l z‖
      ≤ 2 * kc B * D0 + 2 * kc B * W + (3 * kc B + kc B * Bl) * (U / rad z)
        + kc B * Bl * (N * U) := by
    have c : ‖comm A (cutC φ₁ φ₂ ρ s Q) l z‖
        ≤ 2 * (kc B / rad z * D0 + kc B / rad z * W) + |L| * U := by
      rw [comm_eq A H l hU]
      refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · rw [norm_mul, Complex.norm_two]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) zero_le_two
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul b1 X (norm_nonneg _) (div_nonneg hK hr.le)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right b2 hW0
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left c hr.le).trans ?_
    have e : rad z * (2 * (kc B / rad z * D0 + kc B / rad z * W) + |L| * U)
        = 2 * kc B * D0 + 2 * kc B * W + (rad z * |L|) * U := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right hLb hU0
    have e2 : ((3 * kc B + kc B * Bl) / rad z + kc B * Bl * N) * U
        = (3 * kc B + kc B * Bl) * (U / rad z) + kc B * Bl * (N * U) := by ring
    linarith
  have sq4 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    intro a b c d
    have := sq_nonneg (a - b); have := sq_nonneg (a - c); have := sq_nonneg (a - d)
    have := sq_nonneg (b - c); have := sq_nonneg (b - d); have := sq_nonneg (c - d)
    linarith [show (a + b + c + d) ^ 2 = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
      - ((a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2) by
      ring]
  set S0 : ℝ := ∑ a, ‖(A.h2 l).d 0 a z‖ ^ 2 with hS0
  have D2 : D0 ^ 2 ≤ 3 * S0 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖(A.h2 l).d 0 a z‖)
    simpa using this
  have hS00 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun j _ => mul_nonneg (indR_bounds R j z).1 (sq_nonneg _))
  have edens : dens A l z = S0 + (G + N ^ 2 * U ^ 2) := rfl
  have er : ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 = (U / rad z) ^ 2 := by rw [div_pow]; rfl
  rw [← mul_pow, edens, er]
  have h0 : 0 ≤ rad z * ‖comm A (cutC φ₁ φ₂ ρ s Q) l z‖ := mul_nonneg hr.le (norm_nonneg _)
  refine (pow_le_pow_left₀ h0 main 2).trans ((sq4 _ _ _ _).trans ?_)
  set V : ℝ := U / rad z
  set K := kc B
  set T : ℝ := S0 + (G + N ^ 2 * U ^ 2) + V ^ 2 with hT
  have hNU : 0 ≤ N ^ 2 * U ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV := sq_nonneg V
  have T1 : S0 ≤ T := by linarith
  have T2 : G ≤ T := by linarith
  have T3 : V ^ 2 ≤ T := by linarith
  have T4 : N ^ 2 * U ^ 2 ≤ T := by linarith
  have u1 : (2 * K * D0) ^ 2 ≤ 12 * K ^ 2 * T := by
    have := mul_le_mul_of_nonneg_left (D2.trans (mul_le_mul_of_nonneg_left T1
      (by norm_num : (0 : ℝ) ≤ 3))) (show 0 ≤ 4 * K ^ 2 by positivity)
    linarith [this, show (2 * K * D0) ^ 2 = 4 * K ^ 2 * D0 ^ 2 by ring]
  have u2 : (2 * K * W) ^ 2 ≤ 4 * K ^ 2 * Bl * T := by
    have := mul_le_mul_of_nonneg_left (hW2.trans (mul_le_mul_of_nonneg_left T2 hBl))
      (show 0 ≤ 4 * K ^ 2 by positivity)
    linarith [this, show (2 * K * W) ^ 2 = 4 * K ^ 2 * W ^ 2 by ring]
  have u3 : ((3 * K + K * Bl) * V) ^ 2 ≤ (3 * K + K * Bl) ^ 2 * T := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left T3 (sq_nonneg _)
  have u4 : (K * Bl * (N * U)) ^ 2 ≤ (K * Bl) ^ 2 * T := by
    rw [mul_pow, mul_pow N]
    exact mul_le_mul_of_nonneg_left T4 (sq_nonneg _)
  unfold kk
  linarith

end Results.Wall.PL
