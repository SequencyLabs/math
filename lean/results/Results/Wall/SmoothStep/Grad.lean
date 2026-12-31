import Results.Wall.SmoothStep.Cutoffs

/-! Gradient and Laplacian of the cut-offs, and the properties of `ζ_i`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace SS

variable {n : ℕ} {ρ c₀ c₁ : ℝ} {φ : ℝ → ℝ}

/-- The derivative of `cut`. -/
theorem cut_fderiv (hρ : 0 < ρ) (hφ : Flat φ) (z v : Pos (n + 2)) :
    fderiv ℝ (cut ρ φ c₀ c₁ : Pos (n + 2) → ℝ) z v
      = deriv φ (c₀ - c₁ * lam2 ρ z)
        * (-c₁ * ∑ k : Fin (n + 1), fderiv ℝ (gf ρ k) (z k.succ) (v k.succ)) := by
  have hl : HasFDerivAt (fun y : Pos (n + 2) => ∑ k : Fin (n + 1), gf ρ k (y k.succ))
      (∑ k : Fin (n + 1), (fderiv ℝ (gf ρ k) (z k.succ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) k.succ)) z := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    exact (((gf_bddDer hρ k).smooth.differentiable (by simp)) (z k.succ)).hasFDerivAt.comp z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) k.succ).hasFDerivAt
  have e : (cut ρ φ c₀ c₁ : Pos (n + 2) → ℝ)
      = φ ∘ fun y => c₀ - c₁ * ∑ k : Fin (n + 1), gf ρ k (y k.succ) := by
    funext y
    rw [Function.comp_apply, cut, lam2_eq]
  have h1 := (hl.const_mul c₁).const_sub c₀
  have h2 := ((hφ.smooth.differentiable (by simp))
    (c₀ - c₁ * ∑ k : Fin (n + 1), gf ρ k (z k.succ))).hasDerivAt
  have e3 := (h2.comp_hasFDerivAt (f := fun y : Pos (n + 2) =>
    c₀ - c₁ * ∑ k : Fin (n + 1), gf ρ k (y k.succ)) z h1).fderiv
  rw [e, e3, lam2_eq]
  simp only [smul_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, neg_mul]

/-- `cut` does not depend on `x`. -/
theorem pd_cut_zero (hρ : 0 < ρ) (hφ : Flat φ) (z : Pos (n + 2)) (a : Fin 3) :
    pd (cut ρ φ c₀ c₁) 0 a z = 0 := by
  unfold pd
  rw [cut_fderiv hρ hφ]
  have e : ∀ k : Fin (n + 1),
      (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)) : Pos (n + 2)) k.succ = 0 :=
    fun k => Pi.single_eq_of_ne (Fin.succ_ne_zero k) _
  simp

/-- The first derivatives of `cut`. -/
theorem pd_cut_succ (hρ : 0 < ρ) (hφ : Flat φ) (z : Pos (n + 2)) (k : Fin (n + 1)) (a : Fin 3) :
    pd (cut ρ φ c₀ c₁) k.succ a z
      = deriv φ (c₀ - c₁ * lam2 ρ z) * (-c₁ * d1 (gf ρ k) a (z k.succ)) := by
  unfold pd
  rw [cut_fderiv hρ hφ, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
    rfl
  · intro j _ hj
    rw [Pi.single_eq_of_ne (by simpa using hj), map_zero]
  · simp

/-- The second derivatives of `cut`. -/
theorem pd_pd_cut (hρ : 0 < ρ) (hφ : Flat φ) (z : Pos (n + 2)) (k : Fin (n + 1)) (a : Fin 3) :
    pd (pd (cut ρ φ c₀ c₁) k.succ a) k.succ a z
      = deriv (deriv φ) (c₀ - c₁ * lam2 ρ z) * (-c₁ * d1 (gf ρ k) a (z k.succ)) ^ 2
        + deriv φ (c₀ - c₁ * lam2 ρ z) * (-c₁ * d2 (gf ρ k) a (z k.succ)) := by
  have e : pd (cut ρ φ c₀ c₁ : Pos (n + 2) → ℝ) k.succ a
      = fun y => cut ρ (deriv φ) c₀ c₁ y * (-c₁ * d1 (gf ρ k) a (y k.succ)) := by
    funext y
    rw [pd_cut_succ hρ hφ]
    rfl
  have hA : DifferentiableAt ℝ (cut ρ (deriv φ) c₀ c₁ : Pos (n + 2) → ℝ) z :=
    ((cut_smoothBdd hρ hφ.deriv c₀ c₁ n).1.differentiable (by simp)) z
  have hg : ContDiff ℝ ∞ (d1 (gf ρ k) a) := d1_smooth (gf_bddDer hρ k).smooth a
  have hP := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3)
    k.succ).hasFDerivAt (x := z)
  have hB1 := ((hg.differentiable (by simp)) (z k.succ)).hasFDerivAt.comp z hP
  have hB : HasFDerivAt (fun y : Pos (n + 2) => -c₁ * d1 (gf ρ k) a (y k.succ))
      ((-c₁) • (fderiv ℝ (d1 (gf ρ k) a) (z k.succ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) k.succ)) z :=
    hB1.const_mul (-c₁)
  have h := (hA.hasFDerivAt.mul hB).fderiv
  unfold pd at e ⊢
  rw [e]
  refine (congrArg (fun L : Pos (n + 2) →L[ℝ] ℝ =>
    L (Pi.single k.succ (EuclideanSpace.single a 1))) h).trans ?_
  have h2 := cut_fderiv (c₀ := c₀) (c₁ := c₁) hρ hφ.deriv z
    (Pi.single k.succ (EuclideanSpace.single a 1))
  rw [Finset.sum_eq_single k] at h2
  · simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h2,
      Pi.single_eq_same]
    unfold d2 d1 cut
    ring
  · intro j _ hj
    rw [Pi.single_eq_of_ne (by simpa using hj), map_zero]
  · simp

/-- The derivatives of `cut` are continuous. -/
theorem cont_pd_cut (hρ : 0 < ρ) (hφ : Flat φ) (j : Fin (n + 2)) (a : Fin 3) :
    Continuous (pd (cut ρ φ c₀ c₁ : Pos (n + 2) → ℝ) j a) := by
  unfold pd
  exact ((cut_smoothBdd hρ hφ c₀ c₁ n).1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The weighted second derivatives. -/
def lap (F : Pos (n + 2) → ℝ) (z : Pos (n + 2)) : ℝ :=
  ∑ k : Fin (n + 1), wt k.succ * ∑ a, pd (pd F k.succ a) k.succ a z

/-- The weights of `c` and the spectators lie in `(0, 1/2]`. -/
theorem wt_succ_pos (k : Fin (n + 1)) : 0 < wt k.succ ∧ wt k.succ ≤ 1 / 2 := by
  induction k using Fin.cases with
  | zero =>
    have e : wt ((0 : Fin (n + 1)).succ) = 1 / 4 := rfl
    rw [e]
    norm_num
  | succ k =>
    have e : wt (k.succ.succ : Fin (n + 2)) = 1 / 2 := rfl
    rw [e]
    norm_num

/-- `gradSq` of a function independent of `x`. -/
theorem gradSq_split {F : Pos (n + 2) → ℝ} (z : Pos (n + 2)) (h0 : ∀ a, pd F 0 a z = 0) :
    gradSq F z = ∑ k : Fin (n + 1), wt k.succ * ∑ a, pd F k.succ a z ^ 2 := by
  unfold gradSq
  rw [Fin.sum_univ_succ]
  simp [h0]

/-- The estimates of the derivatives, uniform in the number of spectators. -/
theorem cut_bounds (hρ : 0 < ρ) (hφ : Flat φ) (hc₁ : 0 ≤ c₁) : ∃ G L : ℝ, 0 ≤ G ∧ 0 ≤ L ∧
    ∀ (n : ℕ) (R c₀ : ℝ), 6 * ρ ≤ R → c₀ ≤ c₁ → ∀ z : Pos (n + 2),
      gradSq (cut ρ φ c₀ c₁) z ≤ G ∧ |lap (cut ρ φ c₀ c₁) z| ≤ L * nn R z := by
  obtain ⟨B₁, B₂, By, hB₁, hB₂, hBy, b1, b2, b3, b4⟩ := g_bounds hρ
  obtain ⟨M₁, hM₁, hm₁⟩ := hφ.deriv.bounded
  obtain ⟨M₂, hM₂, hm₂⟩ := hφ.deriv.deriv.bounded
  set S : ℝ := 3 * (B₁ ^ 2 + By) with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨c₁ ^ 2 * M₁ ^ 2 * S / 2, c₁ ^ 2 * M₂ * S / 2 + 3 / 2 * (c₁ * M₁ * B₂), by positivity,
    by positivity, fun n R c₀ hR hc z => ?_⟩
  have hsum : lam2 ρ z < 1 →
      ∑ k : Fin (n + 1), ∑ a, d1 (gf ρ k) a (z k.succ) ^ 2 ≤ S := by
    intro hl
    rw [Finset.sum_comm]
    have h1 : ∀ a : Fin 3, ∑ k : Fin (n + 1), d1 (gf ρ k) a (z k.succ) ^ 2 ≤ B₁ ^ 2 + By := by
      intro a
      rw [Fin.sum_univ_succ]
      refine add_le_add (sq_le_sq' (abs_le.1 (b1 a _)).1 (abs_le.1 (b1 a _)).2) ?_
      calc ∑ i : Fin n, d1 (gf ρ i.succ) a (z i.succ.succ) ^ 2
          ≤ ∑ i : Fin n, By * cy ρ (spec z i) := Finset.sum_le_sum fun i _ => b4 a _
        _ = By * ∑ i : Fin n, cy ρ (spec z i) := (Finset.mul_sum _ _ _).symm
        _ ≤ By * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hBy
          refine le_trans ?_ hl.le
          exact le_add_of_nonneg_left (Real.smoothTransition.nonneg _)
        _ = By := mul_one _
    refine (Finset.sum_le_sum fun a _ => h1 a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hS]
    norm_num
    ring
  have hlt : 0 < c₀ - c₁ * lam2 ρ z → lam2 ρ z < 1 := by
    intro h
    by_contra h1
    have := mul_le_mul_of_nonneg_left (not_lt.1 h1) hc₁
    linarith
  have hw : ∀ (f : Fin (n + 1) → ℝ), (∀ k, 0 ≤ f k) →
      ∑ k : Fin (n + 1), wt k.succ * f k ≤ (∑ k, f k) / 2 := by
    intro f hf
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (wt_succ_pos k).2 (hf k)
    linarith
  set W : ℝ := ∑ k : Fin (n + 1), wt k.succ * ∑ a, d1 (gf ρ k) a (z k.succ) ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun k _ =>
    mul_nonneg (wt_succ_pos k).1.le (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hWS : lam2 ρ z < 1 → W ≤ S / 2 := fun hl =>
    (hw _ fun k => Finset.sum_nonneg fun a _ => sq_nonneg _).trans
      (div_le_div_of_nonneg_right (hsum hl) (by norm_num))
  set t : ℝ := c₀ - c₁ * lam2 ρ z with ht
  have key : ∀ (ψ : ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ s, ‖ψ s‖ ≤ M) → (∀ s ≤ 0, ψ s = 0) →
      |ψ t| * W ≤ M * (S / 2) := by
    intro ψ M hM hψ h0
    by_cases h : 0 < t
    · exact mul_le_mul (by simpa using hψ t) (hWS (hlt h)) hW0 hM
    · rw [h0 t (not_lt.1 h), abs_zero, zero_mul]
      positivity
  constructor
  · have e : gradSq (cut ρ φ c₀ c₁) z = c₁ ^ 2 * (deriv φ t ^ 2 * W) := by
      rw [gradSq_split z (pd_cut_zero hρ hφ z), hW, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [pd_cut_succ hρ hφ, ← ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    have h1 := key (fun s => deriv φ s ^ 2) (M₁ ^ 2) (sq_nonneg _)
      (fun s => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hm₁ s) 2)
      (fun s hs => by simp [hφ.deriv_zero (Or.inl hs)])
    rw [abs_of_nonneg (sq_nonneg _)] at h1
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg c₁)).trans_eq ?_
    ring
  · set D : ℝ := ∑ k : Fin (n + 1), wt k.succ * ∑ a, d2 (gf ρ k) a (z k.succ) with hD
    have e : lap (cut ρ φ c₀ c₁) z
        = c₁ ^ 2 * (deriv (deriv φ) t * W) - c₁ * (deriv φ t * D) := by
      rw [lap, hW, hD]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
      rw [pd_pd_cut hρ hφ, ← ht]
      ring
    have hnn : (1 : ℝ) ≤ nn R z := by
      unfold nn cnt
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hDb : |D| ≤ 3 / 2 * B₂ * nn R z := by
      have h1 : ∀ k : Fin (n + 1), |wt k.succ * ∑ a, d2 (gf ρ k) a (z k.succ)|
          ≤ 1 / 2 * (3 * B₂ * (Fin.cases 1
            (fun i => (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z i)) k)) := by
        intro k
        rw [abs_mul, abs_of_pos (wt_succ_pos k).1]
        refine mul_le_mul (wt_succ_pos k).2 ?_ (abs_nonneg _) (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        induction k using Fin.cases with
        | zero =>
          refine (Finset.sum_le_sum fun a _ => (b2 a (z (Fin.succ 0)) : _)).trans_eq ?_
          simp
        | succ i =>
          show ∑ a, |d2 (cy ρ) a (spec z i)|
            ≤ 3 * B₂ * (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z i)
          by_cases h : spec z i ∈ Metric.ball (0 : E3) R
          · rw [Set.indicator_of_mem h]
            refine (Finset.sum_le_sum fun a _ => b3 a _).trans_eq ?_
            simp
          · rw [Set.indicator_of_notMem h]
            rw [Metric.mem_ball, dist_zero_right, not_lt] at h
            refine le_of_eq_of_le (Finset.sum_eq_zero fun a _ => ?_) (by simp)
            rw [(cy_d_zero hρ (hR.trans h) a).2, abs_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_)
      rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, nn, cnt]
      ring
    have h1 := key (deriv (deriv φ)) M₂ hM₂ hm₂ (fun s hs => hφ.deriv.deriv_zero (Or.inl hs))
    have h2 : |deriv φ t| ≤ M₁ := by simpa using hm₁ t
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul c₁, abs_mul (deriv (deriv φ) t), abs_mul (deriv φ t),
      abs_of_nonneg (sq_nonneg c₁), abs_of_nonneg hc₁, abs_of_nonneg hW0]
    have h3 : c₁ ^ 2 * (|deriv (deriv φ) t| * W) ≤ c₁ ^ 2 * M₂ * S / 2 * nn R z := by
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg c₁)).trans ?_
      have : 0 ≤ c₁ ^ 2 * M₂ * S / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hnn this
      linarith
    have h4 : c₁ * (|deriv φ t| * |D|) ≤ 3 / 2 * (c₁ * M₁ * B₂) * nn R z := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h2 hDb (abs_nonneg _) hM₁) hc₁).trans_eq ?_
      ring
    linarith

/-- A spectator derivative is not zero only for a spectator near the window. -/
theorem pd_cut_near (hρ : 0 < ρ) (hφ : Flat φ) {R : ℝ} (hR : 6 * ρ ≤ R) (z : Pos (n + 2))
    (i : Fin n) (a : Fin 3) (h : pd (cut ρ φ c₀ c₁) i.succ.succ a z ≠ 0) : ‖spec z i‖ < R := by
  by_contra h1
  apply h
  rw [pd_cut_succ hρ hφ]
  have : d1 (gf ρ i.succ) a (z i.succ.succ) = 0 :=
    (cy_d_zero hρ (hR.trans (not_lt.1 h1)) a).1
  rw [this, mul_zero, mul_zero]

/-- The product rule for a factor depending on `x`. -/
theorem pd_mul_x {F : Pos (n + 2) → ℝ} {η : E3 → ℝ} (hF : Differentiable ℝ F)
    (hη : Differentiable ℝ η) (z : Pos (n + 2)) (j : Fin (n + 2)) (a : Fin 3) :
    pd (fun y => η (y 0) * F y) j a z
      = η (z 0) * pd F j a z + F z * (if j = 0 then d1 η a (z 0) else 0) := by
  have h1 := ((hη (z 0)).hasFDerivAt.comp z (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 2) => E3) 0).hasFDerivAt).mul (hF z).hasFDerivAt
  have e := h1.fderiv
  unfold pd
  refine (congrArg (fun L : Pos (n + 2) →L[ℝ] ℝ =>
    L (Pi.single j (EuclideanSpace.single a 1))) e).trans ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Function.comp_apply]
  congr 2
  by_cases hj : j = 0
  · subst hj
    rw [Pi.single_eq_same, ite_eq_left rfl]
    rfl
  · rw [Pi.single_eq_of_ne (Ne.symm hj), ite_eq_right hj, map_zero]

end SS

open SS

/-- `zet` is a `cut`. -/
theorem zet_eq (ρ : ℝ) (I i : ℕ) {n : ℕ} :
    (zet ρ I i : Pos (n + 2) → ℝ)
      = cut ρ Real.smoothTransition ((i : ℝ) + 1) ((I : ℝ) + 2) := rfl

/-- The properties of the cut-offs `zet`. -/
theorem zet_props {ρ : ℝ} (hρ : 0 < ρ) {I i : ℕ} (hi : i ≤ I) (n : ℕ) :
    SmoothBdd (zet ρ I i : Pos (n + 2) → ℝ) ∧ Blind ρ (zet ρ I i : Pos (n + 2) → ℝ) ∧
      ∀ z : Pos (n + 2), 0 ≤ zet ρ I i z ∧ zet ρ I i z ≤ 1 ∧ (0 < ell ρ z → zet ρ I i z = 1) ∧
        (zet ρ I i z ≠ 0 → zet ρ I (i + 1) z = 1 ∧ ‖z 1‖ < 5 / 2 * ρ ∧ ∀ a, 4 * ρ < ‖spec z a‖) :=
  by
  refine ⟨cut_smoothBdd hρ flat_st _ _ n, cut_blind hρ _ _ _ n, fun z => ?_⟩
  refine ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, fun hl => ?_,
    fun hz => ?_⟩
  · have h0 : 0 ≤ chi0 ρ (z 1) := Real.smoothTransition.nonneg _
    have h1 : ∀ a, 0 ≤ chi ρ (spec z a) := fun a => Real.smoothTransition.nonneg _
    have hs := Finset.sum_nonneg (s := Finset.univ) fun a _ => h1 a
    unfold ell at hl
    have e0 : cc ρ (z 1) = 0 := by
      have h2 : chi0 ρ (z 1) < 1 := by linarith
      have h3 : (‖z 1‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2) < 1 := by
        by_contra h
        exact absurd (Real.smoothTransition.one_of_one_le (not_lt.1 h)) h2.ne
      rw [div_lt_one (by positivity)] at h3
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
        (by positivity))
      nlinarith
    have e1 : ∀ a, cy ρ (spec z a) = 0 := by
      intro a
      have h2 : chi ρ (spec z a) < 1 := by
        have := Finset.single_le_sum (f := fun a => chi ρ (spec z a)) (fun a _ => h1 a)
          (Finset.mem_univ a)
        linarith
      have h3 : (36 * ρ ^ 2 - ‖spec z a‖ ^ 2) / (11 * ρ ^ 2) < 1 := by
        by_contra h
        exact absurd (Real.smoothTransition.one_of_one_le (not_lt.1 h)) h2.ne
      rw [div_lt_one (by positivity)] at h3
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
        (by positivity))
      nlinarith
    have e : lam2 ρ z = 0 := by
      have : lam2 ρ z = cc ρ (z 1) + ∑ a, cy ρ (spec z a) := rfl
      rw [this, e0, Finset.sum_eq_zero fun a _ => e1 a, add_zero]
    refine Real.smoothTransition.one_of_one_le ?_
    rw [e, mul_zero, sub_zero]
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    linarith
  · have ht : 0 < (i : ℝ) + 1 - ((I : ℝ) + 2) * lam2 ρ z := by
      by_contra h
      exact hz (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
    have hl : lam2 ρ z < 1 := by
      have hi' : (i : ℝ) ≤ I := by exact_mod_cast hi
      have h2 : (0 : ℝ) < (I : ℝ) + 2 := by positivity
      have : ((I : ℝ) + 2) * lam2 ρ z < ((I : ℝ) + 2) * 1 := by linarith
      exact lt_of_mul_lt_mul_left this h2.le
    refine ⟨Real.smoothTransition.one_of_one_le ?_, of_lam2_lt hρ hl⟩
    push_cast
    linarith

end Results.Wall
