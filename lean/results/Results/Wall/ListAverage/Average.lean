import Results.Wall.Defs

/-! The average over the tests, in a C*-algebra: the exponential of `Σ_j Σ_α w_{jα} D_{jα}`, where
operators of different sites commute, is at most `e^{3mt²}` times the average over the choices of
one test (or none) per site of the exponentials of `Σ_j D_{j β_j}`. -/

set_option autoImplicit false

noncomputable section

namespace Results.Wall.ListAverageAux

open NormedSpace (exp)

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A self-adjoint element has spectrum in `[-s, s]` if `‖X‖ ≤ s`. -/
theorem spec_bound {X : A} (hX : IsSelfAdjoint X) {s : ℝ} (hs : ‖X‖ ≤ s) :
    ∀ x ∈ spectrum ℝ X, -s ≤ x ∧ x ≤ s := by
  have h1 : X ≤ algebraMap ℝ A s :=
    hX.le_algebraMap_norm_self.trans (algebraMap_mono A hs)
  have h2 : algebraMap ℝ A (-s) ≤ X := by
    rw [map_neg]
    exact (neg_le_neg (algebraMap_mono A hs)).trans hX.neg_algebraMap_norm_le_self
  exact fun x hx => ⟨(algebraMap_le_iff_le_spectrum hX).1 h2 x hx,
    (le_algebraMap_iff_spectrum_le hX).1 h1 x hx⟩

/-- `1 + X ≤ e^X`. -/
theorem one_add_le_exp {X : A} (hX : IsSelfAdjoint X) : 1 + X ≤ exp X := by
  rw [← CFC.real_exp_eq_normedSpace_exp hX]
  have h : cfc (fun x : ℝ => 1 + x) X = 1 + X := by
    rw [cfc_const_add (1 : ℝ) (fun x => x) X, cfc_id' ℝ X, map_one]
  rw [← h]
  refine cfc_mono fun x _ => ?_
  rw [add_comm]
  exact Real.add_one_le_exp x

/-- `e^X ≤ 1 + X + s²` for `‖X‖ ≤ s ≤ 1`. -/
theorem exp_le_quadratic {X : A} (hX : IsSelfAdjoint X) {s : ℝ} (hs : ‖X‖ ≤ s) (s1 : s ≤ 1) :
    exp X ≤ 1 + X + algebraMap ℝ A (s ^ 2) := by
  rw [← CFC.real_exp_eq_normedSpace_exp hX]
  have h : cfc (fun x : ℝ => (1 + s ^ 2) + x) X = 1 + X + algebraMap ℝ A (s ^ 2) := by
    rw [cfc_const_add (1 + s ^ 2 : ℝ) (fun x => x) X, cfc_id' ℝ X, map_add, map_one]
    abel
  rw [← h]
  refine cfc_mono fun x hx => ?_
  obtain ⟨h1, h2⟩ := spec_bound hX hs x hx
  have habs : |x| ≤ s := abs_le.2 ⟨h1, h2⟩
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (habs.trans s1))).2
  have h4 : x ^ 2 ≤ s ^ 2 := by nlinarith
  linarith

/-- `e^{-1} ≤ e^X` for `‖X‖ ≤ 1`. -/
theorem third_le_exp {X : A} (hX : IsSelfAdjoint X) (hs : ‖X‖ ≤ 1) :
    algebraMap ℝ A (1 / 3) ≤ exp X := by
  rw [← CFC.real_exp_eq_normedSpace_exp hX]
  refine algebraMap_le_cfc _ _ _ fun x hx => ?_
  have h1 := (spec_bound hX hs x hx).1
  have h2 : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.2 h1
  have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
  exact h3.trans h2

omit [PartialOrder A] [StarOrderedRing A] in
/-- The exponentials of commuting elements commute. -/
theorem commute_exp {a b : A} (h : Commute a b) : Commute (exp a) (exp b) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact h.exp

/-- The exponential of a self-adjoint element is positive. -/
theorem exp_nonneg' {X : A} (hX : IsSelfAdjoint X) : 0 ≤ exp X := by
  rw [← CFC.real_exp_eq_normedSpace_exp hX]
  exact cfc_nonneg fun x _ => (Real.exp_pos x).le

/-- The same for a real multiple. -/
theorem exp_smul_nonneg {X : A} (hX : IsSelfAdjoint X) (t : ℝ) : 0 ≤ exp (t • X) :=
  exp_nonneg' ((IsSelfAdjoint.all t).smul hX)

/-- One site: `e^{tM} ≤ e^{3t²} ((1 - Σλ) + Σ λ_α e^{t D_α})`. -/
theorem one_site {k : ℕ} (D : Fin k → A) (hD : ∀ α, IsSelfAdjoint (D α)) (hn : ∀ α, ‖D α‖ ≤ 1)
    (l : Fin k → ℝ) (l0 : ∀ α, 0 ≤ l α) (l1 : ∑ α, l α ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    exp (t • ∑ α, l α • D α) ≤ Real.exp (3 * t ^ 2) •
      ((1 - ∑ α, l α) • (1 : A) + ∑ α, l α • exp (t • D α)) := by
  set M := ∑ α, l α • D α with hM
  set Q := (1 - ∑ α, l α) • (1 : A) + ∑ α, l α • exp (t • D α) with hQ
  have hsa : ∀ α, IsSelfAdjoint (t • D α) := fun α => (IsSelfAdjoint.all t).smul (hD α)
  have hnt : ∀ α, ‖t • D α‖ ≤ 1 := fun α => by
    rw [norm_smul, Real.norm_of_nonneg t0]
    exact (mul_le_mul t1 (hn α) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hMsa : IsSelfAdjoint (t • M) :=
    (IsSelfAdjoint.all t).smul (isSelfAdjoint_sum _ fun α _ => (IsSelfAdjoint.all _).smul (hD α))
  have hMn : ‖t • M‖ ≤ t := by
    have h : ‖M‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun α _ => ?_) l1)
      rw [norm_smul, Real.norm_of_nonneg (l0 α)]
      exact (mul_le_mul_of_nonneg_left (hn α) (l0 α)).trans_eq (mul_one _)
    rw [norm_smul, Real.norm_of_nonneg t0]
    exact (mul_le_mul_of_nonneg_left h t0).trans_eq (mul_one _)
  have hup := exp_le_quadratic hMsa hMn t1
  have hlow : 1 + t • M ≤ Q := by
    have e : 1 + t • M = (1 - ∑ α, l α) • (1 : A) + ∑ α, l α • (1 + t • D α) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sub_smul, one_smul, hM,
        Finset.smul_sum, smul_comm t]
      abel
    rw [e, hQ]
    exact add_le_add le_rfl (Finset.sum_le_sum fun α _ =>
      smul_le_smul_of_nonneg_left (one_add_le_exp (hsa α)) (l0 α))
  have hthird : algebraMap ℝ A (1 / 3) ≤ Q := by
    have e : algebraMap ℝ A (1 / 3) = (1 - ∑ α, l α) • algebraMap ℝ A (1 / 3)
        + ∑ α, l α • algebraMap ℝ A (1 / 3) := by
      rw [← Finset.sum_smul, ← add_smul, sub_add_cancel, one_smul]
    rw [e, hQ]
    have h1 : algebraMap ℝ A (1 / 3) ≤ 1 := by
      have h := algebraMap_mono A (show (1 / 3 : ℝ) ≤ 1 by norm_num)
      rwa [map_one] at h
    exact add_le_add (smul_le_smul_of_nonneg_left h1 (sub_nonneg.2 l1))
      (Finset.sum_le_sum fun α _ =>
        smul_le_smul_of_nonneg_left (third_le_exp (hsa α) (hnt α)) (l0 α))
  have hQ0 : 0 ≤ Q := by
    have h := algebraMap_mono A (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [map_zero] at h
    exact h.trans hthird
  have ht2 : algebraMap ℝ A (t ^ 2) ≤ (3 * t ^ 2) • Q := by
    have h := smul_le_smul_of_nonneg_left hthird (show (0 : ℝ) ≤ 3 * t ^ 2 by positivity)
    have e : (3 * t ^ 2) • algebraMap ℝ A (1 / 3) = algebraMap ℝ A (t ^ 2) := by
      rw [Algebra.smul_def, ← map_mul]
      congr 1
      ring
    rwa [e] at h
  calc exp (t • M) ≤ 1 + t • M + algebraMap ℝ A (t ^ 2) := hup
    _ ≤ Q + (3 * t ^ 2) • Q := add_le_add hlow ht2
    _ = (1 + 3 * t ^ 2) • Q := by rw [add_smul, one_smul]
    _ ≤ Real.exp (3 * t ^ 2) • Q := by
        refine smul_le_smul_of_nonneg_right ?_ hQ0
        rw [add_comm]
        exact Real.add_one_le_exp _

/-- Products of commuting inequalities between positive elements. -/
theorem mul_le_mul_commute {a b c d : A} (ab : a ≤ b) (cd : c ≤ d) (c0 : 0 ≤ c) (b0 : 0 ≤ b)
    (hac : Commute a c) (hbc : Commute b c) (hbd : Commute b d) : a * c ≤ b * d := by
  have h1 : 0 ≤ (b - a) * c :=
    Commute.mul_nonneg (sub_nonneg.2 ab) c0 (hbc.sub_left hac)
  have h2 : 0 ≤ b * (d - c) :=
    Commute.mul_nonneg b0 (sub_nonneg.2 cd) (hbd.sub_right hbc)
  rw [sub_mul, sub_nonneg] at h1
  rw [mul_sub, sub_nonneg] at h2
  exact h1.trans h2

/-- The weight of the choice `b`: a test, or none. -/
def mu {k : ℕ} (l : Fin k → ℝ) (b : Option (Fin k)) : ℝ := b.elim (1 - ∑ α, l α) l

/-- All sites: `e^{tM} ≤ e^{3mt²} Σ_β μ_β e^{t Σ_j D_{j β_j}}`. -/
theorem average {k m : ℕ} (D : Fin m → Fin k → A) (hD : ∀ j α, IsSelfAdjoint (D j α))
    (hn : ∀ j α, ‖D j α‖ ≤ 1) (hc : ∀ i j, i ≠ j → ∀ α β, Commute (D i α) (D j β))
    (w : Fin m → Fin k → ℝ) (w0 : ∀ j α, 0 ≤ w j α) (w1 : ∀ j, ∑ α, w j α ≤ 1) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    exp (t • ∑ j, ∑ α, w j α • D j α) ≤ Real.exp (3 * m * t ^ 2) •
      ∑ β : Fin m → Option (Fin k), (∏ j, mu (w j) (β j)) •
        exp (t • ∑ j, (β j).elim 0 (D j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (fun j => D j.succ) (fun j => hD _) (fun j => hn _)
      (fun i j h => hc _ _ fun e => h (Fin.succ_injective _ e)) (fun j => w j.succ)
      (fun j => w0 _) (fun j => w1 _)
    have h0 := one_site (D 0) (hD 0) (hn 0) (w 0) (w0 0) (w1 0) t0 t1
    have hc0 : ∀ (j : Fin m) α β, Commute (D 0 α) (D j.succ β) := fun j =>
      hc 0 j.succ (Fin.succ_ne_zero j).symm
    have mu0 : ∀ (j : Fin (m + 1)) b, 0 ≤ mu (w j) b := fun j b => by
      cases b with
      | none => exact sub_nonneg.2 (w1 j)
      | some α => exact w0 j α
    have hsum : ∀ j (b : Option (Fin k)), IsSelfAdjoint (b.elim 0 (D j)) := fun j b => by
      cases b with
      | none => exact IsSelfAdjoint.zero _
      | some α => exact hD j α
    have hQ : (1 - ∑ α, w 0 α) • (1 : A) + ∑ α, w 0 α • exp (t • D 0 α)
        = ∑ b : Option (Fin k), mu (w 0) b • exp (t • b.elim 0 (D 0)) := by
      rw [Fintype.sum_option]
      simp [mu, NormedSpace.exp_zero]
    rw [hQ] at h0
    -- names for the two factors
    set M0 := ∑ α, w 0 α • D 0 α with hM0
    set M1 := ∑ j : Fin m, ∑ α, w j.succ α • D j.succ α with hM1
    set E0 : Option (Fin k) → A := fun b => exp (t • b.elim 0 (D 0)) with hE0
    set E1 : (Fin m → Option (Fin k)) → A :=
      fun β => exp (t • ∑ j, (β j).elim 0 (D j.succ)) with hE1
    have key : ∀ X : A, (∀ α, Commute (D 0 α) X) →
        Commute (t • M0) X ∧ ∀ b : Option (Fin k), Commute (t • b.elim 0 (D 0)) X := by
      intro X hX
      refine ⟨(Commute.sum_left _ _ _ fun α _ => (hX α).smul_left _).smul_left _, fun b => ?_⟩
      cases b with
      | none => exact (Commute.zero_left X).smul_left _
      | some α => exact (hX α).smul_left _
    have h01 : ∀ α, Commute (D 0 α) (t • M1) := fun α =>
      (Commute.sum_right _ _ _ fun j _ => Commute.sum_right _ _ _ fun β _ =>
        (hc0 j α β).smul_right _).smul_right _
    have h01' : ∀ (α) (β : Fin m → Option (Fin k)),
        Commute (D 0 α) (t • ∑ j, (β j).elim 0 (D j.succ)) := fun α β => by
      refine (Commute.sum_right _ _ _ fun j _ => ?_).smul_right _
      cases β j with
      | none => exact Commute.zero_right _
      | some γ => exact hc0 j α γ
    have hM0sa : IsSelfAdjoint (t • M0) := (IsSelfAdjoint.all t).smul
      (isSelfAdjoint_sum _ fun α _ => (IsSelfAdjoint.all _).smul (hD 0 α))
    have hM1sa : IsSelfAdjoint (t • M1) := (IsSelfAdjoint.all t).smul
      (isSelfAdjoint_sum _ fun j _ => isSelfAdjoint_sum _ fun α _ =>
        (IsSelfAdjoint.all _).smul (hD _ α))
    have hE0sa : ∀ b : Option (Fin k), IsSelfAdjoint (t • b.elim 0 (D 0)) := fun b =>
      (IsSelfAdjoint.all t).smul (hsum 0 b)
    have hE1sa : ∀ β : Fin m → Option (Fin k),
        IsSelfAdjoint (t • ∑ j, (β j).elim 0 (D j.succ)) := fun β =>
      (IsSelfAdjoint.all t).smul (isSelfAdjoint_sum _ fun j _ => hsum _ _)
    set Q := ∑ b : Option (Fin k), mu (w 0) b • E0 b with hQdef
    set R := ∑ β : Fin m → Option (Fin k), (∏ j, mu (w j.succ) (β j)) • E1 β with hRdef
    have cexp : ∀ X Y : A, Commute X Y → Commute (exp X) (exp Y) := fun X Y h => commute_exp h
    have Q0 : 0 ≤ Q := Finset.sum_nonneg fun b _ =>
      smul_nonneg (mu0 0 b) (exp_nonneg' (hE0sa b))
    have hb : Commute (Real.exp (3 * t ^ 2) • Q) (exp (t • M1)) := by
      refine (Commute.sum_left _ _ _ fun b _ => Commute.smul_left ?_ _).smul_left _
      exact cexp _ _ ((key _ h01).2 b)
    have hbd : Commute (Real.exp (3 * t ^ 2) • Q) (Real.exp (3 * m * t ^ 2) • R) := by
      refine (Commute.sum_left _ _ _ fun b _ => Commute.smul_left ?_ _).smul_left _
      refine (Commute.sum_right _ _ _ fun β _ => Commute.smul_right ?_ _).smul_right _
      exact cexp _ _ ((key _ fun α => h01' α β).2 b)
    have hstep : exp (t • M0) * exp (t • M1)
        ≤ (Real.exp (3 * t ^ 2) • Q) * (Real.exp (3 * m * t ^ 2) • R) :=
      mul_le_mul_commute h0 ih (exp_nonneg' hM1sa)
        (smul_nonneg (Real.exp_pos _).le Q0) (cexp _ _ (key _ h01).1) hb hbd
    have hadd : ∀ X Y : A, Commute X Y → exp (X + Y) = exp X * exp Y := fun X Y h => by
      let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
      exact NormedSpace.exp_add_of_commute h
    have hL : t • ∑ j, ∑ α, w j α • D j α = t • M0 + t • M1 := by
      rw [Fin.sum_univ_succ, smul_add]
    have hR : (∑ β : Fin (m + 1) → Option (Fin k), (∏ j, mu (w j) (β j)) •
        exp (t • ∑ j, (β j).elim 0 (D j))) = Q * R := by
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Option (Fin k)).sum_comp,
        Fintype.sum_prod_type, hQdef, hRdef, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun β _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, smul_add]
      rw [hadd _ _ ((key _ (fun α => h01' α β)).2 b), smul_mul_smul_comm]
    rw [hL, hadd _ _ (key _ h01).1, hR]
    refine hstep.trans_eq ?_
    rw [smul_mul_smul_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring

end Results.Wall.ListAverageAux
