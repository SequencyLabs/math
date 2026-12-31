import Results.Exchange.Defs

/-! Package B18, the integrals of the ground state against its permuted copies, from the crude
pointwise bound (C) of section 3. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter D69N

namespace Results.Exchange.Cluster

variable {n : ℕ} {a A : ℝ} {C : Fin n → E3} {φ : Pos n → ℝ}

/-- The sum of the distances of the electrons from the nuclei assigned by `σ`. -/
def dist1 (C : Fin n → E3) (σ : Equiv.Perm (Fin n)) (x : Pos n) : ℝ :=
  ∑ j, ‖x j - C (σ.symm j)‖

/-- The crude bound (C), as a property of `φ`. -/
def Crude (C : Fin n → E3) (a A : ℝ) (φ : Pos n → ℝ) : Prop :=
  ∀ᵐ x, φ x ≤ Real.exp (A * Real.log a + ∑ i, (-‖x i - C i‖ + A * ‖x i - C i‖ / a))

/-- The integral of `exp(-|z|/20)`. -/
def K20 : ℝ := ∫ z : E3, Real.exp (-(1 / 20 * ‖z‖))

/-- `K20 ≥ 0`. -/
theorem K20_nonneg : 0 ≤ K20 := integral_nonneg fun _ => (Real.exp_pos _).le

/-- The crude bound for the permuted function. -/
theorem crude_perm (h : Crude C a A φ) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ x, φ (x ∘ σ) ≤ Real.exp (A * Real.log a - (1 - A / a) * dist1 C σ x) := by
  have h' := (measurePreserving_comp_perm σ).quasiMeasurePreserving.ae h
  refine h'.mono fun x hx => hx.trans (le_of_eq ?_)
  congr 1
  have e : ∑ i, ‖(x ∘ σ) i - C i‖ = dist1 C σ x := by
    unfold dist1
    rw [← Equiv.sum_comp σ fun j => ‖x j - C (σ.symm j)‖]
    simp
  have e2 : ∑ i, (-‖(x ∘ σ) i - C i‖ + A * ‖(x ∘ σ) i - C i‖ / a)
      = -(1 - A / a) * ∑ i, ‖(x ∘ σ) i - C i‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, e]
  ring

/-- The crude bound for a product of two permuted functions. -/
theorem crude_pair (h : Crude C a A φ) (h0 : ∀ x, 0 ≤ φ x) (σ τ : Equiv.Perm (Fin n)) :
    ∀ᵐ x, φ (x ∘ σ) * φ (x ∘ τ)
      ≤ Real.exp (2 * A * Real.log a - (1 - A / a) * (dist1 C σ x + dist1 C τ x)) := by
  filter_upwards [crude_perm h σ, crude_perm h τ] with x h1 h2
  refine (mul_le_mul h1 h2 (h0 _) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

/-- A moved electron is at distance `≥ a` from the two nuclei together. -/
theorem sum_moved (hC : Equi a C) (σ : Equiv.Perm (Fin n)) (x : Pos n) {m : ℕ}
    (hm : m ≤ (Finset.univ.filter fun j => σ.symm j ≠ j).card) (ha : 0 ≤ a) :
    a * m ≤ dist1 C 1 x + dist1 C σ x := by
  have h1 : ∀ j : Fin n, (if σ.symm j ≠ j then a else 0)
      ≤ ‖x j - C j‖ + ‖x j - C (σ.symm j)‖ := by
    intro j
    split_ifs with h
    · have := hC _ _ (Ne.symm h)
      have t := norm_sub_le_norm_sub_add_norm_sub (C j) (x j) (C (σ.symm j))
      rw [norm_sub_rev (C j) (x j)] at t
      linarith
    · positivity
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h2
  have h3 : dist1 C 1 x = ∑ j, ‖x j - C j‖ := rfl
  rw [h3, mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ha).trans h2

/-- Two or more electrons move under a nontrivial permutation. -/
theorem two_le_moved {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    2 ≤ (Finset.univ.filter fun j => σ.symm j ≠ j).card := by
  have h : σ⁻¹ ≠ 1 := fun h => hσ (inv_eq_one.1 h)
  exact Equiv.Perm.two_le_card_supportFinset_of_ne_one h

/-- The same distance bound, with a remainder that gives integrability. -/
theorem sum_moved_split (hC : Equi a C) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) (x : Pos n)
    (ha : 0 ≤ a) : 9 / 5 * a + dist1 C 1 x / 10 ≤ dist1 C 1 x + dist1 C σ x := by
  have h1 : ∀ j : Fin n, (if σ.symm j ≠ j then 9 / 10 * a else 0) + ‖x j - C j‖ / 10
      ≤ ‖x j - C j‖ + ‖x j - C (σ.symm j)‖ := by
    intro j
    have h0 := norm_nonneg (x j - C j)
    have h0' := norm_nonneg (x j - C (σ.symm j))
    split_ifs with h
    · have := hC _ _ (Ne.symm h)
      have t := norm_sub_le_norm_sub_add_norm_sub (C j) (x j) (C (σ.symm j))
      rw [norm_sub_rev (C j) (x j)] at t
      linarith
    · rw [not_not.1 h]
      linarith
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_div] at h2
  have h3 : dist1 C 1 x = ∑ j, ‖x j - C j‖ := rfl
  have h4 : (2 : ℝ) ≤ (Finset.univ.filter fun j => σ.symm j ≠ j).card := by
    exact_mod_cast two_le_moved hσ
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 9 / 10 * a by positivity)
  rw [h3]
  exact le_trans (by linarith) h2

/-- On `N_1` the permuted distances are large. -/
theorem dist1_of_InN (hC : Equi a C) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) {x : Pos n}
    (hx : InN C a 1 x) (ha : 0 ≤ a) : 7 / 4 * a ≤ dist1 C σ x := by
  have h1 : ∀ j : Fin n, (if σ.symm j ≠ j then 7 / 8 * a else 0) ≤ ‖x j - C (σ.symm j)‖ := by
    intro j
    split_ifs with h
    · have := hC _ _ (Ne.symm h)
      have t := norm_sub_le_norm_sub_add_norm_sub (C j) (x j) (C (σ.symm j))
      rw [norm_sub_rev (C j) (x j)] at t
      have hj : ‖x j - C j‖ < a / 8 := by simpa using hx j
      linarith
    · positivity
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h2
  have h4 : (2 : ℝ) ≤ (Finset.univ.filter fun j => σ.symm j ≠ j).card := by
    exact_mod_cast two_le_moved hσ
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 7 / 8 * a by positivity)
  exact le_trans (by linarith) h2

/-- `N_1` is a product of balls. -/
theorem InN_eq_pi : {x : Pos n | InN C a 1 x}
    = Set.pi Set.univ fun i => Metric.ball (C i) (a / 8) := by
  ext x
  simp [InN, dist_eq_norm]

/-- `N_1` is measurable. -/
theorem measurableSet_InN1 : MeasurableSet {x : Pos n | InN C a 1 x} := by
  rw [InN_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_ball

/-- The volume of `N_1`. -/
theorem volume_InN1 (ha : 0 ≤ a) :
    volume {x : Pos n | InN C a 1 x}
      = ENNReal.ofReal (((a / 8) ^ 3 * volume.real (Metric.ball (0 : E3) 1)) ^ n) := by
  have h : ∀ i : Fin n, volume (Metric.ball (C i) (a / 8))
      = ENNReal.ofReal ((a / 8) ^ 3 * volume.real (Metric.ball (0 : E3) 1)) := by
    intro i
    rw [Measure.addHaar_ball volume (C i) (by positivity), finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), ofReal_measureReal measure_ball_lt_top.ne]
  rw [InN_eq_pi, volume_pi_pi]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- An integral over `N_1` of a function with `0 ≤ h ≤ M`. -/
theorem integral_InN1_le (ha : 0 ≤ a) {h : Pos n → ℝ} {M : ℝ} (h0 : ∀ x, 0 ≤ h x)
    (hM : ∀ᵐ x, InN C a 1 x → h x ≤ M) :
    ∫ x in {x | InN C a 1 x}, h x
      ≤ M * ((a / 8) ^ 3 * volume.real (Metric.ball (0 : E3) 1)) ^ n := by
  have hlt : volume {x : Pos n | InN C a 1 x} < ⊤ := by
    rw [volume_InN1 ha]
    exact ENNReal.ofReal_lt_top
  have h1 := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (f := h) (C := M) hlt (by
    rw [ae_restrict_iff' measurableSet_InN1]
    filter_upwards [hM] with x hx hmem
    rw [Real.norm_of_nonneg (h0 x)]
    exact hx hmem)
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  have h2 : volume.real {x : Pos n | InN C a 1 x}
      = ((a / 8) ^ 3 * volume.real (Metric.ball (0 : E3) 1)) ^ n := by
    rw [measureReal_def, volume_InN1 ha, ENNReal.toReal_ofReal (by positivity)]
  rw [h2]

/-- Two permuted copies, both away from `N_1`. -/
theorem int_far (hC : Equi a C) (h : Crude C a A φ) (h0 : ∀ x, 0 ≤ φ x) (ha : 0 < a)
    (hA : A ≤ a / 2) {σ τ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) (hτ : τ ≠ 1) :
    ∫ x in {x | InN C a 1 x}, φ (x ∘ σ) * φ (x ∘ τ)
      ≤ Real.exp (2 * A * Real.log a - (1 - A / a) * (7 / 2 * a))
        * ((a / 8) ^ 3 * volume.real (Metric.ball (0 : E3) 1)) ^ n := by
  have hk : 0 ≤ 1 - A / a := by
    rw [sub_nonneg, div_le_one ha]
    linarith
  refine integral_InN1_le ha.le (fun x => mul_nonneg (h0 _) (h0 _)) ?_
  filter_upwards [crude_pair h h0 σ τ] with x hx hmem
  refine hx.trans (Real.exp_le_exp.2 ?_)
  have h1 := dist1_of_InN hC hσ hmem ha.le
  have h2 := dist1_of_InN hC hτ hmem ha.le
  have := mul_le_mul_of_nonneg_left (show 7 / 2 * a ≤ dist1 C σ x + dist1 C τ x by linarith) hk
  linarith

/-- The exchange integral of a permutation that moves at least `m` electrons. -/
theorem int_exchange (hC : Equi a C) (h : Crude C a A φ) (h0 : ∀ x, 0 ≤ φ x) (ha : 0 < a)
    (hA : A ≤ a / 2) (σ : Equiv.Perm (Fin n)) {m : ℕ}
    (hm : m ≤ (Finset.univ.filter fun j => σ.symm j ≠ j).card) :
    ∫ x in {x | InN C a 1 x}, φ x * φ (x ∘ σ)
      ≤ Real.exp (2 * A * Real.log a - (1 - A / a) * (a * m))
        * ((a / 8) ^ 3 * volume.real (Metric.ball (0 : E3) 1)) ^ n := by
  have hk : 0 ≤ 1 - A / a := by
    rw [sub_nonneg, div_le_one ha]
    linarith
  refine integral_InN1_le ha.le (fun x => mul_nonneg (h0 _) (h0 _)) ?_
  filter_upwards [crude_pair h h0 1 σ] with x hx _
  refine (show φ x * φ (x ∘ σ) ≤ _ from hx).trans (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (sum_moved hC σ x hm ha.le) hk
  linarith

/-- The product of exponentials is integrable. -/
theorem integrable_prod20 (C : Fin n → E3) :
    Integrable fun x : Pos n => ∏ i, Real.exp (-(1 / 20 * ‖x i - C i‖)) :=
  Integrable.fintype_prod (f := fun i (z : E3) => Real.exp (-(1 / 20 * ‖z - C i‖)))
    fun i => integrable_exp_neg_mul_norm_sub (by norm_num) (C i)

/-- The integral of the product of exponentials. -/
theorem integral_prod20 (C : Fin n → E3) :
    ∫ x : Pos n, ∏ i, Real.exp (-(1 / 20 * ‖x i - C i‖)) = K20 ^ n := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin n)
    (fun i (z : E3) => Real.exp (-(1 / 20 * ‖z - C i‖)))
  have e : ∀ i : Fin n, ∫ z : E3, Real.exp (-(1 / 20 * ‖z - C i‖)) = K20 := fun i =>
    integral_sub_right_eq_self (fun z : E3 => Real.exp (-(1 / 20 * ‖z‖))) (C i)
  rw [h, Finset.prod_congr rfl fun i _ => e i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Pointwise bound for the overlap. -/
theorem overlap_pointwise (hC : Equi a C) (h : Crude C a A φ) (h0 : ∀ x, 0 ≤ φ x) (ha : 0 < a)
    (hA : A ≤ a / 2) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∀ᵐ x, φ x * φ (x ∘ σ) ≤ Real.exp (2 * A * Real.log a - (1 - A / a) * (9 / 5 * a))
      * ∏ i, Real.exp (-(1 / 20 * ‖x i - C i‖)) := by
  have hk : 1 / 2 ≤ 1 - A / a := by
    have : A / a ≤ 1 / 2 := by
      rw [div_le_iff₀ ha]
      linarith
    linarith
  filter_upwards [crude_pair h h0 1 σ] with x hx
  have hx' : φ x * φ (x ∘ σ) ≤ Real.exp (2 * A * Real.log a
      - (1 - A / a) * (dist1 C 1 x + dist1 C σ x)) := hx
  refine hx'.trans ?_
  rw [← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left (sum_moved_split hC hσ x ha.le)
    (show 0 ≤ 1 - A / a by linarith)
  have hd : 0 ≤ dist1 C 1 x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 := mul_le_mul_of_nonneg_right hk hd
  have e : ∑ i, -(1 / 20 * ‖x i - C i‖) = -(dist1 C 1 x / 20) := by
    have e1 : dist1 C 1 x = ∑ i, ‖x i - C i‖ := rfl
    rw [e1, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [e]
  linarith

/-- The overlap of `φ` with a permuted copy. -/
theorem int_overlap (hC : Equi a C) (h : Crude C a A φ) (h0 : ∀ x, 0 ≤ φ x) (ha : 0 < a)
    (hA : A ≤ a / 2) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∫ x, φ x * φ (x ∘ σ)
      ≤ Real.exp (2 * A * Real.log a - (1 - A / a) * (9 / 5 * a)) * K20 ^ n := by
  have h1 := integral_mono_of_nonneg (μ := volume)
    (.of_forall fun x => mul_nonneg (h0 x) (h0 (x ∘ σ)))
    ((integrable_prod20 C).const_mul
      (Real.exp (2 * A * Real.log a - (1 - A / a) * (9 / 5 * a))))
    (overlap_pointwise hC h h0 ha hA hσ)
  rw [integral_const_mul, integral_prod20] at h1
  exact h1

end Results.Exchange.Cluster
