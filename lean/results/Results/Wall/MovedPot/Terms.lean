import Results.Wall.MovedPot.Series

/-! Package A35, helper: the Coulomb potential under a displacement, term by term. -/

set_option autoImplicit false

open MeasureTheory
open D69N (E3 Pos Molecule coulomb nuclearRepulsion attractionWeight repulsionWeight)

noncomputable section

namespace Results.Wall.MovedPot

/-- What is used of a displacement function. -/
structure Disp (mol : Molecule) (w : E3 → ℝ) (e : E3) : Prop where
  meas : Measurable w
  lip : ∀ y z, |w y - w z| ≤ ‖y - z‖
  nuc : ∀ m, w (mol.pos m) = 0
  unit : ‖e‖ = 1

/-- The terms of the potential: electron-nucleus and electron-electron. -/
abbrev Idx (N M : ℕ) : Type := (Fin N × Fin M) ⊕ {p : Fin N × Fin N // p.1 < p.2}

variable {N : ℕ} {mol : Molecule} {w : E3 → ℝ} {e : E3}

/-- The charge factor of a term. -/
def coef (mol : Molecule) : Idx N mol.M → ℝ :=
  Sum.elim (fun q => -(mol.charge q.2 : ℝ)) fun _ => 1

/-- The difference vector of a term. -/
def av (mol : Molecule) (τ : Idx N mol.M) (x : Pos N) : E3 :=
  Sum.elim (fun q => x q.1 - mol.pos q.2) (fun p => x p.1.1 - x p.1.2) τ

/-- The factor with which the difference vector moves. -/
def bt (mol : Molecule) (w : E3 → ℝ) (τ : Idx N mol.M) (x : Pos N) : ℝ :=
  Sum.elim (fun q => w (x q.1)) (fun p => w (x p.1.1) - w (x p.1.2)) τ

/-- The difference moves less than it is long: no pole is created. -/
theorem abs_bt_le (h : Disp mol w e) (τ : Idx N mol.M) (x : Pos N) :
    |bt mol w τ x| ≤ ‖av mol τ x‖ := by
  rcases τ with q | p
  · simpa [bt, av, h.nuc] using h.lip (x q.1) (mol.pos q.2)
  · exact h.lip _ _

/-- The difference vector is measurable. -/
theorem measurable_av (τ : Idx N mol.M) : Measurable (av mol τ) := by
  unfold av
  rcases τ with q | p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The moving factor is measurable. -/
theorem measurable_bt (hw : Measurable w) (τ : Idx N mol.M) : Measurable (bt mol w τ) := by
  unfold bt
  rcases τ with q | p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The potential with all electrons displaced by `w(x_i) τ`. -/
def pot (mol : Molecule) (w : E3 → ℝ) (τ : E3) (x : Pos N) : ℝ :=
  coulomb mol N fun i => x i + w (x i) • τ

/-- At `τ = 0` this is the Coulomb potential. -/
theorem pot_zero (x : Pos N) : pot mol w 0 x = coulomb mol N x := by
  simp [pot]

/-- A sum over ordered pairs. -/
theorem sum_pairs (f : Fin N → Fin N → ℝ) :
    ∑ p : {p : Fin N × Fin N // p.1 < p.2}, f p.1.1 p.1.2
      = ∑ j, ∑ k with j < k, f j k := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2)
    (by simp) (fun p => f p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

/-- The potential term by term. -/
theorem pot_eq (τ : E3) (x : Pos N) :
    pot mol w τ x = nuclearRepulsion mol
      + ∑ i : Idx N mol.M, coef mol i * cou (av mol i x + bt mol w i x • τ) := by
  have h1 : ∀ i k : Fin N, x i + w (x i) • τ - (x k + w (x k) • τ)
      = x i - x k + (w (x i) - w (x k)) • τ := fun i k => by
    rw [sub_smul]; abel
  have h2 : ∀ (i : Fin N) (m : Fin mol.M), x i + w (x i) • τ - mol.pos m
      = x i - mol.pos m + w (x i) • τ := fun i m => by abel
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [coef, av, bt, Sum.elim_inl, Sum.elim_inr]
  rw [sum_pairs (fun j k => 1 * cou (x j - x k + (w (x j) - w (x k)) • τ))]
  simp only [pot, coulomb, h1, h2, cou, mul_one_div, neg_div, Finset.sum_neg_distrib]
  ring

/-- The total weight `|V|` term by term. -/
def Wt (mol : Molecule) (N : ℕ) (x : Pos N) : ℝ :=
  attractionWeight mol N x + repulsionWeight mol N x

/-- The weight is a form weight. -/
theorem isFormWeight_Wt (mol : Molecule) (N : ℕ) : D69N.IsFormWeight (Wt mol N) :=
  (D69N.isFormWeight_attractionWeight mol N).add (D69N.isFormWeight_repulsionWeight mol N)

/-- The weight term by term. -/
theorem Wt_eq (x : Pos N) :
    Wt mol N x = nuclearRepulsion mol
      + ∑ i : Idx N mol.M, |coef mol i| * cou (av mol i x) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [coef, av, Sum.elim_inl, Sum.elim_inr, abs_neg, Nat.abs_cast, abs_one]
  rw [sum_pairs (fun j k => 1 * cou (x j - x k))]
  simp only [Wt, attractionWeight, repulsionWeight, cou, one_mul]
  ring

/-- `cou` is nonnegative. -/
theorem cou_nonneg (a : E3) : 0 ≤ cou a := by unfold cou; positivity

/-- Each term is bounded by the weight. -/
theorem term_le_Wt (i : Idx N mol.M) (x : Pos N) :
    |coef mol i| * cou (av mol i x) ≤ Wt mol N x := by
  rw [Wt_eq]
  have := Finset.single_le_sum (f := fun i => |coef mol i| * cou (av mol i x))
    (fun i _ => mul_nonneg (abs_nonneg _) (cou_nonneg _)) (Finset.mem_univ i)
  linarith [D69N.nuclearRepulsion_nonneg mol]

/-- The nuclear repulsion is bounded by the weight. -/
theorem nuc_le_Wt (x : Pos N) : nuclearRepulsion mol ≤ Wt mol N x := by
  rw [Wt_eq]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (cou_nonneg _))

/-- The weight is nonnegative. -/
theorem Wt_nonneg (x : Pos N) : 0 ≤ Wt mol N x :=
  (D69N.nuclearRepulsion_nonneg mol).trans (nuc_le_Wt x)

/-- A displacement by at most half the length at most doubles `1/|a|`. -/
theorem cou_add_le {a : E3} {b : ℝ} (hab : |b| ≤ ‖a‖) {τ : E3} (hτ : ‖τ‖ ≤ 1 / 2) :
    cou (a + b • τ) ≤ 2 * cou a := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := abs_nonpos_iff.1 (by simpa using hab)
    simp [hb, cou]
  · have h0 : 0 < ‖a‖ := norm_pos_iff.2 ha
    have h1 : ‖b • τ‖ ≤ ‖a‖ * (1 / 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hab hτ (norm_nonneg _) (norm_nonneg _)
    have h2 : ‖a‖ / 2 ≤ ‖a + b • τ‖ := by
      have := norm_sub_norm_le a (-(b • τ))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    calc cou (a + b • τ) = 1 / ‖a + b • τ‖ := rfl
      _ ≤ 1 / (‖a‖ / 2) := one_div_le_one_div_of_le (by positivity) h2
      _ = 2 * cou a := by rw [cou, one_div_div, mul_one_div]

/-- The displaced potential is bounded by twice the weight. -/
theorem abs_pot_le (h : Disp mol w e) {τ : E3} (hτ : ‖τ‖ ≤ 1 / 2) (x : Pos N) :
    |pot mol w τ x| ≤ 2 * Wt mol N x := by
  have hn := D69N.nuclearRepulsion_nonneg mol
  rw [pot_eq, Wt_eq, mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg hn]
    linarith
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (cou_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cou_add_le (abs_bt_le h i x) hτ) (abs_nonneg _)

/-- The displaced potential is measurable. -/
theorem measurable_pot (hw : Measurable w) (τ : E3) :
    Measurable fun x : Pos N => pot mol w τ x := by
  have e : (fun x : Pos N => pot mol w τ x) = fun x => nuclearRepulsion mol
      + ∑ i : Idx N mol.M, coef mol i * (1 / ‖av mol i x + bt mol w i x • τ‖) :=
    funext fun x => pot_eq τ x
  rw [e]
  refine measurable_const.add (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)
  exact measurable_const.div
    ((measurable_av i).add ((measurable_bt hw i).smul measurable_const)).norm

/-- The parameter `α = b ⟪a, e⟫ / |a|²`. -/
def al (mol : Molecule) (w : E3 → ℝ) (e : E3) (i : Idx N mol.M) (x : Pos N) : ℝ :=
  bt mol w i x * inner ℝ (av mol i x) e / ‖av mol i x‖ ^ 2

/-- The parameter `γ = b² / |a|²`. -/
def ga (mol : Molecule) (w : E3 → ℝ) (i : Idx N mol.M) (x : Pos N) : ℝ :=
  bt mol w i x ^ 2 / ‖av mol i x‖ ^ 2

/-- `|α| ≤ 1`. -/
theorem al_mem (h : Disp mol w e) (i : Idx N mol.M) (x : Pos N) :
    al mol w e i x ∈ Set.Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  rw [al, abs_div, abs_of_nonneg (sq_nonneg ‖av mol i x‖)]
  refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  rw [abs_mul, sq]
  refine mul_le_mul (abs_bt_le h i x) ?_ (abs_nonneg _) (norm_nonneg _)
  simpa [h.unit] using abs_real_inner_le_norm (av mol i x) e

/-- `0 ≤ γ ≤ 1`. -/
theorem ga_mem (h : Disp mol w e) (i : Idx N mol.M) (x : Pos N) :
    ga mol w i x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_bt_le h i x) 2

/-- The parameters of a term as a point of the box. -/
def par (h : Disp mol w e) (i : Idx N mol.M) (x : Pos N) : Box :=
  (⟨al mol w e i x, al_mem h i x⟩, ⟨ga mol w i x, ga_mem h i x⟩)

/-- The parameters are measurable. -/
theorem measurable_par (h : Disp mol w e) (i : Idx N mol.M) : Measurable (par h i) := by
  have hb := measurable_bt (mol := mol) (N := N) h.meas i
  have ha := measurable_av (mol := mol) (N := N) i
  refine Measurable.prodMk (Measurable.subtype_mk ?_) (Measurable.subtype_mk ?_)
  · unfold al
    exact (hb.mul (ha.inner measurable_const)).div (ha.norm.pow_const 2)
  · unfold ga
    exact (hb.pow_const 2).div (ha.norm.pow_const 2)

/-- On the real axis the series gives the displaced term. -/
theorem cou_mul_kf (h : Disp mol w e) (i : Idx N mol.M) (x : Pos N) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    (cou (av mol i x) : ℂ) * kf (t : ℂ) (par h i x)
      = (cou (av mol i x + bt mol w i x • (t • e)) : ℂ) := by
  have ht' : ‖(t : ℂ)‖ ≤ 1 / 4 := by rwa [Complex.norm_real]
  have hab := abs_bt_le h i x
  by_cases ha : av mol i x = 0
  · have hb : bt mol w i x = 0 := abs_nonpos_iff.1 (by simpa [ha] using hab)
    simp [ha, hb, cou]
  have h0 : 0 < ‖av mol i x‖ := norm_pos_iff.2 ha
  set z : ℝ := 2 * t * al mol w e i x + t ^ 2 * ga mol w i x with hz
  have hzf : zf (t : ℂ) (par h i x) = (z : ℂ) := by
    have : zf (t : ℂ) (par h i x)
        = 2 * (t : ℂ) * (al mol w e i x : ℂ) + (t : ℂ) ^ 2 * (ga mol w i x : ℂ) := rfl
    rw [this, hz]
    push_cast
    ring
  have hz1 : ‖z‖ ≤ 9 / 16 := by
    have := ((zf (t : ℂ)).norm_coe_le_norm (par h i x)).trans (norm_zf_le ht')
    rwa [hzf, Complex.norm_real] at this
  have hz0 : 0 < 1 + z := by
    have := (abs_le.1 (Real.norm_eq_abs z ▸ hz1)).1
    linarith
  have hsq : ‖av mol i x + bt mol w i x • (t • e)‖ ^ 2 = ‖av mol i x‖ ^ 2 * (1 + z) := by
    rw [smul_smul, norm_add_sq_real, inner_smul_right, norm_smul, h.unit, mul_one,
      Real.norm_eq_abs, sq_abs, hz, al, ga]
    field_simp
    ring
  have hn : ‖av mol i x + bt mol w i x • (t • e)‖ = ‖av mol i x‖ * Real.sqrt (1 + z) := by
    rw [← Real.sqrt_sq (norm_nonneg (av mol i x + _)), hsq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hk : kf (t : ℂ) (par h i x) = (((Real.sqrt (1 + z))⁻¹ : ℝ) : ℂ) := by
    have e1 : (1 : ℂ) + (z : ℂ) = ((1 + z : ℝ) : ℂ) := by push_cast; ring
    have e2 : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [kf_apply ht', hzf, e1, e2, ← Complex.ofReal_cpow hz0.le, Real.rpow_neg hz0.le,
      ← Real.sqrt_eq_rpow]
  rw [hk, ← Complex.ofReal_mul, cou, cou, hn]
  congr 1
  rw [one_div, one_div, mul_inv]

/-- The complex continuation of the displaced potential. -/
def cpot (h : Disp mol w e) (t : ℂ) (x : Pos N) : ℂ :=
  (nuclearRepulsion mol : ℂ)
    + ∑ i : Idx N mol.M, ((coef mol i * cou (av mol i x) : ℝ) : ℂ) * kf t (par h i x)

/-- On the real axis `cpot` is the displaced potential. -/
theorem cpot_real (h : Disp mol w e) {t : ℝ} (ht : |t| ≤ 1 / 4) (x : Pos N) :
    cpot h (t : ℂ) x = (pot mol w (t • e) x : ℂ) := by
  rw [cpot, pot_eq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, cou_mul_kf h i x ht]

end Results.Wall.MovedPot
