import Results.Wall.Regularity.ZPot

/-! Package A57, helpers: the potential at `x = 0` is form bounded with relative bound `0`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Molecule coulomb nuclearRepulsion HasWeakPartial)

noncomputable section

namespace Results.Wall.Res

variable {n : ℕ}

/-- Hardy's inequality in a variable with derivatives, with the constant. -/
theorem hardy_sq {w : Pos (n + 1) → ℂ} {g : Fin n → Fin 3 → Pos (n + 1) → ℂ}
    (hw : MemLp w 2 volume) (hg : ∀ j a, MemLp (g j a) 2 volume)
    (hd : ∀ j a, HasWeakPartial w (g j a) j.succ a) {R : E3 → Pos n → E3}
    (hR : Measurable fun z : Pos (n + 1) => R (z 0) (Fin.tail z)) (j : Fin n)
    (hr : ∀ x, Differentiable ℝ (R x))
    (hrv : ∀ x (y : Pos n) (a : Fin 3), fderiv ℝ (R x) y
      (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    Integrable (fun z => ‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2) ∧
      ∫ z, ‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2 ≤ 4 * ∑ a : Fin 3, ∫ z, ‖g j a z‖ ^ 2 := by
  have h1 := Reg.integrable_hardy hw hg hd hR j hr hrv
  refine ⟨h1, ?_⟩
  obtain ⟨σ, -, hσ⟩ := D69N.exists_subseq_ae_tendsto_mollify hw
  set F : ℕ → Pos (n + 1) → ℝ≥0∞ := fun k z =>
    ENNReal.ofReal (‖D69N.mollify (σ k) w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2) with hF
  have mF : ∀ k, Measurable (F k) := fun k =>
    (((D69N.mollify_continuous (σ k) (hw.locallyIntegrable one_le_two)).norm.pow
      2).measurable.div (hR.norm.pow_const 2)).ennreal_ofReal
  have lim : ∀ᵐ z, ENNReal.ofReal (‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2)
      = liminf (fun k => F k z) atTop := by
    filter_upwards [hσ] with z hz
    exact (ENNReal.tendsto_ofReal ((hz.norm.pow 2).div_const _)).liminf_eq.symm
  have nonneg : 0 ≤ 4 * ∑ a : Fin 3, ∫ z, ‖g j a z‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => integral_nonneg fun z => by positivity)
  have key : ∫⁻ z, ENNReal.ofReal (‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2)
      ≤ ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ z, ‖g j a z‖ ^ 2) := by
    rw [lintegral_congr_ae lim]
    refine (lintegral_liminf_le mF).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    exact Reg.hardy_mollify hw hg hd hR j hr hrv (σ k)
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun z => by positivity)] at key
  exact (ENNReal.ofReal_le_ofReal_iff nonneg).1 key

/-- `U` is form bounded with respect to the derivatives in `c` and `y`, with relative bound `0`. -/
def Good (U : Pos (n + 2) → ℝ) : Prop :=
  ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (w : Pos (n + 2) → ℂ)
    (g : Fin (n + 1) → Fin 3 → Pos (n + 2) → ℂ), MemLp w 2 volume →
    (∀ j a, MemLp (g j a) 2 volume) → (∀ j a, HasWeakPartial w (g j a) j.succ a) →
    ∀ s : ℝ, 0 < s → Integrable (fun z => U z * ‖w z‖ ^ 2) ∧
      ∫ z, U z * ‖w z‖ ^ 2 ≤ K₁ * ((∫ z, ‖w z‖ ^ 2) / (4 * s)
          + s * (4 * ∑ j, ∑ a, ∫ z, ‖g j a z‖ ^ 2)) + K₂ * ∫ z, ‖w z‖ ^ 2

/-- A Coulomb singularity in a variable with derivatives. -/
theorem good_cou (R : E3 → Pos (n + 1) → E3)
    (hR : Measurable fun z : Pos (n + 2) => R (z 0) (Fin.tail z)) (j : Fin (n + 1))
    (hr : ∀ x, Differentiable ℝ (R x))
    (hrv : ∀ x (y : Pos (n + 1)) (a : Fin 3), fderiv ℝ (R x) y
      (Pi.single j (EuclideanSpace.single a (1 : ℝ))) = EuclideanSpace.single a 1) :
    Good fun z => cou (R (z 0) (Fin.tail z)) := by
  refine ⟨1, 0, zero_le_one, le_rfl, fun w g hw hg hd s hs => ?_⟩
  have i1 : Integrable fun z => cou (R (z 0) (Fin.tail z)) * ‖w z‖ ^ 2 :=
    Reg.integrable_cou (g := g) hw hg hd hR j hr hrv
  refine ⟨i1, ?_⟩
  have h2 := hardy_sq (g := g) hw hg hd hR j hr hrv
  have h0 : Integrable fun z => ‖w z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have le : ∫ z, cou (R (z 0) (Fin.tail z)) * ‖w z‖ ^ 2
      ≤ ∫ z, ((1 / (4 * s)) * ‖w z‖ ^ 2 + s * (‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2)) := by
    refine integral_mono i1 ((h0.const_mul _).add (h2.1.const_mul _)) fun z => ?_
    simp only [cou]
    set t := ‖R (z 0) (Fin.tail z)‖
    have ht : 1 / t ≤ 1 / (4 * s) + s / t ^ 2 := by
      have e : 1 / (4 * s) + s / t ^ 2 - 1 / t = s * (1 / t - 1 / (2 * s)) ^ 2 := by
        have : s / t ^ 2 = s * (1 / t) ^ 2 := by rw [div_pow, one_pow, mul_one_div]
        rw [this]
        field_simp
        ring
      have : 0 ≤ s * (1 / t - 1 / (2 * s)) ^ 2 := mul_nonneg hs.le (sq_nonneg _)
      linarith
    calc 1 / t * ‖w z‖ ^ 2 ≤ (1 / (4 * s) + s / t ^ 2) * ‖w z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ht (sq_nonneg _)
      _ = 1 / (4 * s) * ‖w z‖ ^ 2 + s * (‖w z‖ ^ 2 / t ^ 2) := by ring
  rw [integral_add (h0.const_mul _) (h2.1.const_mul _), integral_const_mul,
    integral_const_mul] at le
  have h3 : ∑ a : Fin 3, ∫ z, ‖g j a z‖ ^ 2 ≤ ∑ j, ∑ a, ∫ z, ‖g j a z‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ∑ a, ∫ z, ‖g j a z‖ ^ 2)
      (fun j _ => Finset.sum_nonneg fun a _ => integral_nonneg fun z => by positivity)
      (Finset.mem_univ j)
  have h4 : s * (∫ z, ‖w z‖ ^ 2 / ‖R (z 0) (Fin.tail z)‖ ^ 2)
      ≤ s * (4 * ∑ j, ∑ a, ∫ z, ‖g j a z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (h2.2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) hs.le
  have e : 1 / (4 * s) * ∫ z, ‖w z‖ ^ 2 = (∫ z, ‖w z‖ ^ 2) / (4 * s) := by ring
  rw [e] at le
  linarith

/-- A nonnegative constant. -/
theorem good_const {c : ℝ} (hc : 0 ≤ c) : Good fun _ : Pos (n + 2) => c := by
  refine ⟨0, c, le_rfl, hc, fun w g hw _ _ s _ => ?_⟩
  have h0 : Integrable fun z => ‖w z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  exact ⟨h0.const_mul c, by rw [integral_const_mul]; simp⟩

/-- Sums. -/
theorem Good.add {U V : Pos (n + 2) → ℝ} (hU : Good U) (hV : Good V) :
    Good fun z => U z + V z := by
  obtain ⟨K₁, K₂, h1, h2, h⟩ := hU
  obtain ⟨L₁, L₂, l1, l2, l⟩ := hV
  refine ⟨K₁ + L₁, K₂ + L₂, add_nonneg h1 l1, add_nonneg h2 l2, fun w g hw hg hd s hs => ?_⟩
  obtain ⟨i, b⟩ := h w g hw hg hd s hs
  obtain ⟨j, c⟩ := l w g hw hg hd s hs
  simp only [add_mul (U _)]
  refine ⟨i.add j, ?_⟩
  rw [integral_add i j]
  linarith

/-- Finite sums. -/
theorem good_sum {ι : Type*} (t : Finset ι) {U : ι → Pos (n + 2) → ℝ} (h : ∀ i ∈ t, Good (U i)) :
    Good fun z => ∑ i ∈ t, U i z := by
  classical
  induction t using Finset.induction with
  | empty => simpa using good_const (n := n) le_rfl
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Nonnegative multiples. -/
theorem Good.const_mul {U : Pos (n + 2) → ℝ} (hU : Good U) {c : ℝ} (hc : 0 ≤ c) :
    Good fun z => c * U z := by
  obtain ⟨K₁, K₂, h1, h2, h⟩ := hU
  refine ⟨c * K₁, c * K₂, mul_nonneg hc h1, mul_nonneg hc h2, fun w g hw hg hd s hs => ?_⟩
  obtain ⟨i, b⟩ := h w g hw hg hd s hs
  simp only [mul_assoc c]
  refine ⟨i.const_mul c, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b hc).trans_eq ?_
  ring

/-- Domination. -/
theorem Good.mono {U V : Pos (n + 2) → ℝ} (hU : Good U) (hm : AEStronglyMeasurable V volume)
    (h0 : ∀ z, 0 ≤ V z) (hle : ∀ z, V z ≤ U z) : Good V := by
  obtain ⟨K₁, K₂, h1, h2, h⟩ := hU
  refine ⟨K₁, K₂, h1, h2, fun w g hw hg hd s hs => ?_⟩
  obtain ⟨i, b⟩ := h w g hw hg hd s hs
  have j : Integrable fun z => V z * ‖w z‖ ^ 2 := by
    refine i.mono' (hm.mul (hw.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h0 z), Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hle z) (sq_nonneg _)
  refine ⟨j, le_trans (integral_mono j i fun z => ?_) b⟩
  exact mul_le_mul_of_nonneg_right (hle z) (sq_nonneg _)

/-- The potential at `x = 0`, with the constant `C₁`. -/
def vpot (mol : Molecule) (E C₁ : ℝ) (z : Pos (n + 2)) : ℝ :=
  zpot mol E 0 (z 1) (spec z) + C₁

/-- The kernel `1/|x|` is measurable. -/
theorem meas_cou : Measurable (cou : E3 → ℝ) := measurable_const.div measurable_norm

/-- The nuclear potential is measurable. -/
theorem meas_npot (mol : Molecule) : Measurable (npot cou mol) :=
  Finset.measurable_sum _ fun _ _ => (meas_cou.comp (measurable_id.sub_const _)).const_mul _

/-- The Coulomb energy is measurable. -/
theorem meas_coulomb (mol : Molecule) (m : ℕ) : Measurable fun y : Pos m => coulomb mol m y := by
  have ms : ∀ a : Fin m, Measurable fun y : Pos m => y a := fun a => measurable_pi_apply a
  have h1 : Measurable fun y : Pos m =>
      ∑ j, ∑ k : Fin mol.M, (mol.charge k : ℝ) / ‖y j - mol.pos k‖ :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun k _ =>
      measurable_const.div ((ms a).sub_const _).norm
  have h2 : Measurable fun y : Pos m => ∑ j, ∑ k with j < k, 1 / ‖y j - y k‖ :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      measurable_const.div ((ms a).sub (ms b)).norm
  exact (h1.neg.add h2).add_const (nuclearRepulsion mol)

/-- `vpot` is measurable. -/
theorem meas_vpot (mol : Molecule) (E C₁ : ℝ) : Measurable (vpot (n := n) mol E C₁) := by
  have m1 : Measurable fun z : Pos (n + 2) => z 1 := measurable_pi_apply 1
  have msp : Measurable fun z : Pos (n + 2) => spec z :=
    measurable_pi_iff.2 fun a => measurable_pi_apply (Fin.succ (Fin.succ a))
  have ms : ∀ a : Fin n, Measurable fun z : Pos (n + 2) => spec z a := fun a =>
    measurable_pi_apply a.succ.succ
  have pl : Measurable fun z : Pos (n + 2) => z 1 + (1 / 2 : ℝ) • (0 : E3) := m1.add_const _
  have mi : Measurable fun z : Pos (n + 2) => z 1 - (1 / 2 : ℝ) • (0 : E3) := m1.sub_const _
  have mw : Measurable fun z : Pos (n + 2) => wpot mol 0 (z 1) (spec z) :=
    ((Finset.measurable_sum _ fun a _ => (meas_cou.comp (pl.sub (ms a))).add
      (meas_cou.comp (mi.sub (ms a)))).sub ((meas_npot mol).comp pl)).sub
      ((meas_npot mol).comp mi)
  exact ((mw.add ((meas_coulomb mol n).comp msp)).sub_const E).add_const C₁

/-- The absolute value of the potential at `x = 0` has relative bound `0`. -/
theorem good_vpot (mol : Molecule) (E C₁ : ℝ) :
    Good fun z : Pos (n + 2) => |vpot mol E C₁ z| := by
  have mt : ∀ i : Fin (n + 1), Measurable fun z : Pos (n + 2) => Fin.tail (α := fun _ => E3) z i :=
    fun i => measurable_pi_apply i.succ
  have centre : ∀ a : Fin n, Good fun z : Pos (n + 2) => cou (z 1 - spec z a) := by
    intro a
    refine good_cou (fun _ y => y 0 - y a.succ) ((mt 0).sub (mt a.succ)) 0
      (fun x => by fun_prop) fun x y b => ?_
    have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 1)) y).sub
      (hasFDerivAt_apply (𝕜 := ℝ) a.succ y)
    have e : (fun y : Pos (n + 1) => y 0 - y a.succ)
        = (fun y : Pos (n + 1) => y 0) - fun y : Pos (n + 1) => y a.succ := rfl
    rw [e, h.fderiv]
    simp
  have nucl : ∀ m : Fin mol.M, Good fun z : Pos (n + 2) => cou (z 1 - mol.pos m) := by
    intro m
    refine good_cou (fun _ y => y 0 - mol.pos m) ((mt 0).sub_const _) 0
      (fun x => by fun_prop) fun x y b => ?_
    rw [fderiv_sub_const, (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 1)) y).fderiv]
    simp
  have spn : ∀ (a : Fin n) (m : Fin mol.M),
      Good fun z : Pos (n + 2) => cou (spec z a - mol.pos m) := by
    intro a m
    refine good_cou (fun _ y => y a.succ - mol.pos m) ((mt a.succ).sub_const _) a.succ
      (fun x => by fun_prop) fun x y b => ?_
    rw [fderiv_sub_const, (hasFDerivAt_apply (𝕜 := ℝ) a.succ y).fderiv]
    simp
  have spp : ∀ (a b : Fin n), a ≠ b →
      Good fun z : Pos (n + 2) => cou (spec z a - spec z b) := by
    intro a b hab
    refine good_cou (fun _ y => y a.succ - y b.succ) ((mt a.succ).sub (mt b.succ)) a.succ
      (fun x => by fun_prop) fun x y c => ?_
    have h := (hasFDerivAt_apply (𝕜 := ℝ) a.succ y).sub (hasFDerivAt_apply (𝕜 := ℝ) b.succ y)
    have e : (fun y : Pos (n + 1) => y a.succ - y b.succ)
        = (fun y : Pos (n + 1) => y a.succ) - fun y : Pos (n + 1) => y b.succ := rfl
    rw [e, h.fderiv]
    have : b.succ ≠ a.succ := (Fin.succ_injective _).ne hab.symm
    simp [Pi.single_eq_of_ne this]
  have A : Good fun z : Pos (n + 2) => ∑ a, 2 * cou (z 1 - spec z a) :=
    good_sum _ fun a _ => (centre a).const_mul (by norm_num)
  have B : Good fun z : Pos (n + 2) => ∑ m, 2 * |(mol.charge m : ℝ)| * cou (z 1 - mol.pos m) :=
    good_sum _ fun m _ => (nucl m).const_mul (by positivity)
  have C : Good fun z : Pos (n + 2) =>
      ∑ a, ∑ m, |(mol.charge m : ℝ)| * cou (spec z a - mol.pos m) :=
    good_sum _ fun a _ => good_sum _ fun m _ => (spn a m).const_mul (abs_nonneg _)
  have D : Good fun z : Pos (n + 2) => ∑ a, ∑ b with a < b, cou (spec z a - spec z b) :=
    good_sum _ fun a _ => good_sum _ fun b hb =>
      spp a b (ne_of_lt (Finset.mem_filter.1 hb).2)
  have F : Good fun _ : Pos (n + 2) => |nuclearRepulsion mol| + |E| + |C₁| :=
    good_const (by positivity)
  refine ((((A.add B).add C).add D).add F).mono (meas_vpot mol E C₁).norm.aestronglyMeasurable
    (fun z => abs_nonneg _) fun z => ?_
  have c0 : ∀ x : E3, 0 ≤ cou x := fun x => by unfold cou; positivity
  have e : vpot mol E C₁ z = (∑ a, 2 * cou (z 1 - spec z a))
      - (∑ m, 2 * (mol.charge m : ℝ) * cou (z 1 - mol.pos m))
      + (-(∑ a, ∑ m, (mol.charge m : ℝ) * cou (spec z a - mol.pos m))
        + (∑ a, ∑ b with a < b, cou (spec z a - spec z b)) + nuclearRepulsion mol) - E + C₁ := by
    have h1 : ∑ a, (cou (z 1 + (1 / 2 : ℝ) • (0 : E3) - spec z a)
        + cou (z 1 - (1 / 2 : ℝ) • (0 : E3) - spec z a)) = ∑ a, 2 * cou (z 1 - spec z a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_zero, add_zero, sub_zero, two_mul]
    have h2 : ∑ m, 2 * (mol.charge m : ℝ) * cou (z 1 - mol.pos m)
        = npot cou mol (z 1) + npot cou mol (z 1) := by
      unfold npot
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    have h3 : coulomb mol n (spec z)
        = -(∑ a, ∑ m, (mol.charge m : ℝ) * cou (spec z a - mol.pos m))
          + (∑ a, ∑ b with a < b, cou (spec z a - spec z b)) + nuclearRepulsion mol := by
      unfold coulomb cou
      congr 2
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
    unfold vpot zpot wpot
    rw [h1, h2, h3, smul_zero, add_zero, sub_zero]
    ring
  have s1 : 0 ≤ ∑ a, 2 * cou (z 1 - spec z a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (by norm_num) (c0 _)
  have s2 : |∑ m, 2 * (mol.charge m : ℝ) * cou (z 1 - mol.pos m)|
      ≤ ∑ m, 2 * |(mol.charge m : ℝ)| * cou (z 1 - mol.pos m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (c0 _), abs_two]
  have s3 : |∑ a, ∑ m, (mol.charge m : ℝ) * cou (spec z a - mol.pos m)|
      ≤ ∑ a, ∑ m, |(mol.charge m : ℝ)| * cou (spec z a - mol.pos m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
    rw [abs_mul, abs_of_nonneg (c0 _)]
  have s4 : 0 ≤ ∑ a, ∑ b with a < b, cou (spec z a - spec z b) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => c0 _
  rw [abs_le] at s2 s3
  have n1 := le_abs_self (nuclearRepulsion mol)
  have n2 := neg_abs_le (nuclearRepulsion mol)
  have e1 := le_abs_self E
  have e2 := neg_abs_le E
  have c1 := le_abs_self C₁
  have c2 := neg_abs_le C₁
  rw [e, abs_le]
  constructor <;> linarith [s2.1, s2.2, s3.1, s3.2]

end Results.Wall.Res
