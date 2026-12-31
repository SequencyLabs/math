import Results.Wall.LocalBounds.Cube

/-! Package A28: Lemma 7.1 (i), an almost-ground state has bounded local density and kinetic
energy. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open LocalBounds

/-- **Uniform bound for unit cubes.**  The localized energy inequality and the Pauli principle
bound the number of electrons in every unit cube. -/
theorem LocalBounds.unit_cube_bound (C : ℝ) (hC : 0 ≤ C) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (n : ℕ) (φ : H1State (n + 1)), φ.normSq = 1 →
      (∀ z, grad0 φ z ≤ 16 * (1 + C * wmass φ z)) → ∀ z, wmass φ z ≤ M := by
  obtain ⟨CP, hCP, hsmall⟩ := small_cube
  set I : ℝ := ∫ x, wgt 0 x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  set K : ℝ := Real.exp 4 * I with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.exp_pos _).le hI0
  set A : ℝ := 32 * CP * Real.exp 18 with hA
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := C * K with hB
  have hB0 : 0 ≤ B := mul_nonneg hC hK0
  set s : ℝ := 1 / (1 + 2 * A * B) with hs
  have hden : 0 < 1 + 2 * A * B := by positivity
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hden]
    have : 0 ≤ 2 * A * B := by positivity
    linarith
  have hABs : A * B * s ^ 2 ≤ 1 / 2 := by
    have h1 : A * B * s ≤ 1 / 2 := by
      rw [hs, mul_one_div, div_le_iff₀ hden]
      linarith
    have h2 : A * B * s ^ 2 = A * B * s * s := by ring
    rw [h2]
    exact (mul_le_of_le_one_right (by positivity) hs1).trans h1
  set M0 : ℝ := 2 * (32 / s ^ 3 + A * s ^ 2) with hM0
  have hM00 : 0 ≤ M0 := by positivity
  refine ⟨K * M0, mul_nonneg hK0 hM00, fun n φ hφ hgrad z => ?_⟩
  have hΨ : ‖φ.toL2‖ = 1 := by
    have h := H1State.norm_toL2_sq φ
    rw [hφ] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  obtain ⟨G, hGm, hGae, hGw⟩ := exists_grad_fld φ
  set ρ : E3 → ℝ := fun x => ∑ σ, ‖fld φ.toL2 x σ‖ ^ 2 with hρ
  set g : E3 → ℝ := fun x => ∑ σ, ∑ a, ‖G a x σ‖ ^ 2 with hg
  have hui : ∀ σ, Integrable fun x => ‖fld φ.toL2 x σ‖ ^ 2 := fun σ =>
    (memLp_two_iff_integrable_sq_norm (memLp_fld _ σ).aestronglyMeasurable).1 (memLp_fld _ σ)
  have hGi : ∀ a σ, Integrable fun x => ‖G a x σ‖ ^ 2 := fun a σ =>
    (memLp_two_iff_integrable_sq_norm (hGm a σ).aestronglyMeasurable).1 (hGm a σ)
  have hρi : Integrable ρ := integrable_finsetSum _ fun σ _ => hui σ
  have hgi : Integrable g :=
    integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun a _ => hGi a σ
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the mass is the weighted integral of the density
  have hmass : ∀ z, wmass φ z = ∫ x, wgt z x ^ 2 * ρ x := by
    intro z
    rw [← mass_fld, ← integral_finsetSum _ fun σ _ => integrable_weight (memLp_fld _ σ)
      (wgt_sq_meas z).1 (wgt_sq_meas z).2]
    exact integral_congr_ae (Eventually.of_forall fun x => (Finset.mul_sum _ _ _).symm)
  -- small cubes
  have hcube : ∀ q, ∫ x in cell s q, ρ x ≤ 4 + 2 * CP * s ^ 2 * ∫ x in cell s q, g x := by
    intro q
    have h := fun σ => hsmall n φ.toL2 hΨ σ (fun a x => G a x σ) (fun a => hGm a σ)
      (fun a η hη hc => hGw a σ η hη hc) s q hs0
    have h' := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h σ
    have e1 : ∫ x in cell s q, ρ x = ∑ σ, ∫ x in cell s q, ‖fld φ.toL2 x σ‖ ^ 2 :=
      integral_finsetSum _ fun σ _ => (hui σ).integrableOn
    have e2 : ∫ x in cell s q, g x = ∑ σ, ∑ a, ∫ x in cell s q, ‖G a x σ‖ ^ 2 := by
      rw [hg, integral_finsetSum _ fun σ _ =>
        (integrable_finsetSum _ fun a _ => hGi a σ).integrableOn]
      exact Finset.sum_congr rfl fun σ _ =>
        integral_finsetSum _ fun a _ => (hGi a σ).integrableOn
    rw [e1, e2]
    refine h'.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    norm_num
  -- the largest mass of a unit cube
  set m : E3 → ℝ := fun q => ∫ x in cell 1 q, ρ x with hm
  have hbdd : BddAbove (Set.range m) := by
    refine ⟨∫ x, ρ x, ?_⟩
    rintro - ⟨q, rfl⟩
    exact setIntegral_le_integral hρi (Eventually.of_forall hρ0)
  set M := sSup (Set.range m) with hM
  have hmM : ∀ q, m q ≤ M := fun q => le_csSup hbdd ⟨q, rfl⟩
  have hM0' : 0 ≤ M := le_trans (integral_nonneg fun x => hρ0 x) (hmM 0)
  have hmassM : ∀ z, wmass φ z ≤ K * M := by
    intro z
    rw [hmass]
    exact integral_wgt_sq_mul_le hρi hρ0 hmM z
  -- the gradient near a point
  have hbig : ∀ q, ∫ x in cell (1 + 2 * s) (q - vec s), g x ≤ Real.exp 18 * grad0 φ q := by
    intro q
    have hwm := (wgt_sq_meas q).1
    have hwb := (wgt_sq_meas q).2
    have hGw' : ∀ a σ, Integrable fun x => wgt q x ^ 2 * ‖G a x σ‖ ^ 2 := fun a σ =>
      integrable_weight (hGm a σ) hwm hwb
    have hwg : Integrable fun x => wgt q x ^ 2 * g x := by
      have h : Integrable fun x => ∑ σ, ∑ a, wgt q x ^ 2 * ‖G a x σ‖ ^ 2 :=
        integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun a _ => hGw' a σ
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp only [hg, Finset.mul_sum]
    have e : ∫ x, wgt q x ^ 2 * g x = grad0 φ q := by
      have e1 : ∫ x, wgt q x ^ 2 * g x = ∑ a, ∑ σ, ∫ x, wgt q x ^ 2 * ‖G a x σ‖ ^ 2 := by
        have e2 : (fun x => wgt q x ^ 2 * g x)
            = fun x => ∑ a, ∑ σ, wgt q x ^ 2 * ‖G a x σ‖ ^ 2 := by
          funext x
          simp only [hg, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [e2, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun σ _ => hGw' a σ]
        exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun σ _ => hGw' a σ
      have e3 : ∀ a, ∑ σ, ∫ x, wgt q x ^ 2 * ‖G a x σ‖ ^ 2
          = ((n : ℝ) + 1) * ∑ t : Spin (n + 1), ∫ y : Pos (n + 1),
              wgt q (y 0) ^ 2 * ‖φ.grad 0 a t y‖ ^ 2 := fun a =>
        sum_integral_field (fun σ x => G a x σ) (fun t => φ.grad 0 a t)
          (fun t => φ.grad_memLp 0 a t) (fun σ t => hGae a σ t) hwm hwb
      rw [e1, Finset.sum_congr rfl fun a _ => e3 a, ← Finset.mul_sum, grad0, Finset.sum_comm]
    rw [← e, ← integral_const_mul, ← integral_indicator (measurableSet_cell _ _)]
    refine integral_mono (hgi.indicator (measurableSet_cell _ _)) (hwg.const_mul _) fun x => ?_
    by_cases hx : x ∈ cell (1 + 2 * s) (q - vec s)
    swap
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (hg0 x))
    rw [Set.indicator_of_mem hx]
    have hv : ‖vec s‖ ≤ 2 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [vec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith
    have hxq : ‖x - q‖ ≤ 8 := by
      have h1 := norm_sub_le_of_mem_cell (by linarith : (0 : ℝ) ≤ 1 + 2 * s) hx
      have h2 := norm_sub_le_norm_sub_add_norm_sub x (q - vec s) q
      have h3 : q - vec s - q = -vec s := by abel
      rw [h3, norm_neg] at h2
      linarith
    have h4 := pow_le_pow_left₀ (Real.exp_pos _).le (le_wgt hxq) 2
    rw [← Real.exp_natCast_mul] at h4
    have h5 : (1 : ℝ) ≤ Real.exp 18 * wgt q x ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 18).le
      rw [← Real.exp_add] at h6
      norm_num at h6
      exact h6
    have h7 := mul_le_mul_of_nonneg_right h5 (hg0 x)
    rw [one_mul, mul_assoc] at h7
    exact h7
  -- the bound of the largest mass
  have hmq : ∀ q, m q ≤ 32 / s ^ 3 + A * s ^ 2 * (1 + B * M) := by
    intro q
    have h1 := cube_from_small hρi hρ0 hgi hg0 hs0 hs1 (c := 2 * CP * s ^ 2) (by positivity)
      hcube q
    have h2 : grad0 φ q ≤ 16 * (1 + B * M) := by
      refine (hgrad q).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h := mul_le_mul_of_nonneg_left (hmassM q) hC
      rw [hB, mul_assoc]
      linarith
    have h3 := (hbig q).trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 18).le)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * CP * s ^ 2 by positivity)
    refine h1.trans (add_le_add le_rfl (h4.trans (le_of_eq ?_)))
    rw [hA]
    ring
  have hMM : M ≤ 32 / s ^ 3 + A * s ^ 2 * (1 + B * M) :=
    csSup_le (Set.range_nonempty m) (by
      rintro - ⟨q, rfl⟩
      exact hmq q)
  have hMfin : M ≤ M0 := by
    have h1 := mul_le_mul_of_nonneg_right hABs hM0'
    have e : A * s ^ 2 * (1 + B * M) = A * s ^ 2 + A * B * s ^ 2 * M := by ring
    rw [e] at hMM
    rw [hM0]
    linarith
  exact (hmassM z).trans (mul_le_mul_of_nonneg_left hMfin hK0)

/-- Lemma 7.1 (i): an almost-ground state has bounded local density and kinetic energy. -/
theorem local_bounds (P : Par) {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Adm P,
    A.extra = none → (∀ x y, x ≠ y → ‖x‖ < P.R → ‖y‖ < P.R → ‖x - y‖ ≤ P.σ.η / 2 →
      P.σ.g (x - y) + κ ≤ A.G x y) → ∀ (n : ℕ) (φ : H1State (n + 1)), φ.normSq = 1 →
        (∀ v : H1State (n + 1), ‖(A.ham (n + 1)).form v φ
          - ((A.ham (n + 1)).inf : ℂ) * inner ℂ v.toL2 φ.toL2‖ ≤ 1 / ((n : ℝ) + 1) * ‖v.toL2‖) →
          (∀ z, kinOn (Metric.ball z 1) φ + avg (cnt (Metric.ball z 1)) φ.ψ ≤ C) ∧
            avg (fun x => ∑ i, ∑ j with j ≠ i, {u : E3 × E3 | ‖u.1‖ < P.R ∧ ‖u.2‖ < P.R ∧
              ‖u.1 - u.2‖ ≤ P.σ.η / 2}.indicator (fun _ => (1 : ℝ)) (x i, x j)) φ.ψ ≤ C := by
  obtain ⟨CE, hCE, henergy⟩ := energy_bound P κ
  obtain ⟨M, hM, hcube⟩ := unit_cube_bound CE hCE
  have hR : 0 ≤ P.R := by
    have := P.s1
    unfold Par.R
    linarith
  set Ck : ℝ := Real.exp 4 * (16 * (1 + CE * M)) with hCk
  set Cn : ℝ := Real.exp 4 * M with hCn
  set Cp : ℝ := Real.exp (2 * (1 + P.R)) * ((1 + CE * M) / κ) with hCp
  have hCk0 : 0 ≤ Ck := by positivity
  have hCn0 : 0 ≤ Cn := by positivity
  have hCp0 : 0 ≤ Cp := by positivity
  refine ⟨Ck + Cn + Cp, by positivity, fun A hA hG n φ hφ heq => ?_⟩
  have hen := henergy A hA hG n φ hφ heq
  have hpairs0 : ∀ z, 0 ≤ pairs P φ z := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ =>
        (closeInd_bounds P _ _).1)) (sq_nonneg _))
  have hgrad0 : ∀ z, 0 ≤ grad0 φ z := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmass : ∀ z, wmass φ z ≤ M := by
    refine hcube n φ hφ fun z => ?_
    have h := hen z
    have := mul_nonneg hκ.le (hpairs0 z)
    linarith
  have hgrad : ∀ z, grad0 φ z ≤ 16 * (1 + CE * M) := by
    intro z
    have h := hen z
    have h1 := mul_nonneg hκ.le (hpairs0 z)
    have h2 := mul_le_mul_of_nonneg_left (hmass z) hCE
    linarith
  -- the weight is bounded below on a unit ball
  have hlow : ∀ z x : E3, (Metric.ball z 1).indicator (fun _ => (1 : ℝ)) x
      ≤ Real.exp 4 * wgt z x ^ 2 := by
    intro z x
    by_cases hx : x ∈ Metric.ball z 1
    swap
    · rw [Set.indicator_of_notMem hx]
      positivity
    rw [Set.indicator_of_mem hx]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h := pow_le_pow_left₀ (Real.exp_pos _).le (le_wgt hx.le) 2
    rw [← Real.exp_natCast_mul] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos 4).le
    rw [← Real.exp_add] at h'
    norm_num at h'
    exact h'
  refine ⟨fun z => ?_, ?_⟩
  · have hind : Measurable ((Metric.ball z 1).indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator measurableSet_ball
    have hind1 : ∀ x, |(Metric.ball z 1).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
      by_cases hx : x ∈ Metric.ball z 1 <;> simp [hx]
    have hkin : kinOn (Metric.ball z 1) φ ≤ Ck := by
      have h1 : kinOn (Metric.ball z 1) φ ≤ Real.exp 4 * grad0 φ z := by
        rw [kinOn_eq_first φ measurableSet_ball, grad0, mul_left_comm (Real.exp 4)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have h0m : Measurable fun x : Pos (n + 1) => x 0 := measurable_pi_apply 0
        rw [← integral_const_mul]
        refine integral_mono (integrable_weight (φ.grad_memLp 0 a s) (hind.comp h0m)
          fun x => hind1 _) ((integrable_weight (φ.grad_memLp 0 a s)
          ((wgt_sq_meas z).1.comp h0m) fun x => (wgt_sq_meas z).2 _).const_mul _) fun x => ?_
        simp only
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hlow z (x 0)) (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left (hgrad z) (Real.exp_pos 4).le)
    have hcnt : avg (cnt (Metric.ball z 1)) φ.ψ ≤ Cn := by
      have h1 : avg (cnt (Metric.ball z 1)) φ.ψ ≤ Real.exp 4 * wmass φ z := by
        unfold wmass avg
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← integral_const_mul]
        have hcm : Measurable (cnt (Metric.ball z 1) (n := n + 1)) :=
          Finset.measurable_sum _ fun i _ => hind.comp (measurable_pi_apply i)
        have hcb : ∀ x : Pos (n + 1), |cnt (Metric.ball z 1) x| ≤ (n : ℝ) + 1 := by
          intro x
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ => hind1 (x i)).trans (le_of_eq ?_))
          simp
        have hwm : Measurable fun x : Pos (n + 1) => ∑ i, wgt z (x i) ^ 2 :=
          Finset.measurable_sum _ fun i _ => (wgt_sq_meas z).1.comp (measurable_pi_apply i)
        have hwb : ∀ x : Pos (n + 1), |∑ i, wgt z (x i) ^ 2| ≤ (n : ℝ) + 1 := by
          intro x
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ => (wgt_sq_meas z).2 (x i)).trans (le_of_eq ?_))
          simp
        refine integral_mono (integrable_weight (φ.ψ_memLp s) hcm hcb)
          ((integrable_weight (φ.ψ_memLp s) hwm hwb).const_mul _) fun x => ?_
        simp only
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [cnt, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hlow z (x i)
      exact h1.trans (mul_le_mul_of_nonneg_left (hmass z) (Real.exp_pos 4).le)
    linarith
  · have e : (fun u v : E3 => {u : E3 × E3 | ‖u.1‖ < P.R ∧ ‖u.2‖ < P.R ∧
        ‖u.1 - u.2‖ ≤ P.σ.η / 2}.indicator (fun _ => (1 : ℝ)) (u, v)) = closeInd P := by
      unfold closeInd
      rfl
    have e' : ∀ u v : E3, {u : E3 × E3 | ‖u.1‖ < P.R ∧ ‖u.2‖ < P.R ∧
        ‖u.1 - u.2‖ ≤ P.σ.η / 2}.indicator (fun _ => (1 : ℝ)) (u, v) = closeInd P u v :=
      fun u v => congrFun (congrFun e u) v
    simp only [e']
    rw [avg_two_body φ (measurable_closeInd P) (C := 1) fun x y => by
      rw [abs_of_nonneg (closeInd_bounds P x y).1]
      exact (closeInd_bounds P x y).2]
    have h1 : ((n : ℝ) + 1) * avg (fun x => ∑ j : Fin n, closeInd P (x 0) (x j.succ)) φ.ψ
        ≤ Real.exp (2 * (1 + P.R)) * pairs P φ 0 := by
      unfold pairs
      rw [mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold avg
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← integral_const_mul]
      have h0m : Measurable fun x : Pos (n + 1) => x 0 := measurable_pi_apply 0
      have hsm : Measurable fun x : Pos (n + 1) => ∑ j : Fin n, closeInd P (x 0) (x j.succ) := by
        refine Finset.measurable_sum _ fun j _ => ?_
        have h : Measurable fun x : Pos (n + 1) => (x 0, x j.succ) :=
          h0m.prodMk (measurable_pi_apply _)
        exact Measurable.comp (g := Function.uncurry (closeInd P)) (measurable_closeInd P) h
      have hs0 : ∀ x : Pos (n + 1), 0 ≤ ∑ j : Fin n, closeInd P (x 0) (x j.succ) := fun x =>
        Finset.sum_nonneg fun j _ => (closeInd_bounds P _ _).1
      have hsb : ∀ x : Pos (n + 1), |∑ j : Fin n, closeInd P (x 0) (x j.succ)| ≤ (n : ℝ) := by
        intro x
        rw [abs_of_nonneg (hs0 x)]
        refine (Finset.sum_le_sum fun j _ => (closeInd_bounds P _ _).2).trans (le_of_eq ?_)
        simp
      have hwm : Measurable fun x : Pos (n + 1) =>
          wgt 0 (x 0) ^ 2 * ∑ j : Fin n, closeInd P (x 0) (x j.succ) :=
        ((wgt_sq_meas 0).1.comp h0m).mul hsm
      have hwb : ∀ x : Pos (n + 1),
          |wgt 0 (x 0) ^ 2 * ∑ j : Fin n, closeInd P (x 0) (x j.succ)| ≤ (n : ℝ) := by
        intro x
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ((wgt_sq_meas 0).2 _)).trans (hsb x)
      refine integral_mono (integrable_weight (φ.ψ_memLp s) hsm hsb)
        ((integrable_weight (φ.ψ_memLp s) hwm hwb).const_mul _) fun x => ?_
      simp only
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hx : ‖x 0‖ < P.R
      swap
      · have h0 : closeInd P (x 0) (x j.succ) = 0 := by
          unfold closeInd
          refine Set.indicator_of_notMem (fun h => hx ?_) _
          exact h.1
        rw [h0, mul_zero]
      have h2 : ‖x 0 - 0‖ ≤ P.R := by rw [sub_zero]; exact hx.le
      have h3 := pow_le_pow_left₀ (Real.exp_pos _).le (le_wgt h2) 2
      rw [← Real.exp_natCast_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (2 * (1 + P.R))).le
      rw [← Real.exp_add] at h4
      have h5 : 2 * (1 + P.R) + ((2 : ℕ) : ℝ) * -(1 + P.R) = 0 := by push_cast; ring
      rw [h5, Real.exp_zero] at h4
      exact le_mul_of_one_le_left (closeInd_bounds P _ _).1 h4
    have h2 : pairs P φ 0 ≤ (1 + CE * M) / κ := by
      rw [le_div_iff₀ hκ, mul_comm]
      have h := hen 0
      have h3 := hgrad0 0
      have h4 := mul_le_mul_of_nonneg_left (hmass 0) hCE
      linarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    rw [← hCp] at h3
    linarith

end Results.Wall
