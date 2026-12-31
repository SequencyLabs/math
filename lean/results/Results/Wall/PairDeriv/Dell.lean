import Results.Wall.PairDeriv.Cut
import Results.Wall.PairDeriv.Mov

/-! The derivative of the potential along `A∇ℓ` (Lemma 9.1 (ii)). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ} {ρ : ℝ}

/-- The field `A∇ℓ` (the definition `ellField` of the contract). -/
def eF (ρ : ℝ) {n : ℕ} (z : Pos (n + 2)) : Pos (n + 2) :=
  Fin.cons 0 fun j => WithLp.toLp 2 fun a => wt j.succ * pd (ell ρ) j.succ a z

/-- The scalar coefficients of the `i`th component of the field. -/
def bl (ρ : ℝ) {n : ℕ} (i : Fin 3) (z : Pos (n + 2)) : Fin (n + 2) → ℝ :=
  Fin.cons 0 (Fin.cons (F0 ρ i (z 1)) fun a => F1 ρ i (spec z a))

/-- `x` does not move. -/
theorem bl_zero (i : Fin 3) (z : Pos (n + 2)) : bl ρ i z 0 = 0 := rfl

/-- The coefficient for `c`. -/
theorem bl_one (i : Fin 3) (z : Pos (n + 2)) : bl ρ i z 1 = F0 ρ i (z 1) := rfl

/-- The coefficient for a spectator. -/
theorem bl_succ (i : Fin 3) (z : Pos (n + 2)) (a : Fin n) :
    bl ρ i z a.succ.succ = F1 ρ i (z a.succ.succ) := rfl

/-- The derivative of `ℓ`. -/
theorem hasFDerivAt_ell (z : Pos (n + 2)) : HasFDerivAt (ell ρ)
    (-((fderiv ℝ (chi0 ρ) (z 1)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) 1))
      - ∑ a : Fin n, (fderiv ℝ (chi ρ) (z a.succ.succ)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) a.succ.succ)) z := by
  have hp : ∀ j : Fin (n + 2), HasFDerivAt (fun z : Pos (n + 2) => z j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) j) z :=
    fun j => hasFDerivAt_apply j z
  have h0 : HasFDerivAt (fun z : Pos (n + 2) => chi0 ρ (z 1))
      ((fderiv ℝ (chi0 ρ) (z 1)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) 1))
      z :=
    HasFDerivAt.comp (f := fun z : Pos (n + 2) => z 1) z
      (((smooth_chi0 ρ).differentiable (by simp) (z 1)).hasFDerivAt) (hp 1)
  have h1 : ∀ a : Fin n, HasFDerivAt (fun z : Pos (n + 2) => chi ρ (z a.succ.succ))
      ((fderiv ℝ (chi ρ) (z a.succ.succ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) a.succ.succ)) z := fun a =>
    HasFDerivAt.comp (f := fun z : Pos (n + 2) => z a.succ.succ) z
      (((smooth_chi ρ).differentiable (by simp) (z a.succ.succ)).hasFDerivAt) (hp _)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => h1 a
  exact (h0.const_sub 1).sub h2

/-- The components of `A∇ℓ` are the coefficients `bl`. -/
theorem eF_coord (z : Pos (n + 2)) (c : Fin 3) : (fun j => eF ρ z j c) = bl ρ c z := by
  funext j
  induction j using Fin.cases with
  | zero => simp [eF, bl]
  | succ j =>
    have e : eF ρ z j.succ c = wt j.succ * pd (ell ρ) j.succ c z := by simp [eF]
    rw [e, pd, (hasFDerivAt_ell z).fderiv]
    induction j using Fin.cases with
    | zero =>
      have hs : ∀ a : Fin n, (Pi.single (1 : Fin (n + 2)) (EuclideanSpace.single c (1 : ℝ))
          : Pos (n + 2)) a.succ.succ = 0 := fun a => by
        refine Pi.single_eq_of_ne (fun h => ?_) _
        exact Fin.succ_ne_zero a (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
      have hw : wt (n := n) 1 = 1 / 4 := rfl
      simp only [Fin.succ_zero_eq_one, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, hs, map_zero,
        Finset.sum_const_zero, sub_zero, Pi.single_eq_same, hw, bl_one, F0]
      ring
    | succ b =>
      have h1 : (Pi.single b.succ.succ (EuclideanSpace.single c (1 : ℝ)) : Pos (n + 2)) 1 = 0 := by
        refine Pi.single_eq_of_ne (fun h => ?_) _
        exact Fin.succ_ne_zero b (Fin.succ_injective _ (Fin.succ_zero_eq_one.trans h)).symm
      have hs : ∑ a : Fin n, fderiv ℝ (chi ρ) (z a.succ.succ)
            ((Pi.single b.succ.succ (EuclideanSpace.single c (1 : ℝ)) : Pos (n + 2)) a.succ.succ)
          = fderiv ℝ (chi ρ) (z b.succ.succ) (EuclideanSpace.single c 1) := by
        rw [Finset.sum_eq_single b]
        · rw [Pi.single_eq_same]
        · intro a _ hab
          rw [Pi.single_eq_of_ne (fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))),
            map_zero]
        · exact fun h => absurd (Finset.mem_univ b) h
      have hw : wt (n := n) b.succ.succ = 1 / 2 := rfl
      simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, h1, map_zero,
        neg_zero, zero_sub, hs, hw, bl_succ, F1]
      ring

/-- Where `ℓ > 0`, the centre is near and the spectators are away. -/
theorem of_ell (hρ : 0 < ρ) {z : Pos (n + 2)} (h : 0 < ell ρ z) :
    ‖z 1‖ < 2 * ρ ∧ ∀ a, 5 * ρ < ‖spec z a‖ := by
  unfold ell at h
  have h0 := chi0_nonneg ρ (z 1)
  have hs : 0 ≤ ∑ a, chi ρ (spec z a) := Finset.sum_nonneg fun a _ => chi_nonneg _ _
  refine ⟨?_, fun a => ?_⟩
  · by_contra hc
    rw [chi0_one hρ (not_lt.1 hc)] at h
    linarith
  · by_contra hc
    have h1 := Finset.single_le_sum (f := fun a => chi ρ (spec z a)) (fun a _ => chi_nonneg _ _)
      (Finset.mem_univ a)
    rw [chi_one hρ (not_lt.1 hc)] at h1
    linarith

/-- The kinetic energy of the moved state. -/
theorem kin_mv {R : ℝ} (hR : 6 * ρ ≤ R) (hρ : 0 < ρ) (b0 b1 : Bmp ρ) (p : Par3)
    (w : ZState r n) :
    (mv (stp b0 p hρ) (stp b1 p hρ) w).kin ≤ w.kin + 40 * w.nrm R := by
  set s0 := stp b0 p hρ with hs0
  set s1 := stp b1 p hρ with hs1
  set χ : Fin n → Pos (n + 2) → ℝ := fun j z =>
    (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z j) with hχ
  have hχm : ∀ j, Measurable (χ j) := fun j =>
    (measurable_const.indicator measurableSet_ball).comp (measurable_pi_apply _)
  have hχ0 : ∀ j z, 0 ≤ χ j z := fun j z =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hχ1 : ∀ j z, χ j z ≤ 1 := fun j z =>
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have hsq : ∀ f : Pos (n + 2) → ℂ, MemLp f 2 volume → Integrable fun z => ‖f z‖ ^ 2 :=
    fun f hf => (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hχi : ∀ j (F : Pos (n + 2) → ℝ), Integrable F → Integrable fun z => χ j z * F z := by
    intro j F hF
    refine hF.abs.mono' ((hχm j).aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 j z)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 j z)
  -- one coordinate
  have key : ∀ (k : Fin (n + 2)) (j : Fin (n + 1)) (l : Lab r n) (b : Bmp ρ) (s : Step),
      s = stp b p hρ → k = j.succ → fam (n := n) s0 s1 k = s →
      ∀ (om : Pos (n + 2) → ℝ), Measurable om → (∀ z, 0 ≤ om z) → (∀ z, om z ≤ 1) →
        (∀ z : Pos (n + 2), om z = 1 ∨ 6 * ρ ≤ ‖z k‖) →
        ∑ a, ∫ z, ‖(mv s0 s1 w).g j a l z‖ ^ 2
          ≤ (∑ a, ∫ z, ‖w.g j a l z‖ ^ 2)
            + 40 * ∫ z, om z * (‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j a l z‖ ^ 2) := by
    intro k j l b s hs hk hfam om homm hom0 hom1 hom
    subst hk
    have hV : ∀ a, MemLp (Step.Vf (fam s0 s1) j.succ a (w.w l) fun c => w.g j c l) 2 volume :=
      fun a => Step.Vf_memLp _ _ _ (w.w_memLp l) fun c => w.g_memLp j c l
    have e1 : ∀ a, ∫ z, ‖(mv s0 s1 w).g j a l z‖ ^ 2
        = ∫ z, ‖Step.Vf (fam s0 s1) j.succ a (w.w l) (fun c => w.g j c l) z‖ ^ 2 := fun a =>
      Step.integral_norm_T _ _
    have hg : Integrable fun z => ∑ a, ‖w.g j a l z‖ ^ 2 :=
      integrable_finsetSum _ fun a _ => hsq _ (w.g_memLp j a l)
    have homi : Integrable fun z => om z * (‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j a l z‖ ^ 2) := by
      have hF : Integrable fun z => ‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j a l z‖ ^ 2 :=
        (int_wl w l).add hg
      refine hF.abs.mono' (homm.aestronglyMeasurable.mul hF.aestronglyMeasurable)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hom0 z)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hom1 z)
    simp only [e1]
    rw [← integral_finsetSum _ fun a _ => hsq _ (hV a),
      ← integral_finsetSum _ fun a _ => hsq _ (w.g_memLp j a l), ← integral_const_mul,
      ← integral_add hg (homi.const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun a _ => hsq _ (hV a))
      (hg.add (homi.const_mul _)) fun z => ?_
    have h := grad_bound b p hρ (z j.succ) (w.w l z) (fun c => w.g j c l z) (hom0 z) (hom z)
    rw [← hs, ← hfam] at h
    refine h.trans (add_le_add le_rfl ?_)
    have h0 : 0 ≤ om z * (‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j a l z‖ ^ 2) :=
      mul_nonneg (hom0 z) (add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity))
    calc |p.t| * (80 * om z * (‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j a l z‖ ^ 2))
        ≤ 1 / 2 * (80 * om z * (‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j a l z‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_right p.small ?_
          rw [mul_assoc]; exact mul_nonneg (by norm_num) h0
      _ = 40 * (om z * (‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j a l z‖ ^ 2)) := by ring
  -- one label
  have hl : ∀ l : Lab r n,
      ∑ a, ((1 / 4) * (∫ z, ‖(mv s0 s1 w).g 0 a l z‖ ^ 2)
          + ∑ j : Fin n, (1 / 2) * ∫ z, ‖(mv s0 s1 w).g j.succ a l z‖ ^ 2)
        ≤ (∑ a, ((1 / 4) * (∫ z, ‖w.g 0 a l z‖ ^ 2)
            + ∑ j : Fin n, (1 / 2) * ∫ z, ‖w.g j.succ a l z‖ ^ 2))
          + 40 * ((∑ a, ((∫ z, ‖w.g 0 a l z‖ ^ 2) + ∑ j : Fin n,
              ∫ z, (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z j)
                * ‖w.g j.succ a l z‖ ^ 2))
            + ∫ z, nn R z ^ 2 * ‖w.w l z‖ ^ 2) := by
    intro l
    have hc := key 1 0 l b0 s0 hs0 Fin.succ_zero_eq_one.symm (fam_one s0 s1) (fun _ => 1)
      measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => Or.inl rfl)
    simp only [one_mul] at hc
    have hg0 : ∀ a, Integrable fun z => ‖w.g 0 a l z‖ ^ 2 := fun a => hsq _ (w.g_memLp 0 a l)
    rw [integral_add (f := fun z => ‖w.w l z‖ ^ 2) (g := fun z => ∑ a, ‖w.g 0 a l z‖ ^ 2)
      (int_wl w l) (integrable_finsetSum _ fun a _ => hg0 a),
      integral_finsetSum _ fun a _ => hg0 a] at hc
    have hsj : ∀ j : Fin n, ∑ a, ∫ z, ‖(mv s0 s1 w).g j.succ a l z‖ ^ 2
        ≤ (∑ a, ∫ z, ‖w.g j.succ a l z‖ ^ 2)
          + 40 * ((∫ z, χ j z * ‖w.w l z‖ ^ 2)
            + ∑ a, ∫ z, χ j z * ‖w.g j.succ a l z‖ ^ 2) := by
      intro j
      have h := key j.succ.succ j.succ l b1 s1 hs1 rfl (fam_succ s0 s1 j) (χ j) (hχm j) (hχ0 j)
        (hχ1 j) (fun z => by
          by_cases hz : ‖z j.succ.succ‖ < R
          · left
            exact Set.indicator_of_mem (by simpa [spec] using hz) _
          · right
            exact hR.trans (not_lt.1 hz))
      have hg : ∀ a, Integrable fun z => χ j z * ‖w.g j.succ a l z‖ ^ 2 := fun a =>
        hχi j _ (hsq _ (w.g_memLp j.succ a l))
      have e : (fun z => χ j z * (‖w.w l z‖ ^ 2 + ∑ a, ‖w.g j.succ a l z‖ ^ 2))
          = fun z => χ j z * ‖w.w l z‖ ^ 2 + ∑ a, χ j z * ‖w.g j.succ a l z‖ ^ 2 := by
        funext z; rw [mul_add, Finset.mul_sum]
      rw [e, integral_add (f := fun z => χ j z * ‖w.w l z‖ ^ 2)
        (g := fun z => ∑ a, χ j z * ‖w.g j.succ a l z‖ ^ 2) (hχi j _ (int_wl w l))
        (integrable_finsetSum _ fun a _ => hg a), integral_finsetSum _ fun a _ => hg a] at h
      exact h
    have hnn : (∫ z, ‖w.w l z‖ ^ 2) + ∑ j : Fin n, ∫ z, χ j z * ‖w.w l z‖ ^ 2
        ≤ ∫ z, nn R z ^ 2 * ‖w.w l z‖ ^ 2 := by
      have hnnv : ∀ z : Pos (n + 2), nn R z = 1 + ∑ j, χ j z := fun z => rfl
      have hbd : Integrable fun z => nn R z ^ 2 * ‖w.w l z‖ ^ 2 := by
        have hm : Measurable fun z : Pos (n + 2) => nn R z := by
          simp only [hnnv]
          exact measurable_const.add
            (Finset.measurable_fun_sum Finset.univ fun j _ => hχm j)
        refine ((int_wl w l).const_mul ((1 + (n : ℝ)) ^ 2)).mono'
          ((hm.pow_const 2).aestronglyMeasurable.mul (int_wl w l).aestronglyMeasurable)
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (by positivity)
        · rw [hnnv]
          exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hχ0 j z)
        · rw [hnnv]
          refine add_le_add le_rfl ?_
          exact (Finset.sum_le_sum fun j _ => hχ1 j z).trans (by simp)
      rw [← integral_finsetSum _ fun j _ => hχi j _ (int_wl w l),
        ← integral_add (int_wl w l) (integrable_finsetSum _ fun j _ => hχi j _ (int_wl w l))]
      refine integral_mono
        ((int_wl w l).add (integrable_finsetSum _ fun j _ => hχi j _ (int_wl w l))) hbd fun z => ?_
      have e : ‖w.w l z‖ ^ 2 + ∑ j, χ j z * ‖w.w l z‖ ^ 2 = nn R z * ‖w.w l z‖ ^ 2 := by
        rw [hnnv, add_mul, one_mul, Finset.sum_mul]
      rw [e]
      have h1 : 1 ≤ nn R z := by
        rw [hnnv]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hχ0 j z)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc nn R z = nn R z * 1 := (mul_one _).symm
        _ ≤ nn R z * nn R z := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h1)
        _ = nn R z ^ 2 := (sq _).symm
    have hsum : ∀ (F : Fin 3 → ℝ) (G : Fin 3 → Fin n → ℝ),
        ∑ a, ((1 / 4) * F a + ∑ j : Fin n, (1 / 2) * G a j)
          = (1 / 4) * (∑ a, F a) + (1 / 2) * ∑ j, ∑ a, G a j := by
      intro F G
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum
        (s := Finset.univ) (f := fun j => ∑ a, G a j)]
      simp only [Finset.mul_sum]
    have hsum' : ∀ (F : Fin 3 → ℝ) (G : Fin 3 → Fin n → ℝ),
        ∑ a, (F a + ∑ j : Fin n, G a j) = (∑ a, F a) + ∑ j, ∑ a, G a j := by
      intro F G
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    rw [hsum, hsum, hsum']
    have hS := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hsj j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hS
    have p1 : 0 ≤ ∑ j : Fin n, ∫ z, χ j z * ‖w.w l z‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => integral_nonneg fun z => mul_nonneg (hχ0 j z) (by positivity)
    have p2 : 0 ≤ ∑ j : Fin n, ∑ a, ∫ z, χ j z * ‖w.g j.succ a l z‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
        integral_nonneg fun z => mul_nonneg (hχ0 j z) (by positivity)
    have p3 : 0 ≤ ∫ z, ‖w.w l z‖ ^ 2 := integral_nonneg fun z => by positivity
    have p4 : 0 ≤ ∑ a, ∫ z, ‖w.g 0 a l z‖ ^ 2 :=
      Finset.sum_nonneg fun a _ => integral_nonneg fun z => by positivity
    change _ ≤ _ + 40 * (((∑ a, ∫ z, ‖w.g 0 a l z‖ ^ 2)
      + ∑ j : Fin n, ∑ a, ∫ z, χ j z * ‖w.g j.succ a l z‖ ^ 2)
      + ∫ z, nn R z ^ 2 * ‖w.w l z‖ ^ 2)
    linear_combination (1 / 4) * hc + (1 / 2) * hS + 40 * hnn + 30 * p4 + 30 * p3
      + 20 * p1 + 20 * p2
  unfold ZState.kin ZState.nrm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => hl l

end Results.Wall.PD
