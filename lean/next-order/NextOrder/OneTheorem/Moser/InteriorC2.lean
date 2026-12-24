module

public import NextOrder.OneTheorem.Moser.InteriorSup

/-!
# Second derivatives at the centre of the ball: (9.3b)

Package F2.  Let `div(a∇z) = r` in the unit ball, that is, `a Δz = r - ∇a·∇z`.

1. `F2.sup_est`: `|∇z|` and `|Δz|` are bounded on the ball of radius `1/2`.
2. `F2.holder_pd`: `|∂_i z(x) - ∂_i z(0)| ≤ A K |x|^{1/2}`.  Use the representation of `∂_i z` with
   `S = |x|^{1/2}`, and put the translation on the kernel.
3. `F2.holder_lap`: so `|Δz(x) - Δz(0)| ≤ A K |x|^{1/2}`, by the equation.
4. `F2.hess_est`: in the representation of `∂_j∂_i z(0)` both derivatives of `Δz` are put on the
   kernel, `s ∫ ∂_j∂_iΔz(sy) H(y) dy = s⁻¹ ∫ (Δz(sy)-Δz(0)) ∂_i∂_jH(y) dy = O(s^{-1/2})`, which is
   integrable near `s = 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace F2

/-! ## Step 2: the gradient is Hölder continuous -/

/-- The difference of two means: the translation is on the kernel. -/
theorem mean_sub_le {G : Pos d → ℝ} (hG : Ker G) : ∃ L : ℝ, 0 ≤ L ∧ ∀ f : Pos d → ℝ,
    Continuous f → ∀ (x : Pos d) (S K : ℝ), 0 < S → ‖x‖ ≤ S → 0 ≤ K →
    (∀ w, ‖w‖ ≤ 2 * S → |f w| ≤ K) →
    |(∫ y, f (x + S • y) * G y) - ∫ y, f (0 + S • y) * G y| ≤ L * K * (‖x‖ / S) := by
  obtain ⟨M, hM⟩ := hG.smooth.lipschitzWith_of_hasCompactSupport hG.hcs (by simp)
  refine ⟨M * volume.real (Metric.closedBall (0 : Pos d) 2), by positivity, ?_⟩
  intro f hf x S K hS hx hK0 hK
  set w : Pos d := S⁻¹ • x with hw
  have hwn : ‖w‖ = ‖x‖ / S := by
    rw [hw, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hS]; field_simp
  have hw1 : ‖w‖ ≤ 1 := by rw [hwn, div_le_one hS]; exact hx
  have e1 : ∫ y, f (x + S • y) * G y = ∫ y, f (0 + S • y) * G (y - w) := by
    rw [← integral_sub_right_eq_self (fun y => f (x + S • y) * G y) w]
    congr 1; funext y
    congr 2
    rw [hw, smul_sub, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]; abel
  have i1 : Integrable fun y => f (0 + S • y) * G (y - w) := by
    have h := (hG.integrable_mul (f := fun y => f (x + S • y)) (by fun_prop)).comp_sub_right w
    refine h.congr (.of_forall fun y => ?_)
    simp only
    congr 2
    rw [hw, smul_sub, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]; abel
  have i2 : Integrable fun y => f (0 + S • y) * G y := hG.integrable_mul (by fun_prop)
  rw [e1, ← integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.closedBall (0 : Pos d) 2) (fun y hy => ?_)]
  · have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (Pos d)))
      (s := Metric.closedBall (0 : Pos d) 2) (C := K * (M * ‖w‖))
      (f := fun y => f (0 + S • y) * G (y - w) - f (0 + S • y) * G y) measure_closedBall_lt_top
      (fun y hy => by
        rw [← mul_sub, norm_mul]
        have h2 : ‖y‖ ≤ 2 := by simpa using hy
        refine mul_le_mul (hK _ ?_) ?_ (norm_nonneg _) hK0
        · rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hS]; nlinarith
        · have h3 := hM.dist_le_mul (y - w) y
          rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h3
          exact h3)
    rw [Real.norm_eq_abs, hwn] at h
    linarith
  · have h2 : 2 < ‖y‖ := by simpa using hy
    have h3 : 1 < ‖y - w‖ := by linarith [norm_sub_norm_le y w]
    rw [hG.zero y (by linarith), hG.zero _ h3, mul_zero, sub_self]

/-- **The gradient is Hölder continuous at 0**, if `|∇z|` and `|Δz|` are bounded by `K`. -/
theorem holder_pd (hd : 1 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Pos d → ℝ, ContDiff ℝ ∞ z → ∀ K : ℝ,
    0 ≤ K → (∀ x, ‖x‖ ≤ 1 / 2 → N1 z x ≤ K) → (∀ x, ‖x‖ ≤ 1 / 2 → |lap z x| ≤ K) →
    ∀ x : Pos d, ‖x‖ ≤ 1 / 16 → ∀ j, |pd j z x - pd j z 0| ≤ A * K * √‖x‖ := by
  obtain ⟨G, H, hG, hH, h1, hGH⟩ := exists_ker (d := d) hd
  obtain ⟨L, hL0, hL⟩ := mean_sub_le hG
  set k : ℝ := ∑ j, ∫ y, |pd j H y| with hk
  have hki : ∀ j, ∫ y, |pd j H y| ≤ k := fun j =>
    Finset.single_le_sum (f := fun j => ∫ y, |pd j H y|)
      (fun j _ => integral_nonneg fun y => abs_nonneg _) (Finset.mem_univ j)
  have hk0 : 0 ≤ k := Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  refine ⟨L + 2 * k, by positivity, ?_⟩
  intro z hz K hK0 hK1 hK2 x hx j
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · have : x = 0 := norm_eq_zero.1 h0.symm
    rw [this]; simp
  set S : ℝ := √‖x‖ with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 h0
  have hSS : S * S = ‖x‖ := Real.mul_self_sqrt h0.le
  have hS1 : S ≤ 1 / 4 := by
    rw [hS]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have hxS : ‖x‖ ≤ S := by nlinarith
  have hq : ‖x‖ / S = S := by rw [← hSS]; field_simp
  have t1 := hL (pd j z) (smooth_pd hz j).continuous x S K hS0 hxS hK0 fun w hw =>
    (abs_pd_le_N1 z w j).trans (hK1 w (by linarith))
  rw [hq] at t1
  have t2 : ∀ x' : Pos d, ‖x'‖ ≤ 1 / 16 →
      |∫ s in (0 : ℝ)..S, ∫ y, lap z (x' + s • y) * pd j H y| ≤ S * K * k := fun x' hx' =>
    (lap_term_le (hH.pd j) hS0.le fun w hw => hK2 w (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hki j) (by positivity))
  have t3 := t2 x hx
  have t4 := t2 0 (by simp)
  rw [rep_pd hG hH h1 hGH hz x S j, rep_pd hG hH h1 hGH hz 0 S j]
  rw [abs_le] at t1 t3 t4 ⊢
  constructor <;> nlinarith [t1.1, t1.2, t3.1, t3.2, t4.1, t4.2]

/-! ## Step 3: the Laplacian is Hölder continuous at the centre -/

/-- The equation `div(a∇z) = r` as `a Δz + ∑ ∂_i z ∂_i a = r`. -/
theorem div_eq {a z : Pos d → ℝ} (ha : ContDiff ℝ ∞ a) (hz : ContDiff ℝ ∞ z) (x : Pos d) :
    ∑ i, pd i (fun y => a y * pd i z y) x = a x * lap z x + ∑ i, pd i z x * pd i a x := by
  rw [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => pd_mul ha (smooth_pd hz i) i x

theorem sum_pd_mul_le (z a : Pos d → ℝ) (x : Pos d) {C : ℝ} (hC : ‖fderiv ℝ a x‖ ≤ C) :
    |∑ i, pd i z x * pd i a x| ≤ C * N1 z x := by
  rw [N1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_pd_le a i x).trans hC) (abs_nonneg _)

theorem lipschitz_ball {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ x, ‖x‖ < 1 → ‖fderiv ℝ f x‖ ≤ C) {x : Pos d} (hx : ‖x‖ < 1) :
    |f x - f 0| ≤ C * ‖x‖ := by
  have h := (convex_ball (0 : Pos d) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (C := C) (x := 0) (y := x) (fun y _ => (hf.differentiable (by simp)) y)
    (fun y hy => hC y (by simpa using hy)) (by simp) (by simpa using hx)
  simpa using h

theorem norm_fderiv_pd_le {a : Pos d → ℝ} (ha : ContDiff ℝ ∞ a) (i : Fin d) (x : Pos d) :
    ‖fderiv ℝ (pd i a) x‖ ≤ ‖iteratedFDeriv ℝ 2 a x‖ := by
  have e1 : ‖iteratedFDeriv ℝ 2 a x‖ = ‖fderiv ℝ (fderiv ℝ a) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have h1 : DifferentiableAt ℝ (fderiv ℝ a) x :=
    ((ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const (eb i) x)).fderiv
  rw [e1, show pd i a = fun y => fderiv ℝ a y (eb i) from rfl, h]
  refine ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg (fderiv ℝ (fderiv ℝ a) x)) fun v => ?_
  have h2 : ‖fderiv ℝ (fderiv ℝ a) x v (eb i)‖ ≤ ‖fderiv ℝ (fderiv ℝ a) x‖ * ‖v‖ * ‖eb i‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  simpa using h2

/-- **The Laplacian is Hölder continuous at 0**, by the equation. -/
theorem holder_lap {b C₁ C₂ A K g : ℝ} (hb : 0 < b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hA : 0 ≤ A)
    (hK : 0 ≤ K) {a r z : Pos d → ℝ} (ha : ContDiff ℝ ∞ a) (hz : ContDiff ℝ ∞ z)
    (hab : ∀ x, ‖x‖ < 1 → b ≤ a x) (h1 : ∀ x, ‖x‖ < 1 → ‖fderiv ℝ a x‖ ≤ C₁)
    (h2 : ∀ x, ‖x‖ < 1 → ‖iteratedFDeriv ℝ 2 a x‖ ≤ C₂)
    (heq : ∀ x, ‖x‖ < 1 → ∑ i, pd i (fun y => a y * pd i z y) x = r x)
    (hr : ∀ x, ‖x‖ < 1 → |r x - r 0| ≤ g * √‖x‖) (hz1 : N1 z 0 ≤ K) (hz2 : |lap z 0| ≤ K)
    (hh : ∀ x : Pos d, ‖x‖ ≤ 1 / 16 → ∀ j, |pd j z x - pd j z 0| ≤ A * K * √‖x‖)
    {x : Pos d} (hx : ‖x‖ ≤ 1 / 16) :
    |lap z x - lap z 0| ≤ b⁻¹ * (g + (d * (C₁ * A + C₂) + C₁) * K) * √‖x‖ := by
  have hx1 : ‖x‖ < 1 := by linarith
  have h01 : ‖(0 : Pos d)‖ < 1 := by simp
  set s : ℝ := √‖x‖ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hxs : ‖x‖ ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [norm_nonneg x]
  have e1 := heq x hx1
  have e0 := heq 0 h01
  rw [div_eq ha hz] at e1 e0
  have d1 : |a x - a 0| ≤ C₁ * s :=
    (lipschitz_ball ha h1 hx1).trans (mul_le_mul_of_nonneg_left hxs hC₁)
  have d2 : ∀ i, |pd i a x - pd i a 0| ≤ C₂ * s := fun i =>
    (lipschitz_ball (smooth_pd ha i) (fun y hy => (norm_fderiv_pd_le ha i y).trans (h2 y hy))
      hx1).trans (mul_le_mul_of_nonneg_left hxs hC₂)
  have d3 : |∑ i, pd i z x * pd i a x - ∑ i, pd i z 0 * pd i a 0| ≤
      d * (C₁ * A + C₂) * K * s := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => (C₁ * A + C₂) * K * s) fun i _ => ?_).trans
        (le_of_eq (by simp; ring)))
    have e : pd i z x * pd i a x - pd i z 0 * pd i a 0 =
        (pd i z x - pd i z 0) * pd i a x + pd i z 0 * (pd i a x - pd i a 0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have u1 : |pd i z x - pd i z 0| * |pd i a x| ≤ (A * K * s) * C₁ :=
      mul_le_mul (hh x hx i) ((abs_pd_le a i x).trans (h1 x hx1)) (abs_nonneg _) (by positivity)
    have u2 : |pd i z 0| * |pd i a x - pd i a 0| ≤ K * (C₂ * s) :=
      mul_le_mul ((abs_pd_le_N1 z 0 i).trans hz1) (d2 i) (abs_nonneg _) hK
    linarith
  have d4 : |(a x - a 0) * lap z 0| ≤ C₁ * s * K := by
    rw [abs_mul]; exact mul_le_mul d1 hz2 (abs_nonneg _) (by positivity)
  have key : a x * (lap z x - lap z 0) = (r x - r 0) -
      (∑ i, pd i z x * pd i a x - ∑ i, pd i z 0 * pd i a 0) - (a x - a 0) * lap z 0 := by
    rw [← e1, ← e0]; ring
  have h3 : a x * |lap z x - lap z 0| ≤ (g + (d * (C₁ * A + C₂) + C₁) * K) * s := by
    have hax : 0 < a x := hb.trans_le (hab x hx1)
    rw [← abs_of_pos hax, ← abs_mul, key]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (hr x hx1) d3)) d4).trans (le_of_eq (by ring)))
  have h4 : b * |lap z x - lap z 0| ≤ (g + (d * (C₁ * A + C₂) + C₁) * K) * s :=
    (mul_le_mul_of_nonneg_right (hab x hx1) (abs_nonneg _)).trans h3
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hb]
  linarith

/-! ## Step 4: the second derivatives at the centre -/

/-- `s² ∫ ∂_j∂_i F(sy) H(y) dy = ∫ (F(sy)-F(0)) ∂_i∂_j H(y) dy`. -/
theorem ibp_twice {H F : Pos d → ℝ} (hH : Ker H) (hF : ContDiff ℝ ∞ F) (s : ℝ) (i j : Fin d) :
    s * (s * ∫ y, pd j (pd i F) (0 + s • y) * H y) =
      ∫ y, (F (0 + s • y) - F 0) * pd i (pd j H) y := by
  have h1 := ibp hH (smooth_pd hF i) 0 s j
  have h2 := ibp (hH.pd j) hF 0 s i
  simp only [mul_assoc, integral_const_mul] at h1 h2
  have i1 : Integrable fun y => F (0 + s • y) * pd i (pd j H) y :=
    ((hH.pd j).pd i).integrable_mul (hF.continuous.comp (by fun_prop))
  have i2 : Integrable fun y => F 0 * pd i (pd j H) y :=
    ((hH.pd j).pd i).integrable.const_mul _
  simp only [sub_mul]
  rw [integral_sub i1 i2, integral_const_mul, (hH.pd j).integral_pd i, h1]
  linarith

/-- **The second derivatives at the centre.** -/
theorem hess_est (hd : 1 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Pos d → ℝ, ContDiff ℝ ∞ z →
    ∀ K L : ℝ, 0 ≤ K → 0 ≤ L → (∀ x, ‖x‖ ≤ 1 / 2 → N1 z x ≤ K) →
    (∀ x : Pos d, ‖x‖ ≤ 1 / 16 → |lap z x - lap z 0| ≤ L * √‖x‖) →
    ∀ i j, |pd j (pd i z) 0| ≤ A * (K + L) := by
  obtain ⟨G, H, hG, hH, h1, hGH⟩ := exists_ker (d := d) hd
  set k₁ : ℝ := ∑ j, ∫ y, |pd j G y| with hk₁
  have hk₁j : ∀ j, ∫ y, |pd j G y| ≤ k₁ := fun j =>
    Finset.single_le_sum (f := fun j => ∫ y, |pd j G y|)
      (fun j _ => integral_nonneg fun y => abs_nonneg _) (Finset.mem_univ j)
  have hk₁0 : 0 ≤ k₁ := Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  set k₂ : ℝ := ∑ i, ∑ j, ∫ y, |pd i (pd j H) y| with hk₂
  have hk₂0' : ∀ i, 0 ≤ ∑ j, ∫ y, |pd i (pd j H) y| := fun i =>
    Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  have hk₂j : ∀ i j, ∫ y, |pd i (pd j H) y| ≤ k₂ := fun i j =>
    (Finset.single_le_sum (f := fun j => ∫ y, |pd i (pd j H) y|)
      (fun j _ => integral_nonneg fun y => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∫ y, |pd i (pd j H) y|)
        (fun i _ => hk₂0' i) (Finset.mem_univ i))
  have hk₂0 : 0 ≤ k₂ := Finset.sum_nonneg fun i _ => hk₂0' i
  set J : ℝ := ∫ s in (0 : ℝ)..(1 / 16), s ^ (-(1 / 2) : ℝ) with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
    Real.rpow_nonneg hs.1 _
  refine ⟨16 * k₁ + k₂ * J, by positivity, ?_⟩
  intro z hz K L hK0 hL0 hK hL i j
  set S : ℝ := 1 / 16 with hS
  have t1 : |∫ y, pd j (pd i z) (0 + S • y) * G y| ≤ 16 * (K * k₁) := by
    have h2 := ibp hG (smooth_pd hz i) 0 S j
    simp only [mul_assoc, integral_const_mul] at h2
    have h3 : |∫ y, pd i z (0 + S • y) * pd j G y| ≤ K * ∫ y, |pd j G y| :=
      (hG.pd j).bound fun y hy => (abs_pd_le_N1 z _ i).trans (hK _ (by
        rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < S)]
        rw [hS]; linarith))
    have h4 : |S * ∫ y, pd j (pd i z) (0 + S • y) * G y| ≤ K * k₁ := by
      rw [h2, abs_neg]; exact h3.trans (mul_le_mul_of_nonneg_left (hk₁j j) hK0)
    rw [abs_mul, abs_of_pos (by norm_num : 0 < S), hS] at h4
    linarith
  have hlap : lap (pd j (pd i z)) = pd j (pd i (lap z)) := by
    have h5 : lap (pd i z) = pd i (lap z) := funext fun x => lap_pd hz i x
    funext x
    rw [lap_pd (smooth_pd hz i) j, h5]
  have t2 : |∫ s in (0 : ℝ)..S, s * ∫ y, lap (pd j (pd i z)) (0 + s • y) * H y| ≤
      L * k₂ * J := by
    rw [hJ, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (.of_forall fun s hs => ?_)
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 / 16 := hs.2
    have h6 : |∫ y, (lap z (0 + s • y) - lap z 0) * pd i (pd j H) y| ≤
        (L * √s) * ∫ y, |pd i (pd j H) y| := by
      refine ((hH.pd j).pd i).bound fun y hy => ?_
      have h7 : ‖0 + s • y‖ ≤ s := by
        rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]; nlinarith
      exact (hL _ (h7.trans hs1)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h7) hL0)
    rw [← ibp_twice hH (smooth_lap hz) s i j, abs_mul, abs_of_pos hs0, ← hlap] at h6
    have h8 : s * |s * ∫ y, lap (pd j (pd i z)) (0 + s • y) * H y| ≤ L * √s * k₂ :=
      h6.trans (mul_le_mul_of_nonneg_left (hk₂j i j) (by positivity))
    have hq : 0 < √s := Real.sqrt_pos.2 hs0
    have hqq : √s * √s = s := Real.mul_self_sqrt hs0.le
    rw [Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, ← div_eq_mul_inv,
      le_div_iff₀ hq]
    refine le_of_mul_le_mul_left ?_ hq
    calc √s * (|s * ∫ y, lap (pd j (pd i z)) (0 + s • y) * H y| * √s)
        = (√s * √s) * |s * ∫ y, lap (pd j (pd i z)) (0 + s • y) * H y| := by ring
      _ ≤ L * √s * k₂ := by rw [hqq]; exact h8
      _ = √s * (L * k₂) := by ring
  rw [rep hG hH h1 hGH (smooth_pd (smooth_pd hz i) j) 0 S]
  refine (abs_sub _ _).trans ((add_le_add t1 t2).trans ?_)
  have h9 : 0 ≤ k₁ * L := by positivity
  have h10 : 0 ≤ k₂ * J * K := by positivity
  nlinarith

/-- The norm of the second derivative by the coefficients. -/
theorem norm_iteratedFDeriv_two_le {z : Pos d → ℝ} (hz : ContDiff ℝ ∞ z) (x : Pos d) :
    ‖iteratedFDeriv ℝ 2 z x‖ ≤ ∑ j, ∑ i, |pd j (pd i z) x| := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  refine (norm_le_sum_norm _).trans (Finset.sum_le_sum fun j _ =>
    (norm_le_sum_norm _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [pd_pd z hz, Real.norm_eq_abs]

theorem abs_sub_le_of_holder {r : Pos d → ℝ} {G₁ : ℝ≥0}
    (h : HolderOnWith G₁ (1 / 2) r (Metric.ball 0 1)) {x : Pos d} (hx : ‖x‖ < 1) :
    |r x - r 0| ≤ G₁ * √‖x‖ := by
  have h1 := h.edist_le (x := x) (y := 0) (by simpa using hx) (by simp)
  rw [edist_dist, edist_dist, dist_zero_right, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [Real.sqrt_eq_rpow]
  simpa using h1

end F2

open F2

/-- **Interior estimate at the centre of the unit ball** for `div(a∇z) = r`. -/
theorem interior_C2 (hd : 1 ≤ d) (C : ℕ → ℝ) {b : ℝ} (hb : 0 < b) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ a r z : Pos d → ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ r → ContDiff ℝ ∞ z →
    (∀ x, ‖x‖ < 1 → b ≤ a x) → (∀ n x, ‖x‖ < 1 → ‖iteratedFDeriv ℝ n a x‖ ≤ C n) →
    (∀ x, ‖x‖ < 1 → ∑ i, pd i (fun y => a y * pd i z y) x = r x) →
    ∀ (G₀ : ℝ) (G₁ : ℝ≥0), (∀ x, ‖x‖ < 1 → |r x| ≤ G₀) →
      HolderOnWith G₁ (1 / 2) r (Metric.ball 0 1) →
      ‖fderiv ℝ z 0‖ + ‖iteratedFDeriv ℝ 2 z 0‖ ≤
        A * (√(∫ x in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ z x‖ ^ 2) + G₀ + G₁) := by
  set C₁ : ℝ := |C 1| with hC₁
  set C₂ : ℝ := |C 2| with hC₂
  have hC₁0 : 0 ≤ C₁ := abs_nonneg _
  have hC₂0 : 0 ≤ C₂ := abs_nonneg _
  set c : ℝ := b⁻¹ * (1 + C₁) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨A₁, hA₁0, hA₁⟩ := sup_est (d := d) hd hc0
  obtain ⟨A₂, hA₂0, hA₂⟩ := holder_pd (d := d) hd
  obtain ⟨A₃, hA₃0, hA₃⟩ := hess_est (d := d) hd
  set v : ℝ := √(volume.real (Metric.ball (0 : Pos d) 1)) with hv
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  set k : ℝ := (1 + c) * (1 + A₁ * (v + 1)) with hk
  have hk0 : 0 ≤ k := by positivity
  set m : ℝ := b⁻¹ * (1 + (d * (C₁ * A₂ + C₂) + C₁) * k) with hm
  have hm0 : 0 ≤ m := by positivity
  refine ⟨k + d * (d * (A₃ * (k + m))), by positivity, ?_⟩
  intro a r z ha hr hz hab haC heq G₀ G₁ hG₀ hG₁
  set I : ℝ := √(∫ x in Metric.ball (0 : Pos d) 1, ‖fderiv ℝ z x‖ ^ 2) with hI
  have hI0 : 0 ≤ I := Real.sqrt_nonneg _
  have hG₀0 : 0 ≤ G₀ := (abs_nonneg _).trans (hG₀ 0 (by simp))
  have hG₁0 : (0 : ℝ) ≤ G₁ := G₁.2
  set N : ℝ := I + G₀ + G₁ with hN
  have hN0 : 0 ≤ N := by positivity
  have h1 : ∀ x : Pos d, ‖x‖ < 1 → ‖fderiv ℝ a x‖ ≤ C₁ := fun x hx => by
    rw [← norm_iteratedFDeriv_one]; exact (haC 1 x hx).trans (le_abs_self _)
  have h2 : ∀ x : Pos d, ‖x‖ < 1 → ‖iteratedFDeriv ℝ 2 a x‖ ≤ C₂ := fun x hx =>
    (haC 2 x hx).trans (le_abs_self _)
  -- `|Δz| ≤ c (G₀ + |∇z|)`
  have h3 : ∀ x : Pos d, ‖x‖ < 1 → |lap z x| ≤ c * (G₀ + N1 z x) := fun x hx => by
    have e := heq x hx
    rw [div_eq ha hz] at e
    have hax : b ≤ a x := hab x hx
    have e2 : a x * lap z x = r x - ∑ i, pd i z x * pd i a x := by linarith
    have e3 : a x * |lap z x| ≤ G₀ + C₁ * N1 z x := by
      have hax' : 0 < a x := hb.trans_le hax
      rw [← abs_of_pos hax', ← abs_mul, e2]
      exact (abs_sub _ _).trans (add_le_add (hG₀ x hx) (sum_pd_mul_le z a x (h1 x hx)))
    have e4 : b * |lap z x| ≤ G₀ + C₁ * N1 z x :=
      (mul_le_mul_of_nonneg_right hax (abs_nonneg _)).trans e3
    rw [hc, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hb]
    have e5 := N1_nonneg z x
    nlinarith [mul_nonneg hC₁0 hG₀0]
  have h4 : ∀ x : Pos d, ‖x‖ ≤ 1 / 2 → N1 z x ≤ A₁ * (v + 1) * N := fun x hx => by
    refine (hA₁ z hz G₀ hG₀0 h3 x hx).trans ?_
    have e := integral_norm_le (hz.of_le (by simp))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA₁0
    rw [hN]
    nlinarith [mul_nonneg hv0 hG₀0, mul_nonneg hv0 hG₁0]
  have hkN1 : A₁ * (v + 1) * N ≤ k * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN0
    have : 0 ≤ c * (1 + A₁ * (v + 1)) := by positivity
    rw [hk]; linarith
  have h5 : ∀ x : Pos d, ‖x‖ ≤ 1 / 2 → N1 z x ≤ k * N := fun x hx => (h4 x hx).trans hkN1
  have h6 : ∀ x : Pos d, ‖x‖ ≤ 1 / 2 → |lap z x| ≤ k * N := fun x hx => by
    refine (h3 x (by linarith)).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (show G₀ ≤ N by linarith) (h4 x hx)) hc0).trans ?_)
    have : 0 ≤ (1 + A₁ * (v + 1)) * N := by positivity
    rw [hk]; nlinarith
  have hkN0 : 0 ≤ k * N := by positivity
  have h7 := hA₂ z hz (k * N) hkN0 h5 h6
  have h8 : ∀ x : Pos d, ‖x‖ ≤ 1 / 16 → |lap z x - lap z 0| ≤ m * N * √‖x‖ := fun x hx => by
    refine (holder_lap hb hC₁0 hC₂0 hA₂0 hkN0 ha hz hab h1 h2 heq
      (fun y hy => abs_sub_le_of_holder hG₁ hy) (h5 0 (by simp)) (h6 0 (by simp)) h7 hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have e1 : (G₁ : ℝ) ≤ N := by linarith
    have e2 : m * N = b⁻¹ * (N + (d * (C₁ * A₂ + C₂) + C₁) * (k * N)) := by rw [hm]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hb.le)
  have h9 := hA₃ z hz (k * N) (m * N) hkN0 (by positivity) h5 h8
  have h10 : ‖iteratedFDeriv ℝ 2 z 0‖ ≤ d * (d * (A₃ * (k * N + m * N))) := by
    refine (norm_iteratedFDeriv_two_le hz 0).trans ((Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => h9 i j).trans (le_of_eq (by simp)))
  have h11 : ‖fderiv ℝ z 0‖ ≤ k * N := (norm_fderiv_le_N1 z 0).trans (h5 0 (by simp))
  refine (add_le_add h11 h10).trans (le_of_eq (by ring))

end NextOrder.OneTheorem.Upper
