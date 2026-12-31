import Results.Wall.PairLower.Regions

/-! The two sides of the Carleman inequality for `θu`, at one value of `s`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.PL

variable {ρ R C₁ K₀ ε s δ B Bl τ : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The cut-off `θ₁(|x|/s) θ₂(q)` of 11.4. -/
def theta (ρ s δ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ := cutC th1 (th2 δ) ρ s (3 * δ / 4)

/-- The exponential of the weight where `q ≥ a`. -/
theorem exp_phi_le (hτ : 0 ≤ τ) {z : Pos (n + 2)} {a : ℝ} (a0 : 0 < a) (h1 : a ≤ qq ρ z)
    (h2 : qq ρ z ≤ 1) :
    Real.exp (2 * τ * phi ρ z) ≤ Real.exp (2 * τ * (-Real.log a + a)) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (phi_anti a0 h1 h2) (by positivity))

/-- Where `θ` is not zero. -/
theorem theta_ne (hρ : 0 < ρ) (s0 : 0 < s) (δ0 : 0 < δ)
    (H : CutHyp th1 (th2 δ) B ρ s (3 * δ / 4)) {z : Pos (n + 2)} (h : theta ρ s δ z ≠ 0) :
    s < ‖z 0‖ ∧ ‖z 0‖ < 3 * δ / 4 * ell ρ z ∧ 0 < ell ρ z ∧ ‖z 0‖ ≤ 3 * δ / 4 := by
  obtain ⟨-, b⟩ := cut_ne H h
  have hl : 0 < ell ρ z := by
    by_contra hl
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 * δ / 4 by positivity) (le_of_not_gt hl)
    linarith [norm_nonneg (z 0)]
  have hl1 := (Wts.ell_pos_facts hρ z hl).1
  refine ⟨?_, b, hl, b.le.trans (mul_le_of_le_one_right (by positivity) hl1)⟩
  by_contra hs'
  refine h ?_
  rw [theta, cutC, th1_zero (by rw [div_le_one s0]; exact le_of_not_gt hs'), zero_mul]

/-- The range of `q` for `s ≤ |x| ≤ (3δ/4) ℓ`. -/
theorem q_range (hρ : 0 < ρ) (s0 : 0 < s) (δ1 : δ ≤ 1) {z : Pos (n + 2)} (hl : 0 < ell ρ z)
    (a1 : s ≤ ‖z 0‖) (a2 : ‖z 0‖ ≤ 3 * δ / 4 * ell ρ z) : s ≤ qq ρ z ∧ qq ρ z ≤ 1 := by
  have hl1 := (Wts.ell_pos_facts hρ z hl).1
  constructor
  · rw [qq, le_div_iff₀ hl]
    exact (mul_le_of_le_one_right s0.le hl1).trans a1
  · rw [qq, div_le_one hl]
    exact a2.trans (mul_le_of_le_one_left hl.le (by linarith))

/-- The bound of the right side at one point. -/
theorem point_le (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) (hR : 6 * ρ ≤ R) (s0 : 0 < s)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (τ0 : 0 ≤ τ) (H : CutHyp th1 (th2 δ) B ρ s (3 * δ / 4))
    (h4 : ∀ t : ℝ, 4 < t → deriv th1 t = 0 ∧ deriv (deriv th1) t = 0) (E : EllB ρ Bl)
    (hJ : ∀ z : Pos (n + 2), theta ρ s δ z ≠ 0 → z ∈ pairJ ρ n) (l : Lab r n)
    (z : Pos (n + 2)) :
    Real.exp (2 * τ * phi ρ z) * ‖z 0‖ ^ 2
        * ‖(theta ρ s δ z : ℂ) * A.f l z - comm A (theta ρ s δ) l z‖ ^ 2
      ≤ 2 * Real.exp (2 * τ * (-Real.log s + s))
          * (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z
        + 2 * kk B Bl * Real.exp (2 * τ * (-Real.log s + s))
          * (regI ρ s δ n).indicator
              (fun z => dens A l z + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) z
        + 2 * kk B Bl * Real.exp (2 * τ * (-Real.log (δ / 2) + δ / 2))
          * (regO ρ s δ n).indicator
              (fun z => dens A l z + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) z := by
  have KK0 : 0 ≤ kk B Bl := by
    have h1 : 0 ≤ kc B := by
      have := H.B0; have := sq_nonneg B; unfold kc; linarith
    have := E.nonneg
    unfold kk
    positivity
  set Es : ℝ := Real.exp (2 * τ * (-Real.log s + s)) with hEs
  set Ed : ℝ := Real.exp (2 * τ * (-Real.log (δ / 2) + δ / 2)) with hEd
  set F : Pos (n + 2) → ℝ := fun z => dens A l z + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 with hF
  have Es0 : 0 < Es := Real.exp_pos _
  have Ed0 : 0 < Ed := Real.exp_pos _
  have F0 : ∀ z, 0 ≤ F z := fun z =>
    add_nonneg (dens_nonneg A l z) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  set e : ℝ := Real.exp (2 * τ * phi ρ z) with he
  have e0 : 0 < e := Real.exp_pos _
  set cm : ℂ := comm A (theta ρ s δ) l z with hcm
  have tri : ‖(theta ρ s δ z : ℂ) * A.f l z - cm‖ ^ 2
      ≤ 2 * (theta ρ s δ z ^ 2 * ‖A.f l z‖ ^ 2) + 2 * ‖cm‖ ^ 2 := by
    have h := norm_sub_le ((theta ρ s δ z : ℂ) * A.f l z) cm
    rw [norm_mul, Complex.norm_real] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    have : (‖theta ρ s δ z‖ * ‖A.f l z‖) ^ 2 = theta ρ s δ z ^ 2 * ‖A.f l z‖ ^ 2 := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
    have := add_sq_le (a := ‖theta ρ s δ z‖ * ‖A.f l z‖) (b := ‖cm‖)
    linarith
  have t1 : e * ‖z 0‖ ^ 2 * (2 * (theta ρ s δ z ^ 2 * ‖A.f l z‖ ^ 2))
      ≤ 2 * Es * (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z := by
    by_cases h0 : theta ρ s δ z = 0
    · rw [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    obtain ⟨b1, b2, hl, b3⟩ := theta_ne hρ s0 δ0 H h0
    rw [Set.indicator_of_mem (hJ z h0)]
    obtain ⟨q1, q2⟩ := q_range hρ s0 δ1 hl b1.le b2.le
    have ee : e ≤ Es := exp_phi_le τ0 s0 q1 q2
    have r2 : ‖z 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    have t2 : theta ρ s δ z ^ 2 ≤ 1 := pow_le_one₀ (cut_nn H) (cut_le H)
    have a1 : e * ‖z 0‖ ^ 2 ≤ Es := (mul_le_of_le_one_right e0.le r2).trans ee
    have a2 : theta ρ s δ z ^ 2 * ‖A.f l z‖ ^ 2 ≤ ‖A.f l z‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) t2
    have := mul_le_mul a1 (mul_le_mul_of_nonneg_left a2 (zero_le_two (α := ℝ)))
      (by positivity) Es0.le
    linarith
  have t2 : e * ‖z 0‖ ^ 2 * (2 * ‖cm‖ ^ 2)
      ≤ 2 * kk B Bl * Es * (regI ρ s δ n).indicator F z
        + 2 * kk B Bl * Ed * (regO ρ s δ n).indicator F z := by
    have i1 : 0 ≤ 2 * kk B Bl * Es * (regI ρ s δ n).indicator F z :=
      mul_nonneg (mul_nonneg (by positivity) Es0.le)
        (Set.indicator_nonneg (fun _ _ => F0 _) _)
    have i2 : 0 ≤ 2 * kk B Bl * Ed * (regO ρ s δ n).indicator F z :=
      mul_nonneg (mul_nonneg (by positivity) Ed0.le)
        (Set.indicator_nonneg (fun _ _ => F0 _) _)
    have inT : s ≤ ‖z 0‖ → ‖z 0‖ ≤ 3 * δ / 4 * ell ρ z →
        e * ‖z 0‖ ^ 2 * (2 * ‖cm‖ ^ 2) ≤ 2 * e * (kk B Bl * F z) := by
      intro a1 a2
      have c : rad z ^ 2 * ‖cm‖ ^ 2 ≤ kk B Bl * F z :=
        comm_le A hR H h4 E l (z := z) ⟨by linarith, a2⟩
      have := mul_le_mul_of_nonneg_left c (show 0 ≤ 2 * e by positivity)
      refine le_trans (le_of_eq ?_) this
      change _ = 2 * e * (‖z 0‖ ^ 2 * ‖cm‖ ^ 2)
      ring
    by_cases hzI : z ∈ regI ρ s δ n
    · obtain ⟨hl, a1, -, a3⟩ := id hzI
      obtain ⟨q1, q2⟩ := q_range hρ s0 δ1 hl a1 a3
      have ee : e ≤ Es := exp_phi_le τ0 s0 q1 q2
      refine (inT a1 a3).trans (le_trans ?_ (le_add_of_nonneg_right i2))
      rw [Set.indicator_of_mem hzI]
      have := mul_le_mul_of_nonneg_right ee (mul_nonneg KK0 (F0 z))
      linarith
    by_cases hzO : z ∈ regO ρ s δ n
    · obtain ⟨hl, a1, a2, a3⟩ := id hzO
      obtain ⟨-, q2⟩ := q_range hρ s0 δ1 hl a1 a3
      have q1 : δ / 2 ≤ qq ρ z := by
        rw [qq, le_div_iff₀ hl]; exact a2
      have ee : e ≤ Ed := exp_phi_le τ0 (by positivity) q1 q2
      refine (inT a1 a3).trans (le_trans ?_ (le_add_of_nonneg_left i1))
      rw [Set.indicator_of_mem hzO]
      have := mul_le_mul_of_nonneg_right ee (mul_nonneg KK0 (F0 z))
      linarith
    have c0' : cm = 0 := theta_comm_zero A s0 δ0 H l z hzI hzO
    rw [c0', norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact add_nonneg i1 i2
  refine (mul_le_mul_of_nonneg_left tri (mul_nonneg e0.le (sq_nonneg _))).trans ?_
  rw [mul_add]
  exact (add_le_add t1 t2).trans (le_of_eq (by ring))

/-- **The right side.** -/
theorem rhs_le (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) (hR : 6 * ρ ≤ R) (s0 : 0 < s)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (τ0 : 0 ≤ τ) (H : CutHyp th1 (th2 δ) B ρ s (3 * δ / 4))
    (h4 : ∀ t : ℝ, 4 < t → deriv th1 t = 0 ∧ deriv (deriv th1) t = 0) (E : EllB ρ Bl)
    (hJ : ∀ z : Pos (n + 2), theta ρ s δ z ≠ 0 → z ∈ pairJ ρ n) (mJ : MeasurableSet (pairJ ρ n))
    (l : Lab r n) (P : Pos (n + 2) → ℂ)
    (hP : ∀ᵐ z, P z = (theta ρ s δ z : ℂ) * A.f l z - comm A (theta ρ s δ) l z)
    (iI : IntegrableOn (fun z => ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) (regI ρ s δ n))
    (iO : IntegrableOn (fun z => ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) (regO ρ s δ n)) :
    (∫ z, Real.exp (2 * τ * phi ρ z) * ‖z 0‖ ^ 2 * ‖P z‖ ^ 2)
      ≤ 2 * Real.exp (2 * τ * (-Real.log s + s)) * (∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2)
        + 2 * kk B Bl * Real.exp (2 * τ * (-Real.log s + s))
          * ((∫ z in regI ρ s δ n, dens A l z)
              + ∫ z in regI ρ s δ n, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2)
        + 2 * kk B Bl * Real.exp (2 * τ * (-Real.log (δ / 2) + δ / 2))
          * ((∫ z in regO ρ s δ n, dens A l z)
              + ∫ z in regO ρ s δ n, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) := by
  set Es : ℝ := Real.exp (2 * τ * (-Real.log s + s)) with hEs
  set Ed : ℝ := Real.exp (2 * τ * (-Real.log (δ / 2) + δ / 2)) with hEd
  set F : Pos (n + 2) → ℝ := fun z => dens A l z + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 with hF
  have mI : MeasurableSet (regI ρ s δ n) := meas_regI hρ s δ
  have mO : MeasurableSet (regO ρ s δ n) := meas_regO hρ s δ
  have iF : IntegrableOn F (regI ρ s δ n) := Integrable.add (int_dens A l).integrableOn iI
  have iG : IntegrableOn F (regO ρ s δ n) := Integrable.add (int_dens A l).integrableOn iO
  have j1 : Integrable fun z => 2 * Es * (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z :=
    ((int_sq (A.f_memLp l)).indicator mJ).const_mul _
  have j2 : Integrable fun z => 2 * kk B Bl * Es * (regI ρ s δ n).indicator F z :=
    (iF.integrable_indicator mI).const_mul _
  have j3 : Integrable fun z => 2 * kk B Bl * Ed * (regO ρ s δ n).indicator F z :=
    (iG.integrable_indicator mO).const_mul _
  have j12 : Integrable fun z => 2 * Es * (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z
      + 2 * kk B Bl * Es * (regI ρ s δ n).indicator F z := Integrable.add j1 j2
  have ig : Integrable fun z => 2 * Es * (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z
      + 2 * kk B Bl * Es * (regI ρ s δ n).indicator F z
      + 2 * kk B Bl * Ed * (regO ρ s δ n).indicator F z := Integrable.add j12 j3
  have eg : (∫ z, (2 * Es * (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z
        + 2 * kk B Bl * Es * (regI ρ s δ n).indicator F z
        + 2 * kk B Bl * Ed * (regO ρ s δ n).indicator F z))
      = 2 * Es * (∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2)
        + 2 * kk B Bl * Es * ((∫ z in regI ρ s δ n, dens A l z)
              + ∫ z in regI ρ s δ n, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2)
        + 2 * kk B Bl * Ed * ((∫ z in regO ρ s δ n, dens A l z)
              + ∫ z in regO ρ s δ n, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) := by
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_indicator mJ, integral_indicator mI, integral_indicator mO]
    have a1 : (∫ z in regI ρ s δ n, F z) = (∫ z in regI ρ s δ n, dens A l z)
        + ∫ z in regI ρ s δ n, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 :=
      integral_add (int_dens A l).integrableOn iI
    have a2 : (∫ z in regO ρ s δ n, F z) = (∫ z in regO ρ s δ n, dens A l z)
        + ∫ z in regO ρ s δ n, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 :=
      integral_add (int_dens A l).integrableOn iO
    rw [a1, a2]
  rw [← eg]
  refine integral_mono_of_nonneg (ae_of_all _ fun z =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)) ig ?_
  filter_upwards [hP] with z hz
  rw [hz]
  exact point_le A hρ hR s0 δ0 δ1 τ0 H h4 E hJ l z

/-- **The left side**: on the event of an isolated pair the cut-off is one. -/
theorem lhs_le (hρ : 0 < ρ) (s0 : 0 < s) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (τ0 : 0 ≤ τ)
    (sd : s ≤ δ / 400) (H : CutHyp th1 (th2 δ) B ρ s (3 * δ / 4)) (l : Lab r n)
    (hu : MemLp (u l) 2 volume) (W : Pos (n + 2) → ℂ) (hW : MemLp W 2 volume)
    (Wu : ∀ z, W z = (theta ρ s δ z : ℂ) * u l z) :
    Real.exp (2 * τ * (-Real.log (δ / 2) + δ / 2)) / (δ / 100)
        * (∫ z in isolated ρ (δ / 100) n, ‖u l z‖ ^ 2)
      ≤ ∫ z, qq ρ z * Real.exp (2 * τ * phi ρ z) / ‖z 0‖ ^ 2 * ‖W z‖ ^ 2 := by
  set Es : ℝ := Real.exp (2 * τ * (-Real.log s + s)) with hEs
  set Ed : ℝ := Real.exp (2 * τ * (-Real.log (δ / 2) + δ / 2)) with hEd
  have Es0 : 0 < Es := Real.exp_pos _
  have s2 : 0 < s ^ 2 := pow_pos s0 2
  have mx : Measurable fun z : Pos (n + 2) => ‖z 0‖ := (measurable_pi_apply 0).norm
  have ml : Measurable fun z : Pos (n + 2) => ell ρ z := (Wts.ell_cd hρ).continuous.measurable
  set h : Pos (n + 2) → ℝ := fun z =>
    qq ρ z * Real.exp (2 * τ * phi ρ z) / ‖z 0‖ ^ 2 * ‖W z‖ ^ 2 with hh
  have mq : Measurable fun z : Pos (n + 2) => qq ρ z := mx.div ml
  have mh : AEStronglyMeasurable h volume := by
    have mphi : Measurable fun z : Pos (n + 2) => phi ρ z :=
      (Real.measurable_log.comp mq).neg.add mq
    have a1 : Measurable fun z : Pos (n + 2) =>
        qq ρ z * Real.exp (2 * τ * phi ρ z) / ‖z 0‖ ^ 2 :=
      (mq.mul (Real.measurable_exp.comp (mphi.const_mul _))).div (mx.pow_const 2)
    exact a1.aestronglyMeasurable.mul (hW.aestronglyMeasurable.norm.pow 2)
  have hb : ∀ z, 0 ≤ h z ∧ h z ≤ Es / s ^ 2 * ‖W z‖ ^ 2 := by
    intro z
    by_cases h0 : W z = 0
    · simp [hh, h0]
    have t0 : theta ρ s δ z ≠ 0 := fun t => h0 (by rw [Wu, t]; simp)
    obtain ⟨b1, b2, hl, -⟩ := theta_ne hρ s0 δ0 H t0
    obtain ⟨q1, q2⟩ := q_range hρ s0 δ1 hl b1.le b2.le
    have q0 : 0 ≤ qq ρ z := s0.le.trans q1
    have ee : Real.exp (2 * τ * phi ρ z) ≤ Es := exp_phi_le τ0 s0 q1 q2
    refine ⟨mul_nonneg (div_nonneg (mul_nonneg q0 (Real.exp_pos _).le) (sq_nonneg _))
      (sq_nonneg _), mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    have r2 : s ^ 2 ≤ ‖z 0‖ ^ 2 := pow_le_pow_left₀ s0.le b1.le 2
    refine div_le_div₀ Es0.le ?_ s2 r2
    exact (mul_le_of_le_one_left (Real.exp_pos _).le q2).trans ee
  have ih : Integrable h := by
    refine Integrable.mono' ((int_sq hW).const_mul (Es / s ^ 2)) mh (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hb z).1]
    exact (hb z).2
  have miso : MeasurableSet (isolated ρ (δ / 100) n) := by
    have a : MeasurableSet {z : Pos (n + 2) | ‖z 1‖ < ρ} :=
      measurableSet_lt (measurable_pi_apply 1).norm measurable_const
    have b : MeasurableSet {z : Pos (n + 2) | δ / 100 / 2 < ‖z 0‖} :=
      measurableSet_lt measurable_const mx
    have c : MeasurableSet {z : Pos (n + 2) | ‖z 0‖ < δ / 100} :=
      measurableSet_lt mx measurable_const
    have d : MeasurableSet {z : Pos (n + 2) | ∀ i, 6 * ρ ≤ ‖spec z i‖} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i.succ.succ).norm
    exact a.inter (b.inter (c.inter d))
  refine le_trans ?_ (setIntegral_le_integral (s := isolated ρ (δ / 100) n) ih
    (ae_of_all _ fun z => (hb z).1))
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((int_sq hu).const_mul _).integrableOn
    ih.integrableOn miso fun z hz => ?_
  obtain ⟨hc, x1, x2, hy⟩ := hz
  have x0 : 0 < ‖z 0‖ := lt_trans (by positivity) x1
  have hl : ell ρ z = 1 := by
    have a : chi0 ρ (z 1) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
      have := pow_le_pow_left₀ (norm_nonneg _) hc.le 2
      linarith
    have b : ∀ i, chi ρ (spec z i) = 0 := fun i => Wts.chi_zero hρ (hy i)
    unfold ell
    rw [a, Finset.sum_eq_zero fun i _ => b i]; ring
  have q : qq ρ z = ‖z 0‖ := by rw [qq, hl, div_one]
  have t : theta ρ s δ z = 1 := by
    have hU : z ∈ Uset ρ s (3 * δ / 4) n :=
      T_sub_U H ⟨by linarith, by rw [hl, mul_one]; linarith⟩
    rw [theta, cut_eq_U H hU, cutF0]
    have t1 : th1 (rad z / s) = 1 := by
      refine th1_one ?_
      rw [le_div_iff₀ s0]
      change 2 * s ≤ ‖z 0‖
      linarith
    have t2 : th2 δ (qr ρ z) = 1 := by
      refine th2_one δ0 ?_
      rw [qr, hl, inv_one, mul_one]
      change ‖z 0‖ ≤ δ / 2
      linarith
    rw [t1, t2, one_mul]
  have Wz : W z = u l z := by
    rw [Wu, t]; simp
  have ee : Ed ≤ Real.exp (2 * τ * phi ρ z) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold phi
    rw [q]
    exact phi_anti x0 (by linarith) (by linarith)
  simp only [q, Wz]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have e : ‖z 0‖ * Real.exp (2 * τ * phi ρ z) / ‖z 0‖ ^ 2
      = Real.exp (2 * τ * phi ρ z) / ‖z 0‖ := by
    field_simp
  rw [e]
  exact div_le_div₀ (Real.exp_pos _).le ee x0 x2.le

end Results.Wall.PL
