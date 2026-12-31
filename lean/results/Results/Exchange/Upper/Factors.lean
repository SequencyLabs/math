import Results.Exchange.Upper.Lap
import Results.Exchange.Calculus
import Results.Exchange.Residence

/-! The step `σ`, the residence function, and the jets of one-electron functions. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Up

variable {n : ℕ}

/-! ### `C²` from two derivatives -/

/-- Second-order smoothness from a derivative that is differentiable. -/
theorem contDiffAt_two {f f1 f2 : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h1 : ∀ x ∈ s, HasDerivAt f (f1 x) x) (h2 : ∀ x ∈ s, HasDerivAt f1 (f2 x) x)
    (hc : ContinuousOn f2 s) {x : ℝ} (hx : x ∈ s) : ContDiffAt ℝ 2 f x := by
  have c1 : ContDiffOn ℝ 1 f1 s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun y hy => (h2 y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr fun y hy => (h2 y hy).deriv
  have c2 : ContDiffOn ℝ 2 f s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun y hy => (h1 y hy).differentiableAt.differentiableWithinAt, by simp,
      c1.congr fun y hy => (h1 y hy).deriv⟩
  exact c2.contDiffAt (hs.mem_nhds hx)

/-! ### The step `σ` -/

/-- The polynomial of the step. -/
def spoly (t : ℝ) : ℝ := t ^ 3 * (10 - 15 * t + 6 * t ^ 2)
/-- `σ'`. -/
def sg1 (t : ℝ) : ℝ := 30 * (max 0 (min 1 t)) ^ 2 * (1 - max 0 (min 1 t)) ^ 2
/-- `σ''`. -/
def sg2 (t : ℝ) : ℝ :=
  60 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) * (1 - 2 * max 0 (min 1 t))

/-- The step vanishes on the left. -/
theorem sig_low {t : ℝ} (h : t ≤ 0) : sig t = 0 := by unfold sig; rw [ite_eq_left h]

/-- The step equals one on the right. -/
theorem sig_high {t : ℝ} (h : 1 ≤ t) : sig t = 1 := by
  unfold sig; rw [ite_eq_right (by linarith), ite_eq_left h]

/-- The step is its polynomial in the middle. -/
theorem sig_mid {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : sig t = spoly t := by
  unfold sig spoly
  split_ifs with a b
  · have : t = 0 := le_antisymm a h0
    subst this; ring
  · have : t = 1 := le_antisymm h1 b
    subst this; ring
  · rfl

/-- Derivative of the step polynomial. -/
theorem hasDerivAt_spoly (t : ℝ) : HasDerivAt spoly (30 * t ^ 2 * (1 - t) ^ 2) t := by
  have h := (hasDerivAt_pow 3 t).mul
    ((((hasDerivAt_id t).const_mul 15).const_sub 10).add ((hasDerivAt_pow 2 t).const_mul 6))
  refine (h.congr_deriv ?_ : HasDerivAt spoly _ t)
  simp only [id_eq, Pi.add_apply]
  push_cast
  ring

/-- Second derivative of the step polynomial. -/
theorem hasDerivAt_spoly1 (t : ℝ) :
    HasDerivAt (fun t : ℝ => 30 * t ^ 2 * (1 - t) ^ 2) (60 * t * (1 - t) * (1 - 2 * t)) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul 30).mul (((hasDerivAt_id t).const_sub 1).pow 2)
  refine (h.congr_deriv ?_ :
    HasDerivAt (fun t : ℝ => 30 * t ^ 2 * (1 - t) ^ 2) _ t)
  simp only [id_eq, Pi.pow_apply]
  push_cast
  ring

/-- Gluing a function that is flat at both ends of `[0, 1]` with constants. -/
theorem hasDerivAt_clamp {F p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t)
    (hlo : ∀ t ≤ 0, F t = p 0) (hmid : ∀ t, 0 ≤ t → t ≤ 1 → F t = p t)
    (hhi : ∀ t, 1 ≤ t → F t = p 1) (h0 : p' 0 = 0) (h1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt F (p' (max 0 (min 1 t))) t := by
  have low : ∀ s ≤ (0 : ℝ), HasDerivWithinAt F 0 (Set.Iic 0) s := fun s hs =>
    (hasDerivWithinAt_const s (Set.Iic 0) (p 0)).congr (fun y hy => hlo y hy) (hlo s hs)
  have high : ∀ s, (1 : ℝ) ≤ s → HasDerivWithinAt F 0 (Set.Ici 1) s := fun s hs =>
    (hasDerivWithinAt_const s (Set.Ici 1) (p 1)).congr (fun y hy => hhi y hy) (hhi s hs)
  have mid : ∀ s, 0 ≤ s → s ≤ 1 → HasDerivWithinAt F (p' s) (Set.Icc 0 1) s := fun s a b =>
    (hp s).hasDerivWithinAt.congr (fun y hy => hmid y hy.1 hy.2) (hmid s a b)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have e : max 0 (min 1 t) = 0 := max_eq_left (le_trans (min_le_right _ _) ht.le)
    rw [e, h0]
    exact (low t ht.le).hasDerivAt (Iic_mem_nhds ht)
  · have e : max (0 : ℝ) (min 1 0) = 0 := by norm_num
    rw [e, h0]
    have a := low 0 le_rfl
    have b := mid 0 le_rfl zero_le_one
    rw [h0] at b
    have c := a.union b
    refine c.hasDerivAt ?_
    refine mem_of_superset (Iio_mem_nhds (zero_lt_one' ℝ)) fun y hy => ?_
    rcases le_total y 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_of_lt hy⟩
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have e : max 0 (min 1 t) = t := by rw [min_eq_right ht1.le, max_eq_right ht.le]
    rw [e]
    exact (mid t ht.le ht1.le).hasDerivAt (Icc_mem_nhds ht ht1)
  · have e : max (0 : ℝ) (min 1 1) = 1 := by norm_num
    rw [e, h1]
    have a := mid 1 zero_le_one le_rfl
    rw [h1] at a
    have c := a.union (high 1 le_rfl)
    refine c.hasDerivAt ?_
    refine mem_of_superset (Ioi_mem_nhds (zero_lt_one' ℝ)) fun y hy => ?_
    rcases le_total y 1 with h | h
    · exact Or.inl ⟨le_of_lt hy, h⟩
    · exact Or.inr h
  · have e : max 0 (min 1 t) = 1 := by
      rw [min_eq_left ht1.le, max_eq_right zero_le_one]
    rw [e, h1]
    exact (high t ht1.le).hasDerivAt (Ici_mem_nhds ht1)

/-- Derivative of the step. -/
theorem hasDerivAt_sg (t : ℝ) : HasDerivAt sig (sg1 t) t := by
  refine hasDerivAt_clamp (p := spoly) (p' := fun t => 30 * t ^ 2 * (1 - t) ^ 2)
    hasDerivAt_spoly (fun s hs => ?_) (fun s a b => sig_mid a b) (fun s hs => ?_)
    (by norm_num) (by norm_num) t
  · rw [sig_low hs]; norm_num [spoly]
  · rw [sig_high hs]; norm_num [spoly]

/-- Second derivative of the step. -/
theorem hasDerivAt_sg1 (t : ℝ) : HasDerivAt sg1 (sg2 t) t := by
  refine hasDerivAt_clamp (p := fun t => 30 * t ^ 2 * (1 - t) ^ 2)
    (p' := fun t => 60 * t * (1 - t) * (1 - 2 * t))
    hasDerivAt_spoly1 (fun s hs => ?_) (fun s a b => ?_) (fun s hs => ?_)
    (by norm_num) (by norm_num) t
  · have e : max 0 (min 1 s) = 0 := max_eq_left (le_trans (min_le_right _ _) hs)
    simp only [sg1, e]
  · have e : max 0 (min 1 s) = s := by rw [min_eq_right b, max_eq_right a]
    simp only [sg1, e]
  · have e : max 0 (min 1 s) = 1 := by rw [min_eq_left hs, max_eq_right zero_le_one]
    simp only [sg1, e]

/-- The step is twice continuously differentiable. -/
theorem contDiff_sg : ContDiff ℝ 2 sig := by
  have hc : Continuous sg2 := by unfold sg2; fun_prop
  rw [contDiff_iff_contDiffAt]
  exact fun x => contDiffAt_two isOpen_univ (fun t _ => hasDerivAt_sg t)
    (fun t _ => hasDerivAt_sg1 t) hc.continuousOn (Set.mem_univ x)

/-- The step takes values in the unit interval. -/
theorem sig_unit (t : ℝ) : 0 ≤ sig t ∧ sig t ≤ 1 := by
  have mono : Monotone sig := monotone_of_hasDerivAt_nonneg hasDerivAt_sg fun x => by
    show 0 ≤ sg1 x
    unfold sg1
    positivity
  constructor
  · rcases le_total t 0 with h | h
    · rw [sig_low h]
    · exact (sig_low (le_refl (0 : ℝ))) ▸ mono h
  · rcases le_total t 1 with h | h
    · exact (sig_high (le_refl (1 : ℝ))) ▸ mono h
    · rw [sig_high h]

/-- Bounds on the derivatives of the step. -/
theorem sg_bounds (t : ℝ) : |sg1 t| ≤ 2 ∧ |sg2 t| ≤ 15 := by
  have h0 : 0 ≤ max 0 (min 1 t) := le_max_left _ _
  have h1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold sg1 sg2
  generalize max 0 (min 1 t) = u at h0 h1
  have h : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have h' : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  refine ⟨?_, ?_⟩
  · have : (u * (1 - u)) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h h' 2
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have a : |1 - 2 * u| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have e : 60 * u * (1 - u) * (1 - 2 * u) = 60 * (u * (1 - u)) * (1 - 2 * u) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 60 * (u * (1 - u)))]
    have := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 60 * (u * (1 - u)))
    linarith

/-- The derivatives of the step vanish outside the unit interval. -/
theorem sg_outside {t : ℝ} (h : t ∉ Set.Icc (0 : ℝ) 1) : sg1 t = 0 ∧ sg2 t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have e : max 0 (min 1 t) = 0 := max_eq_left (le_trans (min_le_right _ _) h.le)
    simp [sg1, sg2, e]
  · have e : max 0 (min 1 t) = 1 := by rw [min_eq_left h.le, max_eq_right zero_le_one]
    simp [sg1, sg2, e]

open Classical in
/-- The indicator of the layer `0 ≤ θ ≤ 1`. -/
def chi (t : ℝ) : ℝ := if t ∈ Set.Icc (0 : ℝ) 1 then 1 else 0

/-- The layer indicator is nonnegative. -/
theorem chi_nonneg (t : ℝ) : 0 ≤ chi t := by unfold chi; split_ifs <;> norm_num

/-- `σ ∘ θ` as a factor of the cut-off. -/
theorem bp_sig {θ : Pos n → ℝ} {x : Pos n} {g l : ℝ} (hθ : ContDiffAt ℝ 2 θ x)
    (h : θ x ∈ Set.Icc (0 : ℝ) 1 → N1 θ x ≤ g ∧ |lapR θ x| ≤ l) :
    Bp (fun y => sig (θ y)) x (2 * g * chi (θ x)) ((15 * g ^ 2 + 2 * l) * chi (θ x)) := by
  have hd : deriv sig = sg1 := funext fun t => (hasDerivAt_sg t).deriv
  have hdd : deriv (deriv sig) = sg2 := by
    rw [hd]; exact funext fun t => (hasDerivAt_sg1 t).deriv
  have cd : ContDiffAt ℝ 2 (fun y => sig (θ y)) x := contDiff_sg.contDiffAt.comp x hθ
  have e1 : ∀ j b, fderiv ℝ (fun y => sig (θ y)) x (dir j b)
      = sg1 (θ x) * fderiv ℝ θ x (dir j b) := by
    intro j b
    have h1 := ((hasDerivAt_sg (θ x)).comp_hasFDerivAt x
      (hθ.differentiableAt two_ne_zero).hasFDerivAt)
    have h2 : HasFDerivAt (fun y => sig (θ y)) (sg1 (θ x) • fderiv ℝ θ x) x := h1
    rw [h2.fderiv]; rfl
  have e2 : lapR (fun y => sig (θ y)) x = sg1 (θ x) * lapR θ x
      + sg2 (θ x) * ∑ j, ∑ b, fderiv ℝ θ x (dir j b) ^ 2 := by
    rw [lapR_comp contDiff_sg.contDiffAt hθ, hdd, hd]
  have e3 : N1 (fun y => sig (θ y)) x = |sg1 (θ x)| * N1 θ x := by
    unfold N1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [e1, abs_mul]
  refine ⟨⟨cd, ?_, ?_⟩, (sig_unit _).1, (sig_unit _).2⟩
  · by_cases hm : θ x ∈ Set.Icc (0 : ℝ) 1
    · rw [e3, chi, ite_eq_left hm, mul_one]
      exact mul_le_mul (sg_bounds _).1 (h hm).1 (N1_nonneg _ _) zero_le_two
    · rw [e3, chi, ite_eq_right hm, (sg_outside hm).1]
      simp
  · by_cases hm : θ x ∈ Set.Icc (0 : ℝ) 1
    · rw [e2, chi, ite_eq_left hm, mul_one]
      obtain ⟨hg, hl⟩ := h hm
      have hsq : ∑ j, ∑ b, fderiv ℝ θ x (dir j b) ^ 2 ≤ g ^ 2 :=
        (sum_sq_le_N1 θ x).trans (pow_le_pow_left₀ (N1_nonneg _ _) hg 2)
      have h0 : 0 ≤ ∑ j, ∑ b, fderiv ℝ θ x (dir j b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, add_comm (15 * g ^ 2)]
      exact add_le_add (mul_le_mul (sg_bounds _).1 hl (abs_nonneg _) zero_le_two)
        (mul_le_mul (sg_bounds _).2 hsq h0 (by norm_num))
    · rw [e2, chi, ite_eq_right hm, (sg_outside hm).1, (sg_outside hm).2]
      simp

/-! ### The residence function -/

/-- The radial weight is continuous. -/
theorem wR_cont (R : ℝ) : Continuous (wR R) := by unfold wR; fun_prop

/-- Bound on the radial weight. -/
theorem wR_le (R r : ℝ) : 0 ≤ wR R r ∧ wR R r ≤ 1 :=
  ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩

/-- The radial weight is interval integrable. -/
theorem tau1_int {R : ℝ} (hR : 5 ≤ R) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    IntervalIntegrable (tau1 R) volume s r ∧ ‖∫ q in s..r, tau1 R q‖ ≤ 40 * |r - s| := by
  have hb : ∀ q ∈ Set.uIoc s r, ‖tau1 R q‖ ≤ 40 := by
    intro q hq
    have h0 : 0 < q := lt_of_le_of_lt (le_min hs hr) hq.1
    have h := tau1_bounds hR h0
    rw [Real.norm_of_nonneg h.1]
    linarith [(wR_le R q).2, h.2]
  have hc : ContinuousOn (tau1 R) (Set.Ioi 0) := fun q hq =>
    (tau_deriv hR hq).2.continuousAt.continuousWithinAt
  have hsub : Set.uIoc s r ⊆ Set.Ioi 0 := fun q hq => lt_of_le_of_lt (le_min hs hr) hq.1
  refine ⟨?_, intervalIntegral.norm_integral_le_of_norm_le_const hb⟩
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((hc.mono hsub).aestronglyMeasurable measurableSet_uIoc) 40 ?_
  exact (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall hb)

/-- The radial primitive is Lipschitz. -/
theorem tau_lip {R : ℝ} (hR : 5 ≤ R) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ‖tau R r - tau R s‖ ≤ 40 * ‖r - s‖ := by
  have h := intervalIntegral.integral_interval_sub_left (tau1_int hR le_rfl hr).1
    (tau1_int hR le_rfl hs).1
  unfold tau
  rw [h, Real.norm_eq_abs (r - s)]
  exact (tau1_int hR hs hr).2

/-- The radial primitive is twice differentiable. -/
theorem tau_c2 {R : ℝ} (hR : 5 ≤ R) {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (tau R) r := by
  refine contDiffAt_two (s := Set.Ioi 0) (f1 := tau1 R)
    (f2 := fun r => 2 * tau1 R r - 2 * tau1 R r / r - 2 * (wR R r - cR R)) isOpen_Ioi
    (fun q hq => (tau_deriv hR hq).1) (fun q hq => (tau_deriv hR hq).2) ?_ hr
  have hc : ContinuousOn (tau1 R) (Set.Ioi 0) := fun q hq =>
    (tau_deriv hR hq).2.continuousAt.continuousWithinAt
  exact ((continuousOn_const.mul hc).sub
    ((continuousOn_const.mul hc).div continuousOn_id fun q hq => ne_of_gt hq)).sub
    (continuousOn_const.mul ((wR_cont R).continuousOn.sub continuousOn_const))

/-! ### One-electron functions -/

/-- A one-electron function is smooth in the product space. -/
theorem cd_one {φ : E3 → ℝ} {x : Pos n} {p : Fin n} (h : ContDiffAt ℝ 2 φ (x p)) :
    ContDiffAt ℝ 2 (fun y : Pos n => φ (y p)) x :=
  h.comp x (contDiff_apply ℝ (fun _ : Fin n => E3) p).contDiffAt

/-- Coordinate projection is Lipschitz. -/
theorem lip_apply (p : Fin n) (y z : Pos n) : ‖y p - z p‖ ≤ 1 * ‖y - z‖ := by
  rw [one_mul]; exact norm_le_pi_norm (y - z) p

/-- Gradient norm of a one-electron function. -/
theorem N1_one {φ : E3 → ℝ} {x : Pos n} {p : Fin n} {L : ℝ} (h : ContDiffAt ℝ 2 φ (x p))
    (hL : ‖fderiv ℝ φ (x p)‖ ≤ L) : N1 (fun y : Pos n => φ (y p)) x ≤ 3 * L := by
  have hd := (h.differentiableAt two_ne_zero).hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => E3) p x)
  have hd' : HasFDerivAt (fun y : Pos n => φ (y p)) _ x := hd
  have e : ∀ j b, fderiv ℝ (fun y : Pos n => φ (y p)) x (dir j b)
      = if j = p then fderiv ℝ φ (x p) (EuclideanSpace.single b 1) else 0 := by
    intro j b
    rw [hd'.fderiv]
    show fderiv ℝ φ (x p) (dir j b p) = _
    unfold dir
    split_ifs with hj
    · subst hj; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Ne.symm hj), map_zero]
  unfold N1
  rw [Finset.sum_eq_single p]
  · refine (Finset.sum_le_sum (g := fun _ : Fin 3 => L) fun b _ => ?_).trans (by simp)
    rw [e, ite_eq_left rfl, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa using hL
  · intro j _ hj
    simp [e, hj]
  · simp

/-- Laplacian of a one-electron function. -/
theorem lap_one {φ : E3 → ℝ} {x : Pos n} {p : Fin n} (h : ContDiffAt ℝ 2 φ (x p)) :
    lapR (fun y : Pos n => φ (y p)) x = Laplacian.laplacian φ (x p) := by
  rw [lapR_eq_sum (cd_one h), Finset.sum_eq_single p]
  · simp only [lapi, Function.update_self]
  · intro j _ hj
    have e : (fun y : E3 => φ (Function.update x j y p)) = fun _ => φ (x p) := by
      funext y; rw [Function.update_of_ne (Ne.symm hj)]
    simp only [lapi, e]
    rw [InnerProductSpace.laplacian_const]
    rfl
  · simp

/-- The norm of a shifted point is smooth away from the centre. -/
theorem cd_norm {c y : E3} (h : y ≠ c) : ContDiffAt ℝ 2 (fun z => ‖z - c‖) y :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h)

/-- The distance is 1-Lipschitz. -/
theorem lip_norm (c y z : E3) : ‖‖y - c‖ - ‖z - c‖‖ ≤ 1 * ‖y - z‖ := by
  rw [one_mul, Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [sub_sub_sub_cancel_right]

/-- The jet of `|x_p - c|`. -/
theorem jt_dist {x : Pos n} {p : Fin n} {c : E3} (h : x p ≠ c) :
    Jt (fun y => ‖y p - c‖) x 3 (2 / ‖x p - c‖) := by
  have h0 : (0 : ℝ) < ‖x p - c‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hr := radial (g := id) (c := c) (y := x p) h contDiffAt_id
  refine ⟨cd_one (φ := fun z => ‖z - c‖) (cd_norm h), ?_, ?_⟩
  · have hL : LipAt 1 (fun z : E3 => ‖z - c‖) (x p) := lipAt_global (lip_norm c) _
    simpa using N1_one (φ := fun z => ‖z - c‖) (cd_norm h) (hL.norm_fderiv_le zero_le_one)
  · rw [lap_one (φ := fun z => ‖z - c‖) (cd_norm h)]
    have e := hr.2
    have d1 : deriv (id : ℝ → ℝ) = fun _ => 1 := deriv_id'
    simp only [id_eq, d1, deriv_const] at e
    rw [e, zero_add, mul_one, abs_of_nonneg (by positivity)]

/-- The jet of `τ_R(|x_p - c|)`. -/
theorem jt_tau {R : ℝ} (hR : 5 ≤ R) {x : Pos n} {p : Fin n} {c : E3} (h : x p ≠ c) :
    Jt (fun y => tau R ‖y p - c‖) x 120 100 := by
  have h0 : (0 : ℝ) < ‖x p - c‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have cd : ContDiffAt ℝ 2 (fun z : E3 => tau R ‖z - c‖) (x p) :=
    ContDiffAt.comp (g := tau R) (f := fun z : E3 => ‖z - c‖) (x p) (tau_c2 hR h0) (cd_norm h)
  have hr := radial (g := tau R) (c := c) (y := x p) h (tau_c2 hR h0)
  refine ⟨cd_one (φ := fun z => tau R ‖z - c‖) cd, ?_, ?_⟩
  · have hL : LipAt (40 * 1) (fun z : E3 => tau R ‖z - c‖) (x p) :=
      (lipAt_global (lip_norm c) (x p)).comp (g := tau R) (T := Set.Ici 0) (M := 40) (by norm_num)
        (fun u hu v hv => tau_lip hR hv hu) (Eventually.of_forall fun _ => norm_nonneg _)
    refine (N1_one (φ := fun z => tau R ‖z - c‖) cd
      (hL.norm_fderiv_le (by norm_num))).trans (by norm_num)
  · rw [lap_one (φ := fun z => tau R ‖z - c‖) cd, hr.2]
    have e1 : deriv (tau R) ‖x p - c‖ = tau1 R ‖x p - c‖ := (tau_deriv hR h0).1.deriv
    have e2 : deriv (deriv (tau R)) ‖x p - c‖ = 2 * tau1 R ‖x p - c‖
        - 2 * tau1 R ‖x p - c‖ / ‖x p - c‖ - 2 * (wR R ‖x p - c‖ - cR R) := by
      have ev : deriv (tau R) =ᶠ[𝓝 ‖x p - c‖] tau1 R := by
        filter_upwards [Ioi_mem_nhds h0] with q hq using (tau_deriv hR hq).1.deriv
      rw [ev.deriv_eq]
      exact (tau_deriv hR h0).2.deriv
    have e : deriv (deriv (tau R)) ‖x p - c‖ + 2 * deriv (tau R) ‖x p - c‖ / ‖x p - c‖
        = 2 * tau1 R ‖x p - c‖ - 2 * (wR R ‖x p - c‖ - cR R) := by
      rw [e1, e2]; ring
    have t := tau1_bounds hR h0
    have w := wR_le R ‖x p - c‖
    have k := cR_bounds hR
    have k' : cR R ≤ 8 := k.2.trans (by
      have : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith)
    rw [e, abs_le]
    constructor <;> linarith [t.1, t.2, w.1, w.2, k.1, k']

end Results.Exchange.Up
