import Results.Exchange.Upper.Factors
import Results.Exchange.Repulsion

/-! Lipschitz bounds for `h` and the corrector. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.Up

variable {n : ℕ}

/-- A derivative bound on a convex set gives a Lipschitz bound there. -/
theorem lip_deriv {f f' : ℝ → ℝ} {T : Set ℝ} {M : ℝ} (hT : Convex ℝ T)
    (h : ∀ t ∈ T, HasDerivAt f (f' t) t) (hb : ∀ t ∈ T, |f' t| ≤ M) :
    ∀ u ∈ T, ∀ v ∈ T, ‖f u - f v‖ ≤ M * ‖u - v‖ := by
  intro u hu v hv
  exact hT.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) hv hu

/-- The step is Lipschitz. -/
theorem sig_lip (s t : ℝ) : ‖sig s - sig t‖ ≤ 2 * ‖s - t‖ :=
  lip_deriv (T := Set.univ) convex_univ (fun t _ => hasDerivAt_sg t)
    (fun t _ => (sg_bounds t).1) s trivial t trivial

/-- The smoothed position is Lipschitz. -/
theorem star_lip {a : ℝ} (hR : 0 < R0 a) (c y z : E3) :
    ‖star a c y - star a c z‖ ≤ 5 * ‖y - z‖ := by
  wlog h : ‖z - c‖ ≤ ‖y - c‖ generalizing y z
  · rw [norm_sub_rev, norm_sub_rev y]
    exact this z y (le_of_not_ge h)
  set s := sig (‖y - c‖ / R0 a - 1) with hs
  set t := sig (‖z - c‖ / R0 a - 1) with ht
  have e : star a c y - star a c z = s • (y - z) + (s - t) • (z - c) := by
    unfold star
    rw [← hs, ← ht]
    module
  have s1 : ‖s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sig_unit _).1]; exact (sig_unit _).2
  have key : ‖s - t‖ * ‖z - c‖ ≤ 4 * ‖y - z‖ := by
    by_cases hz : 2 * R0 a ≤ ‖z - c‖
    · have h1 : t = 1 := by
        refine sig_high ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hR]; linarith
      have h2 : s = 1 := by
        refine sig_high ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hR]; linarith
      rw [h1, h2, sub_self, norm_zero, zero_mul]
      positivity
    · have h1 : ‖s - t‖ ≤ 2 * (‖y - z‖ / R0 a) := by
        refine (sig_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        rw [sub_sub_sub_cancel_right, ← sub_div, norm_div, Real.norm_of_nonneg hR.le]
        refine div_le_div_of_nonneg_right ?_ hR.le
        rw [Real.norm_eq_abs]
        refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
        rw [sub_sub_sub_cancel_right]
      refine (mul_le_mul h1 (le_of_not_ge hz) (norm_nonneg _) (by positivity)).trans
        (le_of_eq ?_)
      field_simp
      ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have := mul_le_of_le_one_left (norm_nonneg (y - z)) s1
  linarith

/-- The pair coordinate is Lipschitz. -/
theorem xij_lip (ci cj : E3) (a : ℝ) (y z : E3) :
    ‖xij ci cj a y - xij ci cj a z‖ ≤ 2 * ‖y - z‖ := by
  have h1 := lip_norm cj y z
  have h2 := lip_norm ci y z
  unfold xij
  have e : ‖y - cj‖ - ‖y - ci‖ + a - (‖z - cj‖ - ‖z - ci‖ + a)
      = (‖y - cj‖ - ‖z - cj‖) - (‖y - ci‖ - ‖z - ci‖) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The pair coordinate is nonnegative. -/
theorem xij_nonneg {ci cj : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (y : E3) : 0 ≤ xij ci cj a y := by
  have h := norm_sub_le_norm_sub_add_norm_sub y cj ci
  rw [norm_sub_rev cj ci, hc] at h
  unfold xij; linarith

/-- Upper bound on the pair coordinate. -/
theorem xij_le {ci cj : E3} {a : ℝ} (hc : ‖ci - cj‖ = a) (y : E3) :
    xij ci cj a y ≤ 2 * a := by
  have h := norm_sub_le_norm_sub_add_norm_sub y ci cj
  rw [hc] at h
  unfold xij; linarith

/-- The logarithm is 1-Lipschitz above one. -/
theorem log_lip_one : ∀ u ∈ Set.Ici (1 : ℝ), ∀ v ∈ Set.Ici (1 : ℝ),
    ‖Real.log u - Real.log v‖ ≤ 1 * ‖u - v‖ :=
  lip_deriv (f' := fun t => t⁻¹) (convex_Ici _)
    (fun t ht => Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le one_pos ht)))
    (fun t ht => by
      rw [abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans ht))]
      exact inv_le_one_of_one_le₀ ht)

/-- The repulsion factor is positive. -/
theorem frep_pos {ξ : ℝ} (h : 0 ≤ ξ) : 0 < frep ξ := by
  obtain ⟨A, hA, hb⟩ := frep_size
  refine lt_of_lt_of_le ?_ (hb ξ h).1
  have : 0 < √(1 + ξ) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- The logarithm of the repulsion factor is Lipschitz. -/
theorem logfrep_lip : ∀ u ∈ Set.Ici (0 : ℝ), ∀ v ∈ Set.Ici (0 : ℝ),
    ‖Real.log (frep u) - Real.log (frep v)‖ ≤ 1 * ‖u - v‖ := by
  refine lip_deriv (f' := fun t => frep1 t / frep t) (convex_Ici _) (fun t ht => ?_)
    (fun t ht => ?_)
  · have hd : HasDerivAt frep (frep1 t) t := by
      have h := ((contDiff_frep.differentiable (by simp)) t).hasDerivAt
      rwa [(frep_ode t).1] at h
    exact hd.log (frep_pos ht).ne'
  · have h := frep_bounds (ξ := t) ht
    have hp := frep_pos (ξ := t) ht
    rw [abs_of_nonneg (div_nonneg h.1.le hp.le)]
    refine h.2.1.trans ?_
    have ht' : (0 : ℝ) ≤ t := ht
    rw [div_le_one (by linarith)]
    linarith

/-! ### Smoothed configurations -/

/-- Bound for the star term. -/
theorem lip_stars {a : ℝ} (hR : 0 < R0 a) (C : Fin n → E3) (i : Fin n) (y z : Pos n) :
    ‖stars C a y i - stars C a z i‖ ≤ 5 * ‖y - z‖ := by
  unfold stars
  refine (star_lip hR _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact norm_le_pi_norm (y - z) i

/-- Bound for a difference of positions. -/
theorem lip_diff {a : ℝ} (hR : 0 < R0 a) (C : Fin n → E3) (p q : Fin n) (y z : Pos n) :
    ‖(stars C a y q - stars C a y p) - (stars C a z q - stars C a z p)‖ ≤ 10 * ‖y - z‖ := by
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  linarith [lip_stars hR C q y z, lip_stars hR C p y z]

/-- The axis has length one. -/
theorem norm_ax {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) : ‖ax C a p q‖ = 1 := by
  unfold ax
  rw [norm_smul, hC q p (Ne.symm hpq), norm_inv, Real.norm_of_nonneg ha.le,
    inv_mul_cancel₀ ha.ne']

/-- Bound for the slab coordinate. -/
theorem lip_slab {a : ℝ} (hR : 0 < R0 a) {C : Fin n → E3} {p q : Fin n}
    (he : ‖ax C a p q‖ = 1) (y z : Pos n) :
    ‖slab C a p q (stars C a y) - slab C a p q (stars C a z)‖ ≤ 10 * ‖y - z‖ := by
  unfold slab
  rw [← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [he, mul_one]
  exact lip_diff hR C p q y z

/-- Bound for the clipped coordinate. -/
theorem lip_xiS {a : ℝ} (hR : 0 < R0 a) {C : Fin n → E3} {p q : Fin n}
    (he : ‖ax C a p q‖ = 1) (y z : Pos n) :
    ‖xiS C a p q y - xiS C a p q z‖ ≤ 20 * ‖y - z‖ := by
  have h1 := lip_slab hR he y z
  have h2 : ‖‖stars C a y q - stars C a y p‖ - ‖stars C a z q - stars C a z p‖‖
      ≤ 10 * ‖y - z‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (lip_diff hR C p q y z)
  unfold xiS
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

/-- The clipped coordinate is nonnegative. -/
theorem xiS_nonneg {a : ℝ} {C : Fin n → E3} {p q : Fin n} (he : ‖ax C a p q‖ = 1)
    (x : Pos n) : 0 ≤ xiS C a p q x := by
  unfold xiS slab
  have h := abs_real_inner_le_norm (stars C a x q - stars C a x p) (ax C a p q)
  rw [he, mul_one] at h
  linarith [(abs_le.1 h).1]

/-- Bound for the travel coordinate. -/
theorem lip_ti {a : ℝ} (hR : 5 ≤ R0 a) (C : Fin n → E3) (i : Fin n) (x : Pos n) :
    LipAt 40 (ti C a i) x := by
  have h1 : LipAt 1 (fun y : Pos n => ‖y i - C i‖) x :=
    lipAt_global (fun y z => (lip_norm _ _ _).trans
      (mul_le_mul_of_nonneg_left ((lip_apply i y z).trans (one_mul _).le) zero_le_one)) x
  have := h1.comp (g := tau (R0 a)) (T := Set.Ici 0) (M := 40) (by norm_num)
    (fun u hu v hv => tau_lip hR hv hu) (Eventually.of_forall fun _ => norm_nonneg _)
  exact this.mono (by norm_num)

/-- `log((1 + ξ_ij*) / (1 + 2a))` is Lipschitz. -/
theorem lip_lx {a : ℝ} (hR : 0 < R0 a) (ha : 0 ≤ a) {C : Fin n → E3} {i j : Fin n}
    (hc : ‖C i - C j‖ = a) (x : Pos n) :
    LipAt 10 (fun y => Real.log ((1 + xij (C i) (C j) a (stars C a y i)) / (1 + 2 * a))) x := by
  have h1 : LipAt 10 (fun y => 1 + xij (C i) (C j) a (stars C a y i)) x := by
    refine lipAt_global (fun y z => ?_) x
    rw [add_sub_add_left_eq_sub]
    refine (xij_lip _ _ _ _ _).trans ?_
    linarith [lip_stars hR C i y z]
  have h2 := (h1.comp (g := Real.log) (T := Set.Ici 1) zero_le_one log_lip_one
    (Eventually.of_forall fun y => by
      show (1 : ℝ) ≤ _
      linarith [xij_nonneg hc (stars C a y i)])).sub
    (lipAt_const (Real.log (1 + 2 * a)) x)
  have e : (fun y => Real.log ((1 + xij (C i) (C j) a (stars C a y i)) / (1 + 2 * a)))
      = fun y => Real.log (1 + xij (C i) (C j) a (stars C a y i)) - Real.log (1 + 2 * a) := by
    funext y
    have := xij_nonneg hc (stars C a y i)
    exact Real.log_div (by linarith) (by linarith)
  rw [e]
  exact h2.mono (by norm_num)

/-- The part of `F` that depends on the difference of the two times. -/
theorem lip_P {a : ℝ} (ha : 1 ≤ a) : ∀ u ∈ Set.Icc (0 : ℝ) (a - 1),
    ∀ v ∈ Set.Icc (0 : ℝ) (a - 1),
    ‖(u / (2 * a) + 1 / 2 * Real.log (1 - u / a))
      - (v / (2 * a) + 1 / 2 * Real.log (1 - v / a))‖ ≤ 1 * ‖u - v‖ := by
  have ha0 : 0 < a := by linarith
  have pos : ∀ t ∈ Set.Icc (0 : ℝ) (a - 1), 0 < 1 - t / a := by
    intro t ht
    rw [sub_pos, div_lt_one ha0]; linarith [ht.2]
  refine lip_deriv (f := fun u => u / (2 * a) + 1 / 2 * Real.log (1 - u / a))
    (f' := fun t => 1 / (2 * a) + 1 / 2 * (-(1 / a) / (1 - t / a)))
    (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_)
  · have h1 := (hasDerivAt_id t).div_const (2 * a)
    have h2 := (((hasDerivAt_id t).div_const a).const_sub 1).log (pos t ht).ne'
    exact h1.add (h2.const_mul (1 / 2))
  · have e : -(1 / a) / (1 - t / a) = -(1 / (a - t)) := by
      have : a - t ≠ 0 := by have := ht.2; linarith
      field_simp
    have b1 : 1 / (2 * a) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le two_pos; linarith
    have b2 : 1 / (a - t) ≤ 1 := by
      rw [div_le_one (by linarith [ht.2])]; linarith [ht.2]
    have b3 : 0 ≤ 1 / (a - t) := by
      have : 0 ≤ a - t := by linarith [ht.2]
      positivity
    have b4 : 0 ≤ 1 / (2 * a) := by positivity
    rw [e, abs_le]
    constructor <;> linarith

/-- Bound for the F part of the corrector. -/
theorem lip_F {a : ℝ} (ha : 1 ≤ a) (hR : 5 ≤ R0 a) (C : Fin n → E3) (p q : Fin n) {x : Pos n}
    (hx : |ti C a p x - ti C a q x| < a - 1) :
    LipAt 120 (fun y => Fpq a (ti C a p y) (ti C a q y)) x := by
  have h1 := lip_ti hR C p x
  have h2 := lip_ti hR C q x
  have hd := h1.sub h2
  have hab : LipAt (40 + 40) (fun y => |ti C a p y - ti C a q y|) x := by
    have := hd.comp (g := fun t : ℝ => |t|) (T := Set.univ) zero_le_one
      (fun u _ v _ => by rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub u v)
      (Eventually.of_forall fun _ => trivial)
    simpa only [one_mul] using this
  have hev : ∀ᶠ y in 𝓝 x, |ti C a p y - ti C a q y| ∈ Set.Icc (0 : ℝ) (a - 1) := by
    filter_upwards [hab.continuousAt.eventually_le_const hx] with y hy
    exact ⟨abs_nonneg _, hy⟩
  have hP := hab.comp (M := 1)
    (g := fun u => u / (2 * a) + 1 / 2 * Real.log (1 - u / a)) zero_le_one (lip_P ha) hev
  have hs := (h1.add h2).const_mul (-(1 / (2 * a)))
  have e : (fun y => Fpq a (ti C a p y) (ti C a q y)) = fun y =>
      -(1 / (2 * a)) * (ti C a p y + ti C a q y)
      + (|ti C a p y - ti C a q y| / (2 * a)
        + 1 / 2 * Real.log (1 - |ti C a p y - ti C a q y| / a)) := by
    funext y; unfold Fpq; ring
  rw [e]
  refine (hs.add hP).mono ?_
  have b : |-(1 / (2 * a))| ≤ 1 / 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le two_pos; linarith
  nlinarith

/-- Lipschitz bound for `h`. -/
theorem lip_h {a : ℝ} (ha : 1 ≤ a) (hR : 5 ≤ R0 a) {C : Fin n → E3} (hC : Equi a C)
    {p q : Fin n} (hpq : p ≠ q) {x : Pos n} (hx : |ti C a p x - ti C a q x| < a - 1) :
    LipAt 160 (hfun C a p q) x := by
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R0 a := by linarith
  have he := norm_ax ha0 hC hpq
  have h1 : LipAt (1 * 20) (fun y => Real.log (frep (xiS C a p q y))) x :=
    (lipAt_global (lip_xiS hR0 he) x).comp (g := fun t => Real.log (frep t)) zero_le_one
      logfrep_lip (Eventually.of_forall fun y => xiS_nonneg he y)
  have h2 := h1.sub (lipAt_const (Real.log (frep (2 * a))) x)
  have e : (fun y => Real.log (frep (xiS C a p q y) / frep (2 * a)))
      = fun y => Real.log (frep (xiS C a p q y)) - Real.log (frep (2 * a)) := by
    funext y
    exact Real.log_div (frep_pos (xiS_nonneg he y)).ne' (frep_pos (by linarith)).ne'
  rw [← e] at h2
  have h3 := lip_lx hR0 ha0.le (hC p q hpq) x
  have h4 := lip_lx hR0 ha0.le (hC q p (Ne.symm hpq)) x
  exact (((h2.sub h3).sub h4).add (lip_F ha hR C p q hx)).mono (by norm_num)

/-! ### The corrector -/

/-- The size conditions under which the corrector has slopes at most one. -/
structure Sm (C5 a : ℝ) : Prop where
  kc0 : ∀ t, 0 ≤ t → |kc1 C5 a t| ≤ 1
  ks : ∀ s, |ks1 C5 a s| ≤ 1
  a0 : |A0 a| ≤ 1

/-- Continuity of the first kernel piece. -/
theorem cont_ks1 (C5 : ℝ) {a : ℝ} (hm : 0 < mm a) : Continuous (ks1 C5 a) := by
  have h1 : ∀ s : ℝ, 0 ≤ spl s := by
    intro s
    unfold spl
    have : |s| ≤ √(1 + s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have := neg_abs_le s
    linarith
  have c : Continuous spl := by unfold spl; fun_prop
  unfold ks1
  refine continuous_const.mul ((continuous_const.mul (continuous_const.div ?_ ?_)).add
    (continuous_const.mul ?_))
  · exact ((continuous_const.add (by fun_prop : Continuous fun s : ℝ => √(1 + s ^ 2))).sqrt).mul
      ((continuous_const.add c).sqrt)
  · intro s
    have a1 : 0 < √(10 + √(1 + s ^ 2)) := Real.sqrt_pos.2 (by positivity)
    have a2 : 0 < √(10 + spl s) := Real.sqrt_pos.2 (by linarith [h1 s])
    exact (mul_pos a1 a2).ne'
  · exact (continuous_const.add c).rpow_const fun s =>
      Or.inl (by linarith [h1 s] : (0 : ℝ) < mm a + spl s).ne'

/-- Continuity of the cluster kernel. -/
theorem contOn_kc1 (C5 : ℝ) {a : ℝ} (hm : 0 < mm a) (hL : 0 < Lam a) (hR : 1 ≤ R0 a) :
    ContinuousOn (kc1 C5 a) (Set.Ioi (-(1 / 2))) := by
  have hD : Continuous fun t => Dm a (t + R0 a) := by unfold Dm; fun_prop
  have hD0 : ∀ t, 0 < Dm a (t + R0 a) := fun t => by
    unfold Dm
    exact Real.sqrt_pos.2 (by positivity)
  have hr : ∀ t ∈ Set.Ioi (-(1 / 2) : ℝ), 0 < t + R0 a := by
    intro t ht
    have : -(1 / 2) < t := ht
    linarith
  have c : Continuous fun t => t + R0 a := by fun_prop
  unfold kc1
  refine continuousOn_const.mul (((ContinuousOn.add ?_ ?_).add ?_).add ?_)
  · refine continuousOn_const.div ((continuousOn_const.add c.continuousOn).mul hD.continuousOn)
      fun t ht => (mul_pos (add_pos hL (hr t ht)) (hD0 t)).ne'
  · exact continuousOn_const.div (hD.pow 2).continuousOn fun t _ => (pow_pos (hD0 t) 2).ne'
  · refine continuousOn_const.div
      (continuousOn_const.add ((c.continuousOn.div_const (8 * Lam a)).pow 4)) fun t _ => ?_
    have : 0 ≤ ((t + R0 a) / (8 * Lam a)) ^ 4 := by positivity
    exact (by linarith : (0 : ℝ) < 1 + ((t + R0 a) / (8 * Lam a)) ^ 4).ne'
  · refine continuousOn_const.mul
      ((continuousOn_const.add c.continuousOn).rpow_const fun t ht => Or.inl ?_)
    have := hr t ht
    exact (by linarith : (0 : ℝ) < 1 + (t + R0 a)).ne'

/-- Bound for the cluster part. -/
theorem lip_kc {C5 a : ℝ} (hS : Sm C5 a) (hm : 0 < mm a) (hL : 0 < Lam a) (hR : 1 ≤ R0 a) :
    ∀ u ∈ Set.Ici (0 : ℝ), ∀ v ∈ Set.Ici (0 : ℝ),
      ‖kc C5 a u - kc C5 a v‖ ≤ 1 * ‖u - v‖ := by
  have hc := contOn_kc1 C5 hm hL hR
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ioi (-(1 / 2)) := fun t ht => by
    have : (0 : ℝ) ≤ t := ht
    show -(1 / 2) < t
    linarith
  refine lip_deriv (f' := kc1 C5 a) (convex_Ici _) (fun t ht => ?_) (fun t ht => hS.kc0 t ht)
  have hint : IntervalIntegrable (kc1 C5 a) volume 0 t := by
    refine (hc.mono (Set.Subset.trans ?_ hsub)).intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact Set.Icc_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t (hsub ht))
    (hc.continuousAt (isOpen_Ioi.mem_nhds (hsub ht)))

/-- Bound for the second part. -/
theorem lip_ks {C5 a : ℝ} (hS : Sm C5 a) (hm : 0 < mm a) (u v : ℝ) :
    ‖(∫ s in u..a, ks1 C5 a s) - ∫ s in v..a, ks1 C5 a s‖ ≤ 1 * ‖u - v‖ := by
  have hc := cont_ks1 C5 hm
  refine lip_deriv (f := fun u => ∫ s in u..a, ks1 C5 a s) (f' := fun t => -ks1 C5 a t)
    (T := Set.univ) convex_univ (fun t _ => ?_) (fun t _ => ?_) u trivial v trivial
  · exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  · rw [abs_neg]; exact hS.ks t

/-- Lipschitz bound for the corrector. -/
theorem lip_K (hn : n ≤ 3) {C5 a : ℝ} (hS : Sm C5 a) (ha : 0 < a) (hm : 0 < mm a)
    (hL : 0 < Lam a) (hR : 5 ≤ R0 a) (hRs : 5 ≤ Rs a) {C : Fin n → E3} (hC : Equi a C)
    {p q : Fin n} (hpq : p ≠ q) (x : Pos n) : LipAt 210 (Kcor C5 C a p q) x := by
  have hR0 : 0 < R0 a := by linarith
  have he := norm_ax ha hC hpq
  have hk : ∀ i, LipAt (1 * 40) (fun y => kc C5 a (ti C a i y)) x := by
    intro i
    refine (lip_ti hR C i x).comp (g := kc C5 a) (T := Set.Ici 0) zero_le_one
      (lip_kc hS hm hL (by linarith)) (Eventually.of_forall fun y => ?_)
    obtain ⟨A, h⟩ := tau_size
    exact (h (R0 a) ‖y i - C i‖ hR (norm_nonneg _)).1
  have hs : LipAt (1 * 10) (fun y => ∫ s in (slab C a p q (stars C a y))..a, ks1 C5 a s) x :=
    (lipAt_global (lip_slab hR0 he) x).comp (g := fun u => ∫ s in u..a, ks1 C5 a s)
      (T := Set.univ) zero_le_one (fun u _ v _ => lip_ks hS hm u v)
      (Eventually.of_forall fun _ => trivial)
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      LipAt 40 (fun y : Pos n => tau (Rs a) ‖y i - C i‖) x := by
    intro i _
    have h1 : LipAt 1 (fun y : Pos n => ‖y i - C i‖) x :=
      lipAt_global (fun y z => (lip_norm _ _ _).trans
        (mul_le_mul_of_nonneg_left ((lip_apply i y z).trans (one_mul _).le) zero_le_one)) x
    have := h1.comp (g := tau (Rs a)) (T := Set.Ici 0) (M := 40) (by norm_num)
      (fun u hu v hv => tau_lip hRs hv hu) (Eventually.of_forall fun _ => norm_nonneg _)
    simpa only [mul_one] using this
  have h4 := (LipAt.sum _ ht).const_mul (A0 a)
  refine ((((hk p).add (hk q)).add hs).add h4).mono ?_
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := mul_le_mul hS.a0 (mul_le_mul_of_nonneg_right hn' (by norm_num : (0 : ℝ) ≤ 40))
    (by positivity) zero_le_one
  linarith

end Results.Exchange.Up
