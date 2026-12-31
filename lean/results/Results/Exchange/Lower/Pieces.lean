import Results.Exchange.Lower.Lip
import Results.Exchange.Residence
import Results.Exchange.Repulsion

/-! Package B17, "Lower": every piece of `lowF` is Lipschitz near each point that matters. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Low

variable {n : ℕ}

/-- `τ_R ≥ 0`. -/
theorem tau_nonneg' {R r : ℝ} (hR : 5 ≤ R) (hr : 0 ≤ r) : 0 ≤ tau R r := by
  obtain ⟨A, h⟩ := tau_size
  exact (h R r hR hr).1

/-- `τ_R` is `40`-Lipschitz on `[0, ∞)`. -/
theorem lipschitz_tau {R : ℝ} (hR : 5 ≤ R) :
    LipschitzWith 40 (fun r => tau R (max r 0)) := by
  have hcont : ContinuousOn (tau1 R) (Set.Ioi 0) := fun r hr =>
    (tau_deriv hR hr).2.continuousAt.continuousWithinAt
  have hb : ∀ r : ℝ, 0 < r → ‖tau1 R r‖ ≤ 40 := fun r hr => by
    obtain ⟨h0, h1⟩ := tau1_bounds hR hr
    have : wR R r ≤ 1 := min_le_left _ _
    rw [Real.norm_of_nonneg h0]; linarith
  have hint : ∀ s t : ℝ, 0 ≤ s → s ≤ t → IntervalIntegrable (tau1 R) volume s t := by
    intro s t hs hst
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hsub : Set.Ioc s t ⊆ Set.Ioi 0 := fun u hu => lt_of_le_of_lt hs hu.1
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc) 40 ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hb u (hsub hu)
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |tau R t - tau R s| ≤ 40 * (t - s) := by
    intro s t hs hst
    have e : tau R t - tau R s = ∫ u in s..t, tau1 R u := by
      unfold tau
      exact intervalIntegral.integral_interval_sub_left (hint 0 t le_rfl (hs.trans hst))
        (hint 0 s le_rfl hs)
    rw [e, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 40) (a := s) (b := t)
      (f := tau1 R) (fun u hu => by
        rw [Set.uIoc_of_le hst] at hu
        exact hb u (lt_of_le_of_lt hs hu.1))
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)] at this
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : |max x 0 - max y 0| ≤ |x - y| := abs_max_sub_max_le_abs x y 0
  have h2 : |tau R (max x 0) - tau R (max y 0)| ≤ 40 * |max x 0 - max y 0| := by
    rcases le_total (max y 0) (max x 0) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact key _ _ (le_max_right _ _) h
    · rw [abs_sub_comm, abs_sub_comm (max x 0), abs_of_nonneg (sub_nonneg.2 h)]
      exact key _ _ (le_max_right _ _) h
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- The position of one electron. -/
theorem lipAt_coord (i : Fin n) (x : Pos n) : LipAt (fun y : Pos n => y i) x :=
  LipAt.of_lipschitz (LipschitzWith.eval i) x

/-- A distance to a point. -/
theorem lipAt_dist (i : Fin n) (c : E3) (x : Pos n) : LipAt (fun y : Pos n => ‖y i - c‖) x :=
  ((lipAt_coord i x).sub (LipAt.const c x)).norm

/-- `τ` of a distance. -/
theorem lipAt_tau_dist {R : ℝ} (hR : 5 ≤ R) (i : Fin n) (c : E3) (x : Pos n) :
    LipAt (fun y : Pos n => tau R ‖y i - c‖) x := by
  have := (LipAt.of_lipschitz (lipschitz_tau hR) _).comp (lipAt_dist i c x)
  simpa only [max_eq_left (norm_nonneg _)] using this

/-- The function `τ_i`. -/
theorem lipAt_ti {a : ℝ} (hR : 5 ≤ R0 a) (C : Fin n → E3) (i : Fin n) (x : Pos n) :
    LipAt (ti C a i) x := lipAt_tau_dist hR i (C i) x

/-- The step `σ`. -/
theorem lipAt_sig (t : ℝ) : LipAt sig t := by
  have e : sig = fun t => (fun u : ℝ => u ^ 3 * (10 - 15 * u + 6 * u ^ 2)) (max 0 (min t 1)) := by
    funext t
    unfold sig
    by_cases h0 : t ≤ 0
    · have : max (0 : ℝ) (min t 1) = 0 := max_eq_left ((min_le_left _ _).trans h0)
      simp [h0]
    · push Not at h0
      by_cases h1 : 1 ≤ t
      · have : max (0 : ℝ) (min t 1) = 1 := by rw [min_eq_right h1]; simp
        simp only [not_le.2 h0, h1, ite_true, ite_false, this]
        norm_num
      · have : max (0 : ℝ) (min t 1) = t := by
          rw [min_eq_left (not_le.1 h1).le, max_eq_right h0.le]
        simp [not_le.2 h0, h1, this]
  rw [e]
  refine LipAt.comp₁ (g := fun u : ℝ => u ^ 3 * (10 - 15 * u + 6 * u ^ 2))
    (f := fun t : ℝ => max 0 (min t 1)) ?_
    (LipAt.of_lipschitz ((LipschitzWith.id.min_const 1).const_max 0) t)
  exact (contDiffAt_id.pow 3).mul ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).add
    (contDiffAt_const.mul (contDiffAt_id.pow 2)))

/-- The smoothed positions. -/
theorem lipAt_stars (C : Fin n → E3) (a : ℝ) (i : Fin n) (x : Pos n) :
    LipAt (fun y => stars C a y i) x := by
  unfold stars star
  have h1 : LipAt (fun y : Pos n => ‖y i - C i‖ / R0 a - 1) x :=
    LipAt.comp₁ (g := fun t : ℝ => t / R0 a - 1)
      ((contDiffAt_id.div_const _).sub contDiffAt_const) (lipAt_dist i (C i) x)
  exact (LipAt.const (C i) x).add
    (((lipAt_sig _).comp h1).smul ((lipAt_coord i x).sub (LipAt.const (C i) x)))

/-- An inner product with a fixed vector. -/
theorem lipAt_inner_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E3}
    {x : X} (hf : LipAt f x) (e : E3) : LipAt (fun y => inner ℝ (f y) e) x :=
  LipAt.comp₁ (g := fun v : E3 => inner ℝ v e) (contDiffAt_id.inner ℝ contDiffAt_const) hf

/-- The smoothed `s`. -/
theorem lipAt_slab_stars (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    LipAt (fun y => slab C a p q (stars C a y)) x :=
  lipAt_inner_right ((lipAt_stars C a q x).sub (lipAt_stars C a p x)) _

/-- The axis is a unit vector. -/
theorem norm_ax {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) : ‖ax C a p q‖ = 1 := by
  unfold ax
  rw [norm_smul, hC q p (Ne.symm hpq), norm_inv, Real.norm_of_nonneg ha.le,
    inv_mul_cancel₀ ha.ne']

/-- `ξ* ≥ 0`. -/
theorem xiS_nonneg {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) (x : Pos n) : 0 ≤ xiS C a p q x := by
  unfold xiS slab
  have h := abs_real_inner_le_norm (stars C a x q - stars C a x p) (ax C a p q)
  rw [norm_ax ha hC hpq, mul_one] at h
  linarith [(abs_le.1 h).1]

/-- `ξ_i` is between `0` and `2a`. -/
theorem xij_mem {ci cj : E3} {a : ℝ} (h : ‖ci - cj‖ = a) (y : E3) :
    0 ≤ xij ci cj a y ∧ xij ci cj a y ≤ 2 * a := by
  have e : ‖(y - cj) - (y - ci)‖ = a := by rw [sub_sub_sub_cancel_left, h]
  have h1 := abs_norm_sub_norm_le (y - cj) (y - ci)
  rw [e, abs_le] at h1
  unfold xij
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- `f > 0` on `[0, ∞)`. -/
theorem frep_pos {t : ℝ} (ht : 0 ≤ t) : 0 < frep t := by
  obtain ⟨A, hA, h⟩ := frep_size
  have h1 := (h t ht).1
  have : 0 < A⁻¹ * √(1 + t) := mul_pos (inv_pos.2 hA) (Real.sqrt_pos.2 (by linarith))
  linarith

/-- The attraction logarithms. -/
theorem lipAt_logxi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {x : X} {d : ℝ} (hd : 0 < d) (h0 : 0 ≤ f x) (hf : LipAt f x) :
    LipAt (fun y => Real.log ((1 + f y) / d)) x := by
  refine LipAt.comp₁ (g := fun t => Real.log ((1 + t) / d)) ?_ hf
  refine ContDiffAt.log ((contDiffAt_const.add contDiffAt_id).div_const d) ?_
  exact (div_pos (show (0 : ℝ) < 1 + f x by linarith) hd).ne'

/-- The repulsion logarithm. -/
theorem lipAt_logfrep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {x : X} {d : ℝ} (hd : 0 < d) (h0 : 0 ≤ f x) (hf : LipAt f x) :
    LipAt (fun y => Real.log (frep (f y) / d)) x := by
  refine LipAt.comp₁ (g := fun t => Real.log (frep t / d)) ?_ hf
  refine ContDiffAt.log ((contDiff_frep.contDiffAt.of_le (by exact_mod_cast le_top)).div_const d) ?_
  exact (div_pos (frep_pos h0) hd).ne'

/-- The function `h`. -/
theorem lipAt_hfun {C : Fin n → E3} {a : ℝ} (ha : 0 < a) (hC : Equi a C) {p q : Fin n}
    (hpq : p ≠ q) (hR : 5 ≤ R0 a) {x : Pos n} (hq : |ti C a p x - ti C a q x| < a) :
    LipAt (hfun C a p q) x := by
  unfold hfun
  have hxi : LipAt (xiS C a p q) x := by
    unfold xiS
    exact (((lipAt_stars C a q x).sub (lipAt_stars C a p x)).norm).add
      (lipAt_slab_stars C a p q x)
  have hx : ∀ (i j : Fin n),
      LipAt (fun y => xij (C i) (C j) a (stars C a y i)) x := fun i j => by
    unfold xij
    exact ((((lipAt_stars C a i x).sub (LipAt.const (C j) x)).norm).sub
      (((lipAt_stars C a i x).sub (LipAt.const (C i) x)).norm)).add (LipAt.const a x)
  have hf : 0 < frep (2 * a) := frep_pos (by linarith)
  have h2a : (0 : ℝ) < 1 + 2 * a := by linarith
  refine (((lipAt_logfrep hf (xiS_nonneg ha hC hpq x) hxi).sub
    (lipAt_logxi h2a (xij_mem (hC p q hpq) _).1 (hx p q))).sub
    (lipAt_logxi h2a (xij_mem (hC q p hpq.symm) _).1 (hx q p))).add ?_
  unfold Fpq
  have t1 := lipAt_ti hR C p x
  have t2 := lipAt_ti hR C q x
  have habs : LipAt (fun y => |ti C a p y - ti C a q y|) x :=
    (LipAt.of_lipschitz lipschitzWith_one_norm _).comp (t1.sub t2)
  have hlog : LipAt (fun y => Real.log (1 - |ti C a p y - ti C a q y| / a)) x := by
    refine LipAt.comp₁ (g := fun t => Real.log (1 - t / a)) ?_ habs
    refine ContDiffAt.log (contDiffAt_const.sub (contDiffAt_id.div_const a)) ?_
    have : |ti C a p x - ti C a q x| / a < 1 := by rwa [div_lt_one ha]
    change 1 - |ti C a p x - ti C a q x| / a ≠ 0
    exact (by linarith : (0 : ℝ) < 1 - |ti C a p x - ti C a q x| / a).ne'
  have hsum : LipAt (fun y => -(ti C a p y + ti C a q y) / (2 * a)) x :=
    LipAt.comp₁ (g := fun t : ℝ => -t / (2 * a)) (contDiffAt_id.neg.div_const _) (t1.add t2)
  have hab2 : LipAt (fun y => |ti C a p y - ti C a q y| / (2 * a)) x :=
    LipAt.comp₁ (g := fun t : ℝ => t / (2 * a)) (contDiffAt_id.div_const _) habs
  exact (hsum.add hab2).add ((LipAt.const _ x).mul hlog)

/-- `k'` is continuous. -/
theorem continuousOn_kc1 (C5 : ℝ) {a : ℝ} (hL : 1 ≤ Lam a) (hm : 0 < mm a) (hR : 0 ≤ R0 a) :
    ContinuousOn (kc1 C5 a) (Set.Ioi (-1 / 2)) := by
  unfold kc1 Dm
  generalize R0 a = r at hR ⊢
  generalize Lam a = L at hL ⊢
  generalize mm a = m at hm ⊢
  intro t ht
  have ht' : -1 / 2 < t := ht
  have hD : 0 < √(m ^ 2 + (a - (t + r)) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < 1 + (t + r) := by linarith
  have hb' : 0 < L + (t + r) := by linarith
  apply ContinuousAt.continuousWithinAt
  have hDc : ContinuousAt (fun τ => √(m ^ 2 + (a - (τ + r)) ^ 2)) t := by fun_prop
  have h1 : ContinuousAt (fun τ : ℝ => L + (τ + r)) t := by fun_prop
  have h2 : ContinuousAt (fun τ : ℝ => 1 + ((τ + r) / (8 * L)) ^ 4) t := by fun_prop
  have h3 : ContinuousAt (fun τ : ℝ => 1 + (τ + r)) t := by fun_prop
  refine continuousAt_const.mul (((ContinuousAt.add ?_ ?_).add ?_).add ?_)
  · exact continuousAt_const.div (h1.mul hDc) (mul_ne_zero hb'.ne' hD.ne')
  · exact continuousAt_const.div (hDc.pow 2) (pow_ne_zero 2 hD.ne')
  · exact continuousAt_const.div h2
      (by positivity : (0 : ℝ) < 1 + ((t + r) / (8 * L)) ^ 4).ne'
  · exact continuousAt_const.mul (h3.rpow_const (Or.inl hb.ne'))

/-- `k_s'` is continuous. -/
theorem continuous_ks1 (C5 : ℝ) {a : ℝ} (hm : 0 < mm a) : Continuous (ks1 C5 a) := by
  have hspl : ∀ s : ℝ, 0 < spl s := fun s => by
    have h1 : |s| < √(1 + s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have := neg_abs_le s
    unfold spl
    linarith
  have hsc : Continuous spl := by unfold spl; fun_prop
  unfold ks1
  generalize Lam a = L
  generalize mm a = m at hm ⊢
  refine continuous_const.mul ((continuous_const.mul ?_).add (continuous_const.mul ?_))
  · have hA : Continuous (fun s : ℝ => √(10 + √(1 + s ^ 2))) := by fun_prop
    have hB : Continuous (fun s : ℝ => √(10 + spl s)) := (continuous_const.add hsc).sqrt
    refine continuous_const.div (hA.mul hB) fun s => ?_
    have h1 : 0 < √(10 + √(1 + s ^ 2)) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < √(10 + spl s) := Real.sqrt_pos.2 (by linarith [hspl s])
    exact (mul_pos h1 h2).ne'
  · exact (continuous_const.add hsc).rpow_const fun s => Or.inl (add_pos hm (hspl s)).ne'

/-- The corrector. -/
theorem lipAt_Kcor (C5 : ℝ) (C : Fin n → E3) {a : ℝ} (hL : 1 ≤ Lam a) (hm : 0 < mm a)
    (hR : 5 ≤ R0 a) (hRs : 5 ≤ Rs a) (p q : Fin n) (x : Pos n) :
    LipAt (Kcor C5 C a p q) x := by
  have hkc : ∀ i : Fin n, LipAt (fun y => kc C5 a (ti C a i y)) x := fun i => by
    unfold kc
    have h0 : 0 ≤ ti C a i x := tau_nonneg' hR (norm_nonneg _)
    refine LipAt.comp₁ (g := fun τ => ∫ t in (0 : ℝ)..τ, kc1 C5 a t) ?_ (lipAt_ti hR C i x)
    have h1 : (0 : ℝ) ∈ Set.Ioi (-1 / 2 : ℝ) := Set.mem_Ioi.2 (by norm_num)
    have h2 : ti C a i x ∈ Set.Ioi (-1 / 2 : ℝ) :=
      Set.mem_Ioi.2 (lt_of_lt_of_le (by norm_num) h0)
    exact contDiffAt_primitive (s := Set.Ioi (-1 / 2 : ℝ)) isOpen_Ioi (convex_Ioi _)
      (continuousOn_kc1 C5 hL hm (by linarith)) h1 h2
  have hks : LipAt (fun y => ∫ s in (slab C a p q (stars C a y))..a, ks1 C5 a s) x := by
    have e : (fun y => ∫ s in (slab C a p q (stars C a y))..a, ks1 C5 a s)
        = fun y => -∫ s in a..(slab C a p q (stars C a y)), ks1 C5 a s := by
      funext y; exact intervalIntegral.integral_symm _ _
    rw [e]
    refine (LipAt.comp₁ (g := fun t => ∫ s in a..t, ks1 C5 a s) ?_
      (lipAt_slab_stars C a p q x)).neg
    exact contDiffAt_primitive isOpen_univ convex_univ (continuous_ks1 C5 hm).continuousOn
      (Set.mem_univ _) (Set.mem_univ _)
  have hsum : LipAt (fun y : Pos n => ∑ i, tau (Rs a) ‖y i - C i‖) x :=
    LipAt.sum _ fun i _ => lipAt_tau_dist hRs i (C i) x
  unfold Kcor
  exact (((hkc p).add (hkc q)).add hks).add ((LipAt.const _ x).mul hsum)

/-- The product `U`. -/
theorem lipAt_Uprod (C : Fin n → E3) (x : Pos n) : LipAt (Uprod C) x := by
  unfold Uprod hyd
  refine LipAt.prod _ fun i _ => ?_
  simp only [div_eq_mul_inv]
  exact ((lipAt_dist i (C i) x).neg.exp).mul (LipAt.const _ x)

/-- The exponent of the barrier `S_i`: electron `p`, seen from the nucleus `c`. -/
def Gb (c : E3) (a : ℝ) (p : Fin n) (x : Pos n) : ℝ := -(‖x p - c‖ - 2 * mm a) / 50

/-- The exponent of `S_i`. -/
theorem lipAt_Gb (c : E3) (a : ℝ) (p : Fin n) (x : Pos n) : LipAt (Gb c a p) x := by
  unfold Gb
  simp only [div_eq_mul_inv]
  exact ((lipAt_dist p c x).sub (LipAt.const _ x)).neg.mul (LipAt.const _ x)

/-! ### `C²` -/

/-- A distance is smooth off the point. -/
theorem contDiffAt_dist {m : WithTop ℕ∞} (i : Fin n) (c : E3) {x : Pos n} (h : x i ≠ c) :
    ContDiffAt ℝ m (fun y : Pos n => ‖y i - c‖) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i).contDiff.contDiffAt.sub
    contDiffAt_const).norm ℝ (sub_ne_zero.2 h)

/-- `U` is smooth off the nuclei. -/
theorem contDiffAt_Uprod {C : Fin n → E3} {x : Pos n} (h : ∀ i, x i ≠ C i) :
    ContDiffAt ℝ 2 (Uprod C) x := by
  unfold Uprod hyd
  exact contDiffAt_prod fun i _ => ((contDiffAt_dist i (C i) (h i)).neg.exp).div_const _

/-- The exponent of `S_i` is smooth. -/
theorem contDiffAt_Gb {c : E3} {a : ℝ} {p : Fin n} {x : Pos n} (h : x p ≠ c) :
    ContDiffAt ℝ 2 (Gb c a p) x :=
  (((contDiffAt_dist p c h).sub contDiffAt_const).neg).div_const _

end Results.Exchange.Low
