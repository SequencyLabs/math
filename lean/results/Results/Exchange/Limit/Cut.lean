import Results.Exchange.Limit.Step

/-! Package B23: the cut-off `Θ` in the coordinates of the slab. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Limit

variable {n : ℕ}

/-- The midpoint coordinate as a linear map (up to a constant). -/
def midL (C : Fin n → E3) (a : ℝ) (p q : Fin n) : Pos n →L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    ((innerSL ℝ (ax C a p q)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p)
      + (innerSL ℝ (ax C a p q)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) q))

/-- The projection orthogonal to `e`. -/
def perpL (e : E3) : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ e).smulRight e

/-- The transverse part of the position of electron `i`. -/
def trL (C : Fin n → E3) (a : ℝ) (p q i : Fin n) : Pos n →L[ℝ] E3 :=
  (perpL (ax C a p q)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i)

/-- The direction of `D = e·(∇_q - ∇_p)`. -/
def vdir (C : Fin n → E3) (a : ℝ) (p q : Fin n) : Pos n :=
  Pi.single q (ax C a p q) - Pi.single p (ax C a p q)

/-- The conditions of `M_δ` without the slab. -/
def Core (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) (x : Pos n) : Prop :=
  d * a ≤ mid C a p q x ∧ mid C a p q x ≤ (1 - d) * a ∧
    ‖perp (C p) (ax C a p q) (x p)‖ ≤ √a / d ∧ ‖perp (C p) (ax C a p q) (x q)‖ ≤ √a / d ∧
    d * √a ≤ ‖perp (C p) (ax C a p q) (x p) - perp (C p) (ax C a p q) (x q)‖ ∧
    ∀ i, i ≠ p → i ≠ q → ‖x i - C i‖ ≤ 1 / d

/-- `M_δ` is the slab together with `Core`. -/
theorem mem_Mdel {C : Fin n → E3} {a d : ℝ} {p q : Fin n} {x : Pos n} :
    x ∈ Mdel C a p q d ↔ |slab C a p q x| ≤ 2 ∧ Core C a p q d x := Iff.rfl

/-- The midpoint and its linear part. -/
theorem midL_sub (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    midL C a p q x - inner ℝ (ax C a p q) (C p) = mid C a p q x := by
  have h : ∀ y : E3, inner ℝ (y - C p) (ax C a p q)
      = inner ℝ (ax C a p q) y - inner ℝ (ax C a p q) (C p) := fun y => by
    rw [real_inner_comm, inner_sub_right]
  change (1 / 2 : ℝ) * (inner ℝ (ax C a p q) (x p) + inner ℝ (ax C a p q) (x q))
      - inner ℝ (ax C a p q) (C p)
    = (inner ℝ (x p - C p) (ax C a p q) + inner ℝ (x q - C p) (ax C a p q)) / 2
  rw [h, h]
  ring

/-- `perpL` computes `perp`. -/
theorem perpL_sub (c e y : E3) : perpL e y - perpL e c = perp c e y := by
  rw [← map_sub]
  change (y - c) - inner ℝ e (y - c) • e = (y - c) - inner ℝ (y - c) e • e
  rw [real_inner_comm]

/-- The cut-off `Θ`: `1` on the core of `M_(2d)`, `0` outside the core of `M_d`. -/
def cut (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) (x : Pos n) : ℝ :=
  bump (midL C a p q) (inner ℝ (ax C a p q) (C p) + a / 2) (a * (1 / 2 - 2 * d))
      (a * (1 / 2 - d)) x
    * bump (trL C a p q p) (perpL (ax C a p q) (C p)) (√a / (2 * d)) (√a / d) x
    * bump (trL C a p q q) (perpL (ax C a p q) (C p)) (√a / (2 * d)) (√a / d) x
    * (1 - bump (trL C a p q p - trL C a p q q) 0 (d * √a) (2 * d * √a) x)
    * ∏ k ∈ (Finset.univ.erase p).erase q,
        bump (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) k) (C k)
          (1 / (2 * d)) (1 / d) x

/-- The bump is zero outside the outer ball. -/
theorem bump_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Pos n →L[ℝ] E) (c : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {x : Pos n}
    (hx : R ≤ ‖L x - c‖) : bump L c r R x = 0 := by
  by_contra h
  exact absurd (lt_of_bump_ne_zero L c hr hrR h) (not_lt.2 hx)

/-- The norm appearing in the midpoint factor. -/
theorem norm_midL (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    ‖midL C a p q x - (inner ℝ (ax C a p q) (C p) + a / 2)‖ = |mid C a p q x - a / 2| := by
  rw [Real.norm_eq_abs, ← midL_sub]
  congr 1
  ring

/-- The norm appearing in a transverse factor. -/
theorem norm_trL (C : Fin n → E3) (a : ℝ) (p q i : Fin n) (x : Pos n) :
    ‖trL C a p q i x - perpL (ax C a p q) (C p)‖ = ‖perp (C p) (ax C a p q) (x i)‖ := by
  rw [← perpL_sub]
  rfl

/-- The norm appearing in the factor of the distance of `p` and `q`. -/
theorem norm_trL_sub (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    ‖(trL C a p q p - trL C a p q q) x - 0‖
      = ‖perp (C p) (ax C a p q) (x p) - perp (C p) (ax C a p q) (x q)‖ := by
  rw [sub_zero, ← perpL_sub, ← perpL_sub, sub_sub_sub_cancel_right]
  rfl

/-- The support of `Θ` lies in the core of `M_d`. -/
theorem core_of_cut {C : Fin n → E3} {a d : ℝ} {p q : Fin n} (ha : 0 < a) (hd : 0 < d)
    (hd4 : d < 1 / 4) {x : Pos n} (h : cut C a p q d x ≠ 0) : Core C a p q d x := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  unfold cut at h
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have k1 := lt_of_bump_ne_zero _ _ (mul_nonneg ha.le (by linarith))
    (mul_lt_mul_of_pos_left (by linarith) ha) h1
  rw [norm_midL, abs_lt] at k1
  have hr : (0 : ℝ) ≤ √a / (2 * d) := by positivity
  have hrR : √a / (2 * d) < √a / d := div_lt_div_of_pos_left hs hd (by linarith)
  have k2 := lt_of_bump_ne_zero _ _ hr hrR h2
  have k3 := lt_of_bump_ne_zero _ _ hr hrR h3
  rw [norm_trL] at k2 k3
  refine ⟨by nlinarith [k1.1], by nlinarith [k1.2], k2.le, k3.le, ?_, fun i hip hiq => ?_⟩
  · by_contra hc
    rw [not_le] at hc
    refine h4 (sub_eq_zero.2 (bump_eq_one _ _ (by positivity) ?_ ?_).symm)
    · exact mul_lt_mul_of_pos_right (by linarith) hs
    · rw [norm_trL_sub]
      exact hc.le
  · have k5 := lt_of_bump_ne_zero _ _ (r := 1 / (2 * d)) (R := 1 / d) (by positivity)
      (div_lt_div_of_pos_left one_pos hd (by linarith))
      (h5 i (by simp [hip, hiq]))
    exact k5.le

/-- `Θ = 1` on the core of `M_(2d)`. -/
theorem cut_eq_one {C : Fin n → E3} {a d : ℝ} {p q : Fin n} (ha : 0 < a) (hd : 0 < d)
    (hd4 : d < 1 / 4) {x : Pos n} (h : Core C a p q (2 * d) x) : cut C a p q d x = 1 := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hr : (0 : ℝ) ≤ √a / (2 * d) := by positivity
  have hrR : √a / (2 * d) < √a / d := div_lt_div_of_pos_left hs hd (by linarith)
  unfold cut
  have e1 := bump_eq_one (midL C a p q) (inner ℝ (ax C a p q) (C p) + a / 2)
    (r := a * (1 / 2 - 2 * d)) (R := a * (1 / 2 - d)) (mul_nonneg ha.le (by linarith))
    (mul_lt_mul_of_pos_left (by linarith) ha) (x := x) (by
      rw [norm_midL, abs_le]
      constructor <;> nlinarith)
  have e2 := bump_eq_one (trL C a p q p) (perpL (ax C a p q) (C p)) hr hrR (x := x)
    (by rwa [norm_trL])
  have e3 := bump_eq_one (trL C a p q q) (perpL (ax C a p q) (C p)) hr hrR (x := x)
    (by rwa [norm_trL])
  have e4 := bump_eq_zero (trL C a p q p - trL C a p q q) (0 : E3) (r := d * √a)
    (R := 2 * d * √a) (by positivity) (mul_lt_mul_of_pos_right (by linarith) hs) (x := x)
    (by rwa [norm_trL_sub])
  have e5 : ∏ k ∈ (Finset.univ.erase p).erase q,
      bump (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) k) (C k)
        (1 / (2 * d)) (1 / d) x = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    exact bump_eq_one _ _ (by positivity) (div_lt_div_of_pos_left one_pos hd (by linarith))
      (h6 k hk.2.1 hk.1)
  rw [e1, e2, e3, e4, e5]
  ring

/-- The norm of `perpL`. -/
theorem norm_perpL_le {e : E3} (he : ‖e‖ = 1) (y : E3) : ‖perpL e y‖ ≤ 2 * ‖y‖ := by
  change ‖y - inner ℝ e y • e‖ ≤ 2 * ‖y‖
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, he, mul_one, two_mul]
  refine add_le_add le_rfl ((norm_inner_le_norm e y).trans ?_)
  rw [he, one_mul]

/-- The derivative bound of `Θ`. -/
def Kc (n : ℕ) : ℝ := (4 + n) * (4 * Bst)

/-- `Kc` is nonnegative. -/
theorem Kc_nonneg (n : ℕ) : 0 ≤ Kc n :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) Bst_nonneg)

/-- A factor of `Θ` has derivative at most `4 Bst`. -/
theorem nice_factor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Pos n →L[ℝ] E) (c : E) {r R ℓ : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hℓ : 0 ≤ ℓ)
    (hL : ∀ x, ‖L x‖ ≤ ℓ * ‖x‖) (h : 2 * R * ℓ ≤ 4 * (R ^ 2 - r ^ 2)) :
    Nice (bump L c r R) (4 * Bst) := by
  refine (nice_bump L c hr hrR hℓ hL).mono ?_
  have h0 : 0 < R ^ 2 - r ^ 2 := sub_pos.2 (by gcongr)
  rw [mul_assoc, mul_comm (4 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ Bst_nonneg
  rwa [div_mul_eq_mul_div, div_le_iff₀ h0]

/-- `Θ` is a nice function, with a bound that does not depend on `a` or `d`. -/
theorem nice_cut {C : Fin n → E3} {a d : ℝ} {p q : Fin n} (hd : 0 < d) (hd4 : d < 1 / 4)
    (had : 4 / d ^ 2 ≤ a) (hC : Equi a C) (hpq : p ≠ q) : Nice (cut C a p q d) (Kc n) := by
  have hd2 : (0 : ℝ) < d ^ 2 := by positivity
  have hda : 4 ≤ a * d ^ 2 := (div_le_iff₀ hd2).1 had
  have ha : 0 < a := lt_of_lt_of_le (by positivity) had
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hss : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hsd : 2 ≤ √a * d := by
    have h : (2 : ℝ) ^ 2 ≤ (√a * d) ^ 2 := by rw [mul_pow, hss]; linarith
    exact (sq_le_sq₀ zero_le_two (by positivity)).1 h
  have had1 : 4 ≤ a * d := by nlinarith [mul_pos ha hd]
  have hs1 : 1 ≤ √a := by nlinarith
  have he := Flux.norm_ax ha hC hpq
  have hproj : ∀ (i : Fin n) (x : Pos n), ‖x i‖ ≤ ‖x‖ := fun i x => norm_le_pi_norm x i
  have htr : ∀ (i : Fin n) (x : Pos n), ‖trL C a p q i x‖ ≤ 2 * ‖x‖ := fun i x =>
    (norm_perpL_le he (x i)).trans (mul_le_mul_of_nonneg_left (hproj i x) zero_le_two)
  have f1 : Nice (bump (midL C a p q) (inner ℝ (ax C a p q) (C p) + a / 2)
      (a * (1 / 2 - 2 * d)) (a * (1 / 2 - d))) (4 * Bst) := by
    refine nice_factor _ _ (mul_nonneg ha.le (by linarith))
      (mul_lt_mul_of_pos_left (by linarith) ha) zero_le_one (fun x => ?_) ?_
    · have h : ∀ i : Fin n, |inner ℝ (ax C a p q) (x i)| ≤ ‖x‖ := fun i => by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [he, one_mul]
        exact hproj i x
      change ‖(1 / 2 : ℝ) * (inner ℝ (ax C a p q) (x p) + inner ℝ (ax C a p q) (x q))‖ ≤ 1 * ‖x‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have := (abs_add_le _ _).trans (add_le_add (h p) (h q))
      linarith
    · have e : (a * (1 / 2 - d)) ^ 2 - (a * (1 / 2 - 2 * d)) ^ 2 = a * (a * d) * (1 - 3 * d) := by
        ring
      have h1 : 4 ≤ a * d * (4 * (1 - 3 * d)) := by
        have : (1 : ℝ) ≤ 4 * (1 - 3 * d) := by linarith
        nlinarith
      rw [e]
      nlinarith [mul_pos ha hd]
  have htf : ∀ i : Fin n, Nice (bump (trL C a p q i) (perpL (ax C a p q) (C p)) (√a / (2 * d))
      (√a / d)) (4 * Bst) := by
    intro i
    refine nice_factor _ _ (by positivity) (div_lt_div_of_pos_left hs hd (by linarith))
      zero_le_two (htr i) ?_
    have e : (√a / d) ^ 2 - (√a / (2 * d)) ^ 2 = 3 / 4 * (√a ^ 2 / d ^ 2) := by
      field_simp
      ring
    have e2 : 2 * (√a / d) * 2 = 4 * (√a * d) / d ^ 2 := by
      field_simp
      ring
    rw [e, e2, show 4 * (3 / 4 * (√a ^ 2 / d ^ 2)) = 3 * √a ^ 2 / d ^ 2 by ring]
    refine div_le_div_of_nonneg_right ?_ hd2.le
    nlinarith
  have f4 : Nice (bump (trL C a p q p - trL C a p q q) (0 : E3) (d * √a) (2 * d * √a))
      (4 * Bst) := by
    refine nice_factor _ _ (by positivity) (mul_lt_mul_of_pos_right (by linarith) hs)
      (by norm_num : (0 : ℝ) ≤ 4) (fun x => ?_) ?_
    · change ‖trL C a p q p x - trL C a p q q x‖ ≤ 4 * ‖x‖
      refine (norm_sub_le _ _).trans ?_
      have h1 := htr p x
      have h2 := htr q x
      linarith
    · nlinarith [mul_pos hd hs]
  have f5 : ∀ k : Fin n, Nice (bump (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => E3) k) (C k) (1 / (2 * d)) (1 / d)) (4 * Bst) := by
    intro k
    refine nice_factor _ _ (by positivity) (div_lt_div_of_pos_left one_pos hd (by linarith))
      zero_le_one (fun x => by rw [one_mul]; exact hproj k x) ?_
    have e : (1 / d) ^ 2 - (1 / (2 * d)) ^ 2 = 3 / 4 / d ^ 2 := by
      field_simp
      ring
    have e2 : 2 * (1 / d) * 1 = 2 * d / d ^ 2 := by
      field_simp
    rw [e, e2, show 4 * (3 / 4 / d ^ 2) = 3 / d ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) hd2.le
  have h := (((f1.mul (htf p)).mul (htf q)).mul f4.one_sub).mul
    (Nice.prod ((Finset.univ.erase p).erase q) fun k _ => f5 k)
  refine h.mono ?_
  have hc : ((Finset.univ.erase p).erase q).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hc' : (((Finset.univ.erase p).erase q).card : ℝ) ≤ n := by exact_mod_cast hc
  have := mul_le_mul_of_nonneg_right hc' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Bst_nonneg)
  unfold Kc
  linarith

/-! ### Invariances -/

/-- A bump does not change along a direction in the kernel. -/
theorem bump_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Pos n →L[ℝ] E) (c : E) (r R : ℝ) {v : Pos n} (hv : L v = 0) (x : Pos n) (t : ℝ) :
    bump L c r R (x + t • v) = bump L c r R x := by
  simp only [bump, map_add, map_smul, hv, smul_zero, add_zero]

/-- The component `p` of the direction. -/
theorem vdir_p (C : Fin n → E3) (a : ℝ) {p q : Fin n} (hpq : p ≠ q) :
    vdir C a p q p = -ax C a p q := by
  simp [vdir, hpq]

/-- The component `q` of the direction. -/
theorem vdir_q (C : Fin n → E3) (a : ℝ) {p q : Fin n} (hpq : p ≠ q) :
    vdir C a p q q = ax C a p q := by
  simp [vdir, hpq.symm]

/-- The other components of the direction vanish. -/
theorem vdir_other (C : Fin n → E3) (a : ℝ) {p q k : Fin n} (hkp : k ≠ p) (hkq : k ≠ q) :
    vdir C a p q k = 0 := by
  simp [vdir, hkp, hkq]

section

variable {C : Fin n → E3} {a : ℝ} {p q : Fin n} (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q)
include ha hC hpq

/-- `Θ` is constant along `D`. -/
theorem cut_add (d : ℝ) (x : Pos n) (t : ℝ) :
    cut C a p q d (x + t • vdir C a p q) = cut C a p q d x := by
  have he := Flux.norm_ax ha hC hpq
  have hee : inner ℝ (ax C a p q) (ax C a p q) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hP : perpL (ax C a p q) (ax C a p q) = 0 := by
    change ax C a p q - inner ℝ (ax C a p q) (ax C a p q) • ax C a p q = 0
    rw [hee, one_smul, sub_self]
  have h1 : midL C a p q (vdir C a p q) = 0 := by
    change (1 / 2 : ℝ) * (inner ℝ (ax C a p q) (vdir C a p q p)
      + inner ℝ (ax C a p q) (vdir C a p q q)) = 0
    rw [vdir_p C a hpq, vdir_q C a hpq, inner_neg_right, neg_add_cancel, mul_zero]
  have h2 : trL C a p q p (vdir C a p q) = 0 := by
    change perpL (ax C a p q) (vdir C a p q p) = 0
    rw [vdir_p C a hpq, map_neg, hP, neg_zero]
  have h3 : trL C a p q q (vdir C a p q) = 0 := by
    change perpL (ax C a p q) (vdir C a p q q) = 0
    rw [vdir_q C a hpq, hP]
  have h4 : (trL C a p q p - trL C a p q q) (vdir C a p q) = 0 := by
    change trL C a p q p (vdir C a p q) - trL C a p q q (vdir C a p q) = 0
    rw [h2, h3, sub_zero]
  have h5 : ∏ k ∈ (Finset.univ.erase p).erase q,
      bump (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) k) (C k)
        (1 / (2 * d)) (1 / d) (x + t • vdir C a p q)
      = ∏ k ∈ (Finset.univ.erase p).erase q,
        bump (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) k) (C k)
          (1 / (2 * d)) (1 / d) x := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    exact bump_add _ _ _ _ (vdir_other C a hk.2.1 hk.1) x t
  unfold cut
  rw [bump_add _ _ _ _ h1, bump_add _ _ _ _ h2, bump_add _ _ _ _ h3, bump_add _ _ _ _ h4, h5]

/-- The slab coordinate grows with speed `2` along `D`. -/
theorem slab_add (x : Pos n) (t : ℝ) :
    slab C a p q (x + t • vdir C a p q) = slab C a p q x + 2 * t := by
  have he := Flux.norm_ax ha hC hpq
  have hee : inner ℝ (ax C a p q) (ax C a p q) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [slab, Pi.add_apply, Pi.smul_apply, vdir_p C a hpq, vdir_q C a hpq, inner_sub_left,
    inner_add_left, real_inner_smul_left, inner_neg_left, hee]
  ring

end

/-! ### The exchange of `p` and `q` -/

/-- The slab coordinate changes sign. -/
theorem slab_swap (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) :
    slab C a p q (x ∘ Equiv.swap p q) = -slab C a p q x := by
  simp only [slab, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [← inner_neg_left, neg_sub]

/-- The other electrons stay. -/
theorem swap_other {p q k : Fin n} (hk : k ∈ (Finset.univ.erase p).erase q) (x : Pos n) :
    (x ∘ Equiv.swap p q) k = x k := by
  simp only [Finset.mem_erase] at hk
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1]

/-- `Θ` is symmetric. -/
theorem cut_swap (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) (x : Pos n) :
    cut C a p q d (x ∘ Equiv.swap p q) = cut C a p q d x := by
  have h1 : midL C a p q (x ∘ Equiv.swap p q) = midL C a p q x := by
    change (1 / 2 : ℝ) * (inner ℝ (ax C a p q) (x (Equiv.swap p q p))
        + inner ℝ (ax C a p q) (x (Equiv.swap p q q)))
      = (1 / 2 : ℝ) * (inner ℝ (ax C a p q) (x p) + inner ℝ (ax C a p q) (x q))
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  have h2 : trL C a p q p (x ∘ Equiv.swap p q) = trL C a p q q x := by
    change perpL (ax C a p q) (x (Equiv.swap p q p)) = perpL (ax C a p q) (x q)
    rw [Equiv.swap_apply_left]
  have h3 : trL C a p q q (x ∘ Equiv.swap p q) = trL C a p q p x := by
    change perpL (ax C a p q) (x (Equiv.swap p q q)) = perpL (ax C a p q) (x p)
    rw [Equiv.swap_apply_right]
  have h4 : bump (trL C a p q p - trL C a p q q) 0 (d * √a) (2 * d * √a) (x ∘ Equiv.swap p q)
      = bump (trL C a p q p - trL C a p q q) 0 (d * √a) (2 * d * √a) x := by
    have e : (trL C a p q p - trL C a p q q) (x ∘ Equiv.swap p q)
        = -((trL C a p q p - trL C a p q q) x) := by
      change trL C a p q p (x ∘ Equiv.swap p q) - trL C a p q q (x ∘ Equiv.swap p q)
        = -(trL C a p q p x - trL C a p q q x)
      rw [h2, h3, neg_sub]
    simp only [bump, e, sub_zero, norm_neg]
  have h5 : ∏ k ∈ (Finset.univ.erase p).erase q,
      bump (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) k) (C k)
        (1 / (2 * d)) (1 / d) (x ∘ Equiv.swap p q)
      = ∏ k ∈ (Finset.univ.erase p).erase q,
        bump (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) k) (C k)
          (1 / (2 * d)) (1 / d) x := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [bump, ContinuousLinearMap.proj_apply, swap_other hk]
  have h2' : ∀ c r R, bump (trL C a p q p) c r R (x ∘ Equiv.swap p q)
      = bump (trL C a p q q) c r R x := fun c r R => by simp only [bump, h2]
  have h3' : ∀ c r R, bump (trL C a p q q) c r R (x ∘ Equiv.swap p q)
      = bump (trL C a p q p) c r R x := fun c r R => by simp only [bump, h3]
  have h1' : ∀ c r R, bump (midL C a p q) c r R (x ∘ Equiv.swap p q)
      = bump (midL C a p q) c r R x := fun c r R => by simp only [bump, h1]
  unfold cut
  rw [h1', h2', h3', h4, h5]
  ring

/-- The part of the slab in the core of `M_d` is bounded. -/
theorem bounded_core {C : Fin n → E3} {a d : ℝ} {p q : Fin n} (ha : 0 < a) (hC : Equi a C)
    (hpq : p ≠ q) : ∃ M : ℝ, ∀ x, |slab C a p q x| ≤ 2 → Core C a p q d x → ‖x‖ ≤ M := by
  have he := Flux.norm_ax ha hC hpq
  set e := ax C a p q with hedef
  set L : ℝ := |d * a| + |(1 - d) * a| + 2 + |inner ℝ e (C p)| with hL
  set T : ℝ := |√a / d| + ‖perpL e (C p)‖ with hT
  refine ⟨∑ i, (‖C i‖ + |1 / d|) + (L + 2 * ‖C p‖ + T + ‖C p‖), fun x hs hc => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hc
  have hsum : 0 ≤ ∑ i, (‖C i‖ + |1 / d|) := Finset.sum_nonneg fun i _ => by positivity
  have hL0 : 0 ≤ L + 2 * ‖C p‖ + T + ‖C p‖ := by positivity
  have hsl : slab C a p q x = inner ℝ (x q - C p) e - inner ℝ (x p - C p) e := by
    rw [slab, ← inner_sub_left, sub_sub_sub_cancel_right]
  have hmid : |mid C a p q x| ≤ |d * a| + |(1 - d) * a| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (d * a), abs_nonneg ((1 - d) * a)]
    · linarith [le_abs_self ((1 - d) * a), abs_nonneg (d * a)]
  have key : ∀ i : Fin n, |inner ℝ (x i - C p) e| ≤ |d * a| + |(1 - d) * a| + 2 →
      ‖perp (C p) e (x i)‖ ≤ √a / d → ‖x i‖ ≤ L + 2 * ‖C p‖ + T + ‖C p‖ := by
    intro i hl ht
    have e1 : x i = (perp (C p) e (x i) + inner ℝ (x i - C p) e • e) + C p := by
      rw [perp, sub_add_cancel, sub_add_cancel]
    have h : ‖x i‖ ≤ ‖perp (C p) e (x i)‖ + |inner ℝ (x i - C p) e| + ‖C p‖ := by
      conv_lhs => rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have h' : √a / d ≤ T := (le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _))
    have h'' : |d * a| + |(1 - d) * a| + 2 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
    linarith [norm_nonneg (C p)]
  have hlp : |inner ℝ (x p - C p) e| ≤ |d * a| + |(1 - d) * a| + 2 := by
    have e1 : inner ℝ (x p - C p) e = mid C a p q x - slab C a p q x / 2 := by
      rw [hsl, mid, ← hedef]; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two]
    linarith
  have hlq : |inner ℝ (x q - C p) e| ≤ |d * a| + |(1 - d) * a| + 2 := by
    have e1 : inner ℝ (x q - C p) e = mid C a p q x + slab C a p q x / 2 := by
      rw [hsl, mid, ← hedef]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    linarith
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hsum hL0)).2 fun i => ?_
  by_cases hip : i = p
  · subst hip
    exact (key _ hlp h3).trans (le_add_of_nonneg_left hsum)
  by_cases hiq : i = q
  · subst hiq
    exact (key _ hlq h4).trans (le_add_of_nonneg_left hsum)
  have h : ‖x i‖ ≤ ‖C i‖ + |1 / d| := by
    have := norm_le_norm_add_norm_sub' (x i) (C i)
    exact this.trans (add_le_add le_rfl ((h6 i hip hiq).trans (le_abs_self _)))
  refine h.trans (le_add_of_le_of_nonneg ?_ hL0)
  exact Finset.single_le_sum (f := fun i => ‖C i‖ + |1 / d|) (fun i _ => by positivity)
    (Finset.mem_univ i)

end Results.Exchange.Limit
