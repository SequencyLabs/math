/-
D69N formalization, the route to `WitnessHartree`: auxiliary facts for the parts (c), (d) of node Q1
(`D69N/Route/ResponseProps.lean`): polynomials times the ground state of two hydrogen atoms.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.ResponseGap
public import D69N.Route.Responses

/-!
# Polynomials times the ground state of two hydrogen atoms

`T = h_X + h_Y + 1`, `p(X,Y) = φ(X) φ(Y)`, and `timesGs P = P p`.

* `ResponseProps.PolyBdd P`: `|P(X,Y)| ≤ C (1 + |X|)^k (1 + |Y|)^k`; then `(1 + |x_i|)^m P p ∈ L²`
  (`ResponseProps.PolyBdd.memLp_pow`).  It holds for `dd`, `qd`, `resF`, `resG`.
* `ResponseProps.IsSol l k α β P`: `(α + β (|X| + |Y|)) P p` is in `H¹`, and `T` maps it to
  `fac l k α β P p ∈ L²`.  It holds for products of harmonic polynomials of the degrees `l`, `k`
  (`ResponseProps.isSol_mul`, from H6 and F7) and is stable under linear combinations; so it holds
  for `dd` and `qd` (`ResponseProps.isSol_dd`, `ResponseProps.isSol_qd`).
* `ResponseProps.fac_dd`, `ResponseProps.fac_qd`: `fac dd = dd + resF`, `fac qd = qd + resG` for the
  coefficients of the certificate.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

namespace ResponseProps

/-! ## Polynomials times the ground state -/

theorem measurable_hyd1 : Measurable hyd := by
  unfold hyd
  fun_prop

/-- `F(z) φ(z)` is in `L²(ℝ³)` if `|F(z)| ≤ C (1 + |z|)^k`. -/
theorem memLp_mul_hyd {F : E3 → ℝ} (hF : Measurable F) {C : ℝ} {k : ℕ}
    (h : ∀ z, |F z| ≤ C * (1 + ‖z‖) ^ k) :
    MemLp (fun x : Pos 1 => ((F (x 0) * hyd (x 0) : ℝ) : ℂ)) 2 volume := by
  have hm : Measurable fun x : Pos 1 => F (x 0) * hyd (x 0) :=
    (hF.comp (measurable_pi_apply 0)).mul (measurable_hyd1.comp (measurable_pi_apply 0))
  refine (memLp_radial_poly_exp C k).of_le_mul (c := 1 / Real.sqrt Real.pi)
    (Complex.measurable_ofReal.comp hm).aestronglyMeasurable (.of_forall fun x => ?_)
  have h1 := h (x 0)
  have h2 : 0 ≤ C * (1 + ‖x 0‖) ^ k := (abs_nonneg _).trans h1
  have h3 : 0 ≤ hyd (x 0) := by unfold hyd; positivity
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg h3,
    abs_of_nonneg (mul_nonneg h2 (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right h1 h3).trans (le_of_eq ?_)
  rw [hyd]
  ring

/-- `(1 + |x_i|)^m P(X,Y) p(X,Y)` is in `L²` if `|P(X,Y)| ≤ C (1 + |X|)^k (1 + |Y|)^k`. -/
theorem memLp_pow_timesGs {P : E3 → E3 → ℝ} (hP : Measurable fun q : E3 × E3 => P q.1 q.2)
    {C : ℝ} {k : ℕ} (h : ∀ X Y, |P X Y| ≤ C * ((1 + ‖X‖) ^ k * (1 + ‖Y‖) ^ k)) (i : Fin 2)
    (m : ℕ) : MemLp (fun x => (((‖x i‖ + 1) ^ m : ℝ) : ℂ) * timesGs P x) 2 volume := by
  have g := memLp_mul_hyd (F := fun z => (1 + ‖z‖) ^ (k + m)) (by fun_prop) (C := 1) (k := k + m)
    fun z => by rw [abs_of_nonneg (by positivity), one_mul]
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (h 0 0)
    simpa using this
  have hx : ∀ j : Fin 2, Measurable fun x : Pos 2 => x j := fun j => measurable_pi_apply j
  have hm : Measurable fun x : Pos 2 => P (x 0) (x 1) * pairGs x :=
    (hP.comp ((hx 0).prodMk (hx 1))).mul
      ((measurable_hyd1.comp (hx 0)).mul (measurable_hyd1.comp (hx 1)))
  refine (memLp_tens (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) g g).of_le_mul (c := C)
    ((Complex.measurable_ofReal.comp (by fun_prop)).mul
      (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable (.of_forall fun x => ?_)
  have e : tens (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
      (fun x : Pos 1 => (((1 + ‖x 0‖) ^ (k + m) * hyd (x 0) : ℝ) : ℂ))
      (fun x : Pos 1 => (((1 + ‖x 0‖) ^ (k + m) * hyd (x 0) : ℝ) : ℂ)) x
      = (((1 + ‖x 0‖) ^ (k + m) * (1 + ‖x 1‖) ^ (k + m) * pairGs x : ℝ) : ℂ) := by
    change (((1 + ‖x 0‖) ^ (k + m) * hyd (x 0) : ℝ) : ℂ)
      * (((1 + ‖x 1‖) ^ (k + m) * hyd (x 1) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, pairGs]
    congr 1
    ring
  have hp : 0 ≤ pairGs x := by unfold pairGs hyd; positivity
  have hi : (‖x i‖ + 1) ^ m ≤ (1 + ‖x 0‖) ^ m * (1 + ‖x 1‖) ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h0 := norm_nonneg (x 0)
    have h1 := norm_nonneg (x 1)
    fin_cases i
    · change ‖x 0‖ + 1 ≤ _
      nlinarith
    · change ‖x 1‖ + 1 ≤ _
      nlinarith
  have e₁ : |(‖x i‖ + 1) ^ m * (P (x 0) (x 1) * pairGs x)|
      = (‖x i‖ + 1) ^ m * (|P (x 0) (x 1)| * pairGs x) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (by positivity)]
  have e₂ : |(1 + ‖x 0‖) ^ (k + m) * (1 + ‖x 1‖) ^ (k + m) * pairGs x|
      = (1 + ‖x 0‖) ^ (k + m) * (1 + ‖x 1‖) ^ (k + m) * pairGs x :=
    abs_of_nonneg (by positivity)
  rw [e, timesGs, ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, e₁, e₂]
  calc (‖x i‖ + 1) ^ m * (|P (x 0) (x 1)| * pairGs x)
      ≤ ((1 + ‖x 0‖) ^ m * (1 + ‖x 1‖) ^ m)
        * (C * ((1 + ‖x 0‖) ^ k * (1 + ‖x 1‖) ^ k) * pairGs x) :=
        mul_le_mul hi (mul_le_mul_of_nonneg_right (h _ _) hp) (by positivity) (by positivity)
    _ = C * ((1 + ‖x 0‖) ^ (k + m) * (1 + ‖x 1‖) ^ (k + m) * pairGs x) := by
        rw [pow_add, pow_add]
        ring

/-- A measurable function `P` with `|P(X,Y)| ≤ C (1 + |X|)^k (1 + |Y|)^k`. -/
def PolyBdd (P : E3 → E3 → ℝ) : Prop :=
  (Measurable fun q : E3 × E3 => P q.1 q.2) ∧
    ∃ (C : ℝ) (k : ℕ), ∀ X Y, |P X Y| ≤ C * ((1 + ‖X‖) ^ k * (1 + ‖Y‖) ^ k)

theorem PolyBdd.memLp_pow {P : E3 → E3 → ℝ} (h : PolyBdd P) (i : Fin 2) (m : ℕ) :
    MemLp (fun x => (((‖x i‖ + 1) ^ m : ℝ) : ℂ) * timesGs P x) 2 volume := by
  obtain ⟨hm, C, k, hb⟩ := h
  exact memLp_pow_timesGs hm hb i m

theorem PolyBdd.memLp {P : E3 → E3 → ℝ} (h : PolyBdd P) : MemLp (timesGs P) 2 volume := by
  simpa using h.memLp_pow 0 0

theorem measurable_coord (a : Fin 3) : Measurable fun z : E3 => z a :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a).continuous.measurable

theorem measurable_dd : Measurable fun q : E3 × E3 => dd q.1 q.2 := by
  have h0 : ∀ a, Measurable fun q : E3 × E3 => q.1 a := fun a =>
    (measurable_coord a).comp measurable_fst
  have h1 : ∀ a, Measurable fun q : E3 × E3 => q.2 a := fun a =>
    (measurable_coord a).comp measurable_snd
  exact (((h0 0).mul (h1 0)).add ((h0 1).mul (h1 1))).sub (((h0 2).const_mul 2).mul (h1 2))

theorem measurable_quad : Measurable quad :=
  ((measurable_coord 2).pow_const 2).sub
    ((((measurable_coord 0).pow_const 2).add ((measurable_coord 1).pow_const 2)).div_const 2)

theorem measurable_qd : Measurable fun q : E3 × E3 => qd q.1 q.2 := by
  have h0 : ∀ a, Measurable fun q : E3 × E3 => q.1 a := fun a =>
    (measurable_coord a).comp measurable_fst
  have h1 : ∀ a, Measurable fun q : E3 × E3 => q.2 a := fun a =>
    (measurable_coord a).comp measurable_snd
  exact (((measurable_quad.comp measurable_fst).const_mul (-3)).mul (h1 2)).add
    (((h0 2).const_mul 3).mul (((h0 0).mul (h1 0)).add ((h0 1).mul (h1 1))))

/-- `|dd| ≤ 4 |X| |Y|`. -/
theorem abs_dd_le (X Y : E3) : |dd X Y| ≤ 4 * (‖X‖ * ‖Y‖) := by
  have h : ∀ a, |X a * Y a| ≤ ‖X‖ * ‖Y‖ := fun a => by
    rw [abs_mul]
    exact mul_le_mul (abs_coord_le X a) (abs_coord_le Y a) (abs_nonneg _) (norm_nonneg _)
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  rw [dd, abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem abs_mul_coord_le (z : E3) (a b : Fin 3) : |z a * z b| ≤ ‖z‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (abs_coord_le z a) (abs_coord_le z b) (abs_nonneg _) (norm_nonneg _)

/-- `|𝒯(z)| ≤ 2 |z|²`. -/
theorem abs_quad_le (z : E3) : |quad z| ≤ 2 * ‖z‖ ^ 2 := by
  have h0 := abs_le.1 (abs_mul_coord_le z 0 0)
  have h1 := abs_le.1 (abs_mul_coord_le z 1 1)
  have h2 := abs_le.1 (abs_mul_coord_le z 2 2)
  rw [quad, abs_le]
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- `|qd| ≤ 12 |X|² |Y|`. -/
theorem abs_qd_le (X Y : E3) : |qd X Y| ≤ 12 * (‖X‖ ^ 2 * ‖Y‖) := by
  have h : ∀ a, |X 2 * X a * Y a| ≤ ‖X‖ ^ 2 * ‖Y‖ := fun a => by
    rw [abs_mul]
    exact mul_le_mul (abs_mul_coord_le X 2 a) (abs_coord_le Y a) (abs_nonneg _) (by positivity)
  have h2 : |quad X * Y 2| ≤ 2 * ‖X‖ ^ 2 * ‖Y‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_quad_le X) (abs_coord_le Y 2) (abs_nonneg _) (by positivity)
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 h2
  rw [qd, abs_le]
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- If `|P| ≤ C |X| |Y| (1 + |X|)` and `|S| ≤ D (1 + 1/|X|) (1 + 1/|Y|) (1 + |X|) (1 + |Y|)`, then
`S P` is polynomially bounded. -/
theorem polyBdd_mul {S P : E3 → E3 → ℝ} (hS : Measurable fun q : E3 × E3 => S q.1 q.2)
    (hP : Measurable fun q : E3 × E3 => P q.1 q.2) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ X Y, |P X Y| ≤ C * (‖X‖ * ‖Y‖ * (1 + ‖X‖)))
    (h' : ∀ X Y, |S X Y| ≤ D * ((1 + ‖X‖⁻¹) * (1 + ‖Y‖⁻¹) * ((1 + ‖X‖) * (1 + ‖Y‖)))) :
    PolyBdd fun X Y => S X Y * P X Y := by
  refine ⟨hS.mul hP, D * C, 3, fun X Y => ?_⟩
  have hr := norm_nonneg X
  have hs := norm_nonneg Y
  have key : ∀ t : ℝ, 0 ≤ t → (1 + t⁻¹) * t ≤ 1 + t := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · rw [add_mul, inv_mul_cancel₀ ht.ne']
      linarith
  rw [abs_mul]
  calc |S X Y| * |P X Y|
      ≤ (D * ((1 + ‖X‖⁻¹) * (1 + ‖Y‖⁻¹) * ((1 + ‖X‖) * (1 + ‖Y‖))))
        * (C * (‖X‖ * ‖Y‖ * (1 + ‖X‖))) :=
        mul_le_mul (h' X Y) (h X Y) (abs_nonneg _) (by positivity)
    _ = D * C * (((1 + ‖X‖⁻¹) * ‖X‖) * ((1 + ‖Y‖⁻¹) * ‖Y‖)
        * ((1 + ‖X‖) ^ 2 * (1 + ‖Y‖))) := by ring
    _ ≤ D * C * (((1 + ‖X‖) * (1 + ‖Y‖)) * ((1 + ‖X‖) ^ 2 * (1 + ‖Y‖))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul (key _ hr)
          (key _ hs) (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ ≤ D * C * ((1 + ‖X‖) ^ 3 * (1 + ‖Y‖) ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (1 + ‖Y‖) ^ 2 ≤ (1 + ‖Y‖) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + ‖X‖) ^ 3)]

theorem abs_dd_le' (X Y : E3) : |dd X Y| ≤ 12 * (‖X‖ * ‖Y‖ * (1 + ‖X‖)) := by
  refine (abs_dd_le X Y).trans ?_
  have h1 := mul_nonneg (norm_nonneg X) (norm_nonneg Y)
  nlinarith [mul_nonneg h1 (norm_nonneg X)]

theorem abs_qd_le' (X Y : E3) : |qd X Y| ≤ 12 * (‖X‖ * ‖Y‖ * (1 + ‖X‖)) := by
  refine (abs_qd_le X Y).trans ?_
  have h1 := mul_nonneg (norm_nonneg X) (norm_nonneg Y)
  nlinarith

theorem one_le_aux (X Y : E3) :
    1 ≤ (1 + ‖X‖⁻¹) * (1 + ‖Y‖⁻¹) * ((1 + ‖X‖) * (1 + ‖Y‖)) := by
  have h : ∀ z : E3, (1 : ℝ) ≤ 1 + ‖z‖ ∧ (1 : ℝ) ≤ 1 + ‖z‖⁻¹ := fun z =>
    ⟨by linarith [norm_nonneg z], by linarith [inv_nonneg.2 (norm_nonneg z)]⟩
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h X).2 (h Y).2)
    (one_le_mul_of_one_le_of_one_le (h X).1 (h Y).1)

theorem polyBdd_dd : PolyBdd dd := by
  have h := polyBdd_mul (S := fun _ _ => 1) measurable_const measurable_dd (by norm_num)
    zero_le_one abs_dd_le' fun X Y => by simpa using one_le_aux X Y
  simpa using h

theorem polyBdd_qd : PolyBdd qd := by
  have h := polyBdd_mul (S := fun _ _ => 1) measurable_const measurable_qd (by norm_num)
    zero_le_one abs_qd_le' fun X Y => by simpa using one_le_aux X Y
  simpa using h

/-- `|a₁ s/r + a₂/r + a₃ r/s + a₄/s + a₅| ≤ (|a₁| + … + |a₅|) (1 + 1/r)(1 + 1/s)(1 + r)(1 + s)`. -/
theorem abs_residual_le (a₁ a₂ a₃ a₄ a₅ : ℝ) {r s u v : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : |a₁ * (s * u) + a₂ * u + a₃ * (r * v) + a₄ * v + a₅|
      ≤ (|a₁| + |a₂| + |a₃| + |a₄| + |a₅|) * ((1 + u) * (1 + v) * ((1 + r) * (1 + s))) := by
  set M := (1 + u) * (1 + v) * ((1 + r) * (1 + s)) with hM
  have e : M = 1 + u + v + r + s + u * v + r * s + u * r + s * u + r * v + v * s
      + u * v * r + u * v * s + u * r * s + v * r * s + u * v * r * s := by
    rw [hM]; ring
  have p1 : 0 ≤ s * u := by positivity
  have p2 : 0 ≤ r * v := by positivity
  have p3 : 0 ≤ u * v + r * s + u * r + v * s
      + u * v * r + u * v * s + u * r * s + v * r * s + u * v * r * s := by positivity
  have h1 : s * u ≤ M := by linarith
  have h2 : u ≤ M := by linarith
  have h3 : r * v ≤ M := by linarith
  have h4 : v ≤ M := by linarith
  have h5 : 1 ≤ M := by linarith
  have q : ∀ a t : ℝ, 0 ≤ t → t ≤ M → |a * t| ≤ |a| * M := fun a t ht h => by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg a)
  have h6 := q a₅ 1 zero_le_one h5
  rw [mul_one] at h6
  calc _ ≤ |a₁ * (s * u)| + |a₂ * u| + |a₃ * (r * v)| + |a₄ * v| + |a₅| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ |a₁| * M + |a₂| * M + |a₃| * M + |a₄| * M + |a₅| * M := by
        linarith [q a₁ _ p1 h1, q a₂ _ hu h2, q a₃ _ p2 h3, q a₄ _ hv h4]
    _ = _ := by ring

theorem polyBdd_resF : PolyBdd resF := by
  refine polyBdd_mul (P := dd) (by fun_prop) measurable_dd (by norm_num)
    (D := |1 / 6| + |-1 / 12| + |1 / 6| + |-1 / 12| + |-1 / 3|) (by positivity) abs_dd_le'
    fun X Y => ?_
  refine le_of_eq_of_le ?_ (abs_residual_le _ _ _ _ _ (norm_nonneg X) (norm_nonneg Y)
    (inv_nonneg.2 (norm_nonneg X)) (inv_nonneg.2 (norm_nonneg Y)))
  congr 1
  ring

theorem polyBdd_resG : PolyBdd resG := by
  refine polyBdd_mul (P := qd) (by fun_prop) measurable_qd (by norm_num)
    (D := |1 / 4| + |-1 / 24| + |1 / 8| + |-1 / 12| + |-3 / 8|) (by positivity) abs_qd_le'
    fun X Y => ?_
  refine le_of_eq_of_le ?_ (abs_residual_le _ _ _ _ _ (norm_nonneg X) (norm_nonneg Y)
    (inv_nonneg.2 (norm_nonneg X)) (inv_nonneg.2 (norm_nonneg Y)))
  congr 1
  ring

/-! ## The approximate responses -/

/-- The factor `[l (α + β s)/r + (l + 1) β (1 - 1/r)] + [k (α + β r)/s + (k + 1) β (1 - 1/s)]`,
`r = |X|`, `s = |Y|`, produced by `T` acting on `(α + β (r + s)) H(X) K(Y) p` for harmonic
polynomials `H`, `K` of degrees `l`, `k`. -/
noncomputable def fac (l k : ℕ) (α β : ℝ) (X Y : E3) : ℝ :=
  l * (α + β * ‖Y‖) / ‖X‖ + (l + 1) * β * (1 - 1 / ‖X‖)
    + (k * (α + β * ‖X‖) / ‖Y‖ + (k + 1) * β * (1 - 1 / ‖Y‖))

/-- `(α + β (|X| + |Y|)) P p` is a function `f ∈ H¹` with `T f = fac P p`, and `fac P p ∈ L²`. -/
def IsSol (l k : ℕ) (α β : ℝ) (P : E3 → E3 → ℝ) : Prop :=
  MemLp (timesGs fun X Y => fac l k α β X Y * P X Y) 2 volume ∧ ∃ f : H1Fun 2,
    (∀ x, f.ψ x = timesGs (fun X Y => (α + β * (‖X‖ + ‖Y‖)) * P X Y) x) ∧
    WeakEq (labPot (fun _ => {0}) ∅ 1) f (timesGs fun X Y => fac l k α β X Y * P X Y)

/-- Linear combinations of solutions are solutions. -/
theorem IsSol.comb {l k : ℕ} {α β : ℝ} {P Q : E3 → E3 → ℝ} (hP : IsSol l k α β P)
    (hQ : IsSol l k α β Q) (a b : ℝ) : IsSol l k α β fun X Y => a * P X Y + b * Q X Y := by
  obtain ⟨m1, f, hf, ef⟩ := hP
  obtain ⟨m2, g, hg, eg⟩ := hQ
  have e : ∀ (F : E3 → E3 → ℝ) x, timesGs (fun X Y => F X Y * (a * P X Y + b * Q X Y)) x
      = a * timesGs (fun X Y => F X Y * P X Y) x + b * timesGs (fun X Y => F X Y * Q X Y) x :=
    fun F x => by
      simp only [timesGs]
      push_cast
      ring
  refine ⟨?_, H1Fun.comb a b f g, fun x => ?_, ?_⟩
  · rw [funext (e _)]
    exact (m1.const_mul _).add (m2.const_mul _)
  · rw [e, ← hf, ← hg]
    rfl
  · rw [funext (e _)]
    exact weakEq_comb _ _ m1 m2 ef eg

/-- The right-hand side of H6 is in `L²` if `H` vanishes at `0` at least linearly. -/
theorem memLp_Gr {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) {C : ℝ}
    (hH : ∀ z, |H z| ≤ C * (‖z‖ * (1 + ‖z‖))) (α β : ℝ) :
    MemLp (fun x : Pos 1 => ((Gr H l α β (x 0) : ℝ) : ℂ)) 2 volume := by
  have hm := hD.smooth.continuous.measurable
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hH (EuclideanSpace.single 0 1))
    rw [PiLp.norm_single, norm_one] at h1
    linarith
  refine memLp_mul_hyd (F := fun z => (l * α / ‖z‖ + (l + 1) * β * (1 - 1 / ‖z‖)) * H z)
    (by fun_prop) (C := (l * |α| + 2 * ((l + 1) * |β|)) * C) (k := 2) fun z => ?_
  have hr := norm_nonneg z
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hu : 0 ≤ ‖z‖⁻¹ := inv_nonneg.2 hr
  have hur : ‖z‖⁻¹ * ‖z‖ ≤ 1 := inv_mul_le_one
  have h1 : |l * α / ‖z‖ + (l + 1) * β * (1 - 1 / ‖z‖)|
      ≤ (l * |α| + 2 * ((l + 1) * |β|)) * (1 + ‖z‖⁻¹) := by
    have h2 : |l * α / ‖z‖| = l * |α| * ‖z‖⁻¹ := by
      rw [abs_div, abs_mul, abs_of_nonneg hl, abs_of_nonneg hr, div_eq_mul_inv]
    have h3 : |(l + 1) * β * (1 - 1 / ‖z‖)| ≤ (l + 1) * |β| * (1 + ‖z‖⁻¹) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1), one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine (abs_add_le _ _).trans ?_
    rw [h2]
    have h4 : 0 ≤ l * |α| := by positivity
    have h5 : 0 ≤ (l + 1) * |β| * (1 + ‖z‖⁻¹) := by positivity
    nlinarith
  rw [abs_mul]
  calc _ ≤ ((l * |α| + 2 * ((l + 1) * |β|)) * (1 + ‖z‖⁻¹)) * (C * (‖z‖ * (1 + ‖z‖))) :=
        mul_le_mul h1 (hH z) (abs_nonneg _) (by positivity)
    _ = (l * |α| + 2 * ((l + 1) * |β|)) * C * ((‖z‖ + ‖z‖⁻¹ * ‖z‖) * (1 + ‖z‖)) := by ring
    _ ≤ (l * |α| + 2 * ((l + 1) * |β|)) * C * ((‖z‖ + 1) * (1 + ‖z‖)) := by gcongr
    _ = _ := by ring

/-- Products of two harmonic polynomials: H6 in each electron and the product rule F7. -/
theorem isSol_mul {l k : ℕ} {H K : E3 → ℝ} (hH : HarmData l H) (hK : HarmData k K) {C D : ℝ}
    (bH : ∀ z, |H z| ≤ C * (‖z‖ * (1 + ‖z‖))) (bK : ∀ z, |K z| ≤ D * (‖z‖ * (1 + ‖z‖)))
    (α β : ℝ) : IsSol l k α β fun X Y => H X * K Y := by
  have hs : ∀ {m : ℕ} {J : E3 → ℝ}, HarmData m J → ∀ a b : ℝ, ∃ f : H1Fun 1, f.ψ = resp J a b ∧
      WeakEq (labPot (fun _ => {0}) ∅ (1 / 2)) f fun x => ((Gr J m a b (x 0) : ℝ) : ℂ) := by
    intro m J hJ a b
    obtain ⟨f, h1, h2⟩ := H6_of_harm hJ a b
    refine ⟨f, h1, ?_⟩
    rw [funext HydrogenGap.labPot_atom]
    exact h2
  obtain ⟨f₁, p₁, e₁⟩ := hs hH α β
  obtain ⟨g₁, q₁, i₁⟩ := hs hK 1 0
  obtain ⟨f₂, p₂, e₂⟩ := hs hH 1 0
  obtain ⟨g₂, q₂, i₂⟩ := hs hK 0 β
  have mH := memLp_Gr hH bH
  have mK := memLp_Gr hK bK
  have w₁ := weakEq_tens PairGap.blocks (mH α β) (mK 1 0) e₁ i₁
  have w₂ := weakEq_tens PairGap.blocks (mH 1 0) (mK 0 β) e₂ i₂
  simp only [PairGap.labPot_add_labPot] at w₁ w₂
  have m₁ := (memLp_tens PairGap.blocks (mH α β) g₁.ψ_memLp).add
    (memLp_tens PairGap.blocks f₁.ψ_memLp (mK 1 0))
  have m₂ := (memLp_tens PairGap.blocks (mH 1 0) g₂.ψ_memLp).add
    (memLp_tens PairGap.blocks f₂.ψ_memLp (mK 0 β))
  have w := weakEq_comb 1 1 m₁ m₂ w₁ w₂
  have b0 : ∀ x : Pos 2, resL PairGap.blocks x 0 = x 0 := fun _ => rfl
  have b1 : ∀ x : Pos 2, resR PairGap.blocks x 0 = x 1 := fun _ => rfl
  have e : ∀ x : Pos 2, timesGs (fun X Y => fac l k α β X Y * (H X * K Y)) x
      = 1 * (tens PairGap.blocks (fun x => ((Gr H l α β (x 0) : ℝ) : ℂ)) g₁.ψ
          + tens PairGap.blocks f₁.ψ (fun x => ((Gr K k 1 0 (x 0) : ℝ) : ℂ))) x
        + 1 * (tens PairGap.blocks (fun x => ((Gr H l 1 0 (x 0) : ℝ) : ℂ)) g₂.ψ
          + tens PairGap.blocks f₂.ψ (fun x => ((Gr K k 0 β (x 0) : ℝ) : ℂ))) x := fun x => by
    simp only [Pi.add_apply, tens, p₁, p₂, q₁, q₂, resp, b0, b1, timesGs, pairGs, Gr, fac,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, one_mul]
    congr 1
    ring
  refine ⟨?_, H1Fun.comb 1 1 (H1Fun.tens PairGap.blocks f₁ g₁) (H1Fun.tens PairGap.blocks f₂ g₂),
    fun x => ?_, ?_⟩
  · rw [funext e]
    exact (m₁.const_mul 1).add (m₂.const_mul 1)
  · change 1 * tens PairGap.blocks f₁.ψ g₁.ψ x + 1 * tens PairGap.blocks f₂.ψ g₂.ψ x = _
    simp only [tens, p₁, p₂, q₁, q₂, resp, b0, b1, timesGs, pairGs, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, one_mul]
    congr 1
    ring
  · rw [funext e]
    exact w

/-- The coordinates are harmonic of degree `1`. -/
theorem harmData_coord (a : Fin 3) : HarmData 1 fun z : E3 => z a := by
  have h := harmData_linear (EuclideanSpace.single a 1)
  simpa [EuclideanSpace.inner_single_left] using h

/-- `z ↦ z₃ z_a`, `a ≠ 3`, is harmonic of degree `2`. -/
theorem harmData_two_mul {a : Fin 3} (ha : a ≠ 2) : HarmData 2 fun z : E3 => z 2 * z a := by
  have h := harmData_quad (fun i j => (if i = 2 ∧ j = a then 1 / 2 else 0)
    + if i = a ∧ j = 2 then 1 / 2 else 0) (fun i j => by simp only [and_comm, add_comm])
    (by fin_cases a <;> simp [Fin.sum_univ_three] at ha ⊢)
  convert h using 1
  funext z
  fin_cases a <;> simp [Fin.sum_univ_three] at ha ⊢ <;> ring

/-- `𝒯` is harmonic of degree `2`. -/
theorem harmData_quadrupole : HarmData 2 quad := by
  have h := harmData_quad (fun i j => if i = j then (if i = 2 then 1 else -1 / 2) else 0)
    (fun i j => by by_cases h : i = j <;> simp [h, Ne.symm])
    (by simp [Fin.sum_univ_three])
  convert h using 1
  funext z
  simp [Fin.sum_univ_three, quad]
  ring

theorem coord_bound (a : Fin 3) (z : E3) : |z a| ≤ 1 * (‖z‖ * (1 + ‖z‖)) := by
  nlinarith [abs_coord_le z a, sq_nonneg ‖z‖]

theorem two_mul_bound (a : Fin 3) (z : E3) : |z 2 * z a| ≤ 1 * (‖z‖ * (1 + ‖z‖)) := by
  nlinarith [abs_mul_coord_le z 2 a, norm_nonneg z]

theorem quad_bound (z : E3) : |quad z| ≤ 2 * (‖z‖ * (1 + ‖z‖)) := by
  nlinarith [abs_quad_le z, norm_nonneg z]

/-- `T ((α + β (|X| + |Y|)) dd p) = fac dd p`. -/
theorem isSol_dd (α β : ℝ) : IsSol 1 1 α β dd := by
  have h := fun a : Fin 3 => isSol_mul (harmData_coord a) (harmData_coord a) (coord_bound a)
    (coord_bound a) α β
  have h1 := ((h 0).comb (h 1) 1 1).comb (h 2) 1 (-2)
  convert h1 using 1
  funext X Y
  rw [dd]
  ring

/-- `T ((α + β (|X| + |Y|)) qd p) = fac qd p`. -/
theorem isSol_qd (α β : ℝ) : IsSol 2 1 α β qd := by
  have h := fun (a : Fin 3) (ha : a ≠ 2) => isSol_mul (harmData_two_mul ha) (harmData_coord a)
    (two_mul_bound a) (coord_bound a) α β
  have h1 := ((h 0 (by decide)).comb (h 1 (by decide)) 3 3).comb (isSol_mul harmData_quadrupole
    (harmData_coord 2) quad_bound (coord_bound 2) α β) 1 (-3)
  convert h1 using 1
  funext X Y
  rw [qd]
  ring

theorem fac_dd (X Y : E3) :
    fac 1 1 (1 / 4) (1 / 6) X Y * dd X Y = dd X Y + resF X Y := by
  rw [fac, resF]
  push_cast
  ring

theorem fac_qd (X Y : E3) :
    fac 2 1 (1 / 6) (1 / 8) X Y * qd X Y = qd X Y + resG X Y := by
  rw [fac, resG]
  push_cast
  ring

end ResponseProps

end D69N
