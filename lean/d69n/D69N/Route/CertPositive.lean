/-
D69N formalization, the route to `WitnessHartree`: node Q3, positivity of `C_Q`, from node Q1.
Everything in this file is proved; `Q3_of_Q1` has the statement `Q1_Response` as its hypothesis.
-/
module

public import D69N.Route.CertTable
public import D69N.Route.StatementsStage1

/-!
# Q3: the certificate `C_Q ≥ 300`

`Q3_of_Q1`: the statement `Q1_Response` implies `Q3_CertPositive`.

## Method

1. **Integrals over pairs.**  For a polynomial `P(X,Y)` as in `CertTable.lean`, `P p²` is integrable
   on `(ℝ³)²` (`CertPos.integrable_ev`), and by Fubini `∫ F p² = av2 F` whenever `F p²` is
   integrable (`CertPos.integral_pair`).  This gives the six numbers of Q2 as integrals.
2. **Decomposition.**  With `a = w_W`, `b = w_U` (real by Q1), `u = a - certF dd p` and
   `v = b - certG qd p`,
   `S_z - S_T = 11095/32 + ⟨ℓ_U, v⟩ + ⟨ℓ_W, u⟩ + 2 ⟨X₃ u, v⟩ - ⟨𝒯(X) u, u⟩`
   (`CertPos.S_sub_eq`).
3. **Bounds.**  `‖u‖ ≤ 0.431`, `‖v‖ ≤ 2.523`, `‖|X| u‖ ≤ 1.473`, `‖ℓ_U‖ ≤ 37.6`, `‖ℓ_W‖ ≤ 129.7`,
   and the Cauchy–Schwarz inequality; the four errors add up to less than `161`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace CertPos

open CertTable

/-! ## Integrals over pairs of points -/

/-- Products `f(X) g(Y)` of integrable functions are integrable on `(ℝ³)²`. -/
theorem integrable_pair_mul {f g : E3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable fun x : Pos 2 => f (x 0) * g (x 1) :=
  ((volume_preserving_finTwoArrow E3).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).2 (hf.mul_prod hg)

/-- A polynomial is integrable against `p²`. -/
theorem integrable_ev {P : Poly} (h : ok P = true) :
    Integrable fun x : Pos 2 => ev P (x 0) (x 1) * pairGs x ^ 2 := by
  induction P with
  | nil => simp [ev]
  | cons t P ih =>
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨hm, hn⟩, hP⟩ := h
    refine (((integrable_pair_mul (integrable_val hm) (integrable_val hn)).const_mul
      (t.q : ℝ)).add (ih hP)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, ev, pairGs]
    ring

/-- Fubini: `∫ F p² = av2 F`. -/
theorem integral_pair {F : E3 → E3 → ℝ}
    (hF : Integrable fun x : Pos 2 => F (x 0) (x 1) * pairGs x ^ 2) :
    ∫ x : Pos 2, F (x 0) (x 1) * pairGs x ^ 2 = av2 F := by
  have hm := volume_preserving_finTwoArrow E3
  have h1 : Integrable (fun q : E3 × E3 => F q.1 q.2 * (hyd q.1 * hyd q.2) ^ 2)
      (volume.prod volume) :=
    (hm.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).1 hF
  have h2 := hm.integral_comp MeasurableEquiv.finTwoArrow.measurableEmbedding
    fun q : E3 × E3 => F q.1 q.2 * (hyd q.1 * hyd q.2) ^ 2
  refine h2.trans ((integral_prod _ h1).trans ?_)
  simp only [av2, mul_pow]

theorem measurable_ev (P : Poly) : Measurable fun x : Pos 2 => ev P (x 0) (x 1) := by
  induction P with
  | nil => simp only [ev, measurable_const]
  | cons t P ih =>
    exact ((((measurable_val t.m).comp (measurable_pi_apply 0)).mul
      ((measurable_val t.n).comp (measurable_pi_apply 1))).const_mul _).add ih

theorem measurable_pairGs : Measurable pairGs :=
  (measurable_hyd.comp (measurable_pi_apply 0)).mul (measurable_hyd.comp (measurable_pi_apply 1))

/-- A function `F` that is a polynomial: `F p ∈ L²`, with `‖F p‖² = av2 (F²)`. -/
theorem poly_facts {F : E3 → E3 → ℝ} (P : Poly) (hF : ∀ X Y, F X Y = ev P X Y)
    (h : ok (pmul P P) = true) :
    MemLp (fun x : Pos 2 => F (x 0) (x 1) * pairGs x) 2 volume ∧
      ∫ x : Pos 2, (F (x 0) (x 1) * pairGs x) ^ 2 = av2 fun X Y => F X Y ^ 2 := by
  have h1 : Integrable fun x : Pos 2 => F (x 0) (x 1) ^ 2 * pairGs x ^ 2 := by
    refine (integrable_ev h).congr (ae_of_all _ fun x => ?_)
    simp only [ev_pmul, hF, sq]
  constructor
  · refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · simp only [hF]
      exact ((measurable_ev P).mul measurable_pairGs).aestronglyMeasurable
    · simpa only [mul_pow] using h1
  · simp only [mul_pow]
    exact integral_pair (F := fun X Y => F X Y ^ 2) h1

/-! ## Two inequalities -/

/-- Cauchy–Schwarz with upper bounds for the norms: if `‖f‖ ≤ A` and `‖g‖ ≤ B` then
`|∫ f g| ≤ A B`. -/
theorem abs_integral_mul_le {f g : Pos 2 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (h1 : ∫ x, f x ^ 2 ≤ A ^ 2) (h2 : ∫ x, g x ^ 2 ≤ B ^ 2) :
    |∫ x, f x * g x| ≤ A * B := by
  have i1 := hf.integrable_sq.const_mul (B / (2 * A))
  have i2 := hg.integrable_sq.const_mul (A / (2 * B))
  have h3 : |∫ x, f x * g x| ≤ ∫ x, (B / (2 * A) * f x ^ 2 + A / (2 * B) * g x ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i1.add i2) (ae_of_all _ fun x => ?_)
    have h4 : B / (2 * A) * f x ^ 2 + A / (2 * B) * g x ^ 2 - |f x| * |g x|
        = (B * |f x| - A * |g x|) ^ 2 / (2 * A * B) := by
      rw [← sq_abs (f x), ← sq_abs (g x)]
      field_simp
      ring
    have h5 : 0 ≤ (B * |f x| - A * |g x|) ^ 2 / (2 * A * B) := by positivity
    rw [Real.norm_eq_abs, abs_mul]
    linarith
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at h3
  have h6 : B / (2 * A) * ∫ x, f x ^ 2 ≤ B / (2 * A) * A ^ 2 := by gcongr
  have h7 : A / (2 * B) * ∫ x, g x ^ 2 ≤ A / (2 * B) * B ^ 2 := by gcongr
  have h8 : B / (2 * A) * A ^ 2 + A / (2 * B) * B ^ 2 = A * B := by
    field_simp
    ring
  linarith

/-- `|𝒯(X)| ≤ |X|²`. -/
theorem abs_quad_le (X : E3) : |quad X| ≤ ‖X‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, quad, abs_le]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor <;> nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 2)]

/-- If `|m(X)| ≤ |X|^n` and `|X|^n g ∈ L²`, then `m(X) g ∈ L²`. -/
theorem memLp_weight {m : E3 → ℝ} (hm : Continuous m) {n : ℕ} (hb : ∀ X, |m X| ≤ ‖X‖ ^ n)
    {g : Pos 2 → ℝ} (hg : MemLp g 2 volume) (h : MemLp (fun x => ‖x 0‖ ^ n * g x) 2 volume) :
    MemLp (fun x => m (x 0) * g x) 2 volume := by
  refine h.of_le ((hm.comp (continuous_apply 0)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

/-! ## The decomposition of `S_z - S_T` -/

/-- An integral against a function that is real almost everywhere. -/
theorem integral_real {w : Pos 2 → ℂ} {a : Pos 2 → ℝ} (h : ∀ᵐ x, w x = (a x : ℂ))
    (A : Pos 2 → ℝ) : ∫ x, ((A x : ℝ) : ℂ) * w x = ((∫ x, A x * a x : ℝ) : ℂ) := by
  refine (integral_congr_ae ?_).trans integral_complex_ofReal
  filter_upwards [h] with x hx
  rw [hx, Complex.ofReal_mul]

/-- An integral of a real multiple of `conj(w) w'` for functions that are real almost everywhere. -/
theorem integral_real₂ {w w' : Pos 2 → ℂ} {a b : Pos 2 → ℝ} (h : ∀ᵐ x, w x = (a x : ℂ))
    (h' : ∀ᵐ x, w' x = (b x : ℂ)) (A : Pos 2 → ℝ) :
    ∫ x, conj (w x) * ((A x : ℝ) : ℂ) * w' x = ((∫ x, A x * a x * b x : ℝ) : ℂ) := by
  refine (integral_congr_ae ?_).trans integral_complex_ofReal
  filter_upwards [h, h'] with x hx hx'
  rw [hx, hx', Complex.conj_ofReal]
  push_cast
  ring

/-- `S_z` as a combination of real integrals. -/
theorem S_z_eq {a b : Pos 2 → ℝ} (ha : ∀ᵐ x, w_W.ψ x = (a x : ℂ))
    (hb : ∀ᵐ x, w_U.ψ x = (b x : ℂ)) :
    S_z = 2 * (∫ x : Pos 2, dd (x 0) (x 1) * k_z x * b x)
      + 2 * (∫ x : Pos 2, qd (x 0) (x 1) * k_z x * a x)
      + 2 * ∫ x : Pos 2, x 0 2 * a x * b x := by
  rw [S_z, integral_real hb, integral_real ha, integral_real₂ ha hb]
  norm_cast

/-- `S_T` as a combination of real integrals. -/
theorem S_T_eq {a : Pos 2 → ℝ} (ha : ∀ᵐ x, w_W.ψ x = (a x : ℂ)) :
    S_T = 2 * (∫ x : Pos 2, dd (x 0) (x 1) * k_T x * a x)
      + ∫ x : Pos 2, quad (x 0) * a x * a x := by
  rw [S_T, integral_real ha, integral_real₂ ha ha]
  norm_cast

/-- Linearity of the integral, in the form in which it is used for `S_z - S_T`. -/
theorem integral_five {f₁ f₂ f₃ f₄ f₅ g₀ g₁ g₂ g₃ g₄ : Pos 2 → ℝ} (i1 : Integrable f₁)
    (i2 : Integrable f₂) (i3 : Integrable f₃) (i4 : Integrable f₄) (i5 : Integrable f₅)
    (j0 : Integrable g₀) (j1 : Integrable g₁) (j2 : Integrable g₂) (j3 : Integrable g₃)
    (j4 : Integrable g₄)
    (h : ∀ x, f₁ x + f₂ x + f₃ x - (f₄ x + f₅ x) = g₀ x + g₁ x + g₂ x + g₃ x - g₄ x) :
    (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) - ((∫ x, f₄ x) + ∫ x, f₅ x)
      = (∫ x, g₀ x) + (∫ x, g₁ x) + (∫ x, g₂ x) + (∫ x, g₃ x) - ∫ x, g₄ x := by
  rw [← integral_add' i1 i2, ← integral_add' (i1.add i2) i3, ← integral_add' i4 i5,
    ← integral_sub' ((i1.add i2).add i3) (i4.add i5), ← integral_add' j0 j1,
    ← integral_add' (j0.add j1) j2, ← integral_add' ((j0.add j1).add j2) j3,
    ← integral_sub' (((j0.add j1).add j2).add j3) j4]
  exact integral_congr_ae (ae_of_all _ h)

/-- The integrand of `S_z - S_T` at the approximate responses, without the factor `p²`. -/
noncomputable def mainF (X Y : E3) : ℝ :=
  2 * dd X Y * (1 + ‖X‖ / 2) * X 2 * certG X Y * qd X Y
    + 2 * qd X Y * (1 + ‖X‖ / 2) * X 2 * certF X Y * dd X Y
    + 2 * certF X Y * dd X Y * X 2 * certG X Y * qd X Y
    - 2 * dd X Y * (1 / 2 + ‖X‖ / 3) * quad X * certF X Y * dd X Y
    - (certF X Y * dd X Y) ^ 2 * quad X

/-- The polynomial of `ℓ_U`. -/
noncomputable def ellU (X Y : E3) : ℝ := 2 * ((1 + ‖X‖ / 2) + certF X Y) * X 2 * dd X Y

/-- The polynomial of `ℓ_W`. -/
noncomputable def ellW (X Y : E3) : ℝ :=
  2 * (((1 + ‖X‖ / 2) + certG X Y) * X 2 * qd X Y
    - ((1 / 2 + ‖X‖ / 3) + certF X Y) * quad X * dd X Y)

theorem mainF_facts : (Integrable fun x : Pos 2 => mainF (x 0) (x 1) * pairGs x ^ 2) ∧
    ∫ x : Pos 2, mainF (x 0) (x 1) * pairGs x ^ 2 = 11095 / 32 := by
  have h : Integrable fun x : Pos 2 => mainF (x 0) (x 1) * pairGs x ^ 2 := by
    refine (integrable_ev (P := pS) (by decide +kernel)).congr (ae_of_all _ fun x => ?_)
    simp only [pS, ev_append, ev_pmul, ev_con, ev_pX3, ev_pDd, ev_pQd, ev_pQuad, ev_pF, ev_pG,
      ev_pf₁, ev_pf₂, mainF]
    push_cast
    ring
  exact ⟨h, (integral_pair h).trans Q2_CertificateTable_holds.1⟩

theorem ellU_facts : MemLp (fun x : Pos 2 => ellU (x 0) (x 1) * pairGs x) 2 volume ∧
    ∫ x : Pos 2, (ellU (x 0) (x 1) * pairGs x) ^ 2 = 5649 / 4 := by
  have h := poly_facts (F := ellU) pU (fun X Y => by
    simp only [pU, ev_append, ev_pmul, ev_con, ev_pX3, ev_pDd, ev_pRX, ev_pRY, certF, ellU]
    push_cast
    ring) (by decide +kernel)
  exact ⟨h.1, h.2.trans Q2_CertificateTable_holds.2.2.2.2.1⟩

theorem ellW_facts : MemLp (fun x : Pos 2 => ellW (x 0) (x 1) * pairGs x) 2 volume ∧
    ∫ x : Pos 2, (ellW (x 0) (x 1) * pairGs x) ^ 2 = 538215 / 32 := by
  have h := poly_facts (F := ellW) pW (fun X Y => by
    simp only [pW, ev_append, ev_pmul, ev_con, ev_pX3, ev_pDd, ev_pQd, ev_pQuad, ev_pRX, ev_pRY,
      certF, certG, ellW]
    push_cast
    ring) (by decide +kernel)
  exact ⟨h.1, h.2.trans Q2_CertificateTable_holds.2.2.2.2.2⟩

theorem resF_facts : ∫ x : Pos 2, (resF (x 0) (x 1) * pairGs x) ^ 2 = 5 / 48 :=
  (poly_facts pResF (fun X Y => (ev_pResF X Y).symm) (by decide +kernel)).2.trans
    Q2_CertificateTable_holds.2.1

theorem normX_resF_facts :
    ∫ x : Pos 2, (‖x 0‖ * resF (x 0) (x 1) * pairGs x) ^ 2 = 13 / 12 :=
  (poly_facts (F := fun X Y => ‖X‖ * resF X Y) (pmul pRX pResF)
    (fun X Y => by rw [ev_pmul, ev_pRX, ev_pResF]) (by decide +kernel)).2.trans
    Q2_CertificateTable_holds.2.2.1

theorem resG_facts : ∫ x : Pos 2, (resG (x 0) (x 1) * pairGs x) ^ 2 = 229 / 256 :=
  (poly_facts pResG (fun X Y => (ev_pResG X Y).symm) (by decide +kernel)).2.trans
    Q2_CertificateTable_holds.2.2.2.1

/-- **Decomposition.**  If `w_W = a`, `w_U = b` are real, with enough moments, and
`u = a - certF dd p`, `v = b - certG qd p`, then
`S_z - S_T = 11095/32 + ⟨ℓ_U, v⟩ + ⟨ℓ_W, u⟩ + 2 ⟨X₃ u, v⟩ - ⟨𝒯(X) u, u⟩`. -/
theorem S_sub_eq {a b u v : Pos 2 → ℝ} (ha : ∀ᵐ x, w_W.ψ x = (a x : ℂ))
    (hb : ∀ᵐ x, w_U.ψ x = (b x : ℂ)) (a0 : MemLp a 2 volume) (b0 : MemLp b 2 volume)
    (a1 : MemLp (fun x => x 0 2 * a x) 2 volume) (a2 : MemLp (fun x => quad (x 0) * a x) 2 volume)
    (u0 : MemLp u 2 volume) (v0 : MemLp v 2 volume)
    (u1 : MemLp (fun x => x 0 2 * u x) 2 volume) (u2 : MemLp (fun x => quad (x 0) * u x) 2 volume)
    (hu : ∀ x, a x = certF (x 0) (x 1) * dd (x 0) (x 1) * pairGs x + u x)
    (hv : ∀ x, b x = certG (x 0) (x 1) * qd (x 0) (x 1) * pairGs x + v x) :
    S_z - S_T = 11095 / 32 + (∫ x : Pos 2, ellU (x 0) (x 1) * pairGs x * v x)
      + (∫ x : Pos 2, ellW (x 0) (x 1) * pairGs x * u x)
      + 2 * (∫ x : Pos 2, x 0 2 * u x * v x) - ∫ x : Pos 2, quad (x 0) * u x * u x := by
  have k1 : MemLp (fun x : Pos 2 => dd (x 0) (x 1) * k_z x) 2 volume := by
    refine (poly_facts (F := fun X Y => dd X Y * ((1 + ‖X‖ / 2) * X 2)) (pmul pDd (pmul pf₁ pX3))
      (fun X Y => by rw [ev_pmul, ev_pmul, ev_pDd, ev_pf₁, ev_pX3])
      (by decide +kernel)).1.ae_eq (ae_of_all _ fun x => ?_)
    simp only [k_z]
    ring
  have k2 : MemLp (fun x : Pos 2 => qd (x 0) (x 1) * k_z x) 2 volume := by
    refine (poly_facts (F := fun X Y => qd X Y * ((1 + ‖X‖ / 2) * X 2)) (pmul pQd (pmul pf₁ pX3))
      (fun X Y => by rw [ev_pmul, ev_pmul, ev_pQd, ev_pf₁, ev_pX3])
      (by decide +kernel)).1.ae_eq (ae_of_all _ fun x => ?_)
    simp only [k_z]
    ring
  have k3 : MemLp (fun x : Pos 2 => dd (x 0) (x 1) * k_T x) 2 volume := by
    refine (poly_facts (F := fun X Y => dd X Y * ((1 / 2 + ‖X‖ / 3) * quad X))
      (pmul pDd (pmul pf₂ pQuad))
      (fun X Y => by rw [ev_pmul, ev_pmul, ev_pDd, ev_pf₂, ev_pQuad])
      (by decide +kernel)).1.ae_eq (ae_of_all _ fun x => ?_)
    simp only [k_T]
    ring
  have i1 := (k1.integrable_mul b0).const_mul 2
  have i2 := (k2.integrable_mul a0).const_mul 2
  have i3 := (a1.integrable_mul b0).const_mul 2
  have i4 := (k3.integrable_mul a0).const_mul 2
  have i5 := a2.integrable_mul a0
  have j0 := mainF_facts.1
  have j1 := ellU_facts.1.integrable_mul v0
  have j2 := ellW_facts.1.integrable_mul u0
  have j3 := (u1.integrable_mul v0).const_mul 2
  have j4 := u2.integrable_mul u0
  rw [S_z_eq ha hb, S_T_eq ha, ← mainF_facts.2]
  simp only [← integral_const_mul]
  refine integral_five i1 i2 i3 i4 i5 j0 j1 j2 j3 j4 fun x => ?_
  simp only [hu, hv, mainF, ellU, ellW, k_z, k_T]
  ring

/-! ## The bounds -/

/-- The real part of an `L²` function multiplied by a power of `|X|`. -/
theorem memLp_re_weight {w : Pos 2 → ℂ} {n : ℕ}
    (h : MemLp (fun x => ((‖x 0‖ ^ n : ℝ) : ℂ) * w x) 2 volume) :
    MemLp (fun x => ‖x 0‖ ^ n * (w x).re) 2 volume := by
  refine h.re.ae_eq (ae_of_all _ fun x => ?_)
  exact Complex.re_ofReal_mul _ _

/-- The norm of `F p` as a complex function. -/
theorem norm_timesGs_sq (F : E3 → E3 → ℝ) (x : Pos 2) :
    ‖timesGs F x‖ ^ 2 = (F (x 0) (x 1) * pairGs x) ^ 2 := by
  rw [timesGs, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- From `¾ m ≤ √m √(13/12) + ½ n` and `n ≤ 5/27`: `m ≤ 1.473²`. -/
theorem weighted_bound {m n : ℝ} (h0 : 0 ≤ m) (hn : n ≤ 5 / 27)
    (h : 3 / 4 * m ≤ Real.sqrt m * Real.sqrt (13 / 12) + 1 / 2 * n) : m ≤ (1473 / 1000) ^ 2 := by
  have h1 : Real.sqrt (13 / 12) ≤ 1041 / 1000 := Real.sqrt_le_iff.2 (by norm_num)
  have h2 := Real.sq_sqrt h0
  have h3 := Real.sqrt_nonneg m
  have h4 : Real.sqrt m * Real.sqrt (13 / 12) ≤ Real.sqrt m * (1041 / 1000) := by gcongr
  have h5 : Real.sqrt m ≤ 1473 / 1000 := by
    by_contra h6
    push Not at h6
    nlinarith
  rw [← h2]
  gcongr

end CertPos

open CertPos CertTable in
/-- **Q3 from Q1**: the properties `Q1_Response` of the responses `w_W`, `w_U` imply `C_Q ≥ 300`.
The proof gives `C_Q ≥ 371`. -/
theorem Q3_of_Q1 (h : Q1_Response) : Q3_CertPositive := by
  obtain ⟨-, -, ⟨-, -, hre, -, -, -, hmom⟩, e_W, e_U, heW, heU, -, -, hW, hU, hX⟩ := h
  set a : Pos 2 → ℝ := fun x => (w_W.ψ x).re with ha_def
  set b : Pos 2 → ℝ := fun x => (w_U.ψ x).re with hb_def
  set u : Pos 2 → ℝ := fun x => (e_W.ψ x).re with hu_def
  set v : Pos 2 → ℝ := fun x => (e_U.ψ x).re with hv_def
  have ha : ∀ᵐ x, w_W.ψ x = (a x : ℂ) := hre.mono fun x hx => Complex.ext rfl hx.1
  have hb : ∀ᵐ x, w_U.ψ x = (b x : ℂ) := hre.mono fun x hx => Complex.ext rfl hx.2
  have hu : ∀ x, a x = certF (x 0) (x 1) * dd (x 0) (x 1) * pairGs x + u x := fun x => by
    simp only [ha_def, hu_def, heW, timesGs, Complex.sub_re, Complex.ofReal_re]
    ring
  have hv : ∀ x, b x = certG (x 0) (x 1) * qd (x 0) (x 1) * pairGs x + v x := fun x => by
    simp only [hb_def, hv_def, heU, timesGs, Complex.sub_re, Complex.ofReal_re]
    ring
  have a0 : MemLp a 2 volume := w_W.ψ_memLp.re
  have b0 : MemLp b 2 volume := w_U.ψ_memLp.re
  have u0 : MemLp u 2 volume := e_W.ψ_memLp.re
  have v0 : MemLp v 2 volume := e_U.ψ_memLp.re
  have c1 : Continuous fun X : E3 => X 2 := by fun_prop
  have c2 : Continuous quad := by
    unfold quad
    fun_prop
  have b1 : ∀ X : E3, |X 2| ≤ ‖X‖ ^ 1 := fun X => by
    rw [pow_one, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le X 2
  have a1' := memLp_re_weight (hmom 0 1 (by norm_num)).1
  have a2' := memLp_re_weight (hmom 0 2 le_rfl).1
  have u1' : MemLp (fun x : Pos 2 => ‖x 0‖ ^ 1 * u x) 2 volume := by
    refine (a1'.sub (poly_facts (F := fun X Y => ‖X‖ * (certF X Y * dd X Y))
      (pmul pRX (pmul pF pDd)) (fun X Y => by rw [ev_pmul, ev_pmul, ev_pRX, ev_pF, ev_pDd])
      (by decide +kernel)).1).ae_eq (ae_of_all _ fun x => ?_)
    have := hu x
    simp only [Pi.sub_apply, ha_def] at this ⊢
    rw [this]
    ring
  have u2' : MemLp (fun x : Pos 2 => ‖x 0‖ ^ 2 * u x) 2 volume := by
    refine (a2'.sub (poly_facts (F := fun X Y => ‖X‖ * (‖X‖ * (certF X Y * dd X Y)))
      (pmul pRX (pmul pRX (pmul pF pDd)))
      (fun X Y => by rw [ev_pmul, ev_pmul, ev_pmul, ev_pRX, ev_pF, ev_pDd])
      (by decide +kernel)).1).ae_eq (ae_of_all _ fun x => ?_)
    have := hu x
    simp only [Pi.sub_apply, ha_def] at this ⊢
    rw [this]
    ring
  have u1 := memLp_weight c1 b1 u0 u1'
  have u2 := memLp_weight c2 abs_quad_le u0 u2'
  have key := S_sub_eq ha hb a0 b0 (memLp_weight c1 b1 a0 a1') (memLp_weight c2 abs_quad_le a0 a2')
    u0 v0 u1 u2 hu hv
  -- the errors are real, and their norms are those of `Q1d`
  have nu : ∀ᵐ x, ‖e_W.ψ x‖ ^ 2 = u x ^ 2 := by
    filter_upwards [hre] with x hx
    have h0 : (e_W.ψ x).im = 0 := by
      rw [heW, Complex.sub_im, hx.1, timesGs, Complex.ofReal_im, sub_zero]
    rw [Complex.sq_norm, Complex.normSq_apply, h0, mul_zero, add_zero, sq]
  have nv : ∀ᵐ x, ‖e_U.ψ x‖ ^ 2 = v x ^ 2 := by
    filter_upwards [hre] with x hx
    have h0 : (e_U.ψ x).im = 0 := by
      rw [heU, Complex.sub_im, hx.2, timesGs, Complex.ofReal_im, sub_zero]
    rw [Complex.sq_norm, Complex.normSq_apply, h0, mul_zero, add_zero, sq]
  have eX : ∫ x : Pos 2, ‖x 0‖ ^ 2 * ‖e_W.ψ x‖ ^ 2 = ∫ x : Pos 2, (‖x 0‖ ^ 1 * u x) ^ 2 := by
    refine integral_congr_ae (nu.mono fun x hx => ?_)
    simp only [hx]
    ring
  have rX : ∫ x : Pos 2, ‖x 0‖ ^ 2 * ‖timesGs resF x‖ ^ 2 = 13 / 12 := by
    rw [← normX_resF_facts]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [norm_timesGs_sq]
    ring
  rw [rX, eX] at hX
  simp only [H1Fun.nSq, norm_timesGs_sq, resF_facts, resG_facts, integral_congr_ae nu,
    integral_congr_ae nv] at hW hU hX
  have hW' : ∫ x, u x ^ 2 ≤ 5 / 27 := hW.trans (by norm_num)
  have hX' := weighted_bound (integral_nonneg fun _ => sq_nonneg _) hW' hX
  have hU' : ∫ x, v x ^ 2 ≤ (2523 / 1000) ^ 2 := hU.trans (by norm_num)
  have hW'' : ∫ x, u x ^ 2 ≤ (431 / 1000) ^ 2 := hW'.trans (by norm_num)
  -- the four error terms
  have t1 := abs_integral_mul_le ellU_facts.1 v0 (A := 376 / 10) (B := 2523 / 1000)
    (by norm_num) (by norm_num) (ellU_facts.2.le.trans (by norm_num)) hU'
  have t2 := abs_integral_mul_le ellW_facts.1 u0 (A := 1297 / 10) (B := 431 / 1000)
    (by norm_num) (by norm_num) (ellW_facts.2.le.trans (by norm_num)) hW''
  have hX3 : ∫ x : Pos 2, (x 0 2 * u x) ^ 2 ≤ (1473 / 1000) ^ 2 := by
    refine (integral_mono u1.integrable_sq u1'.integrable_sq fun x => ?_).trans hX'
    refine sq_le_sq.2 ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg (x 0)) 1)]
    exact mul_le_mul_of_nonneg_right (b1 _) (abs_nonneg _)
  have t3 := abs_integral_mul_le u1 v0 (A := 1473 / 1000) (B := 2523 / 1000)
    (by norm_num) (by norm_num) hX3 hU'
  have t4 : |∫ x : Pos 2, quad (x 0) * u x * u x| ≤ (1473 / 1000) ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le u1'.integrable_sq (ae_of_all _ fun x => ?_)).trans hX'
    rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_mul_self]
    calc |quad (x 0)| * (u x * u x) ≤ ‖x 0‖ ^ 2 * (u x * u x) :=
          mul_le_mul_of_nonneg_right (abs_quad_le _) (mul_self_nonneg _)
      _ = (‖x 0‖ ^ 1 * u x) ^ 2 := by ring
  suffices H : 371 ≤ C_Q from le_trans (by norm_num) H
  rw [C_Q, key]
  have t1' := (abs_le.1 t1).1
  have t2' := (abs_le.1 t2).1
  have t3' := (abs_le.1 t3).1
  have t4' := (abs_le.1 t4).2
  norm_num at t1' t2' t3' t4'
  linarith

end D69N
