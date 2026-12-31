/-
D69N formalization, the route to `WitnessHartree`: node Q2 (`Q2_CertificateTable`), the six exact
averages of the certificate.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Moments
public import D69N.Route.OddCoulomb
public import D69N.Route.Statements

/-!
# Q2: the certificate table

`Q2_CertificateTable_holds`: six averages `av2 F = ∫∫ F(X,Y) φ(X)² φ(Y)² dX dY` have exact rational
values.

## Method

Every `F` is a polynomial with rational coefficients in the coordinates of `X` and `Y`, in the
lengths `|X|`, `|Y|` and in their inverses.

1. **One electron.**  A monomial `z₁^a z₂^b z₃^c |z|^i |z|^{-k}` with `k ≤ a + b + c + i`
   (`CertTable.Mono`) is integrable against `φ²`.  The integral is `0` if one of `a`, `b`, `c` is
   odd (reflection of that coordinate); otherwise H7 gives
   `(a-1)‼ (b-1)‼ (c-1)‼ / (a+b+c+1)‼ · (m+2)!/2^{m+1}`, `m = a + b + c + i - k`
   (`CertTable.integral_val`).
2. **Two electrons.**  `av2` is an iterated integral, hence it is additive on finite sums of
   products of such monomials (`CertTable.av2_ev`).  Fubini's theorem is not used.
3. **Arithmetic.**  Polynomials are lists of terms with rational coefficients (`CertTable.Poly`),
   with sums and products that are respected by the evaluation.  The integral of a list is a finite
   sum in `ℚ`, which the kernel evaluates (`decide +kernel`; no compiled code is trusted).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Nat

namespace D69N

namespace CertTable

/-! ## Monomials of one electron -/

/-- The exponents of a monomial `z₁^a z₂^b z₃^c |z|^i |z|^{-k}`. -/
structure Mono where
  /-- Exponent of the first coordinate. -/
  a : ℕ
  /-- Exponent of the second coordinate. -/
  b : ℕ
  /-- Exponent of the third coordinate. -/
  c : ℕ
  /-- Exponent of the length. -/
  i : ℕ
  /-- Exponent of the inverse length. -/
  k : ℕ

/-- The value of a monomial. -/
noncomputable def Mono.val (m : Mono) (z : E3) : ℝ :=
  z 0 ^ m.a * z 1 ^ m.b * z 2 ^ m.c * (‖z‖ ^ m.i * ‖z‖⁻¹ ^ m.k)

/-- The product of two monomials. -/
def Mono.mul (m n : Mono) : Mono := ⟨m.a + n.a, m.b + n.b, m.c + n.c, m.i + n.i, m.k + n.k⟩

/-- The value of a product is the product of the values. -/
theorem Mono.val_mul (m n : Mono) (z : E3) : (m.mul n).val z = m.val z * n.val z := by
  simp only [Mono.val, Mono.mul, pow_add]
  ring

/-- The monomial is bounded near `0`: its total degree is nonnegative. -/
def Mono.ok (m : Mono) : Bool := decide (m.k ≤ m.a + m.b + m.c + m.i)

/-- The integral of the monomial against `φ²`, as a rational number. -/
def Mono.int (m : Mono) : ℚ :=
  if m.a % 2 = 0 ∧ m.b % 2 = 0 ∧ m.c % 2 = 0 then
    ((m.a - 1)‼ * (m.b - 1)‼ * (m.c - 1)‼ : ℕ) / ((m.a + m.b + m.c + 1)‼ : ℕ)
      * ((m.a + m.b + m.c + m.i - m.k + 2)! / 2 ^ (m.a + m.b + m.c + m.i - m.k + 1))
  else 0

/-- `|z|^n |z|^i |z|^{-k} φ² = |z|^{n+i-k} φ²` for almost every `z`, if `k ≤ n + i`. -/
theorem radial_ae {n i k : ℕ} (h : k ≤ n + i) :
    (fun z : E3 => ‖z‖ ^ n * (‖z‖ ^ i * ‖z‖⁻¹ ^ k * hyd z ^ 2)) =ᵐ[volume]
      fun z => ‖z‖ ^ (n + i - k) * hyd z ^ 2 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E3))] with z hz
  have h0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : ‖z‖ ^ n * ‖z‖ ^ i = ‖z‖ ^ (n + i - k) * ‖z‖ ^ k := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel h]
  rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (‖z‖ ^ (n + i - k)), ← mul_pow,
    mul_inv_cancel₀ h0, one_pow, mul_one]

theorem integrable_radial {n i k : ℕ} (h : k ≤ n + i) :
    Integrable fun z : E3 => ‖z‖ ^ n * (‖z‖ ^ i * ‖z‖⁻¹ ^ k * hyd z ^ 2) :=
  (radial_moment (n + i - k)).1.congr (radial_ae h).symm

theorem integral_radial {n i k : ℕ} (h : k ≤ n + i) :
    ∫ z : E3, ‖z‖ ^ n * (‖z‖ ^ i * ‖z‖⁻¹ ^ k * hyd z ^ 2)
      = ((n + i - k + 2)! : ℝ) / 2 ^ (n + i - k + 1) := by
  rw [integral_congr_ae (radial_ae h), (radial_moment _).2]

theorem measurable_val (m : Mono) : Measurable m.val := by
  have h : ∀ j : Fin 3, Measurable fun z : E3 => z j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.measurable
  exact ((((h 0).pow_const _).mul ((h 1).pow_const _)).mul ((h 2).pow_const _)).mul
    ((measurable_norm.pow_const _).mul (measurable_norm.inv.pow_const _))

theorem measurable_hyd : Measurable hyd := by
  unfold hyd
  fun_prop

/-- A monomial of nonnegative total degree is integrable against `φ²`. -/
theorem integrable_val {m : Mono} (h : m.ok = true) :
    Integrable fun z => m.val z * hyd z ^ 2 := by
  have hk : m.k ≤ m.a + m.b + m.c + m.i := of_decide_eq_true h
  refine (integrable_radial hk).mono'
    ((measurable_val m).mul (measurable_hyd.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hb : ∀ (j : Fin 3) (l : ℕ), |z j ^ l| ≤ ‖z‖ ^ l := fun j l => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z j) _
  have h1 : (0 : ℝ) ≤ ‖z‖ ^ m.i * ‖z‖⁻¹ ^ m.k * hyd z ^ 2 := by positivity
  have h2 : |z 0 ^ m.a * z 1 ^ m.b * z 2 ^ m.c| ≤ ‖z‖ ^ (m.a + m.b + m.c) := by
    rw [abs_mul, abs_mul, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul (hb 0 _) (hb 1 _) (abs_nonneg _) (by positivity)) (hb 2 _)
      (abs_nonneg _) (by positivity)
  rw [Mono.val, mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_right h2 h1

/-- The integral of a function that is odd in the coordinate `j` vanishes. -/
theorem integral_eq_zero_of_odd {f : E3 → ℝ} (j : Fin 3)
    (hf : ∀ z, f (OddCoulomb.reflIsom j z) = -f z) : ∫ z, f z = 0 := by
  have h := (OddCoulomb.reflIsom j).measurePreserving.integral_comp
    (OddCoulomb.reflIsom j).toMeasurableEquiv.measurableEmbedding f
  simp only [hf, integral_neg] at h
  linarith

theorem reflIsom_self (j : Fin 3) (z : E3) : OddCoulomb.reflIsom j z j = -z j := by
  rw [OddCoulomb.reflIsom_apply]
  simp
  ring

theorem reflIsom_of_ne {j l : Fin 3} (h : l ≠ j) (z : E3) :
    OddCoulomb.reflIsom j z l = z l := by
  rw [OddCoulomb.reflIsom_apply]
  simp [h]

theorem hyd_reflIsom (j : Fin 3) (z : E3) : hyd (OddCoulomb.reflIsom j z) = hyd z := by
  simp only [hyd, LinearIsometryEquiv.norm_map]

/-- **Integral of a monomial.**  `∫ z₁^a z₂^b z₃^c |z|^i |z|^{-k} φ²` is the rational number
`Mono.int`. -/
theorem integral_val {m : Mono} (h : m.ok = true) :
    ∫ z, m.val z * hyd z ^ 2 = (m.int : ℝ) := by
  have hk : m.k ≤ m.a + m.b + m.c + m.i := of_decide_eq_true h
  unfold Mono.int
  split_ifs with hp
  · obtain ⟨ha, hb, hc⟩ := hp
    have ea : 2 * (m.a / 2) = m.a := by omega
    have eb : 2 * (m.b / 2) = m.b := by omega
    have ec : 2 * (m.c / 2) = m.c := by omega
    have en : 2 * (m.a / 2 + m.b / 2 + m.c / 2) = m.a + m.b + m.c := by omega
    have hA := angular_average (m.a / 2) (m.b / 2) (m.c / 2)
      (fun r => r ^ m.i * r⁻¹ ^ m.k * (Real.exp (-r) / Real.sqrt Real.pi) ^ 2)
      (by rw [en]; exact integrable_radial hk)
    rw [ea, eb, ec, en] at hA
    have hB := integral_radial hk
    simp only [hyd] at hB
    rw [hB] at hA
    simp only [Mono.val, hyd, mul_assoc] at hA ⊢
    rw [hA]
    push_cast
    ring
  · rw [Rat.cast_zero]
    have hodd : m.a % 2 = 1 ∨ m.b % 2 = 1 ∨ m.c % 2 = 1 := by omega
    rcases hodd with h1 | h1 | h1
    · refine integral_eq_zero_of_odd 0 fun z => ?_
      rw [Mono.val, Mono.val, hyd_reflIsom, LinearIsometryEquiv.norm_map, reflIsom_self,
        reflIsom_of_ne (by decide), reflIsom_of_ne (by decide),
        (Nat.odd_iff.2 h1).neg_pow]
      ring
    · refine integral_eq_zero_of_odd 1 fun z => ?_
      rw [Mono.val, Mono.val, hyd_reflIsom, LinearIsometryEquiv.norm_map, reflIsom_self,
        reflIsom_of_ne (by decide), reflIsom_of_ne (by decide),
        (Nat.odd_iff.2 h1).neg_pow]
      ring
    · refine integral_eq_zero_of_odd 2 fun z => ?_
      rw [Mono.val, Mono.val, hyd_reflIsom, LinearIsometryEquiv.norm_map, reflIsom_self,
        reflIsom_of_ne (by decide), reflIsom_of_ne (by decide),
        (Nat.odd_iff.2 h1).neg_pow]
      ring

/-! ## Polynomials of two electrons -/

/-- A term `q · m(X) · n(Y)`. -/
structure Term where
  /-- The coefficient. -/
  q : ℚ
  /-- The monomial in `X`. -/
  m : Mono
  /-- The monomial in `Y`. -/
  n : Mono

/-- A polynomial as a list of terms (not normalised). -/
abbrev Poly : Type := List Term

/-- The value of a polynomial. -/
noncomputable def ev : Poly → E3 → E3 → ℝ
  | [], _, _ => 0
  | t :: P, X, Y => t.q * (t.m.val X * t.n.val Y) + ev P X Y

/-- All monomials of the polynomial have nonnegative degree in `X` and in `Y`. -/
def ok : Poly → Bool
  | [] => true
  | t :: P => t.m.ok && t.n.ok && ok P

/-- The average of a polynomial, as a rational number. -/
def int : Poly → ℚ
  | [] => 0
  | t :: P => t.q * (t.m.int * t.n.int) + int P

/-- The product of a term and a polynomial. -/
def tmul (t : Term) : Poly → Poly
  | [] => []
  | s :: P => ⟨t.q * s.q, t.m.mul s.m, t.n.mul s.n⟩ :: tmul t P

/-- The product of two polynomials. -/
def pmul : Poly → Poly → Poly
  | [], _ => []
  | t :: P, Q => tmul t Q ++ pmul P Q

theorem ev_append (P Q : Poly) (X Y : E3) : ev (P ++ Q) X Y = ev P X Y + ev Q X Y := by
  induction P with
  | nil => simp [ev]
  | cons t P ih => rw [List.cons_append, ev, ih, ev, add_assoc]

theorem ev_tmul (t : Term) (P : Poly) (X Y : E3) :
    ev (tmul t P) X Y = t.q * (t.m.val X * t.n.val Y) * ev P X Y := by
  induction P with
  | nil => simp [tmul, ev]
  | cons s P ih =>
    simp only [tmul, ev, ih, Mono.val_mul, Rat.cast_mul]
    ring

theorem ev_pmul (P Q : Poly) (X Y : E3) : ev (pmul P Q) X Y = ev P X Y * ev Q X Y := by
  induction P with
  | nil => simp [pmul, ev]
  | cons t P ih =>
    rw [pmul, ev_append, ev_tmul, ih, ev]
    ring

/-- For fixed `X`, a polynomial is integrable in `Y` against `φ(X)² φ(Y)²`, and the integral is a
polynomial in `X`. -/
theorem inner_integral {P : Poly} (h : ok P = true) (X : E3) :
    Integrable (fun Y => ev P X Y * (hyd X ^ 2 * hyd Y ^ 2)) ∧
      ∫ Y, ev P X Y * (hyd X ^ 2 * hyd Y ^ 2)
        = (P.map fun t => (t.q : ℝ) * t.n.int * (t.m.val X * hyd X ^ 2)).sum := by
  induction P with
  | nil => simp [ev]
  | cons t P ih =>
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨_, hn⟩, hP⟩ := h
    obtain ⟨i1, i2⟩ := ih hP
    have e : (fun Y => ev (t :: P) X Y * (hyd X ^ 2 * hyd Y ^ 2)) = fun Y =>
        t.q * (t.m.val X * hyd X ^ 2) * (t.n.val Y * hyd Y ^ 2)
          + ev P X Y * (hyd X ^ 2 * hyd Y ^ 2) := by
      funext Y
      rw [ev]
      ring
    have i3 := (integrable_val hn).const_mul (t.q * (t.m.val X * hyd X ^ 2))
    rw [e]
    refine ⟨i3.add i1, ?_⟩
    rw [integral_add i3 i1, integral_const_mul, integral_val hn, i2, List.map_cons, List.sum_cons]
    ring

/-- **The average of a polynomial** is the rational number `int P`. -/
theorem av2_ev {P : Poly} (h : ok P = true) : av2 (ev P) = (int P : ℝ) := by
  simp only [av2, (inner_integral h _).2]
  suffices H : Integrable (fun X =>
      (P.map fun t => (t.q : ℝ) * t.n.int * (t.m.val X * hyd X ^ 2)).sum) ∧
      ∫ X, (P.map fun t => (t.q : ℝ) * t.n.int * (t.m.val X * hyd X ^ 2)).sum = (int P : ℝ) from
    H.2
  induction P with
  | nil => simp [int]
  | cons t P ih =>
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨hm, _⟩, hP⟩ := h
    obtain ⟨i1, i2⟩ := ih hP
    have i3 := (integrable_val hm).const_mul ((t.q : ℝ) * t.n.int)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨i3.add i1, ?_⟩
    rw [integral_add i3 i1, integral_const_mul, integral_val hm, i2, int]
    push_cast
    ring

/-- The average of a function that is a polynomial, from a computation in `ℚ`. -/
theorem av2_eq {F : E3 → E3 → ℝ} (P : Poly) (q : ℚ) (hF : ∀ X Y, F X Y = ev P X Y)
    (h : (ok P && decide (int P = q)) = true) : av2 F = q := by
  rw [Bool.and_eq_true] at h
  rw [show F = ev P from funext fun X => funext fun Y => hF X Y, av2_ev h.1,
    of_decide_eq_true h.2]

/-! ## The polynomials of the certificate -/

/-- The constant `q`. -/
def con (q : ℚ) : Poly := [⟨q, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩]

/-- `X₃`. -/
def pX3 : Poly := [⟨1, ⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩]

/-- `|X|`. -/
def pRX : Poly := [⟨1, ⟨0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩]

/-- `|Y|`. -/
def pRY : Poly := [⟨1, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0⟩⟩]

/-- `1/|X|`. -/
def pIX : Poly := [⟨1, ⟨0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0⟩⟩]

/-- `1/|Y|`. -/
def pIY : Poly := [⟨1, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1⟩⟩]

/-- `𝒯(X)`. -/
def pQuad : Poly :=
  [⟨1, ⟨0, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩, ⟨-1 / 2, ⟨2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨-1 / 2, ⟨0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩]

/-- `dd`. -/
def pDd : Poly :=
  [⟨1, ⟨1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩⟩, ⟨1, ⟨0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩⟩,
    ⟨-2, ⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩⟩]

/-- `qd`. -/
def pQd : Poly :=
  [⟨-3, ⟨0, 0, 2, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩⟩, ⟨3 / 2, ⟨2, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩⟩,
    ⟨3 / 2, ⟨0, 2, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩⟩, ⟨3, ⟨1, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩⟩,
    ⟨3, ⟨0, 1, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩⟩]

variable (X Y : E3)

theorem ev_con (q : ℚ) : ev (con q) X Y = q := by simp [ev, con, Mono.val]

theorem ev_pX3 : ev pX3 X Y = X 2 := by simp [ev, pX3, Mono.val]

theorem ev_pRX : ev pRX X Y = ‖X‖ := by simp [ev, pRX, Mono.val]

theorem ev_pRY : ev pRY X Y = ‖Y‖ := by simp [ev, pRY, Mono.val]

theorem ev_pIX : ev pIX X Y = ‖X‖⁻¹ := by simp [ev, pIX, Mono.val]

theorem ev_pIY : ev pIY X Y = ‖Y‖⁻¹ := by simp [ev, pIY, Mono.val]

theorem ev_pQuad : ev pQuad X Y = quad X := by
  simp [ev, pQuad, Mono.val, quad]
  ring

theorem ev_pDd : ev pDd X Y = dd X Y := by
  simp [ev, pDd, Mono.val, dd]
  ring

theorem ev_pQd : ev pQd X Y = qd X Y := by
  simp [ev, pQd, Mono.val, qd, quad]
  ring

/-- `certF`. -/
def pF : Poly := con (1 / 4) ++ (pmul (con (1 / 6)) pRX ++ pmul (con (1 / 6)) pRY)

/-- `certG`. -/
def pG : Poly := con (1 / 6) ++ (pmul (con (1 / 8)) pRX ++ pmul (con (1 / 8)) pRY)

/-- `1 + |X|/2`. -/
def pf₁ : Poly := con 1 ++ pmul (con (1 / 2)) pRX

/-- `1/2 + |X|/3`. -/
def pf₂ : Poly := con (1 / 2) ++ pmul (con (1 / 3)) pRX

theorem ev_pF : ev pF X Y = certF X Y := by
  simp only [pF, ev_append, ev_pmul, ev_con, ev_pRX, ev_pRY, certF]
  push_cast
  ring

theorem ev_pG : ev pG X Y = certG X Y := by
  simp only [pG, ev_append, ev_pmul, ev_con, ev_pRX, ev_pRY, certG]
  push_cast
  ring

theorem ev_pf₁ : ev pf₁ X Y = 1 + ‖X‖ / 2 := by
  simp only [pf₁, ev_append, ev_pmul, ev_con, ev_pRX]
  push_cast
  ring

theorem ev_pf₂ : ev pf₂ X Y = 1 / 2 + ‖X‖ / 3 := by
  simp only [pf₂, ev_append, ev_pmul, ev_con, ev_pRX]
  push_cast
  ring

/-- The radial factor of `resF`: `-1/3 - (1/12)(1/|X| + 1/|Y|) + (1/6)(|Y|/|X| + |X|/|Y|)`. -/
def pResF : Poly :=
  pmul (con (-1 / 3) ++ (pmul (con (-1 / 12)) (pIX ++ pIY)
    ++ pmul (con (1 / 6)) (pmul pRY pIX ++ pmul pRX pIY))) pDd

/-- The radial factor of `resG`:
`-3/8 - (1/24)/|X| - (1/12)/|Y| + (1/4)|Y|/|X| + (1/8)|X|/|Y|`. -/
def pResG : Poly :=
  pmul (con (-3 / 8) ++ (pmul (con (-1 / 24)) pIX ++ (pmul (con (-1 / 12)) pIY
    ++ (pmul (con (1 / 4)) (pmul pRY pIX) ++ pmul (con (1 / 8)) (pmul pRX pIY))))) pQd

theorem ev_pResF : ev pResF X Y = resF X Y := by
  simp only [pResF, ev_append, ev_pmul, ev_con, ev_pRX, ev_pRY, ev_pIX, ev_pIY, ev_pDd, resF,
    div_eq_mul_inv]
  push_cast
  ring

theorem ev_pResG : ev pResG X Y = resG X Y := by
  simp only [pResG, ev_append, ev_pmul, ev_con, ev_pRX, ev_pRY, ev_pIX, ev_pIY, ev_pQd, resG,
    div_eq_mul_inv]
  push_cast
  ring

/-- The integrand of `S_z - S_T`. -/
def pS : Poly :=
  pmul (pmul pX3 (pmul pDd pQd)) (pmul (con 2) (pmul pf₁ pG ++ (pmul pf₁ pF ++ pmul pF pG)))
    ++ pmul (pmul pQuad (pmul pDd pDd))
      (pmul (con (-2)) (pmul pf₂ pF) ++ pmul (con (-1)) (pmul pF pF))

/-- `ℓ_U` without the factor `p`; `f₁ + certF = 5/4 + (2/3)|X| + (1/6)|Y|`. -/
def pU : Poly :=
  pmul (con (5 / 2) ++ (pmul (con (4 / 3)) pRX ++ pmul (con (1 / 3)) pRY)) (pmul pX3 pDd)

/-- `ℓ_W` without the factor `p`; `f₁ + certG = 7/6 + (5/8)|X| + (1/8)|Y|` and
`f₂ + certF = 3/4 + (1/2)|X| + (1/6)|Y|`. -/
def pW : Poly :=
  pmul (con (7 / 3) ++ (pmul (con (5 / 4)) pRX ++ pmul (con (1 / 4)) pRY)) (pmul pX3 pQd)
    ++ pmul (con (-3 / 2) ++ (pmul (con (-1)) pRX ++ pmul (con (-1 / 3)) pRY)) (pmul pQuad pDd)

end CertTable

open CertTable in
/-- **Q2, certificate table** (`Q2_CertificateTable`): the six averages of the certificate are
`11095/32`, `5/48`, `13/12`, `229/256`, `5649/4` and `538215/32`. -/
theorem Q2_CertificateTable_holds : Q2_CertificateTable := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (av2_eq pS (11095 / 32) (fun X Y => ?_) (by decide +kernel)).trans (by norm_num)
    simp only [pS, ev_append, ev_pmul, ev_con, ev_pX3, ev_pDd, ev_pQd, ev_pQuad, ev_pF, ev_pG,
      ev_pf₁, ev_pf₂]
    push_cast
    ring
  · refine (av2_eq (pmul pResF pResF) (5 / 48) (fun X Y => ?_) (by decide +kernel)).trans
      (by norm_num)
    rw [ev_pmul, ev_pResF, sq]
  · refine (av2_eq (pmul (pmul pRX pResF) (pmul pRX pResF)) (13 / 12) (fun X Y => ?_)
      (by decide +kernel)).trans (by norm_num)
    rw [ev_pmul, ev_pmul, ev_pRX, ev_pResF, sq]
  · refine (av2_eq (pmul pResG pResG) (229 / 256) (fun X Y => ?_) (by decide +kernel)).trans
      (by norm_num)
    rw [ev_pmul, ev_pResG, sq]
  · refine (av2_eq (pmul pU pU) (5649 / 4) (fun X Y => ?_) (by decide +kernel)).trans
      (by norm_num)
    simp only [pU, ev_append, ev_pmul, ev_con, ev_pX3, ev_pDd, ev_pRX, ev_pRY, certF]
    push_cast
    ring
  · refine (av2_eq (pmul pW pW) (538215 / 32) (fun X Y => ?_) (by decide +kernel)).trans
      (by norm_num)
    simp only [pW, ev_append, ev_pmul, ev_con, ev_pX3, ev_pDd, ev_pQd, ev_pQuad, ev_pRX, ev_pRY,
      certF, certG]
    push_cast
    ring

end D69N
