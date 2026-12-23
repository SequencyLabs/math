module

public import NextOrder.Stub.O1
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The energy near a centre, and integration by parts in the time

Let `H = m(hD) - W(x) - hV(x)`, `h = ab`, and let `c = (q,ξ,a,b)` be a centre with `a, b ≤ 1`.

* `InW_energy`: `(H - E)^n` with the energy `E = m(ξ) - W(q)` of the centre maps the ball of order
  `k + n` to the ball of order `k` and gains the factor `(a+b)^n`.
* `time_ibp`: integration by parts in `∫ η(t) e^{itA/h}u dt`.  With `R = A - E`,

      E^n ∫ η e^{itA/h}u dt = Σ_{j≤n} binom(n,j) (ih)^{n-j} (-1)^j ∫ η^{(n-j)} e^{itA/h}R^ju dt.

  Nothing is divided, so the formula holds for `E = 0` too.
* `InW_fourierMul_decay`: `f(hD)` with a Schwartz function `f` gains every power of `1 + |ξ|`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos fourierMul fourier_fourierMul_ae)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op

variable {d : ℕ}

/-! ## The energy at the centre -/

/-- `H - E = [m(hD) - m(ξ)] - [W - W(q)] - hV`. -/
theorem ham_sub_energy {B : ℕ → ℝ} {m W V : Pos d → ℝ} (hm : CbB 1 B m) (hW : CbB 1 B W)
    (hV : CbB 1 B V) (h : ℝ) (q ξ : Pos d) (u : L2 d) :
    (ham h m (fun x => W x + h * V x) - ((m ξ - W q : ℝ) : ℂ) • 1) u =
      opP h (fun p => m p - m ξ) u - opX (fun x => W x - W q) u - (h : ℂ) • opX V u := by
  rw [ham, opX_add_mul hW hV, opP_sub_const hm, opX_sub_const hW]
  simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, ofReal_sub, sub_smul]
  abel

/-- One factor `H - E`. -/
theorem InW_energy_one (k : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d,
    0 < c.a → c.a ≤ 1 → 0 < c.b → c.b ≤ 1 → ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W →
    CbB 1 B V → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW (k + 1) C u →
      c.InW k (A * (c.a + c.b) * C) ((ham (c.a * c.b) m (fun x => W x + c.a * c.b * V x)
        - ((m c.ξ - W c.q : ℝ) : ℂ) • 1) u) := by
  obtain ⟨A₁, hA₁, h₁⟩ := InW_delta_opP (d := d) k B hB
  obtain ⟨A₂, hA₂, h₂⟩ := InW_delta_opX (d := d) k B hB
  obtain ⟨A₃, hA₃, h₃⟩ := InW_opX (d := d) k B hB
  refine ⟨A₁ + A₂ + A₃, by positivity, fun c ha ha1 hb hb1 m W V hm hW hV C u hC hu => ?_⟩
  rw [ham_sub_energy hm hW hV]
  have e₁ := h₁ c ha hb hb1 m hm C u hC hu
  have e₂ := h₂ c ha ha1 W hW C u hC hu
  have e₃ := (h₃ c ha V (hV.scale ha.le ha1) C u hC (hu.mono (Nat.le_succ k) le_rfl)).smul
    ((c.a * c.b : ℝ) : ℂ)
  refine ((e₁.sub e₂).sub e₃).mono le_rfl ?_
  rw [norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos ha hb)]
  have h4 : c.a * c.b ≤ c.a := mul_le_of_le_one_right ha.le hb1
  have h5 : c.a * c.b * (A₃ * C) ≤ c.a * (A₃ * C) := by gcongr
  have h6 : 0 ≤ A₁ * c.a * C := by positivity
  have h7 : 0 ≤ A₂ * c.b * C := by positivity
  have h8 : 0 ≤ A₃ * c.b * C := by positivity
  linarith

/-- P10 (1).  `H - H(z)` on the classes, `H = m(hD) - W - hV`. -/
theorem InW_energy (k n : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d,
    0 < c.a → c.a ≤ 1 → 0 < c.b → c.b ≤ 1 → ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W →
    CbB 1 B V → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW (k + n) C u →
      c.InW k (A * (c.a + c.b) ^ n * C) (((ham (c.a * c.b) m (fun x => W x + c.a * c.b * V x)
        - ((m c.ξ - W c.q : ℝ) : ℂ) • 1) ^ n) u) := by
  induction n with
  | zero =>
    exact ⟨1, zero_le_one, fun c _ _ _ _ m W V _ _ _ C u _ hu => by simpa using hu⟩
  | succ n ih =>
    obtain ⟨A₁, hA₁, h₁⟩ := ih
    obtain ⟨A₂, hA₂, h₂⟩ := InW_energy_one (d := d) (k + n) B hB
    refine ⟨A₁ * A₂, by positivity, fun c ha ha1 hb hb1 m W V hm hW hV C u hC hu => ?_⟩
    have h3 := h₁ c ha ha1 hb hb1 m W V hm hW hV _ _ (by positivity)
      (h₂ c ha ha1 hb hb1 m W V hm hW hV C u hC hu)
    rw [pow_succ]
    refine h3.mono le_rfl (le_of_eq ?_)
    ring

/-! ## Integration by parts in the time -/

/-- The combinatorics of repeated integration by parts: Pascal's rule. -/
theorem pow_smul_eq_sum_choose {M : Type*} [AddCommGroup M] [Module ℂ M] (E : ℂ) (f : ℕ → ℕ → M)
    (h : ∀ j i, E • f j i = f j (i + 1) + f (j + 1) i) (n : ℕ) :
    E ^ n • f 0 0 = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose p.1 • f p.1 p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul f n, pow_succ', mul_smul, ih, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hp).symm,
      ← smul_add, ← h, smul_comm]

section Time

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The functions under the integral are integrable. -/
theorem integrable_smul_prop {η : ℝ → ℂ} (hη : Continuous η) (hc : HasCompactSupport η)
    (A : H →L[ℂ] H) (u : H) : Integrable fun t => η t • prop A t u :=
  (hη.smul (continuous_prop_apply A u)).integrable_of_hasCompactSupport hc.smul_right

/-- One integration by parts: `E ∫ ηe^{itA/h}u = ih ∫ η'e^{itA/h}u - ∫ ηe^{itA/h}(A-E)u`. -/
theorem time_ibp_one (A : H →L[ℂ] H) {h : ℝ} (hh : 0 < h) (E : ℝ) {η : ℝ → ℂ}
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (u : H) :
    (E : ℂ) • ∫ t, η t • prop (((h⁻¹ : ℝ) : ℂ) • A) t u =
      (I * h) • (∫ t, deriv η t • prop (((h⁻¹ : ℝ) : ℂ) • A) t u) -
        ∫ t, η t • prop (((h⁻¹ : ℝ) : ℂ) • A) t ((A - (E : ℂ) • 1) u) := by
  set S := ((h⁻¹ : ℝ) : ℂ) • A with hS
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hd : ∀ t, HasDerivAt (fun t => prop S t u) (I • S (prop S t u)) t := fun t =>
    hasDerivAt_prop_apply S u t
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have i1 := integrable_smul_prop hη.continuous hc S u
  have i2 := integrable_smul_prop hη' hc.deriv S u
  have i3 := integrable_smul_prop hη.continuous hc S ((A - (E : ℂ) • 1) u)
  -- `I • S P u = (I/h) (E P u + P R u)`
  have e : ∀ t, I • S (prop S t u) =
      (I * (h : ℂ)⁻¹) • ((E : ℂ) • prop S t u + prop S t ((A - (E : ℂ) • 1) u)) := by
    intro t
    rw [apply_prop_apply, ← map_smul (prop S t) (E : ℂ) u, ← map_add]
    have : (E : ℂ) • u + (A - (E : ℂ) • 1) u = A u := by simp
    rw [this, hS, smul_apply, map_smul, mul_smul, ofReal_inv]
  have i4 : Integrable fun t => η t • (I • S (prop S t u)) := by
    have h1 := ((i1.smul (E : ℂ)).add i3).smul (I * (h : ℂ)⁻¹)
    refine h1.congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [e, smul_comm (η t) (I * (h : ℂ)⁻¹), smul_add (η t), smul_comm (η t) (E : ℂ)]
  have h1 := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℂ (E := H)) (u := η) (v := fun t => prop S t u)
    (u' := deriv η) (v' := fun t => I • S (prop S t u))
    (fun t _ => ((hη.differentiable one_ne_zero) t).hasDerivAt) (fun t _ => hd t) i4 i2 i1
  simp only [ContinuousLinearMap.lsmul_apply] at h1
  have h2 : ∫ t, η t • (I • S (prop S t u)) = (I * (h : ℂ)⁻¹) •
      ((E : ℂ) • (∫ t, η t • prop S t u) + ∫ t, η t • prop S t ((A - (E : ℂ) • 1) u)) := by
    have e2 := integral_add (i1.smul (E : ℂ)) i3
    simp only [Pi.smul_apply] at e2
    rw [← integral_smul, ← e2, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    beta_reduce
    rw [e, smul_comm (η t) (I * (h : ℂ)⁻¹), smul_add (η t), smul_comm (η t) (E : ℂ)]
  rw [h2] at h1
  have h3 := congrArg (fun x => (-(I * h) : ℂ) • x) h1
  simp only [smul_smul, smul_neg, neg_smul, neg_neg] at h3
  have h4 : -(I * (h : ℂ) * (I * (h : ℂ)⁻¹)) = 1 := by
    field_simp
    rw [I_sq, neg_neg]
  rw [neg_mul, h4, one_smul] at h3
  rw [← h3, add_sub_cancel_right]

/-- P10 (2).  Integration by parts in time. -/
theorem time_ibp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {h : ℝ} (hh : 0 < h) (E : ℝ) (n : ℕ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (u : H) :
    (E : ℂ) ^ n • ∫ t, η t • prop (((h⁻¹ : ℝ) : ℂ) • A) t u =
      ∑ j ∈ Finset.range (n + 1), (n.choose j * (I * h) ^ (n - j) * (-1) ^ j : ℂ) •
        ∫ t, iteratedDeriv (n - j) η t •
          prop (((h⁻¹ : ℝ) : ℂ) • A) t (((A - (E : ℂ) • 1) ^ j) u) := by
  set R := A - (E : ℂ) • 1 with hR
  have hs : ∀ i, HasCompactSupport (iteratedDeriv i η) := fun i => by
    induction i with
    | zero => rwa [iteratedDeriv_zero]
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hC : ∀ i, ContDiff ℝ 1 (iteratedDeriv i η) := fun i => by
    rw [iteratedDeriv_eq_iterate]
    exact (contDiff_infty.1 hη (1 + i)).iterate_deriv' 1 i
  let f : ℕ → ℕ → H := fun j i => ((I * h) ^ i * (-1) ^ j : ℂ) •
    ∫ t, iteratedDeriv i η t • prop (((h⁻¹ : ℝ) : ℂ) • A) t ((R ^ j) u)
  have h1 := pow_smul_eq_sum_choose (E : ℂ) f (fun j i => ?_) n
  · have h2 : f 0 0 = ∫ t, η t • prop (((h⁻¹ : ℝ) : ℂ) • A) t u := by simp [f]
    rw [← h2, h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc]
  · simp only [f]
    rw [smul_comm, time_ibp_one A hh E (hC i) (hs i), ← iteratedDeriv_succ, smul_sub, smul_smul,
      pow_succ' R, pow_succ (I * (h : ℂ)), pow_succ (-1 : ℂ), sub_eq_add_neg, ← neg_smul]
    congr 2
    · ring
    · ring

end Time

/-! ## Decay in the momentum of the centre -/

private theorem mulp_apply (j : Fin d) (f : 𝓢(Pos d, ℂ)) (p : Pos d) :
    mulp j f p = (p j : ℂ) * f p := by
  rw [mulp, SchwartzMap.smulLeftCLM_apply_apply, smul_eq_mul]
  exact Complex.hasTemperateGrowth_ofReal.comp (f := fun p : Pos d => p j)
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth

/-- The symbol of `f(hD)` in Mathlib's variable is bounded. -/
private theorem memLp_schwartz_smul (f : 𝓢(Pos d, ℂ)) (r : ℝ) :
    MemLp (fun ζ => f (r • ζ)) ∞ (volume : Measure (Pos d)) := by
  obtain ⟨C, _, hC⟩ := f.decay 0 0
  refine memLp_top_of_bound
    (f.continuous.comp (continuous_const_smul r)).aestronglyMeasurable C (.of_forall fun ζ => ?_)
  simpa using hC (r • ζ)

/-- `ξ_jf(hD)u = (p_jf)(hD)u - b f(hD)u_j`, where `u_j = ((hD_j-ξ_j)/b)u`. -/
theorem smul_fourierMul_of_rel {c : Cen d} (ha : 0 < c.a) (hb : 0 < c.b) (f : 𝓢(Pos d, ℂ))
    {j : Fin d} {u v : L2 d} (h : c.Rel (.inr j) u v) :
    ((c.ξ j : ℝ) : ℂ) • fourierMul (fun ζ => f ((2 * Real.pi * (c.a * c.b)) • ζ)) u =
      fourierMul (fun ζ => mulp j f ((2 * Real.pi * (c.a * c.b)) • ζ)) u -
        (c.b : ℂ) • fourierMul (fun ζ => f ((2 * Real.pi * (c.a * c.b)) • ζ)) v := by
  have hpi := Real.pi_pos
  apply (Lp.fourierTransformₗᵢ (Pos d) ℂ).injective
  change (𝓕 (_ : L2 d) : L2 d) = 𝓕 (_ : L2 d)
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_sub, FourierTransform.fourier_smul]
  refine Lp.ext ?_
  have h1 := ((rel_fourier_inr ha hb).1 h).ae_inl
  have e1 := fourier_fourierMul_ae (memLp_schwartz_smul f (2 * Real.pi * (c.a * c.b))) u
  have e2 := fourier_fourierMul_ae (memLp_schwartz_smul f (2 * Real.pi * (c.a * c.b))) v
  have e3 := fourier_fourierMul_ae (memLp_schwartz_smul (mulp j f) (2 * Real.pi * (c.a * c.b))) u
  filter_upwards [h1, e1, e2, e3, Lp.coeFn_smul ((c.ξ j : ℝ) : ℂ)
      (𝓕 (fourierMul (fun ζ => f ((2 * Real.pi * (c.a * c.b)) • ζ)) u) : L2 d),
    Lp.coeFn_sub (𝓕 (fourierMul (fun ζ => mulp j f ((2 * Real.pi * (c.a * c.b)) • ζ)) u) : L2 d)
      ((c.b : ℂ) • (𝓕 (fourierMul (fun ζ => f ((2 * Real.pi * (c.a * c.b)) • ζ)) v) : L2 d)),
    Lp.coeFn_smul (c.b : ℂ)
      (𝓕 (fourierMul (fun ζ => f ((2 * Real.pi * (c.a * c.b)) • ζ)) v) : L2 d)]
    with ζ h1 e1 e2 e3 s1 s2 s3
  rw [s1, s2, Pi.smul_apply, Pi.sub_apply, s3, Pi.smul_apply, e1, e2, e3, h1, mulp_apply]
  simp only [smul_eq_mul, Cen.dual, PiLp.smul_apply]
  have ha' : (c.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (c.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  push_cast
  field_simp
  ring

/-- If `u` and all `ξ_ju` are in balls, then `u` is in a ball that is smaller by `1 + |ξ|`. -/
theorem InW_of_coords {c c' : Cen d} {k : ℕ} {C : ℝ} {D : Fin d → ℝ} {u : L2 d}
    (h : c.InW k C u) (hj : ∀ j, c.InW k (D j) (((c'.ξ j : ℝ) : ℂ) • u)) :
    c.InW k ((C + ∑ j, D j) * (1 + ‖c'.ξ‖)⁻¹) u := by
  intro l hl φ
  set N := ‖φ.toLp 2 (volume : Measure (Pos d))‖
  set X := ‖⟪(c.word l φ).toLp 2, u⟫_ℂ‖
  have h1 : X ≤ C * N := h l hl φ
  have h2 : ∀ j, |c'.ξ j| * X ≤ D j * N := fun j => by
    have := hj j l hl φ
    rwa [inner_smul_right, norm_mul, norm_real, Real.norm_eq_abs] at this
  have h3 : (1 + ‖c'.ξ‖) * X ≤ (C + ∑ j, D j) * N := by
    calc (1 + ‖c'.ξ‖) * X ≤ (1 + ∑ j, |c'.ξ j|) * X := by
          gcongr; exact norm_le_sum_abs _
      _ = X + ∑ j, |c'.ξ j| * X := by rw [add_mul, one_mul, Finset.sum_mul]
      _ ≤ C * N + ∑ j, D j * N := add_le_add h1 (Finset.sum_le_sum fun j _ => h2 j)
      _ = _ := by rw [add_mul, Finset.sum_mul]
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm X]
  exact h3

/-- **Decay in the momentum of the centre.**  For a Schwartz function `f` and `u ∈ InW (k+l) C` the
vector `f(hD)u` is in `InW k (AC(1+|ξ|)^{-l})`. -/
theorem InW_fourierMul_decay (l k : ℕ) (f : 𝓢(Pos d, ℂ)) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d, 0 < c.a →
    0 < c.b → c.b ≤ 1 → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW (k + l) C u →
      c.InW k (A * C * ((1 + ‖c.ξ‖) ^ l)⁻¹)
        (fourierMul (fun ζ => f ((2 * Real.pi * (c.a * c.b)) • ζ)) u) := by
  induction l generalizing f with
  | zero =>
    obtain ⟨A, hA, h⟩ := InW_fourierMul (d := d) k f
    exact ⟨A, hA, fun c ha hb hb1 C u hC hu => by simpa using h c ha hb hb1 C u hC hu⟩
  | succ l ih =>
    obtain ⟨A₀, hA₀, h₀⟩ := ih f
    choose A₁ hA₁ h₁ using fun j => ih (mulp j f)
    have hs : 0 ≤ ∑ j, (A₁ j + A₀) := Finset.sum_nonneg fun j _ => add_nonneg (hA₁ j) hA₀
    refine ⟨A₀ + ∑ j, (A₁ j + A₀), by positivity, fun c ha hb hb1 C u hC hu => ?_⟩
    have hu' : c.InW (k + l) C u := hu.mono (Nat.le_succ _) le_rfl
    set P := ((1 + ‖c.ξ‖) ^ l)⁻¹ with hP
    have hP0 : 0 ≤ P := by positivity
    have h2 := InW_of_coords (c' := c) (D := fun j => (A₁ j + A₀) * (C * P))
      (h₀ c ha hb hb1 C u hC hu') fun j => by
        obtain ⟨v, hv, hv'⟩ := Cen.InW.exists_rel (k := k + l) hu (.inr j)
        rw [smul_fourierMul_of_rel ha hb f hv]
        refine ((h₁ j c ha hb hb1 C u hC hu').sub
          ((h₀ c ha hb hb1 C v hC hv').smul (c.b : ℂ))).mono le_rfl ?_
        rw [norm_real, Real.norm_eq_abs, abs_of_pos hb]
        have : c.b * (A₀ * C * P) ≤ 1 * (A₀ * C * P) := by gcongr
        change A₁ j * C * P + c.b * (A₀ * C * P) ≤ _
        linarith
    refine h2.mono le_rfl (le_of_eq ?_)
    rw [← Finset.sum_mul, pow_succ, mul_inv, ← hP]
    ring

end NextOrder.Op
