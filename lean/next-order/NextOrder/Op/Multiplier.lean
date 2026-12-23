module

public import NextOrder.Op.Classes
public import NextOrder.Op.Ball
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Functions of `x` and of `hD` on the weighted balls

`F(x)` and `G(hD)` with symbols in bounded sets of `C_b^∞` map the balls `c.InW k C` to balls of
the same order (`InW_opX`, `InW_opP`).  If the symbol vanishes at the centre, one gains the scale
`c.a` or `c.b` and loses one order (`InW_delta_opX`, `InW_delta_opP`; the general form is
`InW_gain`).

The proofs for `G(hD)` use that the Fourier transform maps the balls of `c` onto the balls of
`c.dual` (`InW_fourier`).  The commutators, with `h = ab`, are

    [F(x), (hD_j-ξ_j)/b] = ia (∂_jF)(x),        [(x_j-q_j)/a, G(hD)] = ib (∂_jG)(hD),

see `rel_opX_inr`, `rel_opP_inl` and, for the Hamiltonian, `rel_ham_inl`, `rel_ham_inr`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos fourierMul mulFn mulFn_ae inner_mulFn_left norm_mulFn_le norm_fourierMul_le
  mulFn_const_mul mulFn_const mulFn_add mulFn_sub fourierMul_const_mul fourierMul_const
  fourierMul_add fourierMul_sub fourierMul_mul fourierMul_commute fourier_fourierMul
  fourier_fourierMul_ae)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder

variable {d : ℕ}

/-! ## Symbols -/

section Symbols

variable {a r : ℝ} {B B' : ℕ → ℝ} {F G : Pos d → ℝ}

/-- Dilations without a condition on the scales. -/
theorem CbB.dil' (ha : 0 ≤ a) (hr : 0 ≤ r) (hG : CbB 1 B G) :
    CbB a (fun n => (a * r) ^ n * B n) fun ζ => G (r • ζ) := by
  refine ⟨hG.smooth.comp (contDiff_const_smul r), fun n x => ?_⟩
  have e := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) r
    (hG.smooth.of_le (by exact_mod_cast le_top))
  rw [e, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hr, ← mul_assoc, ← mul_pow]
  gcongr
  exact hG.norm_iteratedFDeriv_le n _

/-- The symbol of `G(hD)` in Mathlib's variable is in `L^∞`. -/
theorem CbB.memLp_smul (hG : CbB a B G) (r : ℝ) :
    MemLp (fun ζ => (G (r • ζ) : ℂ)) ∞ (volume : Measure (Pos d)) :=
  Kinetic.memLp_top_ofReal
    (hG.smooth.continuous.comp (continuous_const_smul r)).measurable fun ζ => hG.abs_le (r • ζ)

namespace Op

theorem pd_comp_smul (hG : Differentiable ℝ G) (r : ℝ) (j : Fin d) (x : Pos d) :
    pd j (fun ζ => G (r • ζ)) x = r * pd j G (r • x) := by
  have h1 : HasFDerivAt (fun ζ => G (r • ζ))
      ((fderiv ℝ G (r • x)).comp (r • ContinuousLinearMap.id ℝ _)) x :=
    (hG (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  simp [pd, h1.fderiv]

theorem pd_sub_const (F : Pos d → ℝ) (z : ℝ) (j : Fin d) (x : Pos d) :
    pd j (fun y => F y - z) x = pd j F x := by rw [pd, pd, fderiv_sub_const]

/-! ## Rules for `F(x)` and `G(hD)` -/

theorem opX_ae (hF : CbB a B F) (u : L2 d) : ∀ᵐ x, opX F u x = (F x : ℂ) * u x := by
  filter_upwards [mulFn_ae hF.memLp u] with x hx
  rw [opX, hx, smul_eq_mul]

theorem fourier_opP (h : ℝ) (G : Pos d → ℝ) (u : L2 d) :
    (𝓕 (opP h G u) : L2 d) = opX (fun ζ => G ((2 * Real.pi * h) • ζ)) (𝓕 u) :=
  fourier_fourierMul _ _

theorem norm_opX_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |F x| ≤ C) (u : L2 d) :
    ‖opX F u‖ ≤ C * ‖u‖ := ContinuousLinearMap.le_of_opNorm_le _
  (norm_mulFn_le hC (.of_forall fun x => by simpa using h x)) _

theorem norm_opP_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |G x| ≤ C) (η : ℝ) (u : L2 d) :
    ‖opP η G u‖ ≤ C * ‖u‖ := ContinuousLinearMap.le_of_opNorm_le _
  (norm_fourierMul_le hC (.of_forall fun x => by simpa using h _)) _

theorem opX_const_mul (z : ℝ) (F : Pos d → ℝ) : opX (fun x => z * F x) = (z : ℂ) • opX F := by
  simp only [opX, ofReal_mul]; exact mulFn_const_mul _ _

theorem opP_const_mul (h z : ℝ) (G : Pos d → ℝ) :
    opP h (fun x => z * G x) = (z : ℂ) • opP h G := by
  simp only [opP, ofReal_mul]; exact fourierMul_const_mul _ _

theorem opX_const (z : ℝ) : opX (fun _ : Pos d => z) = (z : ℂ) • 1 := mulFn_const _

theorem opP_const (h z : ℝ) : opP h (fun _ : Pos d => z) = (z : ℂ) • 1 := fourierMul_const _

theorem opX_add (hF : CbB a B F) (hG : CbB a B' G) :
    opX (fun x => F x + G x) = opX F + opX G := by
  simp only [opX, ofReal_add]; exact mulFn_add hF.memLp hG.memLp

theorem opX_sub (hF : CbB a B F) (hG : CbB a B' G) :
    opX (fun x => F x - G x) = opX F - opX G := by
  simp only [opX, ofReal_sub]; exact mulFn_sub hF.memLp hG.memLp

theorem opP_add (hF : CbB a B F) (hG : CbB a B' G) (h : ℝ) :
    opP h (fun x => F x + G x) = opP h F + opP h G := by
  simp only [opP, ofReal_add]; exact fourierMul_add (hF.memLp_smul _) (hG.memLp_smul _)

theorem opP_sub (hF : CbB a B F) (hG : CbB a B' G) (h : ℝ) :
    opP h (fun x => F x - G x) = opP h F - opP h G := by
  simp only [opP, ofReal_sub]; exact fourierMul_sub (hF.memLp_smul _) (hG.memLp_smul _)

theorem opX_sub_const (hF : CbB a B F) (z : ℝ) :
    opX (fun x => F x - z) = opX F - (z : ℂ) • 1 := by
  rw [opX_sub hF (.const a z), opX_const]

theorem opP_sub_const (hG : CbB a B G) (h z : ℝ) :
    opP h (fun x => G x - z) = opP h G - (z : ℂ) • 1 := by
  rw [opP_sub hG (.const a z), opP_const]

/-- `W + hV` as an operator. -/
theorem opX_add_mul (hF : CbB a B F) (hG : CbB a B' G) (h : ℝ) :
    opX (fun x => F x + h * G x) = opX F + (h : ℂ) • opX G := by
  rw [opX_add hF (hG.const_mul h), opX_const_mul]

theorem opP_mul (hF : CbB a B F) (hG : CbB a B' G) (h : ℝ) :
    opP h (fun x => F x * G x) = opP h F * opP h G := by
  simp only [opP, ofReal_mul]; exact fourierMul_mul (hF.memLp_smul _) (hG.memLp_smul _)

theorem opP_commute (h h' : ℝ) (F G : Pos d → ℝ) : Commute (opP h F) (opP h' G) :=
  fourierMul_commute _ _

/-! ## Functions of `x` -/

/-- Multiplication by a real function moves to the test function. -/
theorem inner_opX (ha : 0 < a) (hF : CbB a B F) (φ : 𝓢(Pos d, ℂ)) (u : L2 d) :
    ⟪φ.toLp 2, opX F u⟫_ℂ =
      ⟪(SchwartzMap.smulLeftCLM ℂ (fun x => (F x : ℂ)) φ).toLp 2, u⟫_ℂ := by
  have h1 : (SchwartzMap.smulLeftCLM ℂ (fun x => (F x : ℂ)) φ).toLp 2 volume =
      opX F (φ.toLp 2 volume) := by
    refine Lp.ext ?_
    filter_upwards [mulFn_ae hF.memLp (φ.toLp 2 volume), φ.coeFn_toLp two_ne_zero volume,
      (SchwartzMap.smulLeftCLM ℂ (fun x => (F x : ℂ)) φ).coeFn_toLp two_ne_zero volume]
      with x h1 h2 h3
    rw [h3, opX, h1, h2, SchwartzMap.smulLeftCLM_apply_apply (hF.temperate ha)]
  rw [h1, opX, inner_mulFn_left]
  simp

theorem rel_opX_inl {c : Cen d} (ha : 0 < c.a) (hF : CbB c.a B F) {j : Fin d} {u v : L2 d}
    (h : c.Rel (.inl j) u v) : c.Rel (.inl j) (opX F u) (opX F v) := by
  intro φ
  rw [inner_opX ha hF, inner_opX ha hF, ← h]
  congr 2
  ext x
  simp only [op_inl_apply, SchwartzMap.smulLeftCLM_apply_apply (hF.temperate ha), smul_eq_mul]
  ring

/-- `(hD_j-ξ_j)/b F(x) = F(x) (hD_j-ξ_j)/b - ia(∂_jF)(x)`. -/
theorem rel_opX_inr {c : Cen d} (ha : 0 < c.a) (hF : CbB c.a B F) {j : Fin d} {u v : L2 d}
    (h : c.Rel (.inr j) u v) :
    c.Rel (.inr j) (opX F u) (opX F v + (-I) • opX (fun x => c.a * pd j F x) u) := by
  intro φ
  rw [inner_opX ha hF, inner_add_right, inner_smul_right, inner_opX ha hF,
    inner_opX ha (hF.pd ha j), ← h]
  have e : SchwartzMap.smulLeftCLM ℂ (fun x => (F x : ℂ)) (c.op (.inr j) φ) =
      c.op (.inr j) (SchwartzMap.smulLeftCLM ℂ (fun x => (F x : ℂ)) φ) +
        I • SchwartzMap.smulLeftCLM ℂ (fun x => ((c.a * pd j F x : ℝ) : ℂ)) φ := by
    ext x
    have hd : HasFDerivAt (fun x => (F x : ℂ) * φ x) (((F x : ℂ)) • fderiv ℝ φ x +
        (φ x) • (Complex.ofRealCLM.comp (fderiv ℝ F x))) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp x (hF.differentiable x).hasFDerivAt).mul
        (φ.hasFDerivAt x)
    have h1 : fderiv ℝ (SchwartzMap.smulLeftCLM ℂ (fun x => (F x : ℂ)) φ) x (eb j) =
        F x * fderiv ℝ φ x (eb j) + φ x * (pd j F x : ℂ) := by
      rw [SchwartzMap.smulLeftCLM_apply (hF.temperate ha)]
      change fderiv ℝ (fun x => (F x : ℂ) * φ x) x (eb j) = _
      rw [hd.fderiv]
      simp [pd]
    simp only [op_inr_apply, SchwartzMap.smulLeftCLM_apply_apply (hF.temperate ha),
      SchwartzMap.smulLeftCLM_apply_apply ((hF.pd ha j).temperate ha), add_apply, smul_apply,
      h1, smul_eq_mul]
    push_cast
    ring
  rw [e, toLp_add, toLp_smul, inner_add_left, inner_smul_left, conj_I]

/-- **Functions of `x` act on the balls.** -/
theorem InW_opX (k : ℕ) : ∀ B : ℕ → ℝ, (∀ n, 0 ≤ B n) → ∃ A, 0 ≤ A ∧ ∀ c : Cen d, 0 < c.a →
    ∀ F, CbB c.a B F → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW k C u → c.InW k (A * C) (opX F u) := by
  have base : ∀ B : ℕ → ℝ, (∀ n, 0 ≤ B n) → ∀ c : Cen d, ∀ F, CbB c.a B F →
      ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW 0 C u → c.InW 0 (B 0 * C) (opX F u) := by
    intro B hB c F hF C u hC hu
    refine InW_zero_of_norm_le ((norm_opX_le (hB 0) hF.abs_le u).trans ?_)
    exact mul_le_mul_of_nonneg_left (hu.norm_le hC) (hB 0)
  induction k with
  | zero => exact fun B hB => ⟨B 0, hB 0, fun c _ F hF C u hC hu => base B hB c F hF C u hC hu⟩
  | succ k ih =>
    intro B hB
    obtain ⟨A1, hA1, h1⟩ := ih B hB
    obtain ⟨A2, hA2, h2⟩ := ih (fun n => B (n + 1)) fun n => hB _
    refine ⟨B 0 + A1 + A2, add_nonneg (add_nonneg (hB 0) hA1) hA2, fun c ha F hF C u hC hu => ?_⟩
    have h0 := hB 0
    rw [InW_succ_iff]
    refine ⟨(base B hB c F hF C u hC (hu.mono (Nat.zero_le _) le_rfl)).mono le_rfl
      (by nlinarith [mul_nonneg hA1 hC, mul_nonneg hA2 hC]), ?_⟩
    rintro (j | j)
    · obtain ⟨v, hv, hk⟩ := hu.exists_rel (.inl j)
      exact ⟨_, rel_opX_inl ha hF hv, (h1 c ha F hF C v hC hk).mono le_rfl
        (by nlinarith [mul_nonneg h0 hC, mul_nonneg hA2 hC])⟩
    · obtain ⟨v, hv, hk⟩ := hu.exists_rel (.inr j)
      refine ⟨_, rel_opX_inr ha hF hv, ?_⟩
      have h3 := (h2 c ha _ (hF.pd ha j) C u hC (hu.mono (Nat.le_succ k) le_rfl)).smul (-I)
      refine ((h1 c ha F hF C v hC hk).add h3).mono le_rfl ?_
      simp only [norm_neg, norm_I, one_mul]
      nlinarith [mul_nonneg h0 hC]

/-- **The gain, general form.**  Let `|F(x)| ≤ L Σ_j |(x_j-q_j)/a|`, and let `a∂_jF` be `L` times a
function of a fixed class.  Then `F(x)` maps `InW (k+1) C` to `InW k (ALC)`.  It is used with
`L = a` for `F(x)`, and with `L = b` for `F(ζ) = G(2πhζ)` at the dual centre. -/
theorem InW_gain (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (k : ℕ) : ∃ A, 0 ≤ A ∧ ∀ (c : Cen d) (L : ℝ),
    0 < c.a → 0 ≤ L → ∀ F : Pos d → ℝ, (∃ B', CbB c.a B' F) →
      (∀ x, |F x| ≤ L * ∑ j, |(x j - c.q j) / c.a|) →
      (∀ j, ∃ Fj, CbB c.a B Fj ∧ ∀ x, c.a * pd j F x = L * Fj x) →
    ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW (k + 1) C u → c.InW k (A * L * C) (opX F u) := by
  have base : ∀ (c : Cen d) (L : ℝ), 0 ≤ L → ∀ F : Pos d → ℝ, (∃ B', CbB c.a B' F) →
      (∀ x, |F x| ≤ L * ∑ j, |(x j - c.q j) / c.a|) → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW 1 C u →
      c.InW 0 (d * L * C) (opX F u) := by
    intro c L hL F ⟨B', hF⟩ hb C u hC hu
    choose v hv hk using fun j => Cen.InW.exists_rel (k := 0) hu (.inl j)
    have hvn : ∀ j, ‖v j‖ ≤ C := fun j => (hk j).norm_le hC
    -- pointwise `|Fu| ≤ L Σ_j |v_j|`, then the triangle inequality in `L²`
    have h1 : ‖opX F u‖ ≤ L * ∑ j, ‖v j‖ := by
      have hae : ∀ᵐ x, ‖opX F u x‖ ≤ ‖∑ j, L * ‖v j x‖‖ := by
        filter_upwards [opX_ae hF u, ae_all_iff.2 fun j => (hv j).ae_inl] with x h1 h2
        have e : ∑ j, L * ‖v j x‖ = L * (∑ j, |(x j - c.q j) / c.a|) * ‖u x‖ := by
          simp only [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
        rw [h1, norm_mul, Complex.norm_real, e, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans (le_abs_self _)
      have h3 : eLpNorm (opX F u) 2 volume ≤ ∑ j, ENNReal.ofReal L * eLpNorm (v j) 2 volume := by
        refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae).trans ?_
        have h4 := eLpNorm_sum_le (μ := (volume : Measure (Pos d))) (p := 2) (s := Finset.univ)
          (f := fun j x => L * ‖v j x‖) (by norm_num)
        have e : (∑ j, fun x => L * ‖v j x‖) = fun x => ∑ j, L * ‖v j x‖ := by ext x; simp
        rw [e] at h4
        refine h4.trans (Finset.sum_le_sum fun j _ => ?_)
        have h5 := eLpNorm_const_smul_le (c := L) (f := fun x => ‖v j x‖) (p := 2)
          (μ := (volume : Measure (Pos d)))
        refine h5.trans (le_of_eq ?_)
        rw [Real.eNorm_eq_ofReal hL, eLpNorm_norm]
        exact Lp.aestronglyMeasurable _
      have h6 : (∑ j, ENNReal.ofReal L * eLpNorm (v j) 2 volume) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun j _ =>
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)
      have h7 := ENNReal.toReal_mono h6 h3
      rw [ENNReal.toReal_sum fun j _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)] at h7
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at h7
      rw [Finset.mul_sum]
      exact h7
    refine InW_zero_of_norm_le (h1.trans ?_)
    have : ∑ j, ‖v j‖ ≤ d * C := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hvn j
    nlinarith
  induction k with
  | zero =>
    exact ⟨d, by positivity, fun c L _ hL F hF hb _ C u hC hu => base c L hL F hF hb C u hC hu⟩
  | succ k ih =>
    obtain ⟨A1, hA1, h1⟩ := ih
    obtain ⟨A2, hA2, h2⟩ := InW_opX (d := d) k B hB
    refine ⟨d + A1 + A2, by positivity, fun c L ha hL F hF hb hd C u hC hu => ?_⟩
    have hmono : ∀ {A}, 0 ≤ A → 0 ≤ A * L * C := fun h => by positivity
    have hd0 : (0 : ℝ) ≤ d := by positivity
    obtain ⟨B', hF'⟩ := id hF
    rw [InW_succ_iff]
    refine ⟨(base c L hL F hF hb C u hC (hu.mono (by omega) le_rfl)).mono le_rfl
      (by nlinarith [hmono hA1, hmono hA2]), ?_⟩
    rintro (j | j)
    · obtain ⟨v, hv, hk⟩ := hu.exists_rel (.inl j)
      exact ⟨_, rel_opX_inl ha hF' hv, (h1 c L ha hL F hF hb hd C v hC hk).mono le_rfl
        (by nlinarith [hmono hd0, hmono hA2])⟩
    · obtain ⟨v, hv, hk⟩ := hu.exists_rel (.inr j)
      refine ⟨_, rel_opX_inr ha hF' hv, ?_⟩
      obtain ⟨Fj, hFj, e0⟩ := hd j
      have e : opX (fun x => c.a * pd j F x) = (L : ℂ) • opX Fj := by
        rw [funext e0, opX_const_mul]
      have h3 := ((h2 c ha _ hFj C u hC (hu.mono (by omega) le_rfl)).smul (L : ℂ)).smul (-I)
      rw [e]
      refine ((h1 c L ha hL F hF hb hd C v hC hk).add h3).mono le_rfl ?_
      simp only [norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
      nlinarith [hmono hd0]

/-- The gain for the function `G(rx) - G(rq)`, with the factor `L = ar ≤ 1`. -/
theorem InW_delta (k : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) : ∃ A, 0 ≤ A ∧
    ∀ (c : Cen d) (r : ℝ), 0 < c.a → 0 ≤ r → c.a * r ≤ 1 → ∀ G, CbB 1 B G →
    ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW (k + 1) C u →
      c.InW k (A * (c.a * r) * C) (opX (fun x => G (r • x) - G (r • c.q)) u) := by
  have hB1 := hB 1
  obtain ⟨A, hA, h⟩ := InW_gain (d := d) (fun n => B (n + 1) / (1 + B 1))
    (fun n => div_nonneg (hB _) (by linarith)) k
  refine ⟨A * (1 + B 1), by positivity, fun c r ha hr hs G hG C u hC hu => ?_⟩
  rw [mul_assoc A]
  have hL : 0 ≤ c.a * r := by positivity
  refine h c ((1 + B 1) * (c.a * r)) ha (by positivity) _
    ⟨_, (hG.dil ha.le hr hs).sub_const ha.le (G (r • c.q))⟩ (fun x => ?_) (fun j => ?_) C u hC hu
  · have h1 := hG.norm_sub_le (r • x) (r • c.q)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at h1
    refine h1.trans ?_
    have h2 : r * ‖x - c.q‖ ≤ c.a * r * ∑ j, |(x j - c.q j) / c.a| := by
      have h4 : ∑ j, |(x j - c.q j) / c.a| = (∑ j, |(x - c.q) j|) / c.a := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by rw [abs_div, abs_of_pos ha]; rfl
      rw [h4, ← mul_div_assoc, le_div_iff₀ ha]
      calc _ = c.a * r * ‖x - c.q‖ := by ring
        _ ≤ _ := by gcongr; exact norm_le_sum_abs _
    have h5 : 0 ≤ c.a * r * ∑ j, |(x j - c.q j) / c.a| :=
      mul_nonneg hL (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    nlinarith
  · refine ⟨fun x => (1 + B 1)⁻¹ * pd j G (r • x), ?_, fun x => ?_⟩
    · refine (((hG.pd_one j).dil ha.le hr hs).const_mul _).mono fun n => ?_
      rw [abs_of_nonneg (by positivity), div_eq_inv_mul]
    · rw [pd_sub_const, pd_comp_smul hG.differentiable]
      field_simp

/-- **The gain for functions of `x`**: `(F(x) - F(q))u ∈ InW k (AaC)` for `u ∈ InW (k+1) C`. -/
theorem InW_delta_opX (k : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d,
    0 < c.a → c.a ≤ 1 → ∀ F, CbB 1 B F → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW (k + 1) C u →
      c.InW k (A * c.a * C) (opX (fun x => F x - F c.q) u) := by
  obtain ⟨A, hA, h⟩ := InW_delta (d := d) k B hB
  refine ⟨A, hA, fun c ha ha1 F hF C u hC hu => ?_⟩
  simpa using h c 1 ha zero_le_one (by simpa using ha1) F hF C u hC hu

end Op

end Symbols

/-! ## The Fourier transform and the dual centre -/

namespace Op

/-- Multiplication by the coordinate `x_j`, as in Mathlib's rules for the Fourier transform. -/
theorem smulLeft_inner_apply (j : Fin d) (φ : 𝓢(Pos d, ℂ)) (x : Pos d) :
    SchwartzMap.smulLeftCLM ℂ (fun x : Pos d => ⟪x, eb j⟫_ℝ) φ x = (x j : ℂ) * φ x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), inner_eb, Complex.real_smul]

theorem fourier_op_inl (c : Cen d) (ha : 0 < c.a) (j : Fin d) (φ : 𝓢(Pos d, ℂ)) :
    𝓕 (c.op (.inl j) φ) = -(c.dual.op (.inr j) (𝓕 φ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (c.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := SchwartzMap.lineDerivOp_fourier_eq φ (eb j)
  rw [FourierTransform.fourier_smul] at h1
  have e : c.op (.inl j) φ = (-(2 * Real.pi * I * c.a)⁻¹ : ℂ) •
      (-(2 * Real.pi * I) • SchwartzMap.smulLeftCLM ℂ (fun x : Pos d => ⟪x, eb j⟫_ℝ) φ)
        - ((c.q j / c.a : ℝ) : ℂ) • φ := by
    ext x
    simp only [op_inl_apply, sub_apply, smul_apply, smulLeft_inner_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [e, FourierTransform.fourier_sub, FourierTransform.fourier_smul, FourierTransform.fourier_smul,
    FourierTransform.fourier_smul, ← h1, op_inr_eq]
  simp only [Cen.dual]
  ext x
  simp only [sub_apply, smul_apply, neg_apply, smul_eq_mul, PiLp.neg_apply, PiLp.smul_apply]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem fourier_op_inr (c : Cen d) (ha : 0 < c.a) (hb : 0 < c.b) (j : Fin d) (φ : 𝓢(Pos d, ℂ)) :
    𝓕 (c.op (.inr j) φ) = c.dual.op (.inl j) (𝓕 φ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (c.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (c.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [op_inr_eq, FourierTransform.fourier_sub, FourierTransform.fourier_smul,
    FourierTransform.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq]
  ext x
  rw [op_inl_apply]
  simp only [sub_apply, smul_apply, smulLeft_inner_apply, smul_eq_mul, Cen.dual, PiLp.smul_apply]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem fourier_word (c : Cen d) (ha : 0 < c.a) (hb : 0 < c.b) (l : List (Fin d ⊕ Fin d))
    (φ : 𝓢(Pos d, ℂ)) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ 𝓕 (c.word l φ) = e • c.dual.word (l.map Sum.swap) (𝓕 φ) := by
  induction l with
  | nil => exact ⟨1, by simp, by simp [Cen.word]⟩
  | cons i l ih =>
    obtain ⟨e, he, h⟩ := ih
    rcases i with j | j
    · refine ⟨-e, by simpa using he, ?_⟩
      simp only [Cen.word, List.map_cons, Sum.swap_inl, ContinuousLinearMap.comp_apply]
      rw [fourier_op_inl c ha, h, map_smul, neg_smul]
    · refine ⟨e, he, ?_⟩
      simp only [Cen.word, List.map_cons, Sum.swap_inr, ContinuousLinearMap.comp_apply]
      rw [fourier_op_inr c ha hb, h, map_smul]

/-- Plancherel for a Schwartz function and an element of `L²`. -/
theorem inner_fourier_toLp (φ : 𝓢(Pos d, ℂ)) (u : L2 d) :
    ⟪(𝓕 φ).toLp 2, (𝓕 u : L2 d)⟫_ℂ = ⟪φ.toLp 2, u⟫_ℂ := by
  rw [← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq]

/-- **The Fourier transform maps the balls of `c` onto the balls of `c.dual`.** -/
theorem InW_fourier (c : Cen d) (ha : 0 < c.a) (hb : 0 < c.b) (k : ℕ) (C : ℝ) (u : L2 d) :
    c.dual.InW k C (𝓕 u) ↔ c.InW k C u := by
  have key : ∀ (l : List (Fin d ⊕ Fin d)) (φ : 𝓢(Pos d, ℂ)),
      ‖⟪(c.dual.word (l.map Sum.swap) (𝓕 φ)).toLp 2, (𝓕 u : L2 d)⟫_ℂ‖ =
        ‖⟪(c.word l φ).toLp 2, u⟫_ℂ‖ := by
    intro l φ
    obtain ⟨e, he, h⟩ := fourier_word c ha hb l φ
    rw [← inner_fourier_toLp (c.word l φ), h, toLp_smul, inner_smul_left,
      norm_mul, RCLike.norm_conj, he, one_mul]
  have hn : ∀ φ : 𝓢(Pos d, ℂ), ‖(𝓕 φ).toLp 2 (volume : Measure (Pos d))‖ =
      ‖φ.toLp 2 (volume : Measure (Pos d))‖ := fun φ => SchwartzMap.norm_fourier_toL2_eq φ
  constructor
  · intro h l hl φ
    rw [← key, ← hn]
    exact h _ (by simpa using hl) _
  · intro h l hl ψ
    have h2 := h (l.map Sum.swap) (by simpa using hl) (𝓕⁻ ψ)
    rw [← key, ← hn, FourierTransform.fourier_fourierInv_eq] at h2
    simpa [List.map_map] using h2

theorem rel_fourier_inl {c : Cen d} (ha : 0 < c.a) {j : Fin d} {u v : L2 d} :
    c.Rel (.inl j) u v ↔ c.dual.Rel (.inr j) (𝓕 u) (-𝓕 v) := by
  have key : ∀ φ : 𝓢(Pos d, ℂ), ⟪(c.dual.op (.inr j) (𝓕 φ)).toLp 2, (𝓕 u : L2 d)⟫_ℂ =
      -⟪(c.op (.inl j) φ).toLp 2, u⟫_ℂ := by
    intro φ
    rw [← inner_fourier_toLp (c.op (.inl j) φ), fourier_op_inl c ha,
      toLp_neg, inner_neg_left, neg_neg]
  have key2 : ∀ φ : 𝓢(Pos d, ℂ), ⟪(𝓕 φ).toLp 2, (-𝓕 v : L2 d)⟫_ℂ = -⟪φ.toLp 2, v⟫_ℂ :=
    fun φ => by rw [inner_neg_right, inner_fourier_toLp]
  constructor
  · intro h ψ
    have h1 := key (𝓕⁻ ψ)
    have h2 := key2 (𝓕⁻ ψ)
    rw [FourierTransform.fourier_fourierInv_eq] at h1 h2
    rw [h1, h2, h]
  · intro h φ
    have h1 := h (𝓕 φ)
    rw [key, key2] at h1
    exact neg_injective h1

theorem rel_fourier_inr {c : Cen d} (ha : 0 < c.a) (hb : 0 < c.b) {j : Fin d} {u v : L2 d} :
    c.Rel (.inr j) u v ↔ c.dual.Rel (.inl j) (𝓕 u) (𝓕 v) := by
  have key : ∀ φ : 𝓢(Pos d, ℂ), ⟪(c.dual.op (.inl j) (𝓕 φ)).toLp 2, (𝓕 u : L2 d)⟫_ℂ =
      ⟪(c.op (.inr j) φ).toLp 2, u⟫_ℂ := by
    intro φ
    rw [← inner_fourier_toLp (c.op (.inr j) φ), fourier_op_inr c ha hb]
  constructor
  · intro h ψ
    have h1 := key (𝓕⁻ ψ)
    have h2 := inner_fourier_toLp (𝓕⁻ ψ) v
    rw [FourierTransform.fourier_fourierInv_eq] at h1 h2
    rw [h1, h2, h]
  · intro h φ
    have h1 := h (𝓕 φ)
    rwa [key, inner_fourier_toLp] at h1

theorem dual_a_pos {c : Cen d} (ha : 0 < c.a) : 0 < c.dual.a := by
  have := Real.pi_pos
  simp only [Cen.dual]; positivity

theorem dual_mul (c : Cen d) (ha : 0 < c.a) :
    c.dual.a * (2 * Real.pi * (c.a * c.b)) = c.b := by
  have := Real.pi_pos
  simp only [Cen.dual]; field_simp

theorem dual_q (c : Cen d) (ha : 0 < c.a) (hb : 0 < c.b) :
    (2 * Real.pi * (c.a * c.b)) • c.dual.q = c.ξ := by
  have := Real.pi_pos
  simp only [Cen.dual, smul_smul]
  rw [mul_inv_cancel₀ (by positivity), one_smul]

/-! ## Functions of `hD` -/

section Momentum

variable {B B' : ℕ → ℝ} {G m U : Pos d → ℝ}

/-- **Functions of `hD` act on the balls.** -/
theorem InW_opP (k : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d,
    0 < c.a → 0 < c.b → c.b ≤ 1 → ∀ G, CbB 1 B G → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW k C u →
      c.InW k (A * C) (opP (c.a * c.b) G u) := by
  obtain ⟨A, hA, h⟩ := InW_opX (d := d) k B hB
  refine ⟨A, hA, fun c ha hb hb1 G hG C u hC hu => ?_⟩
  have hpi := Real.pi_pos
  have ha' := dual_a_pos ha
  rw [← InW_fourier c ha hb, fourier_opP]
  exact h _ ha' _ (hG.dil ha'.le (by positivity) (by rw [dual_mul c ha]; exact hb1)) C _ hC
    ((InW_fourier c ha hb _ _ _).2 hu)

/-- `(x_j-q_j)/a G(hD) = G(hD) (x_j-q_j)/a + ib(∂_jG)(hD)`, `h = ab`. -/
theorem rel_opP_inl {c : Cen d} (ha : 0 < c.a) (hb : 0 < c.b) (hG : CbB 1 B G) {j : Fin d}
    {u v : L2 d} (h : c.Rel (.inl j) u v) :
    c.Rel (.inl j) (opP (c.a * c.b) G u)
      (opP (c.a * c.b) G v + (I * c.b) • opP (c.a * c.b) (pd j G) u) := by
  have hpi := Real.pi_pos
  have ha' := dual_a_pos ha
  rw [rel_fourier_inl ha] at h ⊢
  have h1 := rel_opX_inr ha' (hG.dil' ha'.le (r := 2 * Real.pi * (c.a * c.b)) (by positivity)) h
  have e : opX (fun x => c.dual.a * pd j (fun ζ => G ((2 * Real.pi * (c.a * c.b)) • ζ)) x) =
      (c.b : ℂ) • opX fun ζ => pd j G ((2 * Real.pi * (c.a * c.b)) • ζ) := by
    rw [← opX_const_mul]
    congr 1 with x
    rw [pd_comp_smul hG.differentiable, ← mul_assoc, dual_mul c ha]
  rw [e] at h1
  rw [fourier_opP, FourierTransform.fourier_add, FourierTransform.fourier_smul, fourier_opP,
    fourier_opP]
  convert h1 using 1
  rw [map_neg, neg_add, smul_apply, smul_smul]
  congr 1
  rw [← neg_smul]; congr 1; ring

/-- `(hD_j-ξ_j)/b` commutes with `G(hD)`. -/
theorem rel_opP_inr {c : Cen d} (ha : 0 < c.a) (hb : 0 < c.b) (hG : CbB 1 B G) {j : Fin d}
    {u v : L2 d} (h : c.Rel (.inr j) u v) :
    c.Rel (.inr j) (opP (c.a * c.b) G u) (opP (c.a * c.b) G v) := by
  have hpi := Real.pi_pos
  have ha' := dual_a_pos ha
  rw [rel_fourier_inr ha hb] at h ⊢
  rw [fourier_opP, fourier_opP]
  exact rel_opX_inl ha' (hG.dil' ha'.le (r := 2 * Real.pi * (c.a * c.b)) (by positivity)) h

/-- **The gain for functions of `hD`**: `(G(hD) - G(ξ))u ∈ InW k (AbC)` for `u ∈ InW (k+1) C`. -/
theorem InW_delta_opP (k : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d,
    0 < c.a → 0 < c.b → c.b ≤ 1 → ∀ G, CbB 1 B G → ∀ (C : ℝ) (u : L2 d), 0 ≤ C →
      c.InW (k + 1) C u → c.InW k (A * c.b * C) (opP (c.a * c.b) (fun p => G p - G c.ξ) u) := by
  obtain ⟨A, hA, h⟩ := InW_delta (d := d) k B hB
  refine ⟨A, hA, fun c ha hb hb1 G hG C u hC hu => ?_⟩
  have hpi := Real.pi_pos
  have h1 := h c.dual (2 * Real.pi * (c.a * c.b)) (dual_a_pos ha) (by positivity)
    (by rw [dual_mul c ha]; exact hb1) G hG C _ hC ((InW_fourier c ha hb _ _ _).2 hu)
  rw [dual_mul c ha, dual_q c ha hb] at h1
  rw [← InW_fourier c ha hb, fourier_opP]
  exact h1

/-! ## The Hamiltonian -/

/-- `[(x_j-q_j)/a, H] = ib(∂_jm)(hD)` for `H = m(hD) - U(x)`, `h = ab`. -/
theorem rel_ham_inl {c : Cen d} (ha : 0 < c.a) (hb : 0 < c.b) (hm : CbB 1 B m) (hU : CbB c.a B' U)
    {j : Fin d} {u v : L2 d} (h : c.Rel (.inl j) u v) :
    c.Rel (.inl j) (ham (c.a * c.b) m U u)
      (ham (c.a * c.b) m U v + (I * c.b) • opP (c.a * c.b) (pd j m) u) := by
  have h1 := (rel_opP_inl ha hb hm h).sub (rel_opX_inl ha hU h)
  rw [add_sub_right_comm] at h1
  exact h1

/-- `[(hD_j-ξ_j)/b, H] = ia(∂_jU)(x)` for `H = m(hD) - U(x)`, `h = ab`. -/
theorem rel_ham_inr {c : Cen d} (ha : 0 < c.a) (hb : 0 < c.b) (hm : CbB 1 B m) (hU : CbB c.a B' U)
    {j : Fin d} {u v : L2 d} (h : c.Rel (.inr j) u v) :
    c.Rel (.inr j) (ham (c.a * c.b) m U u)
      (ham (c.a * c.b) m U v + (I * c.a) • opX (pd j U) u) := by
  have h1 := (rel_opP_inr ha hb hm h).sub (rel_opX_inr ha hU h)
  have e : opP (c.a * c.b) m v - (opX U v + (-I) • opX (fun x => c.a * pd j U x) u) =
      ham (c.a * c.b) m U v + (I * c.a) • opX (pd j U) u := by
    rw [opX_const_mul, smul_apply, smul_smul, neg_mul, neg_smul, ← sub_eq_add_neg, ham, sub_apply]
    abel
  rw [e] at h1
  exact h1

/-! ## Complex symbols -/

/-- `f(hD)` for a complex function with real and imaginary part in a class. -/
theorem fourierMul_eq_opP_add {f : Pos d → ℂ} (hr : CbB 1 B fun p => (f p).re)
    (hi : CbB 1 B' fun p => (f p).im) (h : ℝ) :
    (fourierMul (fun ζ => f ((2 * Real.pi * h) • ζ)) : L2 d →L[ℂ] L2 d) =
      opP h (fun p => (f p).re) + I • opP h (fun p => (f p).im) := by
  rw [opP, opP, ← fourierMul_const_mul, ← fourierMul_add (hr.memLp_smul _)
    ((hi.memLp_smul _).const_mul I)]
  congr 1 with ζ
  rw [mul_comm I, re_add_im]

/-- **Fourier multipliers with a fixed Schwartz function act on the balls.** -/
theorem InW_fourierMul (k : ℕ) (f : 𝓢(Pos d, ℂ)) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d, 0 < c.a → 0 < c.b →
    c.b ≤ 1 → ∀ (C : ℝ) (u : L2 d), 0 ≤ C → c.InW k C u →
      c.InW k (A * C) (fourierMul (fun ζ => f ((2 * Real.pi * (c.a * c.b)) • ζ)) u) := by
  obtain ⟨B, hB, hr, hi⟩ := exists_cbB_schwartz f
  obtain ⟨A, hA, h⟩ := InW_opP (d := d) k B hB
  refine ⟨2 * A, by positivity, fun c ha hb hb1 C u hC hu => ?_⟩
  rw [fourierMul_eq_opP_add hr hi]
  refine ((h c ha hb hb1 _ hr C u hC hu).add
    ((h c ha hb hb1 _ hi C u hC hu).smul I)).mono le_rfl (le_of_eq ?_)
  rw [norm_I]; ring

end Momentum

end Op

end NextOrder
