module

public import NextOrder.OneTheorem.Checks.Class

/-!
# What is in the class `𝒟`

`classDExamples : ClassDExamples`: Gaussians with arbitrary centres and positive definite matrices,
`exp(-⟨x⟩^p)`, the powers `(1+|x|²)^{-s}` for `s > d/2` and for no other `s`, the fish-eye density
and its cut-offs `ρ_R`.

*Powers.*  With `u = (1+|x|²)^{-1}` one has `Du = u (-u D|x|²)` and
`D(1+|x|²)^q = (1+|x|²)^q (q u D|x|²)`; so every derivative gains a factor `1/(1+|x|)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open NextOrder.Loc (dSq dSq_apply hasFDerivAt_sq)
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `(1+|x|)^{-1}`. -/
noncomputable def gain (x : Pos d) : ℝ := (1 + ‖x‖)⁻¹

theorem gain_pos (x : Pos d) : 0 < gain x := by unfold gain; positivity

theorem gain_mul (x : Pos d) : gain x * (1 + ‖x‖) = 1 := inv_mul_cancel₀ (by positivity)

theorem gain_le_one (x : Pos d) : gain x ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])

/-- Affine functions. -/
theorem symK_affine (L : Pos d →L[ℝ] F) (c : F) (n : ℕ) :
    SymK gain n (fun x => 1 + ‖x‖) fun x => L x + c := by
  match n with
  | 0 =>
    refine ⟨‖L‖ + ‖c‖, by positivity, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    refine (norm_add_le _ _).trans ?_
    have := L.le_opNorm x
    nlinarith [norm_nonneg L, norm_nonneg c, norm_nonneg x,
      mul_nonneg (norm_nonneg c) (norm_nonneg x)]
  | 1 =>
    refine ⟨‖L‖, norm_nonneg L, fun x => ?_⟩
    rw [norm_iteratedFDeriv_one, pow_one, mul_assoc, gain_mul, mul_one, fderiv_add_const,
      ContinuousLinearMap.fderiv]
  | n + 2 =>
    refine ⟨0, le_rfl, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x => L x + c) = fun _ => L from
      funext fun x => by rw [fderiv_add_const, ContinuousLinearMap.fderiv],
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    simp

theorem symK_dSq (n : ℕ) : SymK gain n (fun x => 1 + ‖x‖) (dSq d : Pos d → Pos d →L[ℝ] ℝ) := by
  simpa using symK_affine (dSq d) 0 n

/-! ## Powers of `1+|x|²` -/

/-- `u(x) = (1+|x|²)^{-1}`. -/
noncomputable def recip (x : Pos d) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

theorem recip_pos (x : Pos d) : 0 < recip x := by unfold recip; positivity

theorem recip_mul (x : Pos d) : recip x * (1 + ‖x‖ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)

theorem recip_le (x : Pos d) : recip x ≤ 2 * gain x ^ 2 := by
  have h := norm_nonneg x
  rw [recip, gain, inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [sq_nonneg (‖x‖ - 1)]

theorem contDiff_recip : ContDiff ℝ ∞ (recip : Pos d → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x => by positivity

theorem fderiv_recip (x : Pos d) : fderiv ℝ recip x = recip x • ((-1 : ℝ) • recip x • dSq d x) := by
  have h0 : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt x ((hasFDerivAt_sq x).const_add 1)
  refine h.fderiv.trans ?_
  rw [smul_smul, smul_smul, recip]
  congr 1
  field_simp

theorem symK_recip (n : ℕ) : SymK gain n (fun x => gain x ^ 2) (recip : Pos d → ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨2, zero_le_two, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_of_nonneg (recip_pos x).le]
      exact recip_le x
    | succ n =>
      have h1 : ∀ i ≤ n, SymK gain i (fun x : Pos d => gain x)
          fun x => (-1 : ℝ) • recip x • dSq d x := fun i hi =>
         symK_const_smul (contDiff_recip.fun_smul (dSq d).contDiff)
          ((symK_smul contDiff_recip (dSq d).contDiff (fun j hj => ih j (by omega))
            fun j _ => symK_dSq j).mono zero_le_one fun x => by
              have := gain_mul x
              rw [one_mul, pow_two, mul_assoc (gain x), this, mul_one]) _
      obtain ⟨C, C0, hC⟩ := symK_smul (n := n) contDiff_recip
        (contDiff_const.fun_smul (contDiff_recip.fun_smul (dSq d).contDiff))
        (fun i hi => ih i (by omega)) h1
      refine ⟨C, C0, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ recip = _ from funext fderiv_recip]
      refine (hC x).trans (le_of_eq ?_)
      ring

/-- `(1+|x|²)^q`. -/
noncomputable def bpow (q : ℝ) (x : Pos d) : ℝ := (1 + ‖x‖ ^ 2) ^ q

theorem bpow_pos (q : ℝ) (x : Pos d) : 0 < bpow q x := Real.rpow_pos_of_pos (by positivity) _

theorem contDiff_bpow (q : ℝ) : ContDiff ℝ ∞ (bpow q : Pos d → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x => by positivity

theorem hasFDerivAt_bpow (q : ℝ) (x : Pos d) :
    HasFDerivAt (bpow q) (bpow q x • (q • recip x • dSq d x)) x := by
  have h0 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  refine (((hasFDerivAt_sq x).const_add 1).rpow_const (.inl h0.ne')).congr_fderiv ?_
  rw [smul_smul, smul_smul, bpow, recip, Real.rpow_sub_one h0.ne']
  congr 1
  ring

theorem symK_logDeriv_bpow (q : ℝ) (n : ℕ) :
    SymK gain n (gain : Pos d → ℝ) fun x => q • recip x • dSq d x :=
  symK_const_smul (contDiff_recip.fun_smul (dSq d).contDiff)
    ((symK_smul contDiff_recip (dSq d).contDiff (fun j _ => symK_recip j)
      fun j _ => symK_dSq j).mono zero_le_one fun x => by
        have := gain_mul x
        rw [one_mul, pow_two, mul_assoc (gain x), this, mul_one]) _

theorem contDiff_logDeriv_bpow (q : ℝ) :
    ContDiff ℝ ∞ fun x : Pos d => q • recip x • dSq d x :=
  contDiff_const.fun_smul (contDiff_recip.fun_smul (dSq d).contDiff)

/-- **Powers.**  `|D^n (1+|x|²)^q| ≤ C (1+|x|)^{-n} (1+|x|²)^q`. -/
theorem symK_bpow (q : ℝ) (n : ℕ) : SymK gain n (bpow q) (bpow q : Pos d → ℝ) :=
  symK_of_logDeriv (contDiff_bpow q) (fun x => (bpow_pos q x).le) (contDiff_logDeriv_bpow q)
    (symK_logDeriv_bpow q) (fun x => (hasFDerivAt_bpow q x).fderiv) n

theorem dSq_self (x : Pos d) : dSq d x x = 2 * ‖x‖ ^ 2 := by
  rw [dSq_apply, real_inner_self_eq_norm_sq]

theorem fderiv_bpow_self (q : ℝ) (x : Pos d) :
    fderiv ℝ (bpow q) x x = 2 * q * (recip x * ‖x‖ ^ 2) * bpow q x := by
  rw [(hasFDerivAt_bpow q x).fderiv]
  simp only [smul_apply, smul_eq_mul, dSq_self]
  ring

theorem recip_mul_sq (x : Pos d) : recip x * ‖x‖ ^ 2 = 1 - recip x := by
  have := recip_mul x
  linarith

theorem powerDensity_eq (s : ℝ) : powerDensity d s = bpow (-s) := rfl

/-- `(1+|x|²)^{-s}` for `s > d/2`. -/
theorem classD_power {s : ℝ} (hs : (d : ℝ) / 2 < s) : ClassD (powerDensity d s) := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  rw [powerDensity_eq]
  set ε : ℝ := (2 * s - d) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine .of_sharp (contDiff_bpow _) (bpow_pos _) (M := 1) (fun x => ?_) (symK_bpow (-s)) hε0
    (r₀ := max 1 (2 * s / ε)) fun x hx => ?_
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)
  · have h1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
    have h2 : 2 * s / ε ≤ ‖x‖ := (le_max_right _ _).trans hx
    rw [div_le_iff₀ hε0] at h2
    have h3 : 2 * s * recip x ≤ ε := by
      rw [recip, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    rw [fderiv_bpow_self, recip_mul_sq]
    refine mul_le_mul_of_nonneg_right ?_ (bpow_pos _ x).le
    have h4 : 2 * s = d + 2 * ε := by rw [hε]; ring
    linarith

/-- The powers with `s ≤ d/2` are not in `𝒟`. -/
theorem lt_of_classD_power (hd : 1 ≤ d) {s : ℝ} (h : ClassD (powerDensity d s)) :
    (d : ℝ) / 2 < s := by
  obtain ⟨ε, r, h1, -, h2, h3⟩ := h.decay
  -- a point with `|x| = r`
  set x : Pos d := EuclideanSpace.single ⟨0, hd⟩ r with hx
  have hn : ‖x‖ = r := by simp [hx, abs_of_nonneg (by linarith : 0 ≤ r)]
  have h4 := h3 x hn.ge
  rw [powerDensity_eq, fderiv_bpow_self] at h4
  have h5 := le_of_mul_le_mul_right h4 (bpow_pos _ x)
  have h6 : recip x * ‖x‖ ^ 2 ≤ 1 := by rw [recip_mul_sq]; linarith [recip_pos x]
  have h7 : 0 ≤ recip x * ‖x‖ ^ 2 := mul_nonneg (recip_pos x).le (sq_nonneg _)
  have h8 : (0 : ℝ) < d := by exact_mod_cast hd
  by_contra h9
  push Not at h9
  rcases le_or_gt s 0 with h10 | h10
  · nlinarith
  · nlinarith

/-! ## Gaussian decay -/

/-- A criterion for densities with Gaussian upper bound. -/
theorem ClassD.of_gaussian {ρ : Pos d → ℝ} (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ x, 0 < ρ x)
    (h3 : ∀ n, SymK (fun x => (1 + ‖x‖) ^ 1) n ρ ρ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (h4 : ∀ x, ρ x ≤ A * Real.exp (-c * ‖x‖ ^ 2)) {r₀ : ℝ}
    (h5 : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + 1) * ρ x) : ClassD ρ := by
  refine .of_fast h1 h2 h3 (A := A * Real.exp c) (c := c / 2) (p := 2) (by positivity) two_pos
    (fun x => (h4 x).trans ?_) one_pos h5
  rw [mul_assoc, ← Real.exp_add, Real.rpow_two]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  nlinarith [mul_nonneg hc.le (sq_nonneg (‖x‖ - 1))]

/-- A positive definite form is bounded below by `λ|x|²`. -/
theorem exists_coercive (A : Pos d →L[ℝ] Pos d) (hA : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) :
    ∃ l : ℝ, 0 < l ∧ ∀ x, l * ‖x‖ ^ 2 ≤ inner ℝ x (A x) := by
  obtain ⟨l, h1, h2⟩ := (isCompact_sphere (0 : Pos d) 1).exists_forall_le' (a := (0 : ℝ))
    (f := fun x => inner ℝ x (A x)) (by fun_prop) fun x hx => hA x (by
      rintro rfl; simp at hx)
  refine ⟨l, h1, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h3 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h4 := h2 (‖x‖⁻¹ • x) (by simp [norm_smul, h3.ne'])
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h4
    calc l * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ x (A x)) * ‖x‖ ^ 2 := by gcongr
      _ = _ := by field_simp

/-- **Gaussians** with an arbitrary centre and an arbitrary positive definite matrix. -/
theorem classD_gaussian (A : Pos d →L[ℝ] Pos d) (b : Pos d)
    (hA : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) :
    ClassD fun x => Real.exp (-inner ℝ (x - b) (A (x - b))) := by
  obtain ⟨l, hl, hA'⟩ := exists_coercive A hA
  -- the derivative of the exponent
  let L : Pos d →L[ℝ] Pos d →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (Pos d) (Pos d) ℝ).flip A).comp (innerSL ℝ) + (innerSL ℝ).comp A
  have hL : ∀ x v, L x v = inner ℝ x (A v) + inner ℝ (A x) v := fun x v => rfl
  have hsm : ContDiff ℝ ∞ fun x : Pos d => Real.exp (-inner ℝ (x - b) (A (x - b))) := by
    have h1 : ContDiff ℝ ∞ fun x : Pos d => x - b := contDiff_id.sub contDiff_const
    exact (h1.inner ℝ (A.contDiff.comp h1)).neg.exp
  have hD : ∀ x, HasFDerivAt (fun x : Pos d => Real.exp (-inner ℝ (x - b) (A (x - b))))
      (Real.exp (-inner ℝ (x - b) (A (x - b))) • -L (x - b)) x := fun x => by
    have h1 : HasFDerivAt (fun x : Pos d => x - b) (ContinuousLinearMap.id ℝ (Pos d)) x :=
      (hasFDerivAt_id x).sub_const b
    have h2 : HasFDerivAt (fun x : Pos d => A (x - b))
        (A.comp (ContinuousLinearMap.id ℝ (Pos d))) x := A.hasFDerivAt.comp x h1
    refine (h1.inner ℝ h2).neg.exp.congr_fderiv ?_
    congr 2
    ext v
    rw [hL]
    simp [fderivInnerCLM_apply, real_inner_comm]
  set B := 2 * (‖b‖ * ‖A‖) with hB
  have hB0 : 0 ≤ B := by positivity
  refine .of_gaussian hsm (fun x => Real.exp_pos _) (fun n => ?_) (A := Real.exp (l * ‖b‖ ^ 2))
    (c := l / 2) (Real.exp_pos _).le (by positivity) (fun x => ?_) (r₀ := max 1 ((B + (d + 1)) / l))
    fun x hx => ?_
  · refine symK_of_logDeriv hsm (fun x => (Real.exp_pos _).le) (Θ := fun x => -L (x - b))
      (L.contDiff.comp (contDiff_id.sub contDiff_const)).neg (fun n => ?_)
      (fun x => (hD x).fderiv) n
    have h1 := symK_affine (-L) (L b) n
    have e : (fun x => (-L) x + L b) = fun x => -L (x - b) := funext fun x => by
      rw [map_sub]; simp [sub_eq_neg_add, add_comm]
    rw [e] at h1
    refine h1.mono zero_le_one fun x => ?_
    rw [one_mul, pow_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow_le_one₀ (gain_pos x).le (gain_le_one x)).trans
      (one_le_pow₀ (by linarith [norm_nonneg x]))
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hA' (x - b)
    have h2 : ‖x‖ ^ 2 ≤ 2 * ‖x - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h3 : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by simpa using norm_add_le (x - b) b
      nlinarith [norm_nonneg x, sq_nonneg (‖x - b‖ - ‖b‖)]
    nlinarith
  · have h1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
    have h2 : (B + (d + 1)) / l ≤ ‖x‖ := (le_max_right _ _).trans hx
    rw [div_le_iff₀ hl] at h2
    rw [(hD x).fderiv, smul_apply, neg_apply, smul_eq_mul, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (Real.exp_pos _).le
    rw [hL, map_sub, inner_sub_left, inner_sub_left, real_inner_comm x (A x)]
    have h3 := hA' x
    have h4 : inner ℝ b (A x) ≤ ‖b‖ * ‖A‖ * ‖x‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg b)
    have h5 : inner ℝ (A b) x ≤ ‖b‖ * ‖A‖ * ‖x‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [mul_comm ‖b‖]
      exact mul_le_mul_of_nonneg_right (A.le_opNorm b) (norm_nonneg x)
    have h6 : B * ‖x‖ + (d + 1) * ‖x‖ ≤ l * ‖x‖ ^ 2 := by nlinarith
    have h7 : (d + 1 : ℝ) ≤ (d + 1) * ‖x‖ := le_mul_of_one_le_right (by positivity) h1
    have h8 : B * ‖x‖ = 2 * (‖b‖ * ‖A‖ * ‖x‖) := by rw [hB]; ring
    nlinarith [sq_nonneg ‖x‖]

theorem classD_gauss {a : ℝ} (ha : 0 < a) : ClassD (gaussDensity d a) := by
  have h := classD_gaussian (d := d) (a • ContinuousLinearMap.id ℝ (Pos d)) 0 fun x hx => by
    have : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    positivity
  have e : gaussDensity d a = fun x => Real.exp (-inner ℝ (x - 0)
      ((a • ContinuousLinearMap.id ℝ (Pos d)) (x - 0))) := funext fun x => by
    simp only [sub_zero, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, gaussDensity, neg_mul]
  rw [e]; exact h

/-! ## `exp(-⟨x⟩^p)` -/

theorem classD_stretched {p : ℝ} (hp : 0 < p) :
    ClassD fun x : Pos d => Real.exp (-(1 + ‖x‖ ^ 2) ^ (p / 2)) := by
  change ClassD fun x : Pos d => Real.exp (-bpow (p / 2) x)
  have hsm : ContDiff ℝ ∞ fun x : Pos d => Real.exp (-bpow (p / 2) x) := (contDiff_bpow _).neg.exp
  have hD : ∀ x : Pos d, fderiv ℝ (fun x : Pos d => Real.exp (-bpow (p / 2) x)) x =
      Real.exp (-bpow (p / 2) x) • ((-1 : ℝ) • bpow (p / 2) x • ((p / 2) • recip x • dSq d x)) :=
    fun x => by
      refine (hasFDerivAt_bpow (p / 2) x).neg.exp.fderiv.trans ?_
      congr 1
      exact (neg_one_smul ℝ _).symm
  obtain ⟨m, hm⟩ := exists_nat_ge p
  refine .of_fast hsm (fun x => Real.exp_pos _) (m := m) (fun n => ?_) (A := 1)
    (c := (1 / 2) ^ p) (p := p) (by positivity) hp (fun x => ?_) one_pos
    (r₀ := max 1 ((2 * (d + 1) / p) ^ (1 / p))) fun x hx => ?_
  · refine symK_of_logDeriv hsm (fun x => (Real.exp_pos _).le)
      (Θ := fun x => (-1 : ℝ) • bpow (p / 2) x • ((p / 2) • recip x • dSq d x))
      (contDiff_const.fun_smul ((contDiff_bpow _).fun_smul (contDiff_logDeriv_bpow _)))
      (fun n => ?_) hD n
    refine symK_const_smul ((contDiff_bpow _).fun_smul (contDiff_logDeriv_bpow _))
      ((symK_smul (contDiff_bpow _) (contDiff_logDeriv_bpow _) (fun i _ => symK_bpow _ i)
        fun i _ => symK_logDeriv_bpow _ i).mono zero_le_one fun x => ?_) _
    have h1 := norm_nonneg x
    have h2 : bpow (p / 2) x ≤ (1 + ‖x‖) ^ m := by
      calc bpow (p / 2) x ≤ ((1 + ‖x‖) ^ 2) ^ (p / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        _ = (1 + ‖x‖) ^ p := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
        _ ≤ (1 + ‖x‖) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hm
        _ = _ := Real.rpow_natCast _ _
    have h3 := bpow_pos (p / 2) x
    have h4 := gain_le_one x
    have h5 := gain_pos x
    have h6 : (1 : ℝ) ≤ ((1 + ‖x‖) ^ m) ^ n := one_le_pow₀ (one_le_pow₀ (by linarith))
    rw [one_mul]
    calc gain x ^ n * (bpow (p / 2) x * gain x) ≤ 1 * ((1 + ‖x‖) ^ m * 1) := by
          gcongr
          exact pow_le_one₀ h5.le h4
      _ ≤ _ := by rw [mul_one]; gcongr
  · rw [one_mul]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 := (bracket_bounds x).2
    have h2 : (1 + ‖x‖ ^ 2) ^ (p / 2) = √(1 + ‖x‖ ^ 2) ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    change _ ≤ (1 + ‖x‖ ^ 2) ^ (p / 2)
    rw [h2, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hp.le
  · have h1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
    have h2 : (2 * (d + 1) / p) ^ (1 / p) ≤ ‖x‖ := (le_max_right _ _).trans hx
    have h3 : 2 * (d + 1) / p ≤ ‖x‖ ^ p := by
      have := Real.rpow_le_rpow (by positivity) h2 hp.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at this
    have h4 : ‖x‖ ^ p ≤ bpow (p / 2) x := by
      calc ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]; congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h5 : 2 * (d + 1) ≤ p * bpow (p / 2) x := by
      rw [div_le_iff₀ hp] at h3; nlinarith
    have h6 : 1 / 2 ≤ recip x * ‖x‖ ^ 2 := by
      rw [recip, inv_mul_eq_div, div_le_div_iff₀ two_pos (by positivity)]; nlinarith
    rw [hD]
    simp only [smul_apply, smul_eq_mul, dSq_self]
    have h7 : (d + 1 : ℝ) ≤ p * bpow (p / 2) x * (recip x * ‖x‖ ^ 2) := by nlinarith
    calc _ = -(p * bpow (p / 2) x * (recip x * ‖x‖ ^ 2)) * Real.exp (-bpow (p / 2) x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ## The fish-eye density and its cut-offs -/

theorem classD_fishEye (hd : 1 ≤ d) : ClassD (fishEye d) := by
  have h1 : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 := (classD_power (d := d) (s := d) (by linarith)).mult
    (mul_pos (by positivity : (0 : ℝ) < 2 ^ d) (Loc.L0_pos d))
  exact h2

theorem classD_cutFishEye {R : ℝ} (hR : 1 ≤ R) : ClassD (cutFishEye d R) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨c₁, c₂, a, b, -, h1, -, h2, h3⟩ := Loc.gaussian_bounds (d := d) hR0
  refine .of_gaussian (Loc.contDiff_cutFishEye R) (Loc.cutFishEye_pos R) (fun n => ?_) h1.le h2
    (fun x => (h3 x).2) (r₀ := R * max 2 (2 * (d + 1 : ℝ))) fun x hx => ?_
  · obtain ⟨C, C0, hC⟩ := Loc.symAt_cutFishEye (d := d) R n
    exact ⟨C, C0, fun x => by simpa only [pow_one] using hC x⟩
  · set t := ‖x‖ ^ 2 / R ^ 2 with ht
    have h4 : max 2 (2 * (d + 1 : ℝ)) ≤ ‖x‖ / R := by rwa [le_div_iff₀ hR0, mul_comm]
    have h5 : (2 : ℝ) ≤ ‖x‖ / R := (le_max_left _ _).trans h4
    have h6 : 2 * (d + 1 : ℝ) ≤ ‖x‖ / R := (le_max_right _ _).trans h4
    have h7 : ‖x‖ / R ≤ t := by rw [ht, ← div_pow]; nlinarith
    have h8 : 1 / 3 ≤ Loc.cutDeriv 0 t := by
      have h9 : 0 < t - 1 := by linarith
      have h10 : 0 < (t - 1)⁻¹ := inv_pos.2 h9
      have h11 : (t - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h12 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      have h13 : 1 / 3 ≤ expNegInvGlue (t - 1) := by
        rw [expNegInvGlue, ite_eq_right (by linarith)]
        exact h12.trans (Real.exp_le_exp.2 (by linarith))
      simp only [Loc.cutDeriv, Loc.cutPoly, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      nlinarith [mul_nonneg h10.le h10.le]
    rw [Loc.fderiv_cutFishEye]
    simp only [smul_apply, smul_eq_mul, dSq_self]
    rw [mul_comm (cutFishEye d R x)]
    refine mul_le_mul_of_nonneg_right ?_ (Loc.cutFishEye_pos R x).le
    have h9 : Loc.logDerivs d R 0 (‖x‖ ^ 2) =
        -(d * (1 + ‖x‖ ^ 2)⁻¹) - (R ^ 2)⁻¹ * Loc.cutDeriv 0 t := by
      simp [Loc.logDerivs, ht]
    have h10 : 0 ≤ (d : ℝ) * (1 + ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 := by positivity
    have h11 : (R ^ 2)⁻¹ * ‖x‖ ^ 2 = t := by rw [ht]; ring
    have h12 : (d + 1 : ℝ) ≤ 2 * (t * Loc.cutDeriv 0 t) := by
      have h13 : 2 * (d + 1 : ℝ) ≤ t := h6.trans h7
      have h14 : t * (1 / 3) ≤ t * Loc.cutDeriv 0 t :=
        mul_le_mul_of_nonneg_left h8 (by linarith)
      have h15 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    rw [h9]
    calc _ = -(2 * (d * (1 + ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2)) -
          2 * ((R ^ 2)⁻¹ * ‖x‖ ^ 2 * Loc.cutDeriv 0 t) := by ring
      _ ≤ _ := by rw [h11]; linarith

/-- **What is in `𝒟`.** -/
theorem classDExamples : ClassDExamples := fun _ hd =>
  ⟨fun _ ha => classD_gauss ha, classD_gaussian, fun _ hp => classD_stretched hp,
    fun _ => ⟨lt_of_classD_power hd, classD_power⟩, classD_fishEye hd,
    fun _ hR => classD_cutFishEye hR⟩

end NextOrder.OneTheorem
