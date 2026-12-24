module

public import NextOrder.OneTheorem.Statement
public import NextOrder.Locality.CutDensity
public import NextOrder.Results.Main

/-!
# The class `𝒟`

* `SymK κ n w f`: `|D^n f(x)| ≤ C κ(x)^n w(x)`.  With `κ = (1+|x|)^{-1}` a derivative gains a factor
  `1/(1+|x|)`; with `κ = (1+|x|)^m` it may cost a power of `1+|x|`.
* `ClassD.of_symK`: a criterion for `ClassD`; `ClassD.of_sharp`, `ClassD.of_fast`: its two cases.
* `classDForms`, `classDDecay`, `classDInClass`, `classDClosed`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem

variable {d : ℕ} {ρ σ : Pos d → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Derivatives with weights -/

/-- `|D^n f(x)| ≤ C κ(x)^n w(x)` for all `x`, with a constant `C`. -/
def SymK (κ : Pos d → ℝ) (n : ℕ) (w : Pos d → ℝ) (f : Pos d → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * κ x ^ n * w x

theorem SymK.mono {κ κ' w w' : Pos d → ℝ} {n : ℕ} {f : Pos d → F} (h : SymK κ n w f) {A : ℝ}
    (hA : 0 ≤ A) (hw : ∀ x, κ x ^ n * w x ≤ A * (κ' x ^ n * w' x)) : SymK κ' n w' f := by
  obtain ⟨C, C0, hC⟩ := h
  refine ⟨C * A, by positivity, fun x => (hC x).trans ?_⟩
  rw [mul_assoc, mul_assoc C A, mul_assoc C, mul_assoc A]
  exact mul_le_mul_of_nonneg_left (hw x) C0

theorem symK_smul {κ : Pos d → ℝ} {n : ℕ} {w₁ w₂ : Pos d → ℝ} {f : Pos d → ℝ} {g : Pos d → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ i ≤ n, SymK κ i w₁ f)
    (h' : ∀ i ≤ n, SymK κ i w₂ g) : SymK κ n (fun x => w₁ x * w₂ x) fun x => f x • g x := by
  have hc : ∀ i, ∃ C, 0 ≤ C ∧ (i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C * κ x ^ i * w₁ x) :=
    fun i => by
      by_cases hi : i ≤ n
      · obtain ⟨C, h0, hC⟩ := h i hi; exact ⟨C, h0, fun _ => hC⟩
      · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  have hc' : ∀ i, ∃ C, 0 ≤ C ∧ (i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C * κ x ^ i * w₂ x) :=
    fun i => by
      by_cases hi : i ≤ n
      · obtain ⟨C, h0, hC⟩ := h' i hi; exact ⟨C, h0, fun _ => hC⟩
      · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  choose C C0 hC using hc
  choose C' C0' hC' using hc'
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * C' (n - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (C0 i)) (C0' _),
    fun x => ?_⟩
  refine (norm_iteratedFDeriv_smul_le hf hg x (n := n) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
      ≤ (n.choose i : ℝ) * (C i * κ x ^ i * w₁ x) * (C' (n - i) * κ x ^ (n - i) * w₂ x) := by
        have h2 := hC i hi' x
        have h3 := hC' (n - i) (Nat.sub_le _ _) x
        have h4 : 0 ≤ C i * κ x ^ i * w₁ x := (norm_nonneg _).trans h2
        gcongr
    _ = (n.choose i : ℝ) * C i * C' (n - i) * (κ x ^ i * κ x ^ (n - i)) * (w₁ x * w₂ x) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']

theorem symK_const_smul {κ : Pos d → ℝ} {n : ℕ} {w : Pos d → ℝ} {f : Pos d → F}
    (hf : ContDiff ℝ ∞ f) (h : SymK κ n w f) (c : ℝ) : SymK κ n w fun x => c • f x := by
  obtain ⟨C, C0, hC⟩ := h
  refine ⟨|c| * C, by positivity, fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul,
    Real.norm_eq_abs, mul_assoc, mul_assoc, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- If `Dρ = ρ Θ` and `|D^n Θ| ≤ C_n κ^{n+1}` for all `n`, then `|D^n ρ| ≤ C'_n κ^n ρ` for all
`n`. -/
theorem symK_of_logDeriv {κ : Pos d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h0 : ∀ x, 0 ≤ ρ x) {Θ : Pos d → Pos d →L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hs : ∀ n, SymK κ n κ Θ) (h : ∀ x, fderiv ℝ ρ x = ρ x • Θ x) (n : ℕ) : SymK κ n ρ ρ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, one_mul, Real.norm_of_nonneg (h0 x)]
    | succ n =>
      obtain ⟨C, C0, hC⟩ := symK_smul (n := n) hρ hΘ (fun i hi => ih i (by omega))
        (fun i _ => hs i)
      refine ⟨C, C0, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ ρ = fun x => ρ x • Θ x from funext h]
      refine (hC x).trans (le_of_eq ?_)
      ring

/-! ## Criteria for the class -/

/-- The restrictions on `ε` and `r₀` in (R2) are not essential. -/
theorem decay_of (h0 : ∀ x, 0 < ρ x) {ε r₀ : ℝ} (hε : 0 < ε)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) :
    ∃ ε r₀ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ r₀ ∧
      ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x := by
  refine ⟨min ε 1, max r₀ 1, lt_min hε one_pos, min_le_right _ _, le_max_right _ _, fun x hx => ?_⟩
  refine (h x ((le_max_left _ _).trans hx)).trans ?_
  have := min_le_left ε 1
  exact mul_le_mul_of_nonneg_right (by linarith) (h0 x).le

/-- **A criterion.**  `|D^n ρ| ≤ C κ^n ρ`, where the factor `((1+|x|)κ)^n` is compensated by every
power `ρ^δ`. -/
theorem ClassD.of_symK (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ x, 0 < ρ x) {κ : Pos d → ℝ}
    (h3 : ∀ n, SymK κ n ρ ρ)
    (h4 : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ x, ((1 + ‖x‖) * κ x) ^ n * ρ x ^ δ ≤ C)
    {ε r₀ : ℝ} (hε : 0 < ε) (h5 : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) : ClassD ρ := by
  refine ⟨h1, h2, fun n δ hδ _ => ?_, decay_of h2 hε h5⟩
  obtain ⟨C, C0, hC⟩ := h3 n
  obtain ⟨C', hC'⟩ := h4 n δ hδ
  refine ⟨C * C', fun x => ?_⟩
  have h6 := h2 x
  have h7 : ρ x = ρ x ^ δ * ρ x ^ (1 - δ) := by
    rw [← Real.rpow_add h6]; norm_num
  calc (1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ (1 + ‖x‖) ^ n * (C * κ x ^ n * ρ x) := by
        gcongr; exact hC x
    _ = C * (((1 + ‖x‖) * κ x) ^ n * ρ x ^ δ) * ρ x ^ (1 - δ) := by
        conv_lhs => rw [h7]
        rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact hC' x

/-- The case of powers: `|D^n ρ| ≤ C (1+|x|)^{-n} ρ`. -/
theorem ClassD.of_sharp (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ x, 0 < ρ x) {M : ℝ} (hM : ∀ x, ρ x ≤ M)
    (h3 : ∀ n, SymK (fun x => (1 + ‖x‖)⁻¹) n ρ ρ)
    {ε r₀ : ℝ} (hε : 0 < ε) (h5 : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) : ClassD ρ := by
  refine .of_symK h1 h2 h3 (fun n δ hδ => ⟨M ^ δ, fun x => ?_⟩) hε h5
  have h6 : (1 + ‖x‖) * (1 + ‖x‖)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [h6, one_pow, one_mul]
  exact Real.rpow_le_rpow (h2 x).le (hM x) hδ.le

/-- `t^n exp(-c t^p)` is bounded for `t ≥ 1`. -/
theorem exists_pow_mul_exp_le (n : ℕ) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ n * Real.exp (-(c * t ^ p)) ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_ge (n / p)
  refine ⟨m.factorial / c ^ m, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h1 : t ^ n ≤ (t ^ p) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    rwa [div_le_iff₀ hp, mul_comm] at hm
  have h2 := Real.pow_div_factorial_le_exp (c * t ^ p) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc t ^ n * c ^ m ≤ (t ^ p) ^ m * c ^ m := by gcongr
    _ ≤ _ := by linarith

/-- The case of rapid decay: `|D^n ρ| ≤ C (1+|x|)^{mn} ρ` and `ρ ≤ A exp(-c (1+|x|)^p)`. -/
theorem ClassD.of_fast (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ x, 0 < ρ x) {m : ℕ}
    (h3 : ∀ n, SymK (fun x => (1 + ‖x‖) ^ m) n ρ ρ) {A c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (h4 : ∀ x, ρ x ≤ A * Real.exp (-(c * (1 + ‖x‖) ^ p)))
    {ε r₀ : ℝ} (hε : 0 < ε) (h5 : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) : ClassD ρ := by
  have hA : 0 < A := by
    have := (h2 0).trans_le (h4 0)
    exact pos_of_mul_pos_left this (Real.exp_pos _).le
  refine .of_symK h1 h2 h3 (fun n δ hδ => ?_) hε h5
  obtain ⟨C, hC⟩ := exists_pow_mul_exp_le ((m + 1) * n) (c := c * δ) (by positivity) hp
  refine ⟨A ^ δ * C, fun x => ?_⟩
  have h6 : ρ x ^ δ ≤ A ^ δ * Real.exp (-(c * δ * (1 + ‖x‖) ^ p)) := by
    refine (Real.rpow_le_rpow (h2 x).le (h4 x) hδ.le).trans_eq ?_
    rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have h7 : ((1 + ‖x‖) * (1 + ‖x‖) ^ m) ^ n = (1 + ‖x‖) ^ ((m + 1) * n) := by
    rw [← pow_succ', ← pow_mul]
  rw [h7]
  calc _ ≤ (1 + ‖x‖) ^ ((m + 1) * n) * (A ^ δ * Real.exp (-(c * δ * (1 + ‖x‖) ^ p))) := by gcongr
    _ = A ^ δ * ((1 + ‖x‖) ^ ((m + 1) * n) * Real.exp (-(c * δ * (1 + ‖x‖) ^ p))) := by ring
    _ ≤ _ := by gcongr; exact hC _ (by linarith [norm_nonneg x])

/-! ## First consequences -/

/-- `ρ` is bounded. -/
theorem ClassD.bdd (h : ClassD ρ) : ∃ M : ℝ, 0 < M ∧ ∀ x, ρ x ≤ M := by
  obtain ⟨C, hC⟩ := h.deriv 0 1 one_pos le_rfl
  have h1 : ∀ x, ρ x ≤ C := fun x => by
    simpa [Real.norm_of_nonneg (h.pos x).le] using hC x
  exact ⟨C, (h.pos 0).trans_le (h1 0), h1⟩

/-- (R1) for all `δ > 0`, with a nonnegative constant. -/
theorem ClassD.deriv' (h : ClassD ρ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    (1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ C * ρ x ^ (1 - δ) := by
  obtain ⟨M, hM0, hM⟩ := h.bdd
  have h1 : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ δ' ≤ δ := ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _,
    min_le_left _ _⟩
  obtain ⟨δ', h2, h3, h4⟩ := h1
  obtain ⟨C, hC⟩ := h.deriv n δ' h2 h3
  refine ⟨|C| * M ^ (δ - δ'), by positivity, fun x => (hC x).trans ?_⟩
  have h5 := h.pos x
  have h6 : ρ x ^ (1 - δ') = ρ x ^ (δ - δ') * ρ x ^ (1 - δ) := by
    rw [← Real.rpow_add h5]; congr 1; ring
  rw [h6, ← mul_assoc]
  have h7 : ρ x ^ (δ - δ') ≤ M ^ (δ - δ') := Real.rpow_le_rpow h5.le (hM x) (by linarith)
  have h8 : C * ρ x ^ (δ - δ') ≤ |C| * M ^ (δ - δ') :=
    mul_le_mul (le_abs_self C) h7 (by positivity) (abs_nonneg C)
  exact mul_le_mul_of_nonneg_right h8 (by positivity)

/-- `⟨x⟩` and `1+|x|` are comparable. -/
theorem bracket_bounds (x : Pos d) : √(1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ ∧ 1 + ‖x‖ ≤ 2 * √(1 + ‖x‖ ^ 2) := by
  have h0 := norm_nonneg x
  constructor
  · rw [Real.sqrt_le_left (by positivity)]; nlinarith
  · have h1 : 1 ≤ √(1 + ‖x‖ ^ 2) := by rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖x‖]
    have h2 : ‖x‖ ≤ √(1 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    linarith

theorem inner_gradient (ρ : Pos d → ℝ) (x : Pos d) :
    inner ℝ x (gradient ρ x) = fderiv ℝ ρ x x := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)

/-- **The restrictions in `ClassD` play no role.** -/
theorem classDForms : ClassDForms := fun d ρ => by
  constructor
  · intro h
    refine ⟨h.smooth, h.pos, fun n δ hδ => ?_, ?_⟩
    · obtain ⟨C, -, hC⟩ := h.deriv' n hδ
      refine ⟨C, fun x => le_trans ?_ (hC x)⟩
      gcongr
      exact (bracket_bounds x).1
    · obtain ⟨ε, r₀, h1, -, -, h2⟩ := h.decay
      exact ⟨ε, r₀, h1, fun x hx => by rw [inner_gradient]; exact h2 x hx⟩
  · rintro ⟨h1, h2, h3, ε, r₀, h4, h5⟩
    refine ⟨h1, h2, fun n δ hδ _ => ?_, decay_of h2 h4 fun x hx => by
      rw [← inner_gradient]; exact h5 x hx⟩
    obtain ⟨C, hC⟩ := h3 n δ hδ
    refine ⟨2 ^ n * C, fun x => ?_⟩
    calc (1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ n ρ x‖
        ≤ (2 * √(1 + ‖x‖ ^ 2)) ^ n * ‖iteratedFDeriv ℝ n ρ x‖ := by
          gcongr; exact (bracket_bounds x).2
      _ = 2 ^ n * (√(1 + ‖x‖ ^ 2) ^ n * ‖iteratedFDeriv ℝ n ρ x‖) := by rw [mul_pow, mul_assoc]
      _ ≤ 2 ^ n * (C * ρ x ^ (1 - δ)) := mul_le_mul_of_nonneg_left (hC x) (by positivity)
      _ = _ := by rw [mul_assoc]

/-- (R2) integrated along a ray: `ρ(x) ≤ C (1+|x|)^{-d-ε}`. -/
theorem ClassD.upper (h : ClassD ρ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ x, ρ x ≤ C * (1 + ‖x‖) ^ (-(d + ε) : ℝ) := by
  obtain ⟨ε, r, hε, -, hr1, hr⟩ := h.decay
  obtain ⟨M, hM0, hM⟩ := h.bdd
  set s : ℝ := d + ε with hs
  have hs0 : 0 < s := by positivity
  refine ⟨ε, M * (1 + r) ^ s, hε, by positivity, fun x => ?_⟩
  have h1 : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total ‖x‖ r with hx | hx
  · exact mul_le_mul (hM x) (Real.rpow_le_rpow h1.le (by linarith) hs0.le) (by positivity) hM0.le
  -- the function `t ↦ t^s ρ(to)` decreases for `t ≥ r`
  have hx0 : 0 < ‖x‖ := by linarith
  set o : Pos d := ‖x‖⁻¹ • x with ho
  have ho1 : ‖o‖ = 1 := by rw [ho, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hd : ∀ t, HasDerivAt (fun t : ℝ => ρ (t • o)) (fderiv ℝ ρ (t • o) o) t := fun t => by
    have := ((h.smooth.differentiable (by simp)).differentiableAt (x := t • o)).hasFDerivAt
    exact this.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const o)
  have hg : ∀ t, 0 < t → HasDerivAt (fun t : ℝ => t ^ s * ρ (t • o))
      (s * t ^ (s - 1) * ρ (t • o) + t ^ s * fderiv ℝ ρ (t • o) o) t := fun t ht =>
    (Real.hasDerivAt_rpow_const (.inl ht.ne')).mul (hd t)
  have anti : AntitoneOn (fun t : ℝ => t ^ s * ρ (t • o)) (Ici r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici r)
      (fun t ht => (hg t (by linarith [mem_Ici.1 ht])).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Ici] at ht <;>
      have ht0 : 0 < t := by linarith [mem_Ioi.1 ht]
    · exact (hg t ht0).differentiableAt.differentiableWithinAt
    · rw [(hg t ht0).deriv]
      have h2 := hr (t • o) (by
        rw [norm_smul, ho1, mul_one, Real.norm_of_nonneg ht0.le]
        exact (mem_Ioi.1 ht).le)
      rw [map_smul, smul_eq_mul] at h2
      have h3 : t ^ s = t ^ (s - 1) * t := by
        rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
      rw [h3]
      have h4 : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht0 _
      nlinarith
  have h5 := anti (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  have h6 : ‖x‖ • o = x := by rw [ho, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  simp only [h6] at h5
  have h7 : (1 + ‖x‖) ^ s ≤ ((1 + r) / r * ‖x‖) ^ s := by
    refine Real.rpow_le_rpow h1.le ?_ hs0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hr0 : 0 < r := by linarith
  have h8 : 0 < r ^ s := by positivity
  calc ρ x * (1 + ‖x‖) ^ s ≤ ρ x * ((1 + r) / r * ‖x‖) ^ s :=
        mul_le_mul_of_nonneg_left h7 (h.pos x).le
    _ = (1 + r) ^ s / r ^ s * (‖x‖ ^ s * ρ x) := by
        rw [Real.mul_rpow (by positivity) hx0.le, Real.div_rpow (by positivity) hr0.le]; ring
    _ ≤ (1 + r) ^ s / r ^ s * (r ^ s * M) :=
        mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left (hM _) h8.le))
          (by positivity)
    _ = M * (1 + r) ^ s := by field_simp

theorem classDDecay : ClassDDecay := fun _ _ h => by
  obtain ⟨ε, C, h1, -, h2⟩ := h.upper
  exact ⟨ε, C, h1, h2⟩

/-- **`𝒟` is contained in the class of the paper.** -/
theorem ClassD.inClass (h : ClassD ρ) : InClass .whole ρ := by
  obtain ⟨ε, C, hε, hC, hu⟩ := h.upper
  have hi : ∀ s : ℝ, (d : ℝ) < s → Integrable fun x : Pos d => (1 + ‖x‖) ^ (-s) := fun s hs =>
    integrable_one_add_norm (by simpa using hs)
  have hρ : Integrable ρ :=
    ((hi (d + ε) (by linarith)).const_mul C).mono' h.smooth.continuous.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (h.pos x).le]; exact hu x)
  obtain ⟨M, -, hM⟩ := h.bdd
  -- the exponent `δ` depends on `ε/d`
  set δ : ℝ := ε / (4 * (d + ε)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : 2 * δ < 1 := by
    rw [hδ, ← mul_div_assoc, div_lt_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨A, -, hA⟩ := h.deriv' 1 hδ0
  have hgrad : ∀ x, ‖fderiv ℝ ρ x‖ ≤ A * ρ x ^ (1 - δ) := fun x => by
    have h1 := hA x
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    nlinarith [norm_nonneg (fderiv ℝ ρ x), norm_nonneg x]
  refine inClass_whole_of_integrable h.smooth h.pos hM hρ
    (F := fun x => A ^ 2 * (C ^ (1 - 2 * δ) * (1 + ‖x‖) ^ (-(d + ε / 2) : ℝ)))
    (((hi (d + ε / 2) (by linarith)).const_mul _).const_mul _) fun x => ?_
  have h2 : 0 < ρ x := h.pos x
  have h3 : ρ x ^ (1 - 2 * δ) ≤ C ^ (1 - 2 * δ) * (1 + ‖x‖) ^ (-(d + ε / 2) : ℝ) := by
    refine (Real.rpow_le_rpow h2.le (hu x) (by linarith)).trans_eq ?_
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2
    rw [hδ]; field_simp; ring
  calc ‖fderiv ℝ ρ x‖ ^ 2 ≤ (A * ρ x ^ (1 - δ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2
    _ = A ^ 2 * ρ x ^ (1 - 2 * δ) * ρ x := by
        rw [mul_pow, ← Real.rpow_natCast (ρ x ^ (1 - δ)), ← Real.rpow_mul h2.le, mul_assoc,
          ← Real.rpow_add_one h2.ne']
        congr 2; push_cast; ring
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc (A ^ 2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h2.le) (sq_nonneg A)

theorem classDInClass : ClassDInClass := fun _ _ h => h.inClass

/-! ## Sums, products, multiples -/

theorem ClassD.add (h : ClassD ρ) (h' : ClassD σ) : ClassD fun x => ρ x + σ x := by
  have hp : ∀ x, 0 < ρ x + σ x := fun x => add_pos (h.pos x) (h'.pos x)
  obtain ⟨ε, r, e1, -, -, e2⟩ := h.decay
  obtain ⟨ε', r', e1', -, -, e2'⟩ := h'.decay
  refine ⟨h.smooth.add h'.smooth, hp, fun n δ hδ hδ1 => ?_,
    decay_of hp (ε := min ε ε') (r₀ := max r r') (lt_min e1 e1') fun x hx => ?_⟩
  · obtain ⟨C, C0, hC⟩ := h.deriv' n hδ
    obtain ⟨C', C0', hC'⟩ := h'.deriv' n hδ
    refine ⟨C + C', fun x => ?_⟩
    have hs : ∀ {f : Pos d → ℝ}, ContDiff ℝ ∞ f → ContDiffAt ℝ n f x := fun hf =>
      (hf.of_le (by exact_mod_cast le_top)).contDiffAt
    have h1 : iteratedFDeriv ℝ n (fun x => ρ x + σ x) x =
        iteratedFDeriv ℝ n ρ x + iteratedFDeriv ℝ n σ x :=
      iteratedFDeriv_add_apply (hs h.smooth) (hs h'.smooth)
    have h2 := h.pos x
    have h3 := h'.pos x
    have h4 : ρ x ^ (1 - δ) ≤ (ρ x + σ x) ^ (1 - δ) :=
      Real.rpow_le_rpow h2.le (by linarith) (by linarith)
    have h5 : σ x ^ (1 - δ) ≤ (ρ x + σ x) ^ (1 - δ) :=
      Real.rpow_le_rpow h3.le (by linarith) (by linarith)
    rw [h1]
    calc _ ≤ (1 + ‖x‖) ^ n * (‖iteratedFDeriv ℝ n ρ x‖ + ‖iteratedFDeriv ℝ n σ x‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ C * ρ x ^ (1 - δ) + C' * σ x ^ (1 - δ) := by
          rw [mul_add]; exact add_le_add (hC x) (hC' x)
      _ ≤ C * (ρ x + σ x) ^ (1 - δ) + C' * (ρ x + σ x) ^ (1 - δ) := by gcongr
      _ = _ := by ring
  · have h1 : fderiv ℝ (fun x => ρ x + σ x) x = fderiv ℝ ρ x + fderiv ℝ σ x :=
      fderiv_fun_add (h.smooth.differentiable (by simp) x) (h'.smooth.differentiable (by simp) x)
    have h2 := h.pos x
    have h3 := h'.pos x
    have h4 := e2 x ((le_max_left _ _).trans hx)
    have h5 := e2' x ((le_max_right _ _).trans hx)
    have h6 := mul_le_mul_of_nonneg_right (min_le_left ε ε') h2.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right ε ε') h3.le
    rw [h1, add_apply]
    linarith

theorem ClassD.mul (h : ClassD ρ) (h' : ClassD σ) : ClassD fun x => ρ x * σ x := by
  have hp : ∀ x, 0 < ρ x * σ x := fun x => mul_pos (h.pos x) (h'.pos x)
  obtain ⟨ε, r, e1, -, -, e2⟩ := h.decay
  obtain ⟨ε', r', e1', -, -, e2'⟩ := h'.decay
  refine ⟨h.smooth.mul h'.smooth, hp, fun n δ hδ _ => ?_,
    decay_of hp (r₀ := max r r') e1 fun x hx => ?_⟩
  · have a1 := fun i : ℕ => h.deriv' i hδ
    have a2 := fun i : ℕ => h'.deriv' i hδ
    choose C C0 hC using a1
    choose C' C0' hC' using a2
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * C' (n - i), fun x => ?_⟩
    have h2 := h.pos x
    have h3 := h'.pos x
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le h.smooth h'.smooth x (n := n)
      (by exact_mod_cast le_top)) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h4 : (1 + ‖x‖) ^ n = (1 + ‖x‖) ^ i * (1 + ‖x‖) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [h4, Real.mul_rpow h2.le h3.le]
    calc _ = (n.choose i : ℝ) * ((1 + ‖x‖) ^ i * ‖iteratedFDeriv ℝ i ρ x‖) *
          ((1 + ‖x‖) ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) σ x‖) := by ring
      _ ≤ (n.choose i : ℝ) * (C i * ρ x ^ (1 - δ)) * (C' (n - i) * σ x ^ (1 - δ)) := by
          have a3 := C0 i
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hC i x) (by positivity)) (hC' (n - i) x)
            (by positivity) (by positivity)
      _ = _ := by ring
  · have h1 : fderiv ℝ (fun x => ρ x * σ x) x = ρ x • fderiv ℝ σ x + σ x • fderiv ℝ ρ x :=
      fderiv_fun_mul (h.smooth.differentiable (by simp) x) (h'.smooth.differentiable (by simp) x)
    have h2 := h.pos x
    have h3 := h'.pos x
    have h4 := mul_le_mul_of_nonneg_left (e2 x ((le_max_left _ _).trans hx)) h3.le
    have h5 := mul_le_mul_of_nonneg_left (e2' x ((le_max_right _ _).trans hx)) h2.le
    have h6 : 0 ≤ (d + ε') * (ρ x * σ x) := by positivity
    rw [h1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linarith

theorem ClassD.mult (h : ClassD ρ) {c : ℝ} (hc : 0 < c) : ClassD (mult c ρ) := by
  have hp : ∀ x, 0 < NextOrder.mult c ρ x := fun x => mul_pos hc (h.pos x)
  have e : NextOrder.mult c ρ = c • ρ := rfl
  obtain ⟨ε, r, e1, -, -, e2⟩ := h.decay
  refine ⟨contDiff_const.mul h.smooth, hp, fun n δ hδ _ => ?_,
    decay_of hp (r₀ := r) e1 fun x hx => ?_⟩
  · obtain ⟨C, -, hC⟩ := h.deriv' n hδ
    refine ⟨c ^ δ * C, fun x => ?_⟩
    have h2 : c = c ^ δ * c ^ (1 - δ) := by rw [← Real.rpow_add hc]; norm_num
    rw [e, iteratedFDeriv_const_smul_apply (h.smooth.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, Real.norm_of_nonneg hc.le, Pi.smul_apply, smul_eq_mul,
      Real.mul_rpow hc.le (h.pos x).le]
    calc _ = c * ((1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ n ρ x‖) := by ring
      _ ≤ c * (C * ρ x ^ (1 - δ)) := mul_le_mul_of_nonneg_left (hC x) hc.le
      _ = c ^ δ * c ^ (1 - δ) * (C * ρ x ^ (1 - δ)) := by rw [← h2]
      _ = _ := by ring
  · have h1 : fderiv ℝ (NextOrder.mult c ρ) x = c • fderiv ℝ ρ x :=
      fderiv_const_smul (h.smooth.differentiable (by simp) x) c
    have h4 := mul_le_mul_of_nonneg_left (e2 x hx) hc.le
    rw [h1, smul_apply, smul_eq_mul, NextOrder.mult]
    linarith

/-- **`𝒟` is closed** under sums, products and positive multiples. -/
theorem classDClosed : ClassDClosed := fun _ _ _ h h' =>
  ⟨h.add h', h.mul h', fun _ hc => h.mult hc⟩

end NextOrder.OneTheorem
