module

public import NextOrder.Fourth.Stub.G2
public import NextOrder.Fourth.Stub.G3

/-!
# The phase function of one channel

`U = 1/2 + s I + I₂/s + err` as a function of the energy: derivatives up to the third order and
their bounds for `δ ≤ κ ≤ κ_max(λ)`.  With `q = √(κ+λ)` and `Λ = B (log s)^N`:

`|U' + s J| ≤ Λ/(s q³)`, `-U' ≥ s J/2 ≥ s/(Λ q)`, `|U''| ≤ Λ s/q³`, `|U'''| ≤ Λ s/q⁵`.

They are used for the monotonicity of `U` (`zeros_le`) and for the sum over the radial quantum
number (`kappa_sum`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NextOrder.Fourth.Gauss.G4

/-! ### The derivatives -/

/-- The periods `V_j = per (τ^j p^{1/2-j})`: `I = -V_0 - √λ/2`, `J = V_1/2`. -/
noncomputable def VV (j : ℕ) (κ lam : ℝ) : ℝ := per κ lam (mono j 0 (1 - 2 * j) κ lam)

/-- The periods `W_j`: `I₂ = W_0`. -/
noncomputable def WW (j : ℕ) (κ lam : ℝ) : ℝ :=
  per κ lam (mono (3 + j) 1 (-3 - 2 * j) κ lam) / 12 -
    per κ lam (mono (2 + j) 1 (-3 - 2 * j) κ lam) / 6

/-- The phase function `U`. -/
noncomputable def UU (K : ℕ) (s κ lam : ℝ) : ℝ :=
  1 / 2 + s * act κ lam + act2 κ lam / s + err K s κ lam

/-- `U'`. -/
noncomputable def U1 (K : ℕ) (s κ lam : ℝ) : ℝ :=
  -(s * jac κ lam) + (-(3 / 2) * WW 1 κ lam / s - Real.log s ^ K / s ^ 2 / (κ + lam) ^ 2)

/-- `U''`. -/
noncomputable def U2 (K : ℕ) (s κ lam : ℝ) : ℝ :=
  s * VV 2 κ lam / 4 + 15 / 4 * WW 2 κ lam / s + 2 * (Real.log s ^ K / s ^ 2) / (κ + lam) ^ 3

/-- `U'''`. -/
noncomputable def U3 (K : ℕ) (s κ lam : ℝ) : ℝ :=
  -(3 / 8) * (s * VV 3 κ lam) - 105 / 8 * WW 3 κ lam / s -
    6 * (Real.log s ^ K / s ^ 2) / (κ + lam) ^ 4

theorem act_eq_VV (κ lam : ℝ) : act κ lam = -VV 0 κ lam - √lam / 2 := by
  rw [act_eq]; rfl

theorem jac_eq_VV (κ lam : ℝ) : jac κ lam = VV 1 κ lam / 2 := by
  rw [jac_eq]; rfl

theorem act2_eq_WW {κ lam : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) (hl : 0 ≤ lam) (hl1 : lam < 1) :
    act2 κ lam = WW 0 κ lam := by
  rw [act2_eq hκ hκ2 hl hl1]; rfl

theorem err_eq (K : ℕ) {s : ℝ} (hs : 0 < s) (κ lam : ℝ) :
    err K s κ lam = Real.log s ^ K / s ^ 2 / (κ + lam) := by
  rw [err, Real.rpow_neg hs.le, Real.rpow_two]; ring

section Deriv

variable {κ lam : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) (hl : 0 ≤ lam) (hl1 : lam < 1)
include hκ hκ2 hl hl1

theorem hasDerivAt_VV (j : ℕ) :
    HasDerivAt (fun κ => VV j κ lam) ((1 - 2 * (j : ℝ)) / 2 * VV (j + 1) κ lam) κ := by
  have h := (per_deriv j 0 (1 - 2 * j) hκ.le hκ2 hl hl1).1 hκ
  rw [show (1 - 2 * (j : ℤ) - 2 : ℤ) = 1 - 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h
  refine h.congr_deriv ?_
  push_cast [VV]; ring

theorem hasDerivAt_WW (j : ℕ) :
    HasDerivAt (fun κ => WW j κ lam) ((-3 - 2 * (j : ℝ)) / 2 * WW (j + 1) κ lam) κ := by
  have h := (per_deriv (3 + j) 1 (-3 - 2 * j) hκ.le hκ2 hl hl1).1 hκ
  have h' := (per_deriv (2 + j) 1 (-3 - 2 * j) hκ.le hκ2 hl hl1).1 hκ
  rw [show (-3 - 2 * (j : ℤ) - 2 : ℤ) = -3 - 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h h'
  refine ((h.div_const 12).sub (h'.div_const 6)).congr_deriv ?_
  push_cast [WW, add_assoc]; ring

theorem hasDerivAt_act : HasDerivAt (fun κ => act κ lam) (-jac κ lam) κ := by
  have h := (hasDerivAt_VV hκ hκ2 hl hl1 0).neg.sub_const (√lam / 2)
  simp only [act_eq_VV, jac_eq_VV]
  refine h.congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_jac : HasDerivAt (fun κ => jac κ lam) (-(VV 2 κ lam / 4)) κ := by
  have h := (hasDerivAt_VV hκ hκ2 hl hl1 1).div_const 2
  simp only [jac_eq_VV]
  refine h.congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_act2 : HasDerivAt (fun κ => act2 κ lam) (-(3 / 2) * WW 1 κ lam) κ := by
  have h := hasDerivAt_WW hκ hκ2 hl hl1 0
  have e : (fun κ => act2 κ lam) =ᶠ[𝓝 κ] fun κ => WW 0 κ lam := by
    filter_upwards [Ioo_mem_nhds hκ hκ2] with x hx using act2_eq_WW hx.1 hx.2 hl hl1
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  push_cast; ring

omit hκ2 hl1 in
theorem hasDerivAt_inv_pow (c : ℝ) (n : ℕ) : HasDerivAt (fun κ => c / (κ + lam) ^ n)
    (-(n * c) / (κ + lam) ^ (n + 1)) κ := by
  have hD : κ + lam ≠ 0 := by positivity
  have h := ((((hasDerivAt_id κ).add_const lam).pow n).inv (pow_ne_zero n hD)).const_mul c
  simp only [id] at h
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp [div_eq_mul_inv]
  · rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Pi.pow_apply]
      field_simp
      ring

theorem hasDerivAt_UU (K : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun κ => UU K s κ lam) (U1 K s κ lam) κ := by
  have h1 := (hasDerivAt_act hκ hκ2 hl hl1).const_mul s
  have h2 := (hasDerivAt_act2 hκ hκ2 hl hl1).div_const s
  have h3 := hasDerivAt_inv_pow hκ hl (Real.log s ^ K / s ^ 2) 1
  have h := ((h1.const_add (1 / 2)).add h2).add h3
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [UU, err_eq K hs, pow_one, Pi.add_apply]
  · rw [U1]; push_cast; ring

theorem hasDerivAt_U1 (K : ℕ) (s : ℝ) :
    HasDerivAt (fun κ => U1 K s κ lam) (U2 K s κ lam) κ := by
  have h1 := ((hasDerivAt_jac hκ hκ2 hl hl1).const_mul s).neg
  have h2 := ((hasDerivAt_WW hκ hκ2 hl hl1 1).const_mul (-(3 / 2))).div_const s
  have h3 := hasDerivAt_inv_pow hκ hl (Real.log s ^ K / s ^ 2) 2
  refine (h1.add (h2.sub h3)).congr_deriv ?_
  rw [U2]; push_cast; ring

theorem hasDerivAt_U2 (K : ℕ) (s : ℝ) :
    HasDerivAt (fun κ => U2 K s κ lam) (U3 K s κ lam) κ := by
  have h1 := ((hasDerivAt_VV hκ hκ2 hl hl1 2).const_mul s).div_const 4
  have h2 := ((hasDerivAt_WW hκ hκ2 hl hl1 2).const_mul (15 / 4)).div_const s
  have h3 := hasDerivAt_inv_pow hκ hl (2 * (Real.log s ^ K / s ^ 2)) 3
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [U3]; push_cast; ring

theorem continuousAt_U3 (K : ℕ) (s : ℝ) : ContinuousAt (fun κ => U3 K s κ lam) κ := by
  have h1 := ((hasDerivAt_VV hκ hκ2 hl hl1 3).const_mul s).const_mul (-(3 / 8))
  have h2 := ((hasDerivAt_WW hκ hκ2 hl hl1 3).const_mul (105 / 8)).div_const s
  have h3 := hasDerivAt_inv_pow hκ hl (6 * (Real.log s ^ K / s ^ 2)) 4
  exact ((h1.sub h2).sub h3).continuousAt

end Deriv

/-! ### Bounds of the periods -/

/-- The logarithm in `per_bound`. -/
noncomputable def Lg (κ lam : ℝ) : ℝ := 1 + Real.log (3 / (κ + lam))

theorem one_le_Lg {κ lam : ℝ} (hκ2 : κ ≤ 2) (hl1 : lam ≤ 1) (h : 0 < κ + lam) : 1 ≤ Lg κ lam := by
  have : 0 ≤ Real.log (3 / (κ + lam)) := Real.log_nonneg (by rw [le_div_iff₀ h]; linarith)
  rw [Lg]; linarith

/-- `per_bound` with powers of the root. -/
theorem per_bound_sqrt (a b : ℕ) (m : ℤ) (hab : b ≤ a) (n : ℕ)
    (hn : min ((b : ℝ) + m / 2) 0 = -((n : ℝ) / 2)) : ∃ C ≥ (0 : ℝ), ∃ K : ℕ, ∀ κ lam : ℝ,
    0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    |per κ lam (mono a b m κ lam)| ≤ C * Lg κ lam ^ K / √(κ + lam) ^ n := by
  obtain ⟨C, K, H⟩ := per_bound a b m hab
  refine ⟨max C 0, le_max_right _ _, K, fun κ lam h1 h2 h3 h4 h5 => ?_⟩
  refine (H κ lam h1 h2 h3 h4 h5).trans ?_
  have e : (κ + lam) ^ (-((n : ℝ) / 2)) = (√(κ + lam) ^ n)⁻¹ := by
    rw [Real.rpow_neg h5.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h5.le]
    congr 2; ring
  rw [hn, e, ← div_eq_mul_inv]
  have hL := one_le_Lg h2 h4 h5
  have : C * (1 + Real.log (3 / (κ + lam))) ^ K ≤ max C 0 * Lg κ lam ^ K :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hL) _)
  gcongr

theorem VV_bound (j : ℕ) : ∃ C ≥ (0 : ℝ), ∃ K : ℕ, ∀ κ lam : ℝ,
    0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    |VV (j + 1) κ lam| ≤ C * Lg κ lam ^ K / √(κ + lam) ^ (2 * j + 1) := by
  refine per_bound_sqrt (j + 1) 0 (1 - 2 * ((j + 1 : ℕ) : ℤ)) (Nat.zero_le _) (2 * j + 1) ?_
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  push_cast
  rw [min_eq_left (by linarith)]; ring

theorem WW_bound (j : ℕ) : ∃ C ≥ (0 : ℝ), ∃ K : ℕ, ∀ κ lam : ℝ,
    0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    |WW j κ lam| ≤ C * Lg κ lam ^ K / √(κ + lam) ^ (2 * j + 1) := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hm : min (((1 : ℕ) : ℝ) + ((-3 - 2 * (j : ℤ) : ℤ) : ℝ) / 2) 0 =
      -(((2 * j + 1 : ℕ) : ℝ) / 2) := by
    push_cast
    rw [min_eq_left (by linarith)]; ring
  obtain ⟨C, hC, K, H⟩ := per_bound_sqrt (3 + j) 1 (-3 - 2 * j) (by omega) (2 * j + 1) hm
  obtain ⟨C', hC', K', H'⟩ := per_bound_sqrt (2 + j) 1 (-3 - 2 * j) (by omega) (2 * j + 1) hm
  refine ⟨C + C', by positivity, K + K', fun κ lam h1 h2 h3 h4 h5 => ?_⟩
  have hL := one_le_Lg h2 h4 h5
  have hq : 0 < √(κ + lam) ^ (2 * j + 1) := pow_pos (Real.sqrt_pos.2 h5) _
  have a1 := H κ lam h1 h2 h3 h4 h5
  have a2 := H' κ lam h1 h2 h3 h4 h5
  have b1 : C * Lg κ lam ^ K / √(κ + lam) ^ (2 * j + 1) ≤
      C * Lg κ lam ^ (K + K') / √(κ + lam) ^ (2 * j + 1) := by
    gcongr
    omega
  have b2 : C' * Lg κ lam ^ K' / √(κ + lam) ^ (2 * j + 1) ≤
      C' * Lg κ lam ^ (K + K') / √(κ + lam) ^ (2 * j + 1) := by
    gcongr
    omega
  have e : (C + C') * Lg κ lam ^ (K + K') / √(κ + lam) ^ (2 * j + 1) =
      C * Lg κ lam ^ (K + K') / √(κ + lam) ^ (2 * j + 1) +
        C' * Lg κ lam ^ (K + K') / √(κ + lam) ^ (2 * j + 1) := by ring
  rw [e, WW]
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- One constant for finitely many bounds. -/
theorem uniform {f : ℕ → ℝ → ℝ → ℝ} (h : ∀ j, ∃ C ≥ (0 : ℝ), ∃ K : ℕ, ∀ κ lam : ℝ,
    0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    |f j κ lam| ≤ C * Lg κ lam ^ K / √(κ + lam) ^ (2 * j + 1)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ K : ℕ, ∀ j < n, ∀ κ lam : ℝ,
    0 ≤ κ → κ ≤ 2 → 0 ≤ lam → lam ≤ 1 → 0 < κ + lam →
    |f j κ lam| ≤ C * Lg κ lam ^ K / √(κ + lam) ^ (2 * j + 1) := by
  choose C hC K H using h
  refine ⟨∑ j ∈ Finset.range n, C j, Finset.sum_nonneg fun j _ => hC j,
    ∑ j ∈ Finset.range n, K j, fun j hj κ lam h1 h2 h3 h4 h5 => ?_⟩
  refine (H j κ lam h1 h2 h3 h4 h5).trans ?_
  have hL := one_le_Lg h2 h4 h5
  have e1 : C j ≤ ∑ j ∈ Finset.range n, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.2 hj)
  have e2 : K j ≤ ∑ j ∈ Finset.range n, K j :=
    Finset.single_le_sum (f := K) (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  have h0 : 0 ≤ ∑ j ∈ Finset.range n, C j := (hC j).trans e1
  gcongr

/-! ### The range of the energies -/

theorem del_pos {s : ℝ} (hs : 0 < s) : 0 < del s := Real.rpow_pos_of_pos hs _

theorem del_le_one {s : ℝ} (hs : 1 ≤ s) : del s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)

/-- `1/(s √(κ+λ)) ≤ s^{-1/5}` for `κ ≥ δ`. -/
theorem rpow_le_mul_sqrt {s κ lam : ℝ} (hs : 0 < s) (hκ : del s ≤ κ) (hl : 0 ≤ lam) :
    s ^ (1 / 5 : ℝ) ≤ s * √(κ + lam) := by
  have e : s ^ (1 / 5 : ℝ) = s * √(del s) := by
    rw [Real.sqrt_eq_rpow, del, ← Real.rpow_mul hs.le]
    nth_rw 2 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  rw [e]
  gcongr
  linarith

theorem Lg_le {s κ lam : ℝ} (hs : Real.exp 1 ≤ s) (hκ : del s ≤ κ) (hl : 0 ≤ lam) :
    Lg κ lam ≤ 5 * Real.log s := by
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs
  have hlog : 1 ≤ Real.log s := by rwa [Real.le_log_iff_exp_le hs0]
  have hd := del_pos hs0
  have hD : 0 < κ + lam := by linarith
  have h1 : Real.log (3 / (κ + lam)) ≤ Real.log (3 / del s) := by
    apply Real.log_le_log (by positivity)
    gcongr
    linarith
  have h2 : Real.log (3 / del s) = Real.log 3 + 8 / 5 * Real.log s := by
    rw [Real.log_div (by norm_num) hd.ne', del, Real.log_rpow hs0]; ring
  have h3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  rw [Lg]; linarith

/-- Powers of the logarithm are small against `s^{1/5}`. -/
theorem log_small (A : ℝ) (N : ℕ) :
    ∃ s₀ ≥ Real.exp 1, ∀ s ≥ s₀, A * Real.log s ^ N ≤ s ^ (1 / 5 : ℝ) := by
  have h := isLittleO_log_rpow_rpow_atTop (s := 1 / 5) (N : ℝ) (by norm_num)
  have h' := h.def (c := 1 / (|A| + 1)) (by positivity)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 h'
  refine ⟨max s₀ (Real.exp 1), le_max_right _ _, fun s hs => ?_⟩
  have h1 := hs₀ s ((le_max_left _ _).trans hs)
  have hs1 : Real.exp 1 ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs1
  have hlog : 1 ≤ Real.log s := by rwa [Real.le_log_iff_exp_le hs0]
  have hp : 0 < s ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have hq : (0 : ℝ) ≤ Real.log s ^ N := by positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg hq, Real.norm_of_nonneg hp.le,
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [le_abs_self A]

/-- The bounds of the periods for `δ ≤ κ ≤ κ_max(λ)`, with one number `Λ = A (log s)^N`. -/
theorem period_bounds (K : ℕ) : ∃ A ≥ (17 : ℝ), ∃ N ≥ K + 1, ∃ s₀ ≥ Real.exp 1, ∀ s ≥ s₀,
    ∀ κ lam : ℝ, 0 ≤ lam → lam ≤ Real.exp (-1) → del s ≤ κ → κ ≤ kmax lam →
    (∀ j < 3, |VV (j + 1) κ lam| ≤ A * Real.log s ^ N / √(κ + lam) ^ (2 * j + 1)) ∧
    (∀ j < 4, |WW j κ lam| ≤ A * Real.log s ^ N / √(κ + lam) ^ (2 * j + 1)) ∧
    1 / (A * Real.log s ^ N * √(κ + lam)) ≤ jac κ lam ∧
    5 * (A * Real.log s ^ N) ^ 2 ≤ s * √(κ + lam) := by
  obtain ⟨C₁, hC₁, K₁, H₁⟩ := uniform VV_bound 3
  obtain ⟨C₂, hC₂, K₂, H₂⟩ := uniform WW_bound 4
  obtain ⟨c, hc, Hc⟩ := jac_lower
  obtain ⟨A, hA⟩ : ∃ A, A = 17 + C₁ * 5 ^ K₁ + C₂ * 5 ^ K₂ + 5 / c := ⟨_, rfl⟩
  have a1 : 0 ≤ C₁ * 5 ^ K₁ := by positivity
  have a2 : 0 ≤ C₂ * 5 ^ K₂ := by positivity
  have a3 : 0 < 5 / c := by positivity
  have hA1 : 17 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = K₁ + K₂ + K + 1 := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀, Hs⟩ := log_small (5 * A ^ 2) (N * 2)
  refine ⟨A, hA1, N, by omega, s₀, hs₀, fun s hs κ lam hl hl1 hκ hκm => ?_⟩
  have hs1 : Real.exp 1 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs1
  have hlog : 1 ≤ Real.log s := by rwa [Real.le_log_iff_exp_le hs0]
  have hκ0 : 0 < κ := (del_pos hs0).trans_le hκ
  have hκ1 : κ ≤ 1 := hκm.trans (kmax_le_one hl)
  have hlam : lam < 1 := hl1.trans_lt (by rw [Real.exp_lt_one_iff]; norm_num)
  have hD : 0 < κ + lam := by linarith
  have hq0 : 0 < √(κ + lam) := Real.sqrt_pos.2 hD
  have hT := (Hs s hs).trans (rpow_le_mul_sqrt hs0 hκ hl)
  have hLg := Lg_le hs1 hκ hl
  have hLg1 : 1 ≤ Lg κ lam := one_le_Lg (by linarith) hlam.le hD
  have hLg0 : 0 < Lg κ lam := by linarith
  have hℓ0 : 0 < Real.log s := by linarith
  have big (C : ℝ) (k : ℕ) (hC : 0 ≤ C) (h1 : C * 5 ^ k ≤ A) (h2 : k ≤ N) :
      C * Lg κ lam ^ k ≤ A * Real.log s ^ N := by
    calc C * Lg κ lam ^ k ≤ C * (5 * Real.log s) ^ k := by gcongr
      _ = C * 5 ^ k * Real.log s ^ k := by rw [mul_pow]; ring
      _ ≤ A * Real.log s ^ N := by gcongr
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · refine (H₁ j hj κ lam hκ0.le (by linarith) hl hlam.le hD).trans ?_
    gcongr ?_ / _
    exact big C₁ K₁ hC₁ (by linarith) (by omega)
  · refine (H₂ j hj κ lam hκ0.le (by linarith) hl hlam.le hD).trans ?_
    gcongr ?_ / _
    exact big C₂ K₂ hC₂ (by linarith) (by omega)
  · refine le_trans ?_ (Hc κ lam hκ0.le hl hl1 hD hκm).2
    have e1 : (κ + lam) ^ (-(1 / 2) : ℝ) = (√(κ + lam))⁻¹ := by
      rw [Real.rpow_neg hD.le, Real.sqrt_eq_rpow]
    have e2 : (1 + Real.log (3 / (κ + lam))) ^ (-1 : ℝ) = (Lg κ lam)⁻¹ := Real.rpow_neg_one _
    rw [e1, e2]
    have hAc : 5 ≤ A * c := by rw [← div_le_iff₀ hc]; linarith
    have hp : Real.log s ≤ Real.log s ^ N := le_self_pow₀ hlog (by omega)
    rw [show c * (Lg κ lam)⁻¹ * (√(κ + lam))⁻¹ = c / (Lg κ lam * √(κ + lam)) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc Lg κ lam * √(κ + lam) ≤ 5 * Real.log s * √(κ + lam) := by gcongr
      _ ≤ A * c * Real.log s ^ N * √(κ + lam) := by gcongr
      _ = c * (A * Real.log s ^ N * √(κ + lam)) := by ring
  · refine le_trans (le_of_eq ?_) hT
    rw [mul_pow, ← pow_mul]; ring

section Algebra

variable {K : ℕ} {s κ lam q E : ℝ} (hs : 1 ≤ s) (hq : 0 < q) (hqD : κ + lam = q ^ 2) (hE : 1 ≤ E)
  (hsq : 5 * E ^ 2 ≤ s * q) (hK : Real.log s ^ K ≤ E)
include hs hq hE hsq

theorem one_le_sq : 1 ≤ s * q := by nlinarith

/-- Comparison of the powers of `s q`. -/
theorem cmp (a b i n : ℕ) (e : 1 / (s ^ a * q ^ b) * (s * q) ^ i = s / q ^ n) :
    E / (s ^ a * q ^ b) ≤ E * s / q ^ n := by
  have hs0 : 0 < s := by linarith
  have h := one_le_sq hs hq hE hsq
  calc E / (s ^ a * q ^ b) = E * (1 / (s ^ a * q ^ b)) := by ring
    _ ≤ E * (1 / (s ^ a * q ^ b) * (s * q) ^ i) := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)
    _ = E * s / q ^ n := by rw [e]; ring

include hqD hK

theorem U1_diff (b1 : |WW 1 κ lam| ≤ E / q ^ 3) :
    |U1 K s κ lam + s * jac κ lam| ≤ 5 / 2 * (E / (s * q ^ 3)) := by
  have hs0 : 0 < s := by linarith
  have hℓ : 0 ≤ Real.log s ^ K := pow_nonneg (Real.log_nonneg hs) _
  have e : U1 K s κ lam + s * jac κ lam =
      -(3 / 2) * WW 1 κ lam / s - Real.log s ^ K / s ^ 2 / (κ + lam) ^ 2 := by
    rw [U1]; ring
  rw [e, hqD]
  have b2 : |(-(3 / 2) * WW 1 κ lam / s)| ≤ 3 / 2 * (E / (s * q ^ 3)) := by
    rw [abs_div, abs_mul, abs_of_pos hs0, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    calc 3 / 2 * |WW 1 κ lam| / s ≤ 3 / 2 * (E / q ^ 3) / s := by gcongr
      _ = 3 / 2 * (E / (s * q ^ 3)) := by field_simp
  have b3 : Real.log s ^ K / s ^ 2 / (q ^ 2) ^ 2 ≤ E / (s * q ^ 3) := by
    calc Real.log s ^ K / s ^ 2 / (q ^ 2) ^ 2 ≤ E / s ^ 2 / (q ^ 2) ^ 2 := by gcongr
      _ = E / (s * q ^ 3 * (s * q)) := by field_simp
      _ ≤ E / (s * q ^ 3 * 1) := by gcongr; exact one_le_sq hs hq hE hsq
      _ = _ := by rw [mul_one]
  have b4 : 0 ≤ Real.log s ^ K / s ^ 2 / (q ^ 2) ^ 2 := by positivity
  rw [abs_le] at b2 ⊢
  constructor <;> linarith [b2.1, b2.2]

theorem U1_le (b1 : |WW 1 κ lam| ≤ E / q ^ 3) (hJ : 1 / (E * q) ≤ jac κ lam) :
    s / (40 * E * q) ≤ -U1 K s κ lam := by
  have hs0 : 0 < s := by linarith
  have h1 := (abs_le.1 (U1_diff hs hq hqD hE hsq hK b1)).2
  have h2 : s / (E * q) ≤ s * jac κ lam := by
    calc s / (E * q) = s * (1 / (E * q)) := by ring
      _ ≤ _ := by gcongr
  have h3 : 5 / 2 * (E / (s * q ^ 3)) ≤ s / (E * q) / 2 := by
    rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc 5 / 2 * E * (E * q * 2) = 5 * E ^ 2 * q := by ring
      _ ≤ s * q * q := by gcongr
      _ ≤ s * q * q * (s * q) := le_mul_of_one_le_right (by positivity) (one_le_sq hs hq hE hsq)
      _ = s * (s * q ^ 3) := by ring
  have h4 : s / (40 * E * q) ≤ s / (E * q) / 2 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hs0.le (by positivity)
    nlinarith [mul_pos (by linarith : 0 < E) hq]
  linarith

theorem U2_le (b1 : |VV 2 κ lam| ≤ E / q ^ 3) (b2 : |WW 2 κ lam| ≤ E / q ^ 5) :
    |U2 K s κ lam| ≤ 40 * (E * s / q ^ 3) := by
  have hs0 : 0 < s := by linarith
  have hE0 : 0 < E := by linarith
  have hℓ : 0 ≤ Real.log s ^ K := pow_nonneg (Real.log_nonneg hs) _
  have c1 : |s * VV 2 κ lam / 4| ≤ E * s / q ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc s * |VV 2 κ lam| / 4 ≤ s * (E / q ^ 3) / 1 := by gcongr; norm_num
      _ = _ := by ring
  have c2 : |15 / 4 * WW 2 κ lam / s| ≤ 15 / 4 * (E * s / q ^ 3) := by
    rw [abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    have := cmp hs hq hE hsq 1 5 2 3 (by field_simp)
    calc 15 / 4 * |WW 2 κ lam| / s ≤ 15 / 4 * (E / q ^ 5) / s := by gcongr
      _ = 15 / 4 * (E / (s ^ 1 * q ^ 5)) := by field_simp
      _ ≤ _ := by gcongr
  have c3 : 2 * (Real.log s ^ K / s ^ 2) / (κ + lam) ^ 3 ≤ 2 * (E * s / q ^ 3) := by
    have := cmp hs hq hE hsq 2 6 3 3 (by field_simp)
    rw [hqD]
    calc 2 * (Real.log s ^ K / s ^ 2) / (q ^ 2) ^ 3 ≤ 2 * (E / s ^ 2) / (q ^ 2) ^ 3 := by gcongr
      _ = 2 * (E / (s ^ 2 * q ^ 6)) := by field_simp
      _ ≤ _ := by gcongr
  have c4 : 0 ≤ 2 * (Real.log s ^ K / s ^ 2) / (κ + lam) ^ 3 := by rw [hqD]; positivity
  have c5 : 0 < E * s / q ^ 3 := by positivity
  rw [U2]
  rw [abs_le] at c1 c2 ⊢
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

theorem U3_le (b1 : |VV 3 κ lam| ≤ E / q ^ 5) (b2 : |WW 3 κ lam| ≤ E / q ^ 7) :
    |U3 K s κ lam| ≤ 40 * (E * s / q ^ 5) := by
  have hs0 : 0 < s := by linarith
  have hE0 : 0 < E := by linarith
  have hℓ : 0 ≤ Real.log s ^ K := pow_nonneg (Real.log_nonneg hs) _
  have c1 : |s * VV 3 κ lam| ≤ E * s / q ^ 5 := by
    rw [abs_mul, abs_of_pos hs0]
    calc s * |VV 3 κ lam| ≤ s * (E / q ^ 5) := by gcongr
      _ = _ := by ring
  have c2 : |105 / 8 * WW 3 κ lam / s| ≤ 105 / 8 * (E * s / q ^ 5) := by
    rw [abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 8)]
    have := cmp hs hq hE hsq 1 7 2 5 (by field_simp)
    calc 105 / 8 * |WW 3 κ lam| / s ≤ 105 / 8 * (E / q ^ 7) / s := by gcongr
      _ = 105 / 8 * (E / (s ^ 1 * q ^ 7)) := by field_simp
      _ ≤ _ := by gcongr
  have c3 : 6 * (Real.log s ^ K / s ^ 2) / (κ + lam) ^ 4 ≤ 6 * (E * s / q ^ 5) := by
    have := cmp hs hq hE hsq 2 8 3 5 (by field_simp)
    rw [hqD]
    calc 6 * (Real.log s ^ K / s ^ 2) / (q ^ 2) ^ 4 ≤ 6 * (E / s ^ 2) / (q ^ 2) ^ 4 := by gcongr
      _ = 6 * (E / (s ^ 2 * q ^ 8)) := by field_simp
      _ ≤ _ := by gcongr
  have c4 : 0 ≤ 6 * (Real.log s ^ K / s ^ 2) / (κ + lam) ^ 4 := by rw [hqD]; positivity
  have c5 : 0 < E * s / q ^ 5 := by positivity
  rw [U3]
  rw [abs_le] at c1 c2 ⊢
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

theorem small_le (b1 : |WW 0 κ lam| ≤ E / q) :
    |WW 0 κ lam / s + Real.log s ^ K / s ^ 2 / (κ + lam)| ≤ 2 * (E / (s * q)) := by
  have hs0 : 0 < s := by linarith
  have hE0 : 0 < E := by linarith
  have hℓ : 0 ≤ Real.log s ^ K := pow_nonneg (Real.log_nonneg hs) _
  have c1 : |WW 0 κ lam / s| ≤ E / (s * q) := by
    rw [abs_div, abs_of_pos hs0]
    calc |WW 0 κ lam| / s ≤ E / q / s := by gcongr
      _ = _ := by field_simp
  have c2 : Real.log s ^ K / s ^ 2 / (κ + lam) ≤ E / (s * q) := by
    rw [hqD]
    calc Real.log s ^ K / s ^ 2 / q ^ 2 ≤ E / s ^ 2 / q ^ 2 := by gcongr
      _ = E / (s * q * (s * q)) := by field_simp
      _ ≤ E / (s * q * 1) := by gcongr; exact one_le_sq hs hq hE hsq
      _ = _ := by rw [mul_one]
  have c3 : 0 ≤ Real.log s ^ K / s ^ 2 / (κ + lam) := by rw [hqD]; positivity
  rw [abs_le] at c1 ⊢
  constructor <;> linarith [c1.1, c1.2]

end Algebra

/-- **The bounds of the phase function**, with `Λ = B (log s)^N`. -/
theorem phase_bounds (K : ℕ) : ∃ B ≥ (1 : ℝ), ∃ N ≥ K + 1, ∃ s₀ ≥ Real.exp 1, ∀ s ≥ s₀,
    ∀ κ lam : ℝ, 0 ≤ lam → lam ≤ Real.exp (-1) → del s ≤ κ → κ ≤ kmax lam →
    |U1 K s κ lam + s * jac κ lam| ≤ B * Real.log s ^ N / (s * √(κ + lam) ^ 3) ∧
    s / (B * Real.log s ^ N * √(κ + lam)) ≤ s * jac κ lam ∧
    s / (B * Real.log s ^ N * √(κ + lam)) ≤ -U1 K s κ lam ∧
    |U2 K s κ lam| ≤ B * Real.log s ^ N * s / √(κ + lam) ^ 3 ∧
    |U3 K s κ lam| ≤ B * Real.log s ^ N * s / √(κ + lam) ^ 5 ∧
    |act2 κ lam / s + err K s κ lam| ≤ B * Real.log s ^ N / (s * √(κ + lam)) ∧
    2 * (B * Real.log s ^ N) < s * √(κ + lam) := by
  obtain ⟨A, hA, N, hN, s₀, hs₀, H⟩ := period_bounds K
  refine ⟨40 * A, by linarith, N, hN, s₀, hs₀, fun s hs κ lam hl hl1 hκ hκm => ?_⟩
  obtain ⟨bV, bW, bJ, hT⟩ := H s hs κ lam hl hl1 hκ hκm
  have hs1 : Real.exp 1 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs1
  have hlog : 1 ≤ Real.log s := by rwa [Real.le_log_iff_exp_le hs0]
  have hs1' : 1 ≤ s := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hκ0 : 0 < κ := (del_pos hs0).trans_le hκ
  have hκ1 : κ ≤ 1 := hκm.trans (kmax_le_one hl)
  have hlam : lam < 1 := hl1.trans_lt (by rw [Real.exp_lt_one_iff]; norm_num)
  have hD : 0 < κ + lam := by linarith
  have hq : 0 < √(κ + lam) := Real.sqrt_pos.2 hD
  have hqD : κ + lam = √(κ + lam) ^ 2 := (Real.sq_sqrt hD.le).symm
  have hP : 1 ≤ Real.log s ^ N := one_le_pow₀ hlog
  have hPK : Real.log s ^ K ≤ Real.log s ^ N := pow_le_pow_right₀ hlog (by omega)
  have hE : 17 ≤ A * Real.log s ^ N := by nlinarith
  have hK : Real.log s ^ K ≤ A * Real.log s ^ N := by nlinarith
  have hE1 : 1 ≤ A * Real.log s ^ N := by linarith
  have v2 := bV 1 (by norm_num)
  have v3 := bV 2 (by norm_num)
  have w0 := bW 0 (by norm_num)
  have w1 := bW 1 (by norm_num)
  have w2 := bW 2 (by norm_num)
  have w3 := bW 3 (by norm_num)
  norm_num at v2 v3 w0 w1 w2 w3
  have hU := U1_le hs1' hq hqD hE1 hT hK w1 bJ
  rw [act2_eq_WW hκ0 (by linarith) hl hlam, err_eq K hs0]
  simp only [mul_assoc (40 : ℝ) A] at hU ⊢
  set E := A * Real.log s ^ N with hEdef
  set q := √(κ + lam) with hqdef
  have hE0 : 0 < E := by linarith
  have p1 : 0 < E / (s * q ^ 3) := by positivity
  have p2 : 0 < E / (s * q) := by positivity
  refine ⟨(U1_diff hs1' hq hqD hE1 hT hK w1).trans ?_, ?_, ?_,
    (U2_le hs1' hq hqD hE1 hT hK v2 w2).trans_eq (by ring),
    (U3_le hs1' hq hqD hE1 hT hK v3 w3).trans_eq (by ring),
    (small_le hs1' hq hqD hE1 hT hK w0).trans ?_, ?_⟩
  · rw [mul_div_assoc 40 E]; linarith
  · calc s / (40 * E * q) ≤ s / (1 * E * q) := by gcongr; norm_num
      _ = s * (1 / (E * q)) := by ring
      _ ≤ _ := by gcongr
  · exact hU
  · rw [mul_div_assoc 40 E]; linarith
  · nlinarith

end NextOrder.Fourth.Gauss.G4
