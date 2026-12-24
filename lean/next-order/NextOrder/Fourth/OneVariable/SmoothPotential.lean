module

public import NextOrder.Fourth.OneVariable.Expansions
public import NextOrder.Fourth.OneVariable.UniformBounds

/-!
# The potential `V = W + εU`, and the expansion of the density and the energy in `ε = h²`

Let `W > 0` be smooth and periodic on `ℝ`, `n(v) = L v^a` and `p(v) = L v^{a+1}/(a+1)`, `p' = n`.
With `D₂ = W''n''(W)/6 + W'²n'''(W)/12` put `U = -D₂/n'(W)` and `V = W + εU`.

* `mD c b ε V`: the expression `m(V) + ε(V''m''/6 + V'²m'''/12) + ε²(...)` for `m(v) = c v^b`.
* `density_expansion`: for `m = n` this is `n(W) + O(ε²)`, with a Lipschitz constant `O(ε²)`.
* `energy_expansion`: `V n(W) - mD(p) = ψ₀ + εψ₁ + ε²ψ₂ + O(ε³)` with explicit `ψ₀, ψ₁, ψ₂`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace NextOrder.Fourth.OV

/-! ## Smooth periodic functions on the line -/

/-- Smooth functions with the period `Λ`. -/
structure SmPer (Λ : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  per : ∀ t, f (t + Λ) = f t

namespace SmPer
variable {Λ : ℝ} {f g : ℝ → ℝ}

theorem bdd (h : SmPer Λ f) (hΛ : 0 < Λ) : ∃ C, ∀ x, |f x| ≤ C := by
  have h1 := Function.Periodic.isBounded_of_continuous (f := f) (c := Λ) h.per hΛ.ne'
    h.smooth.continuous
  obtain ⟨C, hC⟩ := h1.exists_norm_le
  exact ⟨C, fun x => hC _ (mem_range_self x)⟩

theorem iter (h : SmPer Λ f) (k : ℕ) : SmPer Λ (iteratedDeriv k f) where
  smooth := by
    rw [iteratedDeriv_eq_iterate]
    exact h.smooth.iterate_deriv k
  per t := by
    have h1 := iteratedDeriv_comp_add_const k f Λ
    have h2 : (fun z => f (z + Λ)) = f := funext h.per
    rw [h2] at h1
    exact (congrFun h1 t).symm

theorem add (hf : SmPer Λ f) (hg : SmPer Λ g) : SmPer Λ fun x => f x + g x :=
  ⟨hf.smooth.add hg.smooth, fun t => by rw [hf.per, hg.per]⟩

theorem mul (hf : SmPer Λ f) (hg : SmPer Λ g) : SmPer Λ fun x => f x * g x :=
  ⟨hf.smooth.mul hg.smooth, fun t => by rw [hf.per, hg.per]⟩

theorem const (Λ c : ℝ) : SmPer Λ fun _ => c := ⟨contDiff_const, fun _ => rfl⟩

theorem mN (hf : SmPer Λ f) (h0 : ∀ x, 0 < f x) (c b : ℝ) (k : ℕ) :
    SmPer Λ fun x => mN c b k (f x) :=
  ⟨contDiff_const.mul (hf.smooth.rpow_const_of_ne fun x => (h0 x).ne'), fun t => by
    rw [hf.per]⟩

theorem inv (hf : SmPer Λ f) (h0 : ∀ x, f x ≠ 0) : SmPer Λ fun x => (f x)⁻¹ :=
  ⟨hf.smooth.inv h0, fun t => by rw [hf.per]⟩

theorem hasDerivAt (h : SmPer Λ f) (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  have := (h.smooth.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k) x)
  rw [iteratedDeriv_succ]
  exact this.hasDerivAt

theorem exists_pos_le (h : SmPer Λ f) (hΛ : 0 < Λ) (h0 : ∀ x, 0 < f x) :
    ∃ m, 0 < m ∧ ∀ x, m ≤ f x := by
  obtain ⟨C, hC⟩ := (h.inv fun x => (h0 x).ne').bdd hΛ
  have hC0 : 0 < C := (inv_pos.2 (h0 0)).trans_le ((le_abs_self _).trans (hC 0))
  refine ⟨C⁻¹, inv_pos.2 hC0, fun x => ?_⟩
  exact inv_le_of_inv_le₀ (h0 x) ((le_abs_self _).trans (hC x))

/-- Integrals of derivatives over a period vanish. -/
theorem integral_deriv_eq_zero (h : SmPer Λ f) {f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') : ∫ t in 0..Λ, f' t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  have := h.per 0
  rw [zero_add] at this
  rw [this, sub_self]

/-- Two integrals over a period are equal if the integrands differ by a derivative. -/
theorem integral_congr_deriv (h : SmPer Λ f) {f' u v : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (hu : Continuous u)
    (he : ∀ x, u x + f' x = v x) : ∫ t in 0..Λ, u t = ∫ t in 0..Λ, v t := by
  have h1 := h.integral_deriv_eq_zero hd hc
  have h2 := intervalIntegral.integral_add (hu.intervalIntegrable (μ := MeasureTheory.volume) 0 Λ)
    (hc.intervalIntegrable 0 Λ)
  rw [h1, add_zero] at h2
  rw [← h2]
  exact intervalIntegral.integral_congr fun x _ => he x

end SmPer

/-! ## The expression `mD` -/

/-- `m(V) + ε(V''m''(V)/6 + V'²m'''(V)/12) + ε²(V''''m'''/60 + (V'V'''/30 + V''²/40)m''''
+ 11V'²V''m⁽⁵⁾/360 + V'⁴m⁽⁶⁾/288)` for `m(v) = c v^b`. -/
def mD (c b ε : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  let v := fun k => iteratedDeriv k V x
  mN c b 0 (V x) + ε * (1/6 * v 2 * mN c b 2 (V x) + 1/12 * (v 1 * v 1) * mN c b 3 (V x)) +
    ε * (ε * (1/60 * v 4 * mN c b 3 (V x) +
      (1/30 * (v 1 * v 3) + 1/40 * (v 2 * v 2)) * mN c b 4 (V x) +
      11/360 * (v 1 * v 1 * v 2) * mN c b 5 (V x) +
      1/288 * (v 1 * v 1 * (v 1 * v 1)) * mN c b 6 (V x)))

/-- `D₂ = W''n''(W)/6 + W'²n'''(W)/12`. -/
def D2 (L a : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  1/6 * (iteratedDeriv 2 W x * mN L a 2 (W x)) +
    1/12 * (iteratedDeriv 1 W x * iteratedDeriv 1 W x * mN L a 3 (W x))

/-- The correction of the potential, `U = -D₂/n'(W)`. -/
def Ucorr (L a : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ := -1 * D2 L a W x * (mN L a 1 (W x))⁻¹

theorem mN_pos {L a : ℝ} (hL : 0 < L) (ha : 0 < a) {v : ℝ} (hv : 0 < v) : 0 < mN L a 1 v := by
  simp only [mN, Finset.prod_range_one, Nat.cast_zero, sub_zero]
  have := Real.rpow_pos_of_pos hv (a - (1:ℕ))
  positivity

/-- `p' = n`, for `p(v) = L v^{a+1}/(a+1)` and `n(v) = L v^a`. -/
theorem mN_shift (L : ℝ) {a : ℝ} (ha : a + 1 ≠ 0) (k : ℕ) (v : ℝ) :
    mN (L/(a+1)) (a+1) (k+1) v = mN L a k v := by
  have h1 : ∏ i ∈ Finset.range (k+1), (a + 1 - (i:ℝ)) =
      (∏ i ∈ Finset.range k, (a - i)) * (a+1) := by
    rw [Finset.prod_range_succ']
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
    · push_cast; ring
  have h2 : a + 1 - ((k+1 : ℕ) : ℝ) = a - k := by push_cast; ring
  rw [mN, mN, h1, h2]
  field_simp

section Potential
variable {Λ L a : ℝ} {W : ℝ → ℝ} (hW : SmPer Λ W) (h0 : ∀ x, 0 < W x) (hΛ : 0 < Λ)
include hW h0

theorem smPer_D2 (L a : ℝ) : SmPer Λ (D2 L a W) :=
  ((SmPer.const Λ (1/6)).mul ((hW.iter 2).mul (hW.mN h0 L a 2))).add
    ((SmPer.const Λ (1/12)).mul (((hW.iter 1).mul (hW.iter 1)).mul (hW.mN h0 L a 3)))

theorem smPer_Ucorr (hL : 0 < L) (ha : 0 < a) : SmPer Λ (Ucorr L a W) :=
  ((SmPer.const Λ (-1)).mul (smPer_D2 hW h0 L a)).mul
    ((hW.mN h0 L a 1).inv fun x => (mN_pos hL ha (h0 x)).ne')

omit hW in
theorem mN_mul_Ucorr (hL : 0 < L) (ha : 0 < a) (x : ℝ) :
    mN L a 1 (W x) * Ucorr L a W x = -D2 L a W x := by
  have := (mN_pos hL ha (h0 x)).ne'
  rw [Ucorr]; field_simp

include hΛ

/-- The potential `W + εU` is positive and bounded for small `ε`. -/
theorem exists_range {U : ℝ → ℝ} (hU : SmPer Λ U) : ∃ ε₀ a₀ b₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < a₀ ∧
    ∀ ε ∈ Icc 0 ε₀, ∀ x, W x + ε * U x ∈ Icc a₀ b₀ := by
  obtain ⟨m, hm, h1⟩ := hW.exists_pos_le hΛ h0
  obtain ⟨A, hA⟩ := hW.bdd hΛ
  obtain ⟨B, hB⟩ := hU.bdd hΛ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨min 1 (m/(2*(B+1))), m/2, A + B, by positivity, min_le_left _ _, by positivity,
    fun ε hε x => ?_⟩
  have h2 : ε * (2*(B+1)) ≤ m := by
    rw [← le_div_iff₀ (by positivity)]; exact hε.2.trans (min_le_right _ _)
  have h3 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have h4 : |ε * U x| ≤ ε * B := by
    rw [abs_mul, abs_of_nonneg hε.1]; exact mul_le_mul_of_nonneg_left (hB x) hε.1
  have h5 := abs_le.1 h4
  have h6 := (le_abs_self _).trans (hA x)
  have h7 : ε * B ≤ 1 * B := mul_le_mul_of_nonneg_right h3 hB0
  constructor
  · linarith [h1 x, h5.1, hε.1]
  · linarith [h5.2]

end Potential

section Expansion
variable {Λ L a ε₀ a₀ b₀ : ℝ} {W U : ℝ → ℝ} (hW : SmPer Λ W) (hU : SmPer Λ U) (hΛ : 0 < Λ)
  (he0 : 0 < ε₀) (he1 : ε₀ ≤ 1) (ha₀ : 0 < a₀)
  (hV : ∀ ε ∈ Icc 0 ε₀, ∀ x, W x + ε * U x ∈ Icc a₀ b₀)

include hW hU in
theorem iteratedDeriv_line (ε : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => W t + ε * U t) x =
      iteratedDeriv k W x + ε * iteratedDeriv k U x := by
  have h1 : ContDiffAt ℝ k W x := (hW.smooth.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ k U x := (hU.smooth.of_le (by exact_mod_cast le_top)).contDiffAt
  have h3 := iteratedDeriv_fun_add h1
    (contDiffAt_const.mul h2 : ContDiffAt ℝ k (fun t => ε * U t) x)
  rw [h3, iteratedDeriv_const_mul_field]

include hW hU hΛ he0 he1 ha₀ hV

omit he0 in
/-- The class `Pot1` of the one-dimensional theorem. -/
theorem exists_pot1 : ∃ M, ∀ ε ∈ Icc 0 ε₀, Pot1 M a₀ b₀ (fun t => W t + ε * U t) := by
  choose A hA using fun k => (hW.iter k).bdd hΛ
  choose B hB using fun k => (hU.iter k).bdd hΛ
  have hA0 (k) : 0 ≤ A k := (abs_nonneg _).trans (hA k 0)
  have hB0 (k) : 0 ≤ B k := (abs_nonneg _).trans (hB k 0)
  refine ⟨∑ k ∈ Finset.range 7, (A k + B k), fun ε hε => ⟨hW.smooth.add
    (contDiff_const.mul hU.smooth), ha₀, fun x => (hV ε hε x).1, fun x => (hV ε hε x).2,
    fun k hk x => ?_⟩⟩
  rw [iteratedDeriv_line hW hU]
  have h1 : |ε * iteratedDeriv k U x| ≤ B k := by
    rw [abs_mul, abs_of_nonneg hε.1]
    calc _ ≤ 1 * B k := mul_le_mul (hε.2.trans he1) (hB k x) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ A k + B k := (abs_add_le _ _).trans (add_le_add (hA k x) h1)
    _ ≤ _ := Finset.single_le_sum (f := fun k => A k + B k)
      (fun j _ => add_nonneg (hA0 j) (hB0 j)) (Finset.mem_range.2 (by omega))

/-- **The density**: with `U = -D₂/n'(W)` the terms of the order `ε` cancel. -/
theorem density_expansion (hUD : ∀ x, mN L a 1 (W x) * U x = -D2 L a W x) :
    E2D ε₀ (fun ε => mD L a ε fun t => W t + ε * U t) (fun x => mN L a 0 (W x)) fun _ => 0 := by
  have v (k : ℕ) : E2D ε₀ (fun ε x => iteratedDeriv k (fun t => W t + ε * U t) x)
      (iteratedDeriv k W) (iteratedDeriv k U) := by
    simp only [iteratedDeriv_line hW hU]
    exact .line he1 (hW.hasDerivAt k) (hU.hasDerivAt k) ((hW.iter k).bdd hΛ) ((hU.iter k).bdd hΛ)
      ((hW.iter (k+1)).bdd hΛ) ((hU.iter (k+1)).bdd hΛ)
  have hW1 := hW.hasDerivAt 0
  have hU1 := hU.hasDerivAt 0
  simp only [iteratedDeriv_zero] at hW1 hU1
  have m (k : ℕ) : E2D ε₀ (fun ε x => mN L a k (W x + ε * U x)) (fun x => mN L a k (W x))
      (fun x => mN L a (k+1) (W x) * U x) :=
    .mN he1 ha₀ hV he0.le hW1 hU1 (hU.bdd hΛ) ((hW.iter 1).bdd hΛ) ((hU.iter 1).bdd hΛ) L a k
  have c (t : ℝ) : E2D ε₀ (fun _ _ => t) (fun _ => t) (fun _ => 0) := .const t he1
  have e := E2D.eps (ε₀ := ε₀) he1
  have t1 := (((c (1/6)).mul he1 (v 2)).mul he1 (m 2)).add
    (((c (1/12)).mul he1 ((v 1).mul he1 (v 1))).mul he1 (m 3))
  have t2 := ((((c (1/60)).mul he1 (v 4)).mul he1 (m 3)).add
    ((((c (1/30)).mul he1 ((v 1).mul he1 (v 3))).add
      ((c (1/40)).mul he1 ((v 2).mul he1 (v 2)))).mul he1 (m 4))).add
    (((c (11/360)).mul he1 (((v 1).mul he1 (v 1)).mul he1 (v 2))).mul he1 (m 5)) |>.add
    (((c (1/288)).mul he1 (((v 1).mul he1 (v 1)).mul he1 ((v 1).mul he1 (v 1)))).mul he1 (m 6))
  have key := ((m 0).add (e.mul he1 t1)).add (e.mul he1 (e.mul he1 t2))
  refine E2D.congr key (fun x => ?_) fun x => ?_
  · ring
  · have h1 := hUD x
    rw [D2] at h1
    linear_combination h1

/-- **The energy**: the coefficients of `1, ε, ε²` in `V n(W) - mD(p)`. -/
theorem energy_expansion {ψ0 ψ1 ψ2 : ℝ → ℝ} (ha : a + 1 ≠ 0)
    (e0 : ∀ x, ψ0 x = W x * mN L a 0 (W x) - mN (L/(a+1)) (a+1) 0 (W x))
    (e1 : ∀ x, ψ1 x = -(1/6 * iteratedDeriv 2 W x * mN L a 1 (W x) +
      1/12 * iteratedDeriv 1 W x^2 * mN L a 2 (W x)))
    (e2 : ∀ x, ψ2 x = -(mN L a 1 (W x) * U x^2 / 2 +
      1/6 * (iteratedDeriv 2 U x * mN L a 1 (W x) +
        iteratedDeriv 2 W x * mN L a 2 (W x) * U x) +
      1/12 * (2 * iteratedDeriv 1 W x * iteratedDeriv 1 U x * mN L a 2 (W x) +
        iteratedDeriv 1 W x^2 * mN L a 3 (W x) * U x) +
      (1/60 * iteratedDeriv 4 W x * mN L a 2 (W x) +
        (1/30 * (iteratedDeriv 1 W x * iteratedDeriv 3 W x) + 1/40 * iteratedDeriv 2 W x^2) *
          mN L a 3 (W x) +
        11/360 * (iteratedDeriv 1 W x^2 * iteratedDeriv 2 W x) * mN L a 4 (W x) +
        1/288 * iteratedDeriv 1 W x^4 * mN L a 5 (W x)))) :
    E3 ε₀ (fun ε x => (W x + ε * U x) * mN L a 0 (W x) +
      -1 * mD (L/(a+1)) (a+1) ε (fun t => W t + ε * U t) x) ψ0 ψ1 ψ2 := by
  have hWp (x) : 0 < W x := by
    have := (hV 0 ⟨le_rfl, he0.le⟩ x).1
    rw [zero_mul, add_zero] at this
    exact ha₀.trans_le this
  have v (k : ℕ) : E3 ε₀ (fun ε x => iteratedDeriv k (fun t => W t + ε * U t) x)
      (iteratedDeriv k W) (iteratedDeriv k U) (fun _ => 0) := by
    simp only [iteratedDeriv_line hW hU]
    exact .line ((hW.iter k).bdd hΛ) ((hU.iter k).bdd hΛ)
  have m (k : ℕ) := E3.mN ha₀ hV he0.le (hU.bdd hΛ) (L/(a+1)) (a+1) k
  have c (t : ℝ) : E3 ε₀ (fun _ _ => t) (fun _ => t) (fun _ => 0) (fun _ => 0) := .const t
  have e := E3.eps (ε₀ := ε₀)
  have t1 := (((c (1/6)).mul he1 (v 2)).mul he1 (m 2)).add
    (((c (1/12)).mul he1 ((v 1).mul he1 (v 1))).mul he1 (m 3))
  have t2 := ((((c (1/60)).mul he1 (v 4)).mul he1 (m 3)).add
    ((((c (1/30)).mul he1 ((v 1).mul he1 (v 3))).add
      ((c (1/40)).mul he1 ((v 2).mul he1 (v 2)))).mul he1 (m 4))).add
    (((c (11/360)).mul he1 (((v 1).mul he1 (v 1)).mul he1 (v 2))).mul he1 (m 5)) |>.add
    (((c (1/288)).mul he1 (((v 1).mul he1 (v 1)).mul he1 ((v 1).mul he1 (v 1)))).mul he1 (m 6))
  have t3 := (E3.line (ε₀ := ε₀) (hW.bdd hΛ) (hU.bdd hΛ)).mul he1
    (E3.of_bounded ((hW.mN hWp L a 0).bdd hΛ))
  have key := t3.add ((c (-1)).mul he1 (((m 0).add (e.mul he1 t1)).add
    (e.mul he1 (e.mul he1 t2))))
  refine E3.congr key (fun x => ?_) (fun x => ?_) fun x => ?_
  · rw [e0]; ring
  · rw [e1]
    simp only [mN_shift L ha]; ring
  · rw [e2]
    simp only [mN_shift L ha]; ring

end Expansion

end NextOrder.Fourth.OV
