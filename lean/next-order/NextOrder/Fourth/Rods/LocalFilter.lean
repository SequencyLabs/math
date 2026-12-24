module

public import NextOrder.Fourth.Rods.NearbyOrbits
public import NextOrder.Fourth.Rods.LocalPotential
public import NextOrder.Fourth.Rods.LocalityOrbit
public import NextOrder.Fourth.Rods.ToolsFilter
public import NextOrder.Fourth.Stub.R4

/-!
# The local action filter

`local_filter_InW`: let `κ` be a kernel of band width `δ`.  If the action `∫_0^T 2W` along an orbit
is not within `δ₀ > δ` of `S`, then
`∫_{|s| ≤ h^{-1/2}} κ(s) e^{-iSs} e^{-iTK_s} u ds = O(h^N)`, `K_s = H/h - 2sW`, for every vector `u`
of the weighted class at the initial point.

1. Cut `[0,T]` into `n` parts of length `τ`, such that the orbit stays near `q_j = q(jτ)` in the
   part `j`, and let `W_j` be the potential of `local_pot` at `q_j`.
2. The orbit of `(1+2hs)W` is within `O(√h)` of the orbit of `W` (`traj_close`).  By `locality` the
   factors `e^{-iτK_s}` can be replaced one after the other by those for `W_j` (`telescope`).
3. For the product of these factors the integral over all `s` is `0` by the exact filter
   (`filter_prod`), because `∑ 2τW_j` is near the action, uniformly in space.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace NextOrder.Fourth.R5

open Rods

variable {d : ℕ}

/-! ### One step -/

/-- `⟨u, F u⟩ ≥ a ‖u‖²` if `F ≥ a`. -/
theorem le_inner_opX {B : ℕ → ℝ} {F : Pos d → ℝ} (hF : CbB 1 B F) {a : ℝ} (ha : ∀ x, a ≤ F x)
    (u : L2 d) : a * ‖u‖ ^ 2 ≤ (⟪u, opX F u⟫_ℂ).re := by
  obtain ⟨h1, h2⟩ := Kinetic.inner_mulFn_self hF.memLp u
  rw [opX, h2, Complex.ofReal_re, Kinetic.norm_sq_eq_integral, ← integral_const_mul]
  have h3 : Integrable fun x => ‖u x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  exact integral_mono (h3.const_mul a) h1 fun x =>
    mul_le_mul_of_nonneg_right (ha x) (by positivity)

/-- `⟨u, Au⟩` is real. -/
theorem im_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (u : H) : (⟪u, A u⟫_ℂ).im = 0 := by
  have h1 : ⟪A u, u⟫_ℂ = ⟪u, A u⟫_ℂ := hA.isSymmetric u u
  have h2 := inner_conj_symm (𝕜 := ℂ) u (A u)
  rw [h1] at h2
  exact Complex.conj_eq_iff_im.1 h2

/-- `H_s/h = H/h - 2sW`. -/
theorem hamh_potS {W : Pos d → ℝ} {h : ℝ} (hh : 0 < h) (m : Pos d → ℝ) (s : ℝ) :
    hamh h m (potS W h s) = hamh h m W - ((2 * s : ℝ) : ℂ) • opX W := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  ext1 u
  have e : opX (potS W h s) = ((1 + 2 * h * s : ℝ) : ℂ) • opX W := Op.opX_const_mul _ _
  simp only [hamh, ham, e, smul_apply, sub_apply, smul_sub]
  rw [sub_sub, smul_smul, ← add_smul]
  congr 2
  push_cast
  field_simp

/-- The signs in `exists_step`. -/
theorem step_aux {E : Type*} [AddCommGroup E] [Module ℂ E] (K G : E) (y z : ℂ) :
    y • (-K - -z • G) = -y • (K - z • G) := by
  rw [neg_smul y, neg_smul z, ← smul_neg y]; congr 1; abel

/-- The step `e^{-iτK_s}`, `K_s = H/h - 2sW`, as a function of `z = εs`, `ε² = 1`. -/
theorem exists_step {B : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 B W) {h : ℝ} (hh : 0 < h)
    (m : Pos d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {ε : ℝ} (hε : ε * ε = 1) {a : ℝ}
    (ha : ∀ x, a ≤ -(2 * ε) * W x) : ∃ q : Step (L2 d), q.t = τ ∧ q.a = a ∧
      ∀ s : ℝ, q.op ((ε * s : ℝ) : ℂ) = Ug h m (potS W h s) (-τ) := by
  refine ⟨⟨τ, -hamh h m W, opX fun x => -(2 * ε) * W x, a, hτ,
    im_inner_self (Op.isSelfAdjoint_hamh h m W).neg, im_inner_self (Op.isSelfAdjoint_opX _),
    le_inner_opX (hW.const_mul _) ha⟩, rfl, rfl, fun s => ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hε' : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
  change NormedSpace.exp ((I * (τ : ℂ)) • (-hamh h m W -
    ((ε * s : ℝ) : ℂ) • opX fun x => -(2 * ε) * W x)) = _
  rw [Ug, prop, Kinetic.evol, hamh_potS hh m s, Op.opX_const_mul]
  congr 1
  rw [smul_smul, show ((ε * s : ℝ) : ℂ) * ((-(2 * ε) : ℝ) : ℂ) = -((2 * s : ℝ) : ℂ) by
    push_cast; linear_combination (-2 * s : ℂ) * hε']
  rw [show -(2 * (Real.pi : ℂ) * ((-(-τ / (2 * Real.pi)) : ℝ) : ℂ) * I) = -(I * τ) by
    push_cast; field_simp]
  exact step_aux _ _ _ _

/-! ### Products of steps -/

/-- The product `e^{-iτK_{n-1}} ⋯ e^{-iτK_0} u`, `K_j = H_j/h - 2sW_j`. -/
def prodU (h : ℝ) (m : Pos d → ℝ) (W : ℕ → Pos d → ℝ) (τ s : ℝ) (u : L2 d) : ℕ → L2 d
  | 0 => u
  | n + 1 => Ug h m (potS (W n) h s) (-τ) (prodU h m W τ s u n)

theorem norm_prodU (h : ℝ) (m : Pos d → ℝ) (W : ℕ → Pos d → ℝ) (τ s : ℝ) (u : L2 d) (n : ℕ) :
    ‖prodU h m W τ s u n‖ = ‖u‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodU, Op.norm_Ug_apply, ih]

/-- The product as a list of steps in the variable `z = εs`. -/
theorem exists_steps {B : ℕ → ℝ} {W : ℕ → Pos d → ℝ} (hW : ∀ j, CbB 1 B (W j)) {h : ℝ} (hh : 0 < h)
    (m : Pos d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {ε : ℝ} (hε : ε * ε = 1) {a : ℕ → ℝ}
    (ha : ∀ j x, a j ≤ -(2 * ε) * W j x) (n : ℕ) : ∃ l : List (Step (L2 d)),
      weight l = ∑ j ∈ Finset.range n, τ * a j ∧
        ∀ (s : ℝ) (u : L2 d), steps l ((ε * s : ℝ) : ℂ) u = prodU h m W τ s u n := by
  induction n with
  | zero => exact ⟨[], by simp [weight], fun s u => by simp [steps, prodU]⟩
  | succ n ih =>
    obtain ⟨l, hl, hl'⟩ := ih
    obtain ⟨q, h1, h2, h3⟩ := exists_step (hW n) hh m hτ hε (ha n)
    refine ⟨q :: l, ?_, fun s u => ?_⟩
    · rw [Finset.sum_range_succ, ← hl, weight, List.map_cons, List.sum_cons, h1, h2, add_comm]; rfl
    · rw [prodU, ← hl' s u, ← h3 s, steps, List.map_cons, List.prod_cons]; rfl

theorem continuous_prodU {B : ℕ → ℝ} {W : ℕ → Pos d → ℝ} (hW : ∀ j, CbB 1 B (W j)) {h : ℝ}
    (hh : 0 < h) (m : Pos d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (u : L2 d) (n : ℕ) :
    Continuous fun s => prodU h m W τ s u n := by
  obtain ⟨l, -, hl⟩ := exists_steps hW hh m hτ (ε := 1) (by norm_num) (a := fun _ => -(2 * |B 0|))
    (fun j x => by
      have h1 := neg_abs_le (W j x)
      have h2 := ((hW j).abs_le x).trans (le_abs_self _)
      have h3 := le_abs_self (W j x)
      linarith) n
  have h1 : Continuous fun s : ℝ => steps l ((1 * s : ℝ) : ℂ) u :=
    ((steps_differentiable l).continuous.comp (by fun_prop)).clm_apply continuous_const
  exact h1.congr fun s => hl s u

/-! ### The exact filter for the product -/

/-- The weight `κ(s)e^{-iSs}` of a kernel. -/
def wtK (κ : ℝ → ℝ) (S s : ℝ) : ℂ := (κ s : ℂ) * cexp (-(I * S * s))

theorem norm_wtK {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S s : ℝ) : ‖wtK κ S s‖ = κ s := by
  have e : -(I * S * s) = ((-(S * s) : ℝ) : ℂ) * I := by push_cast; ring
  rw [wtK, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hκ.nonneg s)]

theorem continuous_wtK {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) : Continuous (wtK κ S) := by
  have := hκ.band.cont
  unfold wtK
  fun_prop

theorem integrable_wtK_smul {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) {f : ℝ → L2 d}
    (hf : Continuous f) {C : ℝ} (hC : ∀ s, ‖f s‖ ≤ C) : Integrable fun s => wtK κ S s • f s := by
  refine (hκ.integrable.mul_const C).mono' ((continuous_wtK hκ S).smul hf).aestronglyMeasurable
    (.of_forall fun s => ?_)
  rw [norm_smul, norm_wtK hκ]
  exact mul_le_mul_of_nonneg_left (hC s) (hκ.nonneg s)

/-- Reflection of the variable of integration by `ε = ±1`. -/
theorem integral_comp_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (f : ℝ → ℂ) :
    ∫ x, f (ε * x) = ∫ x, f x := by
  rcases hε with rfl | rfl
  · simp
  · simpa using integral_neg_eq_self f volume

/-- **The filter for the product of steps.**  Here `ε = 1` if the frequencies `∑ 2τW_j` are below
`S - δ` and `ε = -1` if they are above `S + δ`. -/
theorem filter_prod {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) {B : ℕ → ℝ}
    {W : ℕ → Pos d → ℝ} (hW : ∀ j, CbB 1 B (W j)) {h : ℝ} (hh : 0 < h) (m : Pos d → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a : ℕ → ℝ} (ha : ∀ j x, a j ≤ -(2 * ε) * W j x)
    {n : ℕ} (hS : δ - ε * S < ∑ j ∈ Finset.range n, τ * a j) (u : L2 d) :
    ∫ s, wtK κ S s • prodU h m W τ s u n = 0 := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨l, hl, hl'⟩ := exists_steps hW hh m hτ hε2 ha n
  obtain ⟨Ψ, hΨ, hΨκ, C, hC, hΨb⟩ := kernel_entire hκ
  have hi := integrable_wtK_smul hκ S (continuous_prodU hW hh m hτ u n)
    fun s => (norm_prodU h m W τ s u n).le
  refine ext_inner_left ℂ fun v => ?_
  rw [inner_zero_right, ← integral_inner hi v]
  have hd : Differentiable ℂ fun z : ℂ => Ψ (ε * z) * cexp (-(I * S * (ε * z))) := by
    refine (hΨ.comp (by fun_prop)).mul (by fun_prop)
  have h1 := action_filter hd (C := C) (c := δ - ε * S) hC (fun x σ hσ => ?_) l (by rwa [hl]) v u
  · rw [← integral_comp_sign hε, ← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : ε * (ε * x) = x := by rw [← mul_assoc, hε2, one_mul]
    have h2 := hl' (ε * x) u
    rw [e] at h2
    simp only
    rw [inner_smul_right, ← h2, wtK, ← hΨκ]
    push_cast
    rfl
  · have e1 : (ε : ℂ) * (x + (-σ : ℝ) * I) = (ε * x : ℝ) + (-(ε * σ) : ℝ) * I := by
      push_cast; ring
    have e2 : -(I * S * (((ε * x : ℝ) : ℂ) + (-(ε * σ) : ℝ) * I)) =
        ((-(ε * S * σ) : ℝ) : ℂ) + ((-(S * (ε * x)) : ℝ) : ℂ) * I := by
      push_cast; linear_combination (S * ε * σ : ℂ) * I_sq
    rw [e1, norm_mul, e2, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_exp_ofReal]
    have h2 := hΨb (ε * x) (-(ε * σ))
    rw [abs_neg, abs_mul, hεa, one_mul, abs_of_nonneg hσ, mul_pow, pow_two ε, hε2, one_mul] at h2
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [show (δ - ε * S) * σ = δ * σ + -(ε * S * σ) by ring, Real.exp_add]
    ring

/-! ### Replacing the factors -/

/-- The factors are replaced one after the other. -/
theorem telescope {h : ℝ} {m U : Pos d → ℝ} {W : ℕ → Pos d → ℝ} {τ s E : ℝ} {u : L2 d} (n : ℕ)
    (hE : ∀ j < n, ‖Ug h m U (-τ) (Ug h m U (-(j * τ)) u) -
      Ug h m (potS (W j) h s) (-τ) (Ug h m U (-(j * τ)) u)‖ ≤ E) :
    ‖Ug h m U (-(n * τ)) u - prodU h m W τ s u n‖ ≤ n * E := by
  induction n with
  | zero => simp [prodU]
  | succ n ih =>
    have h1 := ih fun j hj => hE j (hj.trans n.lt_succ_self)
    have h2 := hE n n.lt_succ_self
    have e : Ug h m U (-((n + 1 : ℕ) * τ)) u = Ug h m U (-τ) (Ug h m U (-(n * τ)) u) := by
      rw [← Op.Ug_add_apply]; congr 2; push_cast; ring
    rw [prodU, e]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Ug h m (potS (W n) h s) (-τ) (Ug h m U (-(n * τ)) u)) _).trans ?_
    rw [← map_sub, Op.norm_Ug_apply]
    push_cast
    linarith

/-- The Riemann sum of a Lipschitz function. -/
theorem riemann_sum {f : ℝ → ℝ} (hf : Continuous f) {τ E : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    (hE : ∀ j < n, ∀ t ∈ Icc (j * τ) ((j + 1 : ℕ) * τ), |f (j * τ) - f t| ≤ E) :
    |∑ j ∈ Finset.range n, τ * f (j * τ) - ∫ t in (0 : ℝ)..n * τ, f t| ≤ n * (τ * E) := by
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun j : ℕ => j * τ) (n := n) fun k _ => hf.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul] at h1
  rw [← h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Finset.range n, τ * E := Finset.sum_le_sum fun j hj => ?_
    _ = _ := by simp
  have hle : (j * τ : ℝ) ≤ (j + 1 : ℕ) * τ := by push_cast; linarith
  have e : τ * f (j * τ) = ∫ _t in (j * τ : ℝ)..(j + 1 : ℕ) * τ, f (j * τ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  rw [e, ← intervalIntegral.integral_sub (by simp) (hf.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E) fun t ht => ?_).trans ?_
  · rw [uIoc_of_le hle] at ht
    exact hE j (Finset.mem_range.1 hj) t ⟨ht.1.le, ht.2⟩
  · rw [show ((j + 1 : ℕ) * τ - j * τ : ℝ) = τ by push_cast; ring, abs_of_nonneg hτ, mul_comm]

/-! ### The window -/

theorem measurableSet_win (h : ℝ) : MeasurableSet (win h) :=
  (isClosed_le continuous_abs continuous_const).measurableSet

/-- `h |s| ≤ √h` in the window. -/
theorem mul_abs_le_of_mem_win {h s : ℝ} (hh : 0 < h) (hs : s ∈ win h) : h * |s| ≤ √h := by
  have h1 : |s| ≤ h ^ (-(1 / 2) : ℝ) := hs
  calc h * |s| ≤ h * h ^ (-(1 / 2) : ℝ) := by gcongr
    _ = √h := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh.le (by norm_num)]; norm_num

/-- `1 ≤ h^N |s|^{2N}` outside the window. -/
theorem one_le_of_notMem_win {h s : ℝ} (hh : 0 < h) (hs : s ∉ win h) (N : ℕ) :
    1 ≤ h ^ N * |s| ^ (2 * N) := by
  have h1 : h ^ (-(1 / 2) : ℝ) < |s| := not_le.1 hs
  have h2 : (h ^ (-(1 / 2) : ℝ)) ^ 2 = h⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_neg_one]; norm_num
  have h3 : h⁻¹ ≤ |s| ^ 2 := by rw [← h2]; gcongr
  rw [pow_mul, ← mul_pow]
  exact one_le_pow₀ ((inv_le_iff_one_le_mul₀' hh).1 h3)

/-- The potentials `(1+2hs)W`, `s` in the window, are in one bounded set. -/
theorem CbB_potS {B : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 B W) {h s : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hs : s ∈ win h) : CbB 1 (fun n => 3 * |B n|) (potS W h s) := by
  refine (hW.abs.const_mul (1 + 2 * h * s)).mono fun n => ?_
  gcongr
  have h1 := mul_abs_le_of_mem_win hh hs
  have h2 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have h3 : |2 * h * s| = 2 * (h * |s|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * h)]; ring
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, h3]
  linarith

/-- `|∇((1+2hs)W) - ∇W| ≤ 2√h B₁` for `s` in the window. -/
theorem norm_gradient_potS_sub_le {B : ℕ → ℝ} {W : Pos d → ℝ} (hW : CbB 1 B W) {h s : ℝ}
    (hh : 0 < h) (hs : s ∈ win h) (x : Pos d) :
    ‖gradient (potS W h s) x - gradient W x‖ ≤ 2 * √h * |B 1| := by
  have h1 : fderiv ℝ (potS W h s) x = (1 + 2 * h * s) • fderiv ℝ W x :=
    ((hW.differentiable x).hasFDerivAt.const_smul (1 + 2 * h * s)).fderiv
  have h2 : (1 + 2 * h * s) • fderiv ℝ W x - fderiv ℝ W x = (2 * h * s) • fderiv ℝ W x := by
    rw [add_smul, one_smul, add_sub_cancel_left]
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map, h1, h2, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * h), mul_assoc 2]
  have h3 := mul_abs_le_of_mem_win hh hs
  gcongr
  exact (hW.norm_fderiv_le x).trans (le_abs_self _)

/-- The speed of a trajectory is at most `B₁`. -/
theorem norm_traj_sub_le {B : ℕ → ℝ} {m W : Pos d → ℝ} (hm : CbB 1 B m) {q p : ℝ → Pos d}
    (hT : Traj m W q p) (t t' : ℝ) : ‖q t - q t'‖ ≤ |B 1| * |t - t'| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun s _ => (hT.hq s).hasDerivWithinAt)
    (fun s _ => (hm.norm_gradient_le (p s)).trans (le_abs_self _)) (mem_univ t') (mem_univ t)

/-! ### Integrals with a kernel -/

/-- The weight has the total mass `1`. -/
theorem norm_setIntegral_wtK_le {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) {f : ℝ → L2 d} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ s ∈ A, ‖f s‖ ≤ C) :
    ‖∫ s in A, wtK κ S s • f s‖ ≤ C := by
  have hi := hκ.integrable.mul_const C
  refine (norm_integral_le_of_norm_le hi.integrableOn (ae_restrict_of_forall_mem hA
    fun s hs => ?_)).trans ?_
  · rw [norm_smul, norm_wtK hκ]
    exact mul_le_mul_of_nonneg_left (hf s hs) (hκ.nonneg s)
  · refine (setIntegral_le_integral hi
      (.of_forall fun s => mul_nonneg (hκ.nonneg s) hC)).trans_eq ?_
    rw [integral_mul_const, hκ.mass, one_mul]

/-- The part of the integral outside the window is `O(h^N)`, by the moments of `κ`. -/
theorem norm_tail_le {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsKernel κ δ) (S : ℝ) (N : ℕ) {h : ℝ} (hh : 0 < h)
    {f : ℝ → L2 d} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ s, ‖f s‖ ≤ C) :
    ‖∫ s in (win h)ᶜ, wtK κ S s • f s‖ ≤ (∫ s, |s| ^ (2 * N) * |κ s|) * (C * h ^ N) := by
  have hi := (hκ.band.moments (2 * N)).mul_const (C * h ^ N)
  refine (norm_integral_le_of_norm_le hi.integrableOn (ae_restrict_of_forall_mem
    (measurableSet_win h).compl fun s hs => ?_)).trans ?_
  · have h1 := one_le_of_notMem_win hh hs N
    have h2 := hκ.nonneg s
    rw [norm_smul, norm_wtK hκ, abs_of_nonneg h2]
    calc _ ≤ κ s * C := mul_le_mul_of_nonneg_left (hf s) h2
      _ ≤ (h ^ N * |s| ^ (2 * N)) * (κ s * C) := le_mul_of_one_le_left (by positivity) h1
      _ = _ := by ring
  · refine (setIntegral_le_integral hi (.of_forall fun s => ?_)).trans_eq (integral_mul_const _ _)
    simp only [Pi.zero_apply]
    positivity

end NextOrder.Fourth.R5

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

open R5

set_option linter.unusedVariables false in
/-- F3.  **The local action filter**, for every vector of the class at the initial point (so for
`χ(hD)U_zv` too).  If the action `∫_0^T 2W` along the orbit is not within `δ₀` of `S`, the average
over `s` is `O(h^N)`. -/
theorem local_filter_InW (B : ℕ → ℝ) (M S δ₀ : ℝ) (hδ₀ : 0 < δ₀) {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : IsKernel κ δ) (hδ : δ < δ₀) (N : ℕ) : ∃ (k : ℕ) (A : ℝ), 0 ≤ A ∧
    ∀ m W : Pos d → ℝ, CbB 1 B m → CbB 1 B W → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ T, 0 ≤ T → T ≤ M → δ₀ ≤ |(∫ t in (0 : ℝ)..T, 2 * W (q t)) - S| → ∀ h, 0 < h → h ≤ 1 →
    ∀ (C₁ : ℝ) (u : L2 d), 0 ≤ C₁ → (cen h (q 0, p 0)).InW k C₁ u →
      ‖∫ s in win h, ((κ s : ℂ) * cexp (-(I * S * s))) • Ug h m (potS W h s) (-T) u‖ ≤
        A * C₁ * h ^ N := by
  -- the choice of the constants
  obtain ⟨c, hc, Hc⟩ := local_pot (d := d) B
  set b := |B 1| with hb
  have hb0 : 0 ≤ b := abs_nonneg _
  set D := 2 * (c + b) * |M| + 1 with hD
  have hD0 : 0 < D := by positivity
  set r := min 1 ((δ₀ - δ) / D) with hr
  have hr0 : 0 < r := lt_min one_pos (div_pos (by linarith) hD0)
  have hrD : 2 * (c + b) * |M| * r < δ₀ - δ := by
    have h1 : r * D ≤ δ₀ - δ := (le_div_iff₀ hD0).1 (min_le_right _ _)
    rw [hD] at h1
    linarith
  obtain ⟨B', HB'⟩ := Hc r hr0 (min_le_left _ _)
  set Bt : ℕ → ℝ := fun n => 3 * |B n| + 3 * |B' n| with hBt
  obtain ⟨k, L, hL, HL⟩ := locality (d := d) Bt |M| r hr0 N
  obtain ⟨P, hP, HP⟩ := propagation_one (d := d) Bt k |M|
  obtain ⟨Y, hY, HY⟩ := traj_close (d := d) Bt |M|
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * b * |M| / r)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hnr : 2 * b * |M| < n * r := (div_lt_iff₀ hr0).1 hn
  set g := r / (4 * b * Y + 1) with hg
  have hg0 : 0 < g := by positivity
  have hMom : 0 ≤ ∫ s, |s| ^ (2 * N) * |κ s| := integral_nonneg fun s => by positivity
  refine ⟨k, n * (L * P) + (∫ s, |s| ^ (2 * N) * |κ s|) + ((g ^ 2)⁻¹) ^ N, by positivity,
    fun m W hm hW q p hT T hT0 hTM hS h hh hh1 C₁ u hC₁ hu => ?_⟩
  change ‖∫ s in win h, wtK κ S s • Ug h m (potS W h s) (-T) u‖ ≤ _
  have hun : ‖u‖ ≤ C₁ := hu.norm_le hC₁
  have hUn : ∀ s, ‖Ug h m (potS W h s) (-T) u‖ ≤ C₁ := fun s => by rwa [Op.norm_Ug_apply]
  rcases le_or_gt h (g ^ 2) with hh0 | hh0
  swap
  · -- `h` is not small
    refine (norm_setIntegral_wtK_le hκ S (measurableSet_win h) hC₁ fun s _ => hUn s).trans ?_
    have h1 : 1 ≤ ((g ^ 2)⁻¹) ^ N * h ^ N := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [← div_eq_inv_mul, one_le_div (by positivity)]; exact hh0.le)
    calc C₁ ≤ (((g ^ 2)⁻¹) ^ N * h ^ N) * C₁ := le_mul_of_one_le_left hC₁ h1
      _ = (0 + ((g ^ 2)⁻¹) ^ N) * C₁ * h ^ N := by ring
      _ ≤ _ := by gcongr; positivity
  -- `h` is small
  have hsq : √h ≤ g := (Real.sqrt_le_left hg0.le).2 hh0
  have hTM' : T ≤ |M| := hTM.trans (le_abs_self M)
  set τ := T / n with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hnτ : n * τ = T := by rw [hτ]; field_simp
  have hbτ : b * τ ≤ r / 2 := by
    have h1 : n * (b * τ) ≤ n * (r / 2) := by
      have : b * T ≤ b * |M| := by gcongr
      calc _ = b * T := by rw [← hnτ]; ring
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left h1 hn0
  have hjT : ∀ j < n, ((j + 1 : ℕ) : ℝ) * τ ≤ T := fun j hj => by
    rw [← hnτ]; gcongr; exact_mod_cast hj
  have hqL := norm_traj_sub_le hm hT
  have hnear : ∀ (j : ℕ) (t : ℝ), |t - j * τ| ≤ τ → ‖q t - q (j * τ)‖ ≤ r / 2 := fun j t ht =>
    (hqL _ _).trans ((mul_le_mul_of_nonneg_left ht hb0).trans hbτ)
  choose W' hW'1 hW'2 hW'3 using fun j : ℕ => HB' W hW (q (j * τ))
  have hmt : CbB 1 Bt m := hm.mono fun n => by
    have h1 := le_abs_self (B n); have h2 := abs_nonneg (B n); have h3 := abs_nonneg (B' n)
    simp only [hBt]; linarith
  -- replacing the factors
  have hrep : ∀ s ∈ win h, ‖Ug h m (potS W h s) (-T) u - prodU h m W' τ s u n‖ ≤
      n * (L * (P * C₁) * h ^ N) := fun s hs => by
    have hUs : CbB 1 Bt (potS W h s) := (CbB_potS hW hh hh1 hs).mono fun n => by
      have h3 := abs_nonneg (B' n)
      simp only [hBt]; linarith
    have hWs : ∀ j, CbB 1 Bt (potS (W' j) h s) := fun j =>
      (CbB_potS (hW'1 j) hh hh1 hs).mono fun n => by
        have h3 := abs_nonneg (B n)
        simp only [hBt]; linarith
    have hWt : CbB 1 Bt W := hW.mono fun n => by
      have h1 := le_abs_self (B n); have h2 := abs_nonneg (B n); have h3 := abs_nonneg (B' n)
      simp only [hBt]; linarith
    obtain ⟨q', p', hT', hq0, hp0⟩ := Op.exists_traj hmt hUs (q 0, p 0)
    have hclose : ∀ t, |t| ≤ |M| → ‖q t - q' t‖ ≤ r / 2 := fun t ht => by
      have h1 := HY m W (potS W h s) hmt hWt hUs (2 * √h * b) (by positivity)
        (norm_gradient_potS_sub_le hW hh hs) q p q' p' hT hT' hq0.symm hp0.symm t ht
      have h2 : Y * (2 * √h * b) ≤ Y * (2 * g * b) := by gcongr
      have h3 : g * (4 * b * Y + 1) = r := by rw [hg]; field_simp
      have h4 : Y * (2 * g * b) ≤ r / 2 := by linarith
      have h5 := norm_nonneg (p t - p' t)
      linarith
    have h1 := telescope (h := h) (m := m) (U := potS W h s) (W := W') (τ := τ) (s := s)
      (E := L * (P * C₁) * h ^ N) (u := u) n fun j hj => ?_
    · rwa [hnτ] at h1
    have hj1 := hjT j hj
    push_cast at hj1
    have hj0 : 0 ≤ (j : ℝ) * τ := by positivity
    have h2 := HP h hh hh1 m _ hmt hUs q' p' hT' (j * τ)
      (by rw [abs_of_nonneg hj0]; linarith) C₁ u hC₁ (by rw [hq0, hp0]; exact hu)
    refine HL m _ _ hmt hUs (hWs j) (fun t => q' (j * τ + t)) (fun t => p' (j * τ + t))
      (hT'.shift _) τ (by rw [abs_of_nonneg hτ0]; linarith) (fun t ht x hx => ?_) h hh hh1
      (P * C₁) _ (by positivity) (by simpa using h2)
    rw [uIcc_of_le hτ0] at ht
    have h3 := hnear j (j * τ + t) (by rw [add_sub_cancel_left, abs_of_nonneg ht.1]; exact ht.2)
    have h4 := hclose (j * τ + t) (by
      rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
    have h5 : ‖x - q (j * τ)‖ ≤ 2 * r := by
      have e : x - q (j * τ) = (x - q' (j * τ + t)) - (q (j * τ + t) - q' (j * τ + t)) +
        (q (j * τ + t) - q (j * τ)) := by abel
      rw [e]
      have h6 := norm_add_le ((x - q' (j * τ + t)) - (q (j * τ + t) - q' (j * τ + t)))
        (q (j * τ + t) - q (j * τ))
      have h7 := norm_sub_le (x - q' (j * τ + t)) (q (j * τ + t) - q' (j * τ + t))
      linarith
    rw [potS, potS, hW'2 j x h5]
  -- the exact filter for the product
  obtain ⟨ε, hε, hεS⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      δ₀ ≤ -ε * ((∫ t in (0 : ℝ)..T, 2 * W (q t)) - S) := by
    rcases le_abs'.1 hS with h1 | h1
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t => (hT.hq t).continuousAt
  have hR := riemann_sum (f := fun t => 2 * W (q t)) (E := 2 * (b * r))
    (continuous_const.mul (hW.smooth.continuous.comp hqc)) hτ0 n fun j hj t ht => by
      have h1 := hnear j t (by
        push_cast at ht
        rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
      have h2 := (hW.norm_sub_le (q (j * τ)) (q t)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      rw [norm_sub_rev] at h2
      rw [← mul_sub, abs_mul, abs_two]
      have h3 : b * ‖q t - q (j * τ)‖ ≤ b * r := by gcongr; linarith
      linarith
  rw [hnτ] at hR
  have h0 : ∫ s, wtK κ S s • prodU h m W' τ s u n = 0 := by
    refine filter_prod hκ S hW'1 hh m hτ0 hε
      (a := fun j => -(2 * ε) * W (q (j * τ)) - 2 * (c * r)) (fun j x => ?_) ?_ u
    · have h1 := abs_le.1 (hW'3 j x)
      rcases hε with rfl | rfl <;> linarith [h1.1, h1.2]
    · have e : ∑ j ∈ Finset.range n, τ * (-(2 * ε) * W (q (j * τ)) - 2 * (c * r)) =
          -ε * (∑ j ∈ Finset.range n, τ * (2 * W (q (j * τ)))) - 2 * (c * r) * T := by
        rw [Finset.mul_sum, ← hnτ]
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring
      rw [e]
      have h1 : n * (τ * (2 * (b * r))) = 2 * (b * r) * T := by rw [← hnτ]; ring
      rw [h1] at hR
      have h2 : 2 * (b * r) * T + 2 * (c * r) * T ≤ 2 * (c + b) * |M| * r := by
        calc _ = 2 * (c + b) * T * r := by ring
          _ ≤ _ := by gcongr
      have h3 := abs_le.1 hR
      rcases hε with rfl | rfl <;> linarith [h3.1, h3.2]
  -- the end
  have hc1 : Continuous fun s => Ug h m (potS W h s) (-T) u :=
    continuous_prodU (fun _ => hW) hh m hT0 u 1
  have hc2 := continuous_prodU hW'1 hh m hτ0 u n
  have hp2 : ∀ s, ‖prodU h m W' τ s u n‖ ≤ C₁ := fun s => by rwa [norm_prodU]
  have hi1 := integrable_wtK_smul hκ S hc1 hUn
  have hi2 := integrable_wtK_smul hκ S hc2 hp2
  have e1 : ∫ s in win h, wtK κ S s • Ug h m (potS W h s) (-T) u =
      (∫ s in win h, wtK κ S s • (Ug h m (potS W h s) (-T) u - prodU h m W' τ s u n)) -
        ∫ s in (win h)ᶜ, wtK κ S s • prodU h m W' τ s u n := by
    have h1 := integral_add_compl (measurableSet_win h) hi2
    rw [h0] at h1
    simp only [smul_sub]
    rw [integral_sub hi1.integrableOn hi2.integrableOn, sub_sub, h1, sub_zero]
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_setIntegral_wtK_le hκ S (measurableSet_win h)
    (by positivity) hrep) (norm_tail_le hκ S N hh hC₁ hp2)).trans ?_)
  have h1 : 0 ≤ ((g ^ 2)⁻¹) ^ N * C₁ * h ^ N := by positivity
  linarith

end NextOrder.Fourth.Rods
