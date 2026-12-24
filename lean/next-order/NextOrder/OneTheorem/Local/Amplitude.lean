module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.Op.PointVec
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Amplitudes: integration by parts for solutions of `-k²Δφ - uφ = εφ`

`notes/onetheorem/LEAN-ROUTE.md`, Section 3, B2, formula (B2.1).

For a momentum `p = 2πkζ` put `σ = 1+|p|²+|ε|`, `τ = k/√σ`, `v = p/√σ` and `r = σ/(|p|²-u-ε)`.
Then for smooth `b` with support in the ball of radius `3/4` around `z`

    ∫ e^{-ip·x/k} b φ dx = -τ ∫ e^{-ip·x/k} (Mb) φ dx,        Mb = 2i v·∇(rb) - τΔ(rb),

if `φ` solves the equation in the unit ball around `z` (`B2.green_step`).  Here `|v| ≤ 1`, `τ ≤ 1`,
and all derivatives of `r` are bounded; so `M` maps functions with bounded derivatives into such
functions, with bounds that do not depend on `k`, `p`, `ε`. Hence `N` steps give the factor `τ^N`
(`B2.amp_le`).

* `B2.Bd C b`: `b` is smooth and `|D^n b| ≤ C_n` for all `n`;
* `B2.Mop`: the operator `M`; `B2.bd_iter`: bounds for `M^N b`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace B2

/-! ## 1. Functions with bounded derivatives -/

/-- `b` is smooth, and `‖D^n b‖ ≤ C_n` for all `n`. -/
structure Bd (C : ℕ → ℝ) (b : Pos d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ b
  le : ∀ n x, ‖iteratedFDeriv ℝ n b x‖ ≤ C n

/-- The bounds of a product. -/
def mulC (C C' : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * C' (n - i)

theorem Bd.nonneg {C : ℕ → ℝ} {b : Pos d → ℂ} (hb : Bd C b) (n : ℕ) : 0 ≤ C n :=
  (norm_nonneg _).trans (hb.le n 0)

theorem Bd.norm_le {C : ℕ → ℝ} {b : Pos d → ℂ} (hb : Bd C b) (x : Pos d) : ‖b x‖ ≤ C 0 := by
  simpa using hb.le 0 x

theorem Bd.mul {C C' : ℕ → ℝ} {b b' : Pos d → ℂ} (hb : Bd C b) (hb' : Bd C' b') :
    Bd (mulC C C') (fun x => b x * b' x) := by
  refine ⟨hb.smooth.mul hb'.smooth, fun n x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hb.smooth hb'.smooth x (n := n) (mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hb.le i x
  have h2 := hb'.le (n - i) x
  have h3 := hb.nonneg i
  gcongr

theorem Bd.dir {C : ℕ → ℝ} {b : Pos d → ℂ} (hb : Bd C b) {v : Pos d} (hv : ‖v‖ ≤ 1) :
    Bd (fun n => C (n + 1)) (fun x => fderiv ℝ b x v) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ b) := hb.smooth.fderiv_right (m := ∞) (by simp)
  refine ⟨h1.clm_apply contDiff_const, fun n x => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (h1.contDiffAt (x := x)) (n := n)
    (mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (hb.le _ x)

theorem Bd.const_mul {C : ℕ → ℝ} {b : Pos d → ℂ} (hb : Bd C b) (c : ℂ) :
    Bd (fun n => ‖c‖ * C n) (fun x => c * b x) := by
  refine ⟨contDiff_const.mul hb.smooth, fun n x => ?_⟩
  have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := n) (a := c) (x := x)
    (hb.smooth.contDiffAt.of_le (mod_cast le_top))
  have h2 : (c • b) = fun x => c * b x := by ext; simp
  rw [h2] at h1
  rw [h1, norm_smul]
  exact mul_le_mul_of_nonneg_left (hb.le n x) (norm_nonneg _)

theorem Bd.add {C C' : ℕ → ℝ} {b b' : Pos d → ℂ} (hb : Bd C b) (hb' : Bd C' b') :
    Bd (fun n => C n + C' n) (fun x => b x + b' x) := by
  refine ⟨hb.smooth.add hb'.smooth, fun n x => ?_⟩
  have h1 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := x)
    (hb.smooth.contDiffAt.of_le (mod_cast le_top)) (hb'.smooth.contDiffAt.of_le (mod_cast le_top))
  have h2 : (b + b') = fun x => b x + b' x := rfl
  rw [h2] at h1
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (hb.le n x) (hb'.le n x))

theorem Bd.sum {ι : Type*} {C : ℕ → ℝ} {b : ι → Pos d → ℂ} (s : Finset ι)
    (hb : ∀ i ∈ s, Bd C (b i)) : Bd (fun n => s.card * C n) (fun x => ∑ i ∈ s, b i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiff_const, fun n x => ?_⟩
    have : (fun _ : Pos d => (0 : ℂ)) = 0 := rfl
    simp [this]
  | insert a s ha ih =>
    have h1 := (hb a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))
    refine ⟨by simpa [Finset.sum_insert ha] using h1.smooth, fun n x => ?_⟩
    have h2 := h1.le n x
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine h2.trans (le_of_eq ?_)
    push_cast; ring

theorem Bd.mono {C C' : ℕ → ℝ} {b : Pos d → ℂ} (hb : Bd C b) (h : ∀ n, C n ≤ C' n) : Bd C' b :=
  ⟨hb.smooth, fun n x => (hb.le n x).trans (h n)⟩

/-- A smooth function of compact support has bounds. -/
theorem exists_bd {b : Pos d → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ∃ C, Bd C b := by
  have h1 : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n b x‖ ≤ C := fun n =>
    (hc.iteratedFDeriv n).exists_bound_of_continuous
      (hb.continuous_iteratedFDeriv (mod_cast le_top))
  choose C hC using h1
  exact ⟨C, hb, hC⟩

theorem Bd.comp_sub {C : ℕ → ℝ} {b : Pos d → ℂ} (hb : Bd C b) (z : Pos d) :
    Bd C (fun x => b (x - z)) := by
  refine ⟨hb.smooth.comp (contDiff_id.sub contDiff_const), fun n x => ?_⟩
  rw [iteratedFDeriv_comp_sub]
  exact hb.le n _

/-! ## 2. The operator `M` -/

/-- `Mb = 2i v·∇(rb) - τΔ(rb)`. -/
def Mop (v : Pos d) (τ : ℝ) (r b : Pos d → ℂ) (x : Pos d) : ℂ :=
  2 * I * fderiv ℝ (fun y => r y * b y) x v +
    -(τ : ℂ) * ∑ a, fderiv ℝ (fun y => fderiv ℝ (fun y => r y * b y) y (eb a)) x (eb a)

/-- The bounds for `Mb`. -/
def stepC (d : ℕ) (R C : ℕ → ℝ) (n : ℕ) : ℝ := 2 * mulC R C (n + 1) + d * mulC R C (n + 2)

/-- The bounds for `M^N b`. -/
def itC (d : ℕ) (R C : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => C
  | N + 1 => stepC d R (itC d R C N)

theorem bd_Mop {R C : ℕ → ℝ} {v : Pos d} {τ : ℝ} {r b : Pos d → ℂ} (hv : ‖v‖ ≤ 1) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hr : Bd R r) (hb : Bd C b) : Bd (stepC d R C) (Mop v τ r b) := by
  have h1 := hr.mul hb
  have h2 := (h1.dir hv).const_mul (2 * I)
  have h3 := (Bd.sum Finset.univ fun a (_ : a ∈ Finset.univ) =>
    (h1.dir (v := eb a) (by simp)).dir (v := eb a) (by simp)).const_mul (-(τ : ℂ))
  refine (h2.add h3).mono fun n => ?_
  have h4 : 0 ≤ mulC R C (n + 2) := h1.nonneg _
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ, Complex.norm_I,
    Complex.norm_ofNat, mul_one, Finset.card_univ, Fintype.card_fin, stepC]
  have h5 : τ * (d * mulC R C (n + 2)) ≤ 1 * (d * mulC R C (n + 2)) := by gcongr
  linarith

theorem bd_iter {R C : ℕ → ℝ} {v : Pos d} {τ : ℝ} {r b : Pos d → ℂ} (hv : ‖v‖ ≤ 1) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hr : Bd R r) (hb : Bd C b) (N : ℕ) :
    Bd (itC d R C N) ((Mop v τ r)^[N] b) := by
  induction N with
  | zero => exact hb
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact bd_Mop hv hτ hτ1 hr ih

/-- `b = 0` outside the ball of radius `3/4` around `z`. -/
def Van (z : Pos d) (b : Pos d → ℂ) : Prop := ∀ x, 3 / 4 < ‖x - z‖ → b x = 0

theorem Van.compact {z : Pos d} {b : Pos d → ℂ} (hb : Van z b) : HasCompactSupport b := by
  refine HasCompactSupport.intro (isCompact_closedBall z (3 / 4)) fun x hx => hb x ?_
  simpa [dist_eq_norm] using hx

theorem Van.dir {z : Pos d} {b : Pos d → ℂ} (hb : Van z b) (v : Pos d) :
    Van z fun x => fderiv ℝ b x v := by
  intro x hx
  have h1 : b =ᶠ[𝓝 x] fun _ => 0 := by
    have : IsOpen {x | 3 / 4 < ‖x - z‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [this.mem_nhds hx] with y hy using hb y hy
  simp [h1.fderiv_eq]

theorem Van.mul_left {z : Pos d} {b : Pos d → ℂ} (hb : Van z b) (r : Pos d → ℂ) :
    Van z fun x => r x * b x := fun x hx => by simp [hb x hx]

theorem Van.step {z : Pos d} {b : Pos d → ℂ} (hb : Van z b) (v : Pos d) (τ : ℝ) (r : Pos d → ℂ) :
    Van z (Mop v τ r b) := by
  intro x hx
  have h1 := hb.mul_left r
  have h2 := h1.dir v x hx
  have h3 : ∀ a, fderiv ℝ (fun y => fderiv ℝ (fun y => r y * b y) y (eb a)) x (eb a) = 0 :=
    fun a => (h1.dir (eb a)).dir (eb a) x hx
  beta_reduce at h2
  rw [Mop, h2, Finset.sum_eq_zero fun a _ => h3 a]
  simp

theorem Van.iter {z : Pos d} {b : Pos d → ℂ} (hb : Van z b) (v : Pos d) (τ : ℝ) (r : Pos d → ℂ)
    (N : ℕ) : Van z ((Mop v τ r)^[N] b) := by
  induction N with
  | zero => exact hb
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step v τ r

/-! ## 3. Green's formula -/

theorem laplacian_eq_sum (w : Pos d → ℂ) (hw : ContDiff ℝ ∞ w) (x : Pos d) :
    Δ w x = ∑ a, fderiv ℝ (fun y => fderiv ℝ w y (eb a)) x (eb a) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h2 : fderiv ℝ (fun y => fderiv ℝ w y (eb a)) x =
      (fderiv ℝ (fderiv ℝ w) x).flip (eb a) := by
    have := h1.hasFDerivAt.clm_apply (hasFDerivAt_const (eb a) x)
    rw [this.fderiv]; ext; simp
  rw [h2]
  simp [iteratedFDeriv_two_apply]

theorem smooth_dir {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) (v : Pos d) :
    ContDiff ℝ ∞ fun x => fderiv ℝ w x v :=
  (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Van.integrable {z : Pos d} {g f : Pos d → ℂ} (hg : Van z g) (hgc : Continuous g)
    (hf : Continuous f) : Integrable fun x => g x * f x :=
  (hgc.mul hf).integrable_of_hasCompactSupport hg.compact.mul_right

theorem ibp {z : Pos d} {g φ : Pos d → ℂ} (hg : Van z g) (hgs : ContDiff ℝ ∞ g)
    (hφ : ContDiff ℝ ∞ φ) (v : Pos d) :
    ∫ x, g x * fderiv ℝ φ x v = -∫ x, fderiv ℝ g x v * φ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hg.dir v).integrable (smooth_dir hgs v).continuous hφ.continuous)
    (hg.integrable hgs.continuous (smooth_dir hφ v).continuous)
    (hg.integrable hgs.continuous hφ.continuous)
    (fun x _ => hgs.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

/-- Green's formula. -/
theorem green {z : Pos d} {g φ : Pos d → ℂ} (hg : Van z g) (hgs : ContDiff ℝ ∞ g)
    (hφ : ContDiff ℝ ∞ φ) : ∫ x, g x * Δ φ x =
      ∫ x, (∑ a, fderiv ℝ (fun y => fderiv ℝ g y (eb a)) x (eb a)) * φ x := by
  simp only [laplacian_eq_sum φ hφ, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => hg.integrable hgs.continuous
      (smooth_dir (smooth_dir hφ (eb a)) (eb a)).continuous,
    integral_finsetSum _ fun a _ => ((hg.dir (eb a)).dir (eb a)).integrable
      (smooth_dir (smooth_dir hgs (eb a)) (eb a)).continuous hφ.continuous]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ibp hg hgs (smooth_dir hφ (eb a)), ibp (hg.dir (eb a)) (smooth_dir hgs (eb a)) hφ, neg_neg]

theorem contDiff_chr (ζ : Pos d) : ContDiff ℝ ∞ (Op.Point.chr ζ) := by
  have h : ContDiff ℝ ∞ fun x : Pos d => (((-(2 * Real.pi * ⟪ζ, x⟫_ℝ) : ℝ) : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).neg).mul contDiff_const
  exact h.cexp

theorem fderiv_chr_mul (ζ v : Pos d) {c : Pos d → ℂ} (hc : ContDiff ℝ ∞ c) (x : Pos d) :
    fderiv ℝ (fun y => Op.Point.chr ζ y * c y) x v =
      Op.Point.chr ζ x * (fderiv ℝ c x v - 2 * Real.pi * I * ⟪ζ, v⟫_ℝ * c x) := by
  have h := (Op.Point.hasFDerivAt_chr ζ x).mul (hc.differentiable (by simp) x).hasFDerivAt
  have h' : HasFDerivAt (fun y => Op.Point.chr ζ y * c y) _ x := h
  rw [h'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem fderiv_fderiv_chr_mul (ζ v : Pos d) {c : Pos d → ℂ} (hc : ContDiff ℝ ∞ c) (x : Pos d) :
    fderiv ℝ (fun y => fderiv ℝ (fun y => Op.Point.chr ζ y * c y) y v) x v =
      Op.Point.chr ζ x * (fderiv ℝ (fun y => fderiv ℝ c y v) x v -
        4 * Real.pi * I * ⟪ζ, v⟫_ℝ * fderiv ℝ c x v - 4 * Real.pi ^ 2 * ⟪ζ, v⟫_ℝ ^ 2 * c x) := by
  have h1 : (fun y => fderiv ℝ (fun y => Op.Point.chr ζ y * c y) y v) = fun y =>
      Op.Point.chr ζ y * (fderiv ℝ c y v - 2 * Real.pi * I * ⟪ζ, v⟫_ℝ * c y) :=
    funext fun y => fderiv_chr_mul ζ v hc y
  have h2 : ContDiff ℝ ∞ fun y => fderiv ℝ c y v - 2 * Real.pi * I * ⟪ζ, v⟫_ℝ * c y :=
    (smooth_dir hc v).sub (contDiff_const.mul hc)
  have h3 : fderiv ℝ (fun y => fderiv ℝ c y v - 2 * Real.pi * I * ⟪ζ, v⟫_ℝ * c y) x v =
      fderiv ℝ (fun y => fderiv ℝ c y v) x v - 2 * Real.pi * I * ⟪ζ, v⟫_ℝ * fderiv ℝ c x v := by
    have h4 := ((smooth_dir hc v).differentiable (by simp) x).hasFDerivAt.sub
      ((hc.differentiable (by simp) x).hasFDerivAt.const_mul (2 * Real.pi * I * ⟪ζ, v⟫_ℝ))
    have h5 : HasFDerivAt (fun y => fderiv ℝ c y v - 2 * Real.pi * I * ⟪ζ, v⟫_ℝ * c y) _ x := h4
    rw [h5.fderiv]
    simp
  rw [h1, fderiv_chr_mul ζ v h2, h3]
  linear_combination (4 * Op.Point.chr ζ x * Real.pi ^ 2 * (⟪ζ, v⟫_ℝ : ℂ) ^ 2 * c x) * I_sq

/-- **One integration by parts.**  `φ` solves `-k²Δφ - uφ = εφ` in the unit ball around `z`. -/
theorem green_step {k σ τ ε : ℝ} {z ζ v : Pos d} {u : Pos d → ℝ} {φ r b : Pos d → ℂ}
    (hσ : σ ≠ 0) (hφ : ContDiff ℝ ∞ φ)
    (heq : ∀ x, ‖x - z‖ ≤ 1 → -(k ^ 2 : ℂ) * Δ φ x - u x * φ x = ε * φ x)
    (hr : ContDiff ℝ ∞ r) (hb : ContDiff ℝ ∞ b) (hb0 : Van z b)
    (hrD : ∀ x, ((‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x : ℝ) : ℂ) * r x = σ)
    (hτ : σ * τ ^ 2 = k ^ 2) (hv : (σ * τ) • v = (2 * Real.pi * k ^ 2) • ζ) :
    ∫ x, Op.Point.chr ζ x * b x * φ x = -(τ : ℂ) * ∫ x, Op.Point.chr ζ x * Mop v τ r b x * φ x := by
  have hc : ContDiff ℝ ∞ fun x => r x * b x := hr.mul hb
  have hc0 : Van z fun x => r x * b x := hb0.mul_left r
  set c : Pos d → ℂ := fun x => r x * b x with hcdef
  have hE := contDiff_chr ζ
  have hg : ContDiff ℝ ∞ fun x => Op.Point.chr ζ x * c x := hE.mul hc
  have hg0 : Van z fun x => Op.Point.chr ζ x * c x := hc0.mul_left _
  have hG := green hg0 hg hφ
  -- the equation, multiplied by `g`
  have h1 : ∀ x, (Op.Point.chr ζ x * c x) * ((k : ℂ) ^ 2 * Δ φ x) =
      -((Op.Point.chr ζ x * c x * (u x + ε)) * φ x) := by
    intro x
    by_cases hx : ‖x - z‖ ≤ 1
    · linear_combination (-(Op.Point.chr ζ x * c x)) * heq x hx
    · rw [hc0 x (by push Not at hx; linarith)]; ring
  have h2 : (k : ℂ) ^ 2 * ∫ x, (Op.Point.chr ζ x * c x) * Δ φ x =
      -∫ x, (Op.Point.chr ζ x * c x * (u x + ε)) * φ x := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := h1 x
    beta_reduce
    linear_combination this
  -- the operator on `g`
  have hinner : ∀ x, ((σ * τ : ℝ) : ℂ) * fderiv ℝ c x v =
      ((2 * Real.pi * k ^ 2 : ℝ) : ℂ) * ∑ a, (⟪ζ, eb a⟫_ℝ : ℂ) * fderiv ℝ c x (eb a) := by
    intro x
    have h3 : ((σ * τ : ℝ) : ℂ) * fderiv ℝ c x v = fderiv ℝ c x ((σ * τ) • v) := by
      rw [map_smul, Complex.real_smul]
    have h4 : ζ = ∑ a, ⟪ζ, eb a⟫_ℝ • eb a := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ζ
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at this
      simp only [Op.inner_eb]
      exact this.symm
    rw [h3, hv, map_smul, Complex.real_smul]
    congr 1
    conv_lhs => rw [h4]
    simp only [map_sum, map_smul, Complex.real_smul]
  have hnorm : ∑ a, (⟪ζ, eb a⟫_ℝ : ℂ) ^ 2 = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Op.inner_eb, EuclideanSpace.real_norm_sq_eq]
    push_cast; rfl
  have h5 : ∀ x, (k : ℂ) ^ 2 * (∑ a, fderiv ℝ (fun y => fderiv ℝ
        (fun y => Op.Point.chr ζ y * c y) y (eb a)) x (eb a)) + Op.Point.chr ζ x * c x * (u x + ε) =
      -(σ : ℂ) * (Op.Point.chr ζ x * b x + τ * (Op.Point.chr ζ x * Mop v τ r b x)) := by
    intro x
    have h6 : (‖(2 * Real.pi * k) • ζ‖ ^ 2 : ℝ) = 4 * Real.pi ^ 2 * k ^ 2 * ‖ζ‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have h7 := hrD x
    rw [h6] at h7
    have h8 := hinner x
    have h9 : (σ : ℂ) * τ ^ 2 = k ^ 2 := by exact_mod_cast hτ
    simp only [fderiv_fderiv_chr_mul ζ _ hc]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h10 : ∑ a, 4 * (Real.pi : ℂ) ^ 2 * (⟪ζ, eb a⟫_ℝ : ℂ) ^ 2 =
        4 * Real.pi ^ 2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by rw [← hnorm, Finset.mul_sum]
    have h11 : ∑ a, 4 * (Real.pi : ℂ) * I * (⟪ζ, eb a⟫_ℝ : ℂ) * fderiv ℝ c x (eb a) =
        4 * Real.pi * I * ∑ a, (⟪ζ, eb a⟫_ℝ : ℂ) * fderiv ℝ c x (eb a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h10, h11, Mop, ← hcdef]
    have h12 : c x = r x * b x := rfl
    push_cast at h7 h8 ⊢
    generalize ∑ a, (⟪ζ, eb a⟫_ℝ : ℂ) * fderiv ℝ c x (eb a) = T at *
    generalize ∑ a, fderiv ℝ (fun y => fderiv ℝ c y (eb a)) x (eb a) = L at *
    linear_combination (Op.Point.chr ζ x * -L) * h9 +
      (2 * I * Op.Point.chr ζ x) * h8 - (Op.Point.chr ζ x * b x) * h7 +
      (Op.Point.chr ζ x * (u x + ε - 4 * Real.pi ^ 2 * k ^ 2 * (‖ζ‖ : ℂ) ^ 2)) * h12
  have hM : Continuous fun x => Mop v τ r b x := by
    refine (continuous_const.mul (smooth_dir hc v).continuous).add (continuous_const.mul
      (continuous_finsetSum _ fun a _ => (smooth_dir (smooth_dir hc (eb a)) (eb a)).continuous))
  have i1 : Integrable fun x => Op.Point.chr ζ x * b x * φ x :=
    (hb0.mul_left _).integrable (hE.continuous.mul hb.continuous) hφ.continuous
  have i2 : Integrable fun x => Op.Point.chr ζ x * Mop v τ r b x * φ x :=
    ((hb0.step v τ r).mul_left _).integrable (hE.continuous.mul hM) hφ.continuous
  have i3 : Integrable fun x => (∑ a, fderiv ℝ (fun y => fderiv ℝ
      (fun y => Op.Point.chr ζ y * c y) y (eb a)) x (eb a)) * φ x := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun a _ => ((hg0.dir (eb a)).dir (eb a)).integrable
      (smooth_dir (smooth_dir hg (eb a)) (eb a)).continuous hφ.continuous
  have h13 : -(σ : ℂ) * ((∫ x, Op.Point.chr ζ x * b x * φ x) +
      τ * ∫ x, Op.Point.chr ζ x * Mop v τ r b x * φ x) =
      (k : ℂ) ^ 2 * (∫ x, (Op.Point.chr ζ x * c x) * Δ φ x) +
        ∫ x, (Op.Point.chr ζ x * c x * (u x + ε)) * φ x := by
    have i4 : Integrable fun x => (Op.Point.chr ζ x * c x * (u x + ε)) * φ x := by
      have : (fun x => (Op.Point.chr ζ x * c x * (u x + ε)) * φ x) = fun x =>
          -(σ : ℂ) * (Op.Point.chr ζ x * b x * φ x +
            τ * (Op.Point.chr ζ x * Mop v τ r b x * φ x)) - (k : ℂ) ^ 2 * ((∑ a,
              fderiv ℝ (fun y => fderiv ℝ (fun y => Op.Point.chr ζ y * c y) y (eb a)) x (eb a)) *
                φ x) := by
        funext x
        linear_combination φ x * h5 x
      rw [this]
      exact ((i1.add (i2.const_mul _)).const_mul _).sub (i3.const_mul _)
    rw [hG, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 (i2.const_mul _),
      ← integral_const_mul, ← integral_add (i3.const_mul _) i4]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    linear_combination -φ x * h5 x
  rw [h2, neg_add_cancel] at h13
  have h14 := (mul_eq_zero.1 h13).resolve_left (neg_ne_zero.2 (by exact_mod_cast hσ))
  linear_combination h14

/-! ## 4. The factor `r = σ/(s-u)` -/

/-- The function `σ/(s-u(x))`. -/
def rfn (σ s : ℝ) (u : Pos d → ℝ) (x : Pos d) : ℂ := ((σ * (s - u x)⁻¹ : ℝ) : ℂ)

/-- The bounds for the derivatives of `σ/(s-u)`. -/
def rC (Λ : ℝ) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.factorial * (n.factorial * Λ ^ (n + 1)) * (1 + ∑ j ∈ Finset.range (n + 1), |B j|) ^ n

theorem iteratedDeriv_inv_le {σ Λ t : ℝ} (hσ : 1 ≤ σ) (hΛ : 1 ≤ Λ) (ht : σ ≤ Λ * t) {i n : ℕ}
    (hi : i ≤ n) : ‖iteratedDeriv i (fun t : ℝ => σ * t⁻¹) t‖ ≤ n.factorial * Λ ^ (n + 1) := by
  have ht0 : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : iteratedDeriv i (fun t : ℝ => σ * t⁻¹) t =
      σ * ((-1) ^ i * i.factorial * t ^ (-1 - i : ℤ)) := by
    rw [iteratedDeriv_const_mul_field, ← iter_deriv_inv, iteratedDeriv_eq_iterate]
  have h2 : t ^ (-1 - i : ℤ) = t⁻¹ * t⁻¹ ^ i := by
    rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow, pow_succ']
  have h3 : σ * t⁻¹ ≤ Λ := by rwa [← div_eq_mul_inv, div_le_iff₀ ht0]
  have h4 : t⁻¹ ≤ Λ := (le_mul_of_one_le_left (by positivity) hσ).trans h3
  rw [h1, h2]
  have h5 : ‖σ * ((-1) ^ i * i.factorial * (t⁻¹ * t⁻¹ ^ i))‖ =
      i.factorial * ((σ * t⁻¹) * t⁻¹ ^ i) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (zero_le_one.trans hσ), Real.norm_natCast,
      Real.norm_of_nonneg (by positivity)]
    ring
  rw [h5]
  have h6 : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have h7 : Λ * Λ ^ i ≤ Λ ^ (n + 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hΛ (by omega)
  have h8 : 0 ≤ σ * t⁻¹ := by positivity
  calc (i.factorial : ℝ) * ((σ * t⁻¹) * t⁻¹ ^ i) ≤ n.factorial * (Λ * Λ ^ i) := by gcongr
    _ ≤ n.factorial * Λ ^ (n + 1) := by gcongr

theorem bd_rfn {σ s Λ : ℝ} {B : ℕ → ℝ} {u : Pos d → ℝ} (hσ : 1 ≤ σ) (hΛ : 1 ≤ Λ) (hu : CbB 1 B u)
    (h : ∀ x, σ ≤ Λ * (s - u x)) : Bd (rC Λ B) (rfn σ s u) := by
  have hpos : ∀ x, 0 < s - u x := fun x => by
    by_contra h0
    push Not at h0
    nlinarith [h x]
  have hf : ContDiff ℝ ∞ fun x => s - u x := contDiff_const.sub hu.smooth
  have hreal : ContDiff ℝ ∞ fun x => σ * (s - u x)⁻¹ :=
    contDiff_const.mul (hf.inv fun x => (hpos x).ne')
  refine ⟨Complex.ofRealCLM.contDiff.comp hreal, fun n x => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ n (rfn σ s u) x‖ =
      ‖iteratedFDeriv ℝ n (fun x => σ * (s - u x)⁻¹) x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hreal.contDiffAt) (mod_cast le_top)
  rw [h1]
  have hg : ContDiffOn ℝ ∞ (fun t : ℝ => σ * t⁻¹) (Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.inv fun t ht => (ne_of_gt ht))
  refine norm_iteratedFDeriv_comp_le' (g := fun t : ℝ => σ * t⁻¹) (f := fun x => s - u x)
    (t := Ioi 0) (N := ∞) ?_ isOpen_Ioi.uniqueDiffOn hg hf (mod_cast le_top) x
    (fun i hi => ?_) (fun i hi1 hi => ?_)
  · rintro _ ⟨y, rfl⟩
    exact hpos y
  · rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos x),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact iteratedDeriv_inv_le hσ hΛ (h x) hi
  · have h2 : iteratedFDeriv ℝ i (fun x => s - u x) x = -iteratedFDeriv ℝ i u x := by
      have h3 : (fun x => s - u x) = (fun _ => s) + -u := by ext; simp [sub_eq_add_neg]
      have h4 : ContDiffAt ℝ i (-u) x := hu.smooth.neg.contDiffAt.of_le (mod_cast le_top)
      rw [h3, iteratedFDeriv_add_apply contDiffAt_const h4,
        iteratedFDeriv_neg_apply,
        iteratedFDeriv_const_of_ne (by omega)]
      simp
    have h4 : ‖iteratedFDeriv ℝ i u x‖ ≤ |B i| := by
      simpa using (hu.bound i x).trans (le_abs_self _)
    have h5 : |B i| ≤ ∑ j ∈ Finset.range (n + 1), |B j| :=
      Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    rw [h2, norm_neg]
    have h6 : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (n + 1), |B j| := by
      have : 0 ≤ ∑ j ∈ Finset.range (n + 1), |B j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      linarith
    exact (h4.trans (h5.trans (by linarith))).trans (le_self_pow₀ h6 (by omega))

/-! ## 5. `N` integrations by parts -/

/-- **The function `φ` solves `-k²Δφ-uφ = εφ` in the unit ball around `z`, and `∫_ball |φ|² ≤ 1`.**
Nothing else is used about the eigenfunctions of the torus. -/
structure IsSol (k ε : ℝ) (z : Pos d) (u : Pos d → ℝ) (φ : Pos d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  eq : ∀ x, ‖x - z‖ ≤ 1 → -(k ^ 2 : ℂ) * Δ φ x - u x * φ x = ε * φ x
  norm : ∫ x in Metric.ball z 1, ‖φ x‖ ^ 2 ≤ 1

/-- The number `(1+|B_1|)/2`, a bound for `∫_{B_1}|φ|`. -/
def vB (d : ℕ) : ℝ := (1 + volume.real (Metric.ball (0 : Pos d) 1)) / 2

theorem vB_nonneg (d : ℕ) : 0 ≤ vB d := by unfold vB; positivity

theorem IsSol.l1 {k ε : ℝ} {z : Pos d} {u : Pos d → ℝ} {φ : Pos d → ℂ} (h : IsSol k ε z u φ) :
    ∫ x in Metric.ball z 1, ‖φ x‖ ≤ vB d := by
  have hc := h.smooth.continuous
  have i1 : IntegrableOn (fun x => ‖φ x‖ ^ 2) (Metric.ball z 1) :=
    ((hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z 1)).mono_set
      Metric.ball_subset_closedBall
  have i2 : IntegrableOn (fun x => ‖φ x‖) (Metric.ball z 1) :=
    (hc.norm.continuousOn.integrableOn_compact (isCompact_closedBall z 1)).mono_set
      Metric.ball_subset_closedBall
  have i3 : IntegrableOn (fun _ : Pos d => (1 : ℝ)) (Metric.ball z 1) :=
    integrableOn_const measure_ball_lt_top.ne
  have h1 : ∫ x in Metric.ball z 1, ‖φ x‖ ≤ ∫ x in Metric.ball z 1, (1 + ‖φ x‖ ^ 2) / 2 :=
    integral_mono i2 ((i3.add i1).div_const 2) fun x => by
      beta_reduce
      nlinarith [sq_nonneg (‖φ x‖ - 1)]
  refine h1.trans ?_
  rw [integral_div, integral_add i3 i1, setIntegral_const, smul_eq_mul, mul_one, vB]
  have h2 : volume.real (Metric.ball z 1) = volume.real (Metric.ball (0 : Pos d) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  rw [h2]
  linarith [h.norm]

/-- The trivial bound of the transform. -/
theorem IsSol.trivial {k ε : ℝ} {z : Pos d} {u : Pos d → ℝ} {φ : Pos d → ℂ} (h : IsSol k ε z u φ)
    {b : Pos d → ℂ} (hb0 : Van z b) {A : ℝ} (hA : ∀ x, ‖b x‖ ≤ A) (ζ : Pos d) :
    ‖∫ x, Op.Point.chr ζ x * b x * φ x‖ ≤ A * vB d := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have h1 : ∫ x, Op.Point.chr ζ x * b x * φ x =
      ∫ x in Metric.ball z 1, Op.Point.chr ζ x * b x * φ x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [hb0 x (by rw [Metric.mem_ball, dist_eq_norm] at hx; linarith)]; simp
  have hc := h.smooth.continuous
  have i2 : IntegrableOn (fun x => A * ‖φ x‖) (Metric.ball z 1) :=
    ((hc.norm.continuousOn.integrableOn_compact (isCompact_closedBall z 1)).mono_set
      Metric.ball_subset_closedBall).const_mul A
  rw [h1]
  refine (norm_integral_le_of_norm_le i2 (.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul, norm_mul, Op.Point.norm_chr, one_mul]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.l1 hA0

theorem green_iter {k σ τ ε : ℝ} {z ζ v : Pos d} {u : Pos d → ℝ} {φ r b : Pos d → ℂ}
    (hσ : σ ≠ 0) (h : IsSol k ε z u φ) {R C : ℕ → ℝ} (hv1 : ‖v‖ ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hr : Bd R r) (hb : Bd C b) (hb0 : Van z b)
    (hrD : ∀ x, ((‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x : ℝ) : ℂ) * r x = σ)
    (hτ : σ * τ ^ 2 = k ^ 2) (hv : (σ * τ) • v = (2 * Real.pi * k ^ 2) • ζ) (N : ℕ) :
    ∫ x, Op.Point.chr ζ x * b x * φ x =
      (-(τ : ℂ)) ^ N * ∫ x, Op.Point.chr ζ x * (Mop v τ r)^[N] b x * φ x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, green_step hσ h.smooth h.eq hr.smooth (bd_iter hv1 hτ0 hτ1 hr hb N).smooth
      (hb0.iter v τ r N) hrD hτ hv, Function.iterate_succ_apply', pow_succ, mul_assoc]

/-- **`N` integrations by parts** give the factor `(k/√σ)^N`, with a constant that depends on `N`,
the bounds `B`, `C` and the lower bound `Λ⁻¹` for `(|p|²-u-ε)/σ` only. -/
theorem amp_le (B C : ℕ → ℝ) (Λ : ℝ) (hΛ : 1 ≤ Λ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (k ε σ : ℝ) (z ζ : Pos d) (u : Pos d → ℝ) (φ b : Pos d → ℂ), 0 < k → k ≤ 1 → 1 ≤ σ →
      CbB 1 B u → IsSol k ε z u φ → Bd C b → Van z b → ‖(2 * Real.pi * k) • ζ‖ ^ 2 ≤ σ →
      (∀ x, σ ≤ Λ * (‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x)) →
      ‖∫ x, Op.Point.chr ζ x * b x * φ x‖ ≤ A * (k / √σ) ^ N := by
  refine ⟨|itC d (rC Λ B) C N 0| * vB d, mul_nonneg (abs_nonneg _) (vB_nonneg d), ?_⟩
  intro k ε σ z ζ u φ b hk hk1 hσ hu h hb hb0 hp hΛσ
  have hσ0 : 0 < σ := by linarith
  have hsq : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hsq1 : 1 ≤ √σ := Real.one_le_sqrt.2 hσ
  have hss : √σ ^ 2 = σ := Real.sq_sqrt hσ0.le
  have hτ0 : 0 ≤ k / √σ := by positivity
  have hτ1 : k / √σ ≤ 1 := by rw [div_le_one hsq]; linarith
  have hr := bd_rfn hσ hΛ hu hΛσ
  have hv1 : ‖(√σ)⁻¹ • (2 * Real.pi * k) • ζ‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq.le, inv_mul_le_one₀ hsq]
    exact Real.le_sqrt_of_sq_le hp
  have hD : ∀ x, ‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε - u x ≠ 0 := fun x h0 => by
    have := hΛσ x
    rw [h0, mul_zero] at this
    linarith
  have hit := green_iter (τ := k / √σ) (v := (√σ)⁻¹ • (2 * Real.pi * k) • ζ)
    (r := rfn σ (‖(2 * Real.pi * k) • ζ‖ ^ 2 - ε) u) (ζ := ζ) hσ0.ne' h hv1 hτ0 hτ1 hr hb hb0
    (fun x => by
      rw [rfn, ← Complex.ofReal_mul]
      congr 1
      field_simp [hD x])
    (by rw [div_pow, hss]; field_simp)
    (by
      rw [smul_smul, smul_smul]
      congr 1
      have : σ * (k / √σ) * (√σ)⁻¹ * (2 * Real.pi * k) = σ / √σ ^ 2 * (2 * Real.pi * k ^ 2) := by
        ring
      rw [this, hss, div_self hσ0.ne', one_mul]) N
  have hbN := bd_iter hv1 hτ0 hτ1 hr hb N
  have htr := h.trivial (hb0.iter _ _ _ N)
    (fun x => (hbN.norm_le x).trans (le_abs_self _)) ζ
  rw [hit, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ0, mul_comm]
  exact mul_le_mul_of_nonneg_right htr (by positivity)

end B2

end NextOrder.OneTheorem.Upper
