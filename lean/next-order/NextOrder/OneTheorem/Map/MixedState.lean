module

public import NextOrder.OneTheorem.Map.FormBound
public import NextOrder.OneTheorem.Map.ClassM
public import NextOrder.Examples.FatCritical
public import NextOrder.Sphere.Constants

/-!
# The mixed state for comparison (Lemma 3) and the variational principle for `P`

`ground_le`: let `(g_n)` be a Bessel family with density `h^{-d}ρ`, `θ` a smooth function with
support in a ball of the open cell, and `(hN/ℓ)^d ≥ f` where `cos θ ≠ 0`.  The functions

`sin θ g_n`   and   `(hN)^{-d/2} cos θ f^{1/2} e^{ipx}`,  `p ∈ (2π/ℓ){0,…,N-1}^d`,

are a Bessel family on the torus with the density `h^{-d}f`.  Hence the number `h^d ∑_{i ∈ S} e_i +
∫(W+hV)f` of a ground state is at most the kinetic energy of this family.  No operator is defined:
`b_i = ∑_n |⟨φ_i, ·⟩|²` is a number in `[0,1]`, and `∑_{i ∈ S} e_i ≤ ∑_{i ∈ S} e_i b_i`.

`n8 : N8`: with `θ = (π/2)τ(M_ρ/M₀ - 1)` all error terms are `≤ C h^{2+c}`, because `M₀^{1+2/d} =
h^{2+2/(d+1)}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos IsWeakGradient IsBessel MemH1 dirichlet IsH1Density kineticInf)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ h : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

namespace E5

/-! ## 1. Gradients -/

theorem continuous_pd {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (a : Fin d) : Continuous (pd a f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_gradSq {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (Loc.gradSq f) :=
  continuous_finsetSum _ fun a _ => (continuous_pd hf a).pow 2

theorem gradSq_nonneg (f : Pos d → ℝ) (x : Pos d) : 0 ≤ Loc.gradSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradSq_congr {f g : Pos d → ℝ} {x : Pos d} (h : f =ᶠ[𝓝 x] g) :
    Loc.gradSq f x = Loc.gradSq g x :=
  Finset.sum_congr rfl fun a _ => by simp only [Loc.pd, h.fderiv_eq]

theorem gradSq_le (f : Pos d → ℝ) (x : Pos d) : Loc.gradSq f x ≤ d * ‖fderiv ℝ f x‖ ^ 2 := by
  refine (Finset.sum_le_sum (g := fun _ => ‖fderiv ℝ f x‖ ^ 2) fun a _ => ?_).trans (by simp)
  have h1 := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single a 1)
  rw [show ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 by simp, mul_one] at h1
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem hasCompactSupport_gradSq {f : Pos d → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (Loc.gradSq f) := by
  refine (hc.fderiv ℝ).mono fun x hx => ?_
  by_contra h
  exact hx (by simp [Loc.gradSq, Loc.pd, Function.notMem_support.1 h])

/-- `|∇(f^{1/2} cos θ)|² ≤ 2|∇θ|² f + cos²θ |∇f|²/(2f)`. -/
theorem gradSq_weight {f θ : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, 0 < f x)
    (hθ : ContDiff ℝ ∞ θ) (x : Pos d) :
    Loc.gradSq (fun x => √(f x) * Real.cos (θ x)) x ≤
      2 * Loc.gradSq θ x * f x + Real.cos (θ x) ^ 2 * Loc.gradSq f x / (2 * f x) := by
  have hp := hf0 x
  have hs : 0 < √(f x) := Real.sqrt_pos.2 hp
  have hs2 : √(f x) ^ 2 = f x := Real.sq_sqrt hp.le
  have h1 := (hf.differentiable (by simp) x).hasFDerivAt.sqrt hp.ne'
  have h2 := (hθ.differentiable (by simp) x).hasFDerivAt.cos
  have h3 : ∀ a, Loc.pd (fun x => √(f x) * Real.cos (θ x)) a x =
      Real.cos (θ x) * Loc.pd f a x / (2 * √(f x)) -
        √(f x) * Real.sin (θ x) * Loc.pd θ a x := fun a => by
    simp only [Loc.pd]
    rw [show (fun x => √(f x) * Real.cos (θ x)) = (fun x => √(f x)) * fun x => Real.cos (θ x)
      from rfl, (h1.mul h2).fderiv]
    simp
    ring
  have h4 : ∀ a, Loc.pd (fun x => √(f x) * Real.cos (θ x)) a x ^ 2 ≤
      2 * Loc.pd θ a x ^ 2 * f x + Real.cos (θ x) ^ 2 * Loc.pd f a x ^ 2 / (2 * f x) := fun a => by
    rw [h3]
    have h5 : (Real.cos (θ x) * Loc.pd f a x / (2 * √(f x))) ^ 2 =
        Real.cos (θ x) ^ 2 * Loc.pd f a x ^ 2 / (2 * f x) / 2 := by
      rw [div_pow, mul_pow, mul_pow, hs2]
      field_simp
    have h6 : (√(f x) * Real.sin (θ x) * Loc.pd θ a x) ^ 2 ≤ Loc.pd θ a x ^ 2 * f x := by
      rw [mul_pow, mul_pow, hs2]
      have := Real.sin_sq_le_one (θ x)
      have : f x * Real.sin (θ x) ^ 2 ≤ f x := mul_le_of_le_one_right hp.le this
      nlinarith [sq_nonneg (Loc.pd θ a x)]
    have h7 : ∀ s t : ℝ, (s - t) ^ 2 ≤ 2 * s ^ 2 + 2 * t ^ 2 := fun s t => by
      nlinarith [sq_nonneg (s + t)]
    refine (h7 _ _).trans ?_
    rw [h5]
    linarith
  refine (Finset.sum_le_sum fun a _ => h4 a).trans_eq ?_
  rw [Finset.sum_add_distrib, Loc.gradSq, Loc.gradSq, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_div]

/-- The energy of the functions `sin θ g_n`. -/
theorem sin_energy {θ : Pos d → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    {g : ℕ → L2 d} {σ : Pos d → ℝ} (hσ0 : ∀ x, 0 ≤ σ x) (hσi : Integrable σ)
    (hσ : ∀ᵐ x, ∑' n, ‖g n x‖ₑ ^ 2 = ENNReal.ofReal (σ x)) :
    ∑' n, dirichlet (Loc.mulR (fun x => Real.sin (θ x)) (g n)) ≤
      ∑' n, dirichlet (g n : Pos d → ℂ) +
        ENNReal.ofReal (∫ x, Loc.gradSq θ x * σ x) := by
  have hd : ∀ j, ∃ C : ℝ, ∀ x, |Loc.pd θ j x| ≤ C := fun j =>
    bdd_of_cpt (continuous_pd hθ j) (hc.fderiv_apply ℝ (eb j))
  choose C hC using hd
  have h1 : ∀ n, dirichlet (Loc.mulR (fun x => Real.sin (θ x)) (g n)) ≤
      dirichlet (g n : Pos d → ℂ) +
        ∫⁻ x, ENNReal.ofReal (Loc.gradSq θ x) * ‖g n x‖ₑ ^ 2 := fun n =>
    le_add_self.trans (Loc.dirichlet_cos_add_sin_le hθ (c := ∑ j, |C j|) (fun j x =>
      (hC j x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))) (g n))
  have cg := continuous_gradSq hθ
  obtain ⟨B, hB⟩ := bdd_of_cpt cg (hasCompactSupport_gradSq hc)
  refine (tsum_le_tsum h1).trans_eq ?_
  rw [tsum_add, ← Kinetic.lintegral_mul_tsum_enorm_sq g
    cg.measurable.ennreal_ofReal.aemeasurable, ofReal_integral_eq_lintegral_ofReal
    (hσi.bdd_mul cg.aestronglyMeasurable (.of_forall hB))
    (.of_forall fun x => mul_nonneg (gradSq_nonneg _ _) (hσ0 x))]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hσ] with x hx
  rw [hx, ENNReal.ofReal_mul (gradSq_nonneg _ _)]
/-! ## 2. The comparison -/

/-- **The variational principle with the mixed state of Lemma 3.** -/
theorem ground_le (hh : 0 < h) (hE : Eig ℓ h u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {S : Finset ℕ} (hS : ∀ i, e i < 0 → i ∈ S)
    (hS' : ∀ i ∈ S, e i ≤ 0) {f ρ : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, 0 < f x)
    (hfp : Geom.Invariant f (.periodic ℓ)) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) {r : ℝ}
    (hr : r < ℓ / 2) {θ : Pos d → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ x, r ≤ ‖x‖ → θ x = 0)
    (hfρ : ∀ x, θ x ≠ 0 → f x = ρ x) {N : ℕ} (hN : 0 < N)
    (hfN : ∀ x ∈ centredCell d ℓ, Real.cos (θ x) ≠ 0 → f x ≤ (h * N / ℓ) ^ d)
    {g : ℕ → L2 d} (hg : IsBessel g)
    (hσ : ∀ᵐ x, ∑' n, ‖g n x‖ₑ ^ 2 = ENNReal.ofReal ((h ^ d)⁻¹ * ρ x))
    (hfin : ∑' n, dirichlet (g n : Pos d → ℂ) ≠ ⊤) :
    h ^ d * ∑ i ∈ S, e i + ∫ x in tcell d ℓ, u x * f x ≤
      h ^ (d + 2) * (∑' n, dirichlet (g n : Pos d → ℂ)).toReal +
      h ^ 2 * (∫ x, Loc.gradSq θ x * ρ x) +
      h ^ 2 * (∫ x in centredCell d ℓ, (2 * Loc.gradSq θ x * f x +
        Real.cos (θ x) ^ 2 * Loc.gradSq f x / (2 * f x))) +
      h ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2)) *
        ∫ x in centredCell d ℓ, Real.cos (θ x) ^ 2 * f x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨Θ, t1, t2, t3⟩ := exists_ext hℓ hr hθ h0
  have t4 : ∀ x ∈ centredCell d ℓ, Θ x = θ x := fun x hx => (t3 x hx).eq_of_nhds
  have out : ∀ x, x ∉ centredCell d ℓ → θ x = 0 := fun x hx =>
    h0 x (lt_of_not_ge fun h => hx (ball_subset_cell hr h)).le
  have hc := hasCompactSupport_of h0
  have hχ : ContDiff ℝ ∞ fun x => Real.sin (θ x) := hθ.sin
  have hχ0 : ∀ x, r ≤ ‖x‖ → Real.sin (θ x) = 0 := fun x hx => by rw [h0 x hx, Real.sin_zero]
  have hq : 0 < h ^ d := pow_pos hh d
  have hq' : 0 < (h ^ d)⁻¹ := inv_pos.2 hq
  -- the constant of normalisation
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ ^ 2 = ((h * N) ^ d)⁻¹ := ⟨_, Real.sq_sqrt (by positivity)⟩
  have hκ0 : 0 < κ ^ 2 := by rw [hκ]; positivity
  have hNκ : (N : ℝ) ^ d * κ ^ 2 = (h ^ d)⁻¹ := by rw [hκ, mul_pow]; field_simp
  -- the weight
  have hw : ContDiff ℝ ∞ fun x => √(f x) * Real.cos (Θ x) :=
    (hf.sqrt fun x => (hf0 x).ne').mul t1.cos
  have hw2 : ∀ x, (√(f x) * Real.cos (Θ x)) ^ 2 = Real.cos (Θ x) ^ 2 * f x := fun x => by
    rw [mul_pow, Real.sq_sqrt (hf0 x).le, mul_comm]
  have hwp : Geom.Invariant (fun x => √(f x) * Real.cos (Θ x)) (.periodic ℓ) := fun a x => by
    simp only [hfp a x, t2 a x]
  have cf := hf.continuous
  have cu := hu.continuous
  have cΘ := t1.continuous
  have cθ := hθ.continuous
  have cφ : ∀ i, Continuous (φ i) := fun i => (hE.smooth i).continuous
  -- the two parts of the form
  have se := sin_energy hθ hc (fun x => mul_nonneg hq'.le (hρ0 x)) (hρi.const_mul (h ^ d)⁻¹) hσ
  have hfin' := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) se
  have I1 := bessel_form hE hℓ hu hup hS hr hχ hχ0 hg (fun x => mul_nonneg hq'.le (hρ0 x))
    (hρi.const_mul (h ^ d)⁻¹) hσ (fun n => Kinetic.dirichlet_lt_top_iff.1
      (lt_top_iff_ne_top.2 (ne_top_of_tsum_ne_top hfin n))) hfin'
  have I2 := pw_form hE hℓ hu hup hS (g := fun x => κ * (√(f x) * Real.cos (Θ x)))
    (contDiff_const.mul hw) (fun a x => by simp only [hfp a x, t2 a x]) N
  -- the numbers `b_i`
  have pt : ∀ x, ℓ ^ d * κ ^ 2 * (Real.cos (Θ x) ^ 2 * f x) ≤ Real.cos (Θ x) ^ 2 := fun x => by
    obtain ⟨a, ha, -⟩ := (isTiling_centredCell (d := d) hℓ).existsUnique x
    have e1 : Θ (x + latt ℓ a) = Θ x := t2 a x
    have e2 : f (x + latt ℓ a) = f x := hfp a x
    rw [← e1, ← e2, t4 _ ha]
    by_cases hz : Real.cos (θ (x + latt ℓ a)) = 0
    · rw [hz]; simp
    · have h1 := hfN _ ha hz
      have h2 : ℓ ^ d * κ ^ 2 * f (x + latt ℓ a) ≤ 1 := by
        calc _ ≤ ℓ ^ d * κ ^ 2 * (h * N / ℓ) ^ d := by gcongr
          _ = 1 := by rw [hκ, div_pow]; field_simp
      nlinarith [sq_nonneg (Real.cos (θ (x + latt ℓ a)))]
  have hb : ∀ i, ∑' n, ‖∫ x, conj (φ i x) * ((Real.sin (θ x) : ℂ) * g n x)‖ ^ 2 +
      ∑ p ∈ box d N, ‖ec ℓ φ (fun x => ((κ * (√(f x) * Real.cos (Θ x)) : ℝ) : ℂ) *
        pw ℓ p x) i‖ ^ 2 ≤ 1 := fun i => by
    have h1 := (bessel_le hE hχ hχ0 hg i).2
    have h2 := pw_bessel hE hℓ (contDiff_const.mul hw : ContDiff ℝ ∞ fun x =>
      κ * (√(f x) * Real.cos (Θ x))).continuous (box d N) i
    have e1 : ∫ x in tcell d ℓ, Real.sin (Θ x) ^ 2 * ‖φ i x‖ ^ 2 =
        ∫ x, Real.sin (θ x) ^ 2 * ‖φ i x‖ ^ 2 :=
      integral_cell_ext hℓ (by fun_prop) (fun a x => by simp only [t2 a x, hE.per i a x])
        (fun x hx => by rw [t4 x hx]) fun x hx => by simp [out x hx]
    have e2 : ℓ ^ d * (∫ x in tcell d ℓ, (κ * (√(f x) * Real.cos (Θ x))) ^ 2 * ‖φ i x‖ ^ 2) ≤
        ∫ x in tcell d ℓ, Real.cos (Θ x) ^ 2 * ‖φ i x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono (A3.intC (by fun_prop) ℓ) (A3.intC (by fun_prop) ℓ) fun x => ?_
      simp only [mul_pow κ, hw2]
      have := mul_le_mul_of_nonneg_right (pt x) (sq_nonneg ‖φ i x‖)
      linarith
    have e3 : (∫ x in tcell d ℓ, Real.sin (Θ x) ^ 2 * ‖φ i x‖ ^ 2) +
        ∫ x in tcell d ℓ, Real.cos (Θ x) ^ 2 * ‖φ i x‖ ^ 2 = 1 := by
      rw [← integral_add (A3.intC (by fun_prop) ℓ) (A3.intC (by fun_prop) ℓ), ← hE.integral_sq i]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [← add_mul, Real.sin_sq_add_cos_sq, one_mul]
    linarith
  have vp := Finset.sum_le_sum fun i hi => (by
    have := mul_nonneg_of_nonpos_of_nonpos (hS' i hi) (sub_nonpos.2 (hb i))
    linarith : e i ≤ e i * (∑' n, ‖∫ x, conj (φ i x) * ((Real.sin (θ x) : ℂ) * g n x)‖ ^ 2) +
      e i * ∑ p ∈ box d N, ‖ec ℓ φ (fun x => ((κ * (√(f x) * Real.cos (Θ x)) : ℝ) : ℂ) *
        pw ℓ p x) i‖ ^ 2)
  rw [Finset.sum_add_distrib] at vp
  -- the potential energies add up to `∫ u f`
  have U1 : ∫ x, u x * Real.sin (θ x) ^ 2 * ((h ^ d)⁻¹ * ρ x) =
      (h ^ d)⁻¹ * ∫ x in tcell d ℓ, u x * (Real.sin (Θ x) ^ 2 * f x) := by
    rw [integral_cell_ext hℓ (F' := fun x => u x * (Real.sin (θ x) ^ 2 * ρ x)) (by fun_prop)
      (fun a x => by simp only [t2 a x, hup a x, hfp a x]) (fun x hx => ?_)
      fun x hx => by simp [out x hx], ← integral_const_mul]
    · exact integral_congr_ae (.of_forall fun x => by ring)
    · rw [t4 x hx]
      by_cases hz : θ x = 0
      · simp [hz]
      · rw [hfρ x hz]
  have U2 : ∫ x in tcell d ℓ, u x * (κ * (√(f x) * Real.cos (Θ x))) ^ 2 =
      κ ^ 2 * ∫ x in tcell d ℓ, u x * (Real.cos (Θ x) ^ 2 * f x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [mul_pow κ, hw2]
    ring
  have U3 : ∫ x in tcell d ℓ, u x * f x = (∫ x in tcell d ℓ, u x * (Real.sin (Θ x) ^ 2 * f x)) +
      ∫ x in tcell d ℓ, u x * (Real.cos (Θ x) ^ 2 * f x) := by
    rw [← integral_add (A3.intC (by fun_prop) ℓ) (A3.intC (by fun_prop) ℓ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← mul_add, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]
  -- the integral of the density of the second part
  have W1 : ∫ x in tcell d ℓ, (κ * (√(f x) * Real.cos (Θ x))) ^ 2 =
      κ ^ 2 * ∫ x in centredCell d ℓ, Real.cos (θ x) ^ 2 * f x := by
    simp only [mul_pow κ, hw2]
    rw [integral_const_mul, integral_two_cells hℓ (by fun_prop) fun a x => by
      simp only [t2 a x, hfp a x]]
    congr 1
    exact setIntegral_congr_fun (isTiling_centredCell hℓ).measurableSet fun x hx => by
      simp only [t4 x hx]
  -- the gradient terms
  have G1 : ∫ x in tcell d ℓ, ∑ a, pd a (fun x => κ * (√(f x) * Real.cos (Θ x))) x ^ 2 =
      κ ^ 2 * ∫ x in tcell d ℓ, Loc.gradSq (fun x => √(f x) * Real.cos (Θ x)) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Loc.gradSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd, fderiv_const_mul (hw.differentiable (by simp) x), ← mul_pow]
    rfl
  have G2 : ∫ x in tcell d ℓ, Loc.gradSq (fun x => √(f x) * Real.cos (Θ x)) x ≤
      ∫ x in centredCell d ℓ, (2 * Loc.gradSq θ x * f x +
        Real.cos (θ x) ^ 2 * Loc.gradSq f x / (2 * f x)) := by
    have c1 := continuous_gradSq hw
    have c2 := continuous_gradSq hθ
    have c3 := continuous_gradSq hf
    rw [integral_two_cells hℓ c1 fun a x => Finset.sum_congr rfl fun b _ => by
      have := A1.per_fderiv hwp (eb b) a x
      simp only at this
      simp only [Loc.pd, this]]
    refine setIntegral_mono_on (intCell c1) (intCell ?_) (isTiling_centredCell hℓ).measurableSet
      fun x hx => ?_
    · refine ((continuous_const.mul c2).mul cf).add (((Real.continuous_cos.comp cθ).pow 2).mul
        c3 |>.div (continuous_const.mul cf) fun x => (mul_pos two_pos (hf0 x)).ne')
    · have h1 := gradSq_weight hf hf0 t1 x
      rwa [gradSq_congr (t3 x hx), t4 x hx] at h1
  -- the energy of the first part
  have X1 : (∑' n, dirichlet (Loc.mulR (fun x => Real.sin (θ x)) (g n))).toReal ≤
      (∑' n, dirichlet (g n : Pos d → ℂ)).toReal +
        (h ^ d)⁻¹ * ∫ x, Loc.gradSq θ x * ρ x := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) se
    have h2 : ∫ x, Loc.gradSq θ x * ((h ^ d)⁻¹ * ρ x) =
        (h ^ d)⁻¹ * ∫ x, Loc.gradSq θ x * ρ x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by ring)
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, h2, ENNReal.toReal_ofReal
      (mul_nonneg hq'.le (integral_nonneg fun x => mul_nonneg (gradSq_nonneg _ _) (hρ0 x)))] at h1
  -- the sum
  rw [U1] at I1
  rw [G1, W1, U2] at I2
  rw [U3]
  generalize ∫ x in tcell d ℓ, u x * (Real.sin (Θ x) ^ 2 * f x) = Us at *
  generalize ∫ x in tcell d ℓ, u x * (Real.cos (Θ x) ^ 2 * f x) = Uc at *
  generalize ∫ x in centredCell d ℓ, Real.cos (θ x) ^ 2 * f x = Wc at *
  generalize ∫ x in tcell d ℓ, Loc.gradSq (fun x => √(f x) * Real.cos (Θ x)) x = Gw at *
  generalize ∫ x in centredCell d ℓ, (2 * Loc.gradSq θ x * f x +
        Real.cos (θ x) ^ 2 * Loc.gradSq f x / (2 * f x)) = Gc at *
  generalize ∫ x, Loc.gradSq θ x * ρ x = Gt at *
  generalize (∑' n, dirichlet (Loc.mulR (fun x => Real.sin (θ x)) (g n))).toReal = X at *
  generalize (∑' n, dirichlet (g n : Pos d → ℂ)).toReal = K at *
  generalize h ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2)) = P at *
  have I2' : (N : ℝ) ^ d * (h ^ 2 * (κ ^ 2 * Gw) + P * (κ ^ 2 * Wc) - κ ^ 2 * Uc) =
      (h ^ d)⁻¹ * (h ^ 2 * Gw + P * Wc - Uc) := by rw [← hNκ]; ring
  rw [I2'] at I2
  have key : ∑ i ∈ S, e i ≤ h ^ 2 * (K + (h ^ d)⁻¹ * Gt) - (h ^ d)⁻¹ * Us +
      (h ^ d)⁻¹ * (h ^ 2 * Gc + P * Wc - Uc) := by
    have a1 := mul_le_mul_of_nonneg_left X1 (sq_nonneg h)
    have a2 : (h ^ d)⁻¹ * (h ^ 2 * Gw + P * Wc - Uc) ≤
        (h ^ d)⁻¹ * (h ^ 2 * Gc + P * Wc - Uc) := by gcongr
    linarith
  have key2 := mul_le_mul_of_nonneg_left key hq.le
  have e4 : h ^ d * (h ^ 2 * (K + (h ^ d)⁻¹ * Gt) - (h ^ d)⁻¹ * Us +
      (h ^ d)⁻¹ * (h ^ 2 * Gc + P * Wc - Uc)) =
      h ^ (d + 2) * K + h ^ 2 * Gt - Us + (h ^ 2 * Gc + P * Wc - Uc) := by
    rw [pow_add]; field_simp
  rw [e4] at key2
  linarith
/-! ## 3. The cut-off function -/

/-- `θ = (π/2)τ(M_ρ/M₀ - 1)`: `0` where `M_ρ ≤ M₀`, and `π/2` where `M_ρ ≥ 2M₀`. -/
noncomputable def tht (ρ : Pos d → ℝ) (h : ℝ) (x : Pos d) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (Mr ρ x / M0 d h - 1)

theorem M0_pos (hh : 0 < h) : 0 < M0 d h := Real.rpow_pos_of_pos hh _

theorem contDiff_Mr' {ρ : Pos d → ℝ} (hρ : ClassD ρ) : ContDiff ℝ ∞ (Mr ρ) := by
  have h1 : Mr ρ = fun x => jb x ^ (d : ℝ) * ρ x := by funext x; rw [Mr, Real.rpow_natCast]
  rw [h1]; exact (jb_deriv d d).1.mul hρ.smooth

theorem contDiff_tht {ρ : Pos d → ℝ} (hρ : ClassD ρ) (h : ℝ) : ContDiff ℝ ∞ (tht ρ h) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_Mr' hρ).div_const _).sub contDiff_const))

theorem tht_eq_zero {ρ : Pos d → ℝ} (hh : 0 < h) {x : Pos d} (hx : Mr ρ x ≤ M0 d h) :
    tht ρ h x = 0 := by
  rw [tht, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos]; exact (div_le_one (M0_pos hh)).2 hx

theorem cos_tht_eq_zero {ρ : Pos d → ℝ} (hh : 0 < h) {x : Pos d} (hx : 2 * M0 d h ≤ Mr ρ x) :
    Real.cos (tht ρ h x) = 0 := by
  rw [tht, Real.smoothTransition.one_of_one_le, mul_one, Real.cos_pi_div_two]
  have := (le_div_iff₀ (M0_pos hh)).2 hx
  linarith

/-- Powers of `M₀` for `0 < h ≤ 1`: `h² ≤ M₀ ≤ h`, `M₀^{3/4} ≤ h`, `h ≤ M₀^{1/d}`. -/
theorem M0_pow (hd : 2 ≤ d) (hh : 0 < h) (h1 : h ≤ 1) : h ^ 2 ≤ M0 d h ∧ M0 d h ≤ h ∧
    M0 d h ^ (3 / 4 : ℝ) ≤ h ∧ h ≤ M0 d h ^ (1 / d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e1 : (4 / 3 : ℝ) ≤ 2 * d / (d + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e2 : (2 * d / (d + 1) : ℝ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e3 : (2 * d / (d + 1) : ℝ) * (1 / d) ≤ 1 := by
    rw [mul_one_div, div_div, div_le_one (by positivity)]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 e2
  · conv_rhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
  · rw [M0, ← Real.rpow_mul hh.le]
    conv_rhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
  · rw [M0, ← Real.rpow_mul hh.le]
    conv_lhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 e3

theorem jb_inv_le (x : Pos d) : (jb x)⁻¹ ≤ 2 * (1 + ‖x‖)⁻¹ := by
  have h1 := half_le_jb x
  have h2 : 0 < (1 + ‖x‖) / 2 := by positivity
  calc (jb x)⁻¹ ≤ ((1 + ‖x‖) / 2)⁻¹ := inv_anti₀ h2 h1
    _ = _ := by rw [inv_div]; ring

/-- `|∇θ|² ρ ≤ C h (1+|x|)^{-d-2}`, and `∇θ = 0` where `M_ρ ≤ M₀`. -/
theorem tht_bound (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ x, (Loc.gradSq (tht ρ h) x ≠ 0 → M0 d h < Mr ρ x) ∧
      Loc.gradSq (tht ρ h) x * ρ x ≤ C * h * (1 + ‖x‖)⁻¹ ^ (d + 2) := by
  obtain ⟨B, B0, hB⟩ := Ex.exists_bound_iteratedDeriv_smoothTransition 1
  obtain ⟨D, D0, hD⟩ := Mr_deriv hρ 1 (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨d * (Real.pi / 2 * B * (D * 2)) ^ 2 * 2 * 2 ^ (d + 2), by positivity,
    fun h hh h1 x => ?_⟩
  have hM := M0_pos (d := d) hh
  have hp := hρ.pos x
  have hj := jb_pos x
  have hmr := E1.Mr_pos hρ x
  have hst : ∀ t, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t := fun t =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
  have hfd : fderiv ℝ (tht ρ h) x = (Real.pi / 2 * deriv Real.smoothTransition
      (Mr ρ x / M0 d h - 1) * (M0 d h)⁻¹) • fderiv ℝ (Mr ρ) x := by
    have h2 := ((contDiff_Mr' hρ).differentiable (by simp) x).hasFDerivAt
    have h3 : HasFDerivAt (fun x => Mr ρ x / M0 d h - 1) ((M0 d h)⁻¹ • fderiv ℝ (Mr ρ) x) x := by
      simpa only [div_eq_mul_inv] using (h2.mul_const (M0 d h)⁻¹).sub_const 1
    have h4 := ((hst _).comp_hasFDerivAt x h3).const_mul (Real.pi / 2)
    have h5 : fderiv ℝ (tht ρ h) x = _ := h4.fderiv
    rw [h5, smul_smul, smul_smul, mul_assoc]
  by_cases hcase : M0 d h < Mr ρ x ∧ Mr ρ x < 2 * M0 d h
  · refine ⟨fun _ => hcase.1, ?_⟩
    set m := M0 d h with hm
    have h2 : ‖fderiv ℝ (Mr ρ) x‖ ≤ (D * 2) * m ^ (7 / 8 : ℝ) * (jb x)⁻¹ := by
      have h3 := (hD x).2
      rw [norm_iteratedFDeriv_one, pow_one] at h3
      have h4 : Mr ρ x ^ (1 - 1 / 8 : ℝ) ≤ 2 * m ^ (7 / 8 : ℝ) := by
        calc Mr ρ x ^ (1 - 1 / 8 : ℝ) ≤ (2 * m) ^ (1 - 1 / 8 : ℝ) :=
              Real.rpow_le_rpow hmr.le hcase.2.le (by norm_num)
          _ = (2 : ℝ) ^ (7 / 8 : ℝ) * m ^ (7 / 8 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hM.le]; norm_num
          _ ≤ _ := by
              gcongr
              conv_rhs => rw [← Real.rpow_one 2]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [← div_eq_mul_inv, le_div_iff₀ hj, mul_comm, mul_assoc]
      exact h3.trans (mul_le_mul_of_nonneg_left h4 D0)
    have h3 : ‖fderiv ℝ (tht ρ h) x‖ ≤
        Real.pi / 2 * B * (D * 2) * m ^ (-(1 / 8) : ℝ) * (jb x)⁻¹ := by
      have h4 := hB (Mr ρ x / m - 1)
      rw [iteratedDeriv_one] at h4
      have e1 : m⁻¹ * m ^ (7 / 8 : ℝ) = m ^ (-(1 / 8) : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hM]; norm_num
      rw [hfd, norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi / 2),
        Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
      calc _ ≤ Real.pi / 2 * B * m⁻¹ * ((D * 2) * m ^ (7 / 8 : ℝ) * (jb x)⁻¹) := by gcongr
        _ = _ := by rw [← e1]; ring
    have h4 : ρ x ≤ 2 * m * (jb x)⁻¹ ^ d := by
      have h5 : ρ x = Mr ρ x * (jb x)⁻¹ ^ d := by
        rw [Mr, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hj.ne', one_pow, one_mul]
      rw [h5]
      have := hcase.2.le
      gcongr
    have e2 : (m ^ (-(1 / 8) : ℝ)) ^ 2 * m = m ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le, ← Real.rpow_add_one hM.ne']; norm_num
    have e3 := (M0_pow hd hh h1).2.2.1
    have e4 := jb_inv_le x
    calc Loc.gradSq (tht ρ h) x * ρ x ≤ (d * (Real.pi / 2 * B * (D * 2) * m ^ (-(1 / 8) : ℝ) *
          (jb x)⁻¹) ^ 2) * (2 * m * (jb x)⁻¹ ^ d) := by
          refine mul_le_mul ((gradSq_le _ x).trans ?_) h4 hp.le (by positivity)
          gcongr
      _ = d * (Real.pi / 2 * B * (D * 2)) ^ 2 * 2 * ((m ^ (-(1 / 8) : ℝ)) ^ 2 * m) *
          (jb x)⁻¹ ^ (d + 2) := by ring
      _ ≤ d * (Real.pi / 2 * B * (D * 2)) ^ 2 * 2 * h * (2 * (1 + ‖x‖)⁻¹) ^ (d + 2) := by
          rw [e2]; gcongr
      _ = _ := by rw [mul_pow]; ring
  · have h2 : deriv Real.smoothTransition (Mr ρ x / M0 d h - 1) = 0 := by
      rw [not_and_or, not_lt, not_lt] at hcase
      rcases hcase with h3 | h3
      · exact Ex.deriv_smoothTransition_of_nonpos (sub_nonpos.2 ((div_le_one hM).2 h3))
      · refine Ex.deriv_smoothTransition_of_one_le ?_
        have := (le_div_iff₀ hM).2 h3
        linarith
    have h3 : Loc.gradSq (tht ρ h) x = 0 := by
      have : fderiv ℝ (tht ρ h) x = 0 := by rw [hfd, h2]; simp
      simp [Loc.gradSq, Loc.pd, this]
    refine ⟨fun h4 => absurd h3 h4, ?_⟩
    rw [h3, zero_mul]; positivity

/-! ## 4. The density outside the region `Ω` -/

/-- Where `M_ρ < 2M₀`: `f ≤ C M₀ (1+|x|)^{-d}` and `|∇f|²/f ≤ C h^{1/4} (1+|x|)^{-d-2}`. -/
theorem cell_bounds (hd : 2 ≤ d) {ρ : Pos d → ℝ} {ε r₀ δ : ℝ} {A : ℕ → ℝ} {f j : Pos d → ℝ}
    {F : Pos d → Pos d} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) (T : Torus ρ ε r₀ δ A h ℓ f j F)
    (hh : 0 < h) (h1 : h ≤ 1) {a : ℝ} (ha : |A 0| + |A 1| + 2 ≤ a) {x : Pos d}
    (hx : x ∈ centredCell d ℓ) (hM : Mr ρ x < 2 * M0 d h) :
    f x ≤ a * (2 * a) ^ d * M0 d h * (1 + ‖x‖)⁻¹ ^ d ∧
      Loc.gradSq f x / (2 * f x) ≤
        d * a ^ 5 * (2 * a) ^ (d + 2) * h ^ (1 / 4 : ℝ) * (1 + ‖x‖)⁻¹ ^ (d + 2) := by
  have a0 : A 0 ≤ a := by linarith [le_abs_self (A 0), abs_nonneg (A 1)]
  have a1 : A 1 ≤ a := by linarith [le_abs_self (A 1), abs_nonneg (A 0)]
  have a2 : 2 ≤ a := by linarith [abs_nonneg (A 0), abs_nonneg (A 1)]
  have ap : 0 < a := by linarith
  have hM0 := M0_pos (d := d) hh
  obtain ⟨hf, hj⟩ := T.pos x
  have hm : 0 < Mt f j x := mul_pos (pow_pos hj d) hf
  have hy : 0 < (1 + ‖x‖)⁻¹ := by positivity
  obtain ⟨p1, p2, -, -⟩ := M0_pow hd hh h1
  -- `M ≤ a M₀`
  have b1 : Mt f j x ≤ a * M0 d h := by
    by_cases hc : M0 d h ≤ Mr ρ x
    · obtain ⟨e1, e2⟩ := T.eq x hc
      have : Mt f j x = Mr ρ x := by rw [Mt, Mr, e1, e2]
      rw [this]
      exact hM.le.trans (by gcongr)
    · exact (T.outside x hx (not_le.1 hc)).trans (by gcongr)
  -- `j⁻¹ ≤ 2a/(1+|x|)`
  have b2 : (j x)⁻¹ ≤ 2 * a * (1 + ‖x‖)⁻¹ := by
    have h2 := (T.j_comp x hx).1
    have h3 := half_le_jb x
    have h4 : (1 + ‖x‖) / (2 * a) ≤ j x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc (j x)⁻¹ ≤ ((1 + ‖x‖) / (2 * a))⁻¹ := inv_anti₀ (by positivity) h4
      _ = _ := by rw [inv_div]; ring
  have hj' : 0 < (j x)⁻¹ := inv_pos.2 hj
  have b3 : f x ≤ a * (2 * a) ^ d * M0 d h * (1 + ‖x‖)⁻¹ ^ d := by
    have e1 : f x = Mt f j x * (j x)⁻¹ ^ d := by
      rw [Mt, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hj.ne', one_pow, one_mul]
    rw [e1]
    calc _ ≤ (a * M0 d h) * (2 * a * (1 + ‖x‖)⁻¹) ^ d := by gcongr
      _ = _ := by rw [mul_pow (2 * a)]; ring
  refine ⟨b3, ?_⟩
  -- `M^{-δ} ≤ a h^{-3/8}`
  have b4 : (Mt f j x ^ δ)⁻¹ ≤ a * h ^ (-(3 / 8) : ℝ) := by
    have h2 : h ^ 3 / a ≤ Mt f j x := by
      rw [div_le_iff₀ ap]
      have h3 := T.lower x
      have h4 : h ≤ h ^ δ := by
        conv_lhs => rw [← Real.rpow_one h]
        exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
      calc h ^ 3 = h * h ^ 2 := by ring
        _ ≤ h ^ δ * M0 d h := by gcongr
        _ ≤ _ := h3
        _ ≤ a * Mt f j x := by gcongr
        _ = _ := mul_comm _ _
    have h3 : 0 < h ^ 3 / a := by positivity
    have h4 : h ^ 3 / a ≤ 1 := by
      rw [div_le_one ap]
      exact (pow_le_one₀ hh.le h1).trans (by linarith)
    have h5 : (h ^ 3 / a) ^ (1 / 8 : ℝ) ≤ Mt f j x ^ δ :=
      (Real.rpow_le_rpow_of_exponent_ge h3 h4 hδ1).trans (Real.rpow_le_rpow h3.le h2 hδ.le)
    have e1 : ((h ^ 3 / a) ^ (1 / 8 : ℝ))⁻¹ = a ^ (1 / 8 : ℝ) * h ^ (-(3 / 8) : ℝ) := by
      rw [Real.div_rpow (by positivity) ap.le, inv_div, div_eq_mul_inv, ← Real.rpow_natCast h,
        ← Real.rpow_mul hh.le, ← Real.rpow_neg hh.le]
      norm_num
    refine (inv_anti₀ (by positivity) h5).trans ?_
    rw [e1]
    gcongr
    conv_rhs => rw [← Real.rpow_one a]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have b5 : ‖fderiv ℝ f x‖ ≤ a * (2 * a * (1 + ‖x‖)⁻¹ * (a * h ^ (-(3 / 8) : ℝ))) * f x := by
    have h2 := T.deriv 1 x
    rw [norm_iteratedFDeriv_one, pow_one, mul_inv] at h2
    refine h2.trans ?_
    have : 0 < (Mt f j x ^ δ)⁻¹ := by positivity
    gcongr
  have e2 : (h ^ (-(3 / 8) : ℝ)) ^ 2 * h = h ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add_one hh.ne']; norm_num
  rw [div_le_iff₀ (by positivity)]
  calc Loc.gradSq f x ≤ d * (a * (2 * a * (1 + ‖x‖)⁻¹ * (a * h ^ (-(3 / 8) : ℝ))) * f x) ^ 2 := by
        refine (gradSq_le f x).trans ?_
        gcongr
    _ = d * (a * (2 * a * (1 + ‖x‖)⁻¹ * (a * h ^ (-(3 / 8) : ℝ)))) ^ 2 * f x * f x := by ring
    _ ≤ d * (a * (2 * a * (1 + ‖x‖)⁻¹ * (a * h ^ (-(3 / 8) : ℝ)))) ^ 2 *
          (a * (2 * a) ^ d * h * (1 + ‖x‖)⁻¹ ^ d) * f x := by
        have : f x ≤ a * (2 * a) ^ d * h * (1 + ‖x‖)⁻¹ ^ d := b3.trans (by gcongr)
        gcongr
    _ = d * a ^ 5 * (2 * a) ^ (d + 2) * ((h ^ (-(3 / 8) : ℝ)) ^ 2 * h) * (1 + ‖x‖)⁻¹ ^ (d + 2) *
          f x := by ring
    _ ≤ _ := by
        rw [e2]
        have : 0 ≤ d * a ^ 5 * (2 * a) ^ (d + 2) * h ^ (1 / 4 : ℝ) * (1 + ‖x‖)⁻¹ ^ (d + 2) *
            f x := by positivity
        linarith
/-! ## 5. The integrals of the error terms -/

theorem setIntegral_le_of {Q : Set (Pos d)} (hQ : MeasurableSet Q) {F G : Pos d → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hG : Integrable G) (hG0 : ∀ x, 0 ≤ G x) (h : ∀ x ∈ Q, F x ≤ G x) :
    ∫ x in Q, F x ≤ ∫ x, G x :=
  (integral_mono_of_nonneg (.of_forall hF) hG.integrableOn
    ((ae_restrict_iff' hQ).2 (.of_forall h))).trans
    (setIntegral_le_integral hG (.of_forall hG0))

theorem integrable_br (d : ℕ) : Integrable fun x : Pos d => (1 + ‖x‖)⁻¹ ^ (d + 2) := by
  have h1 : Integrable fun x : Pos d => (1 + ‖x‖) ^ (-(d + 2 : ℕ) : ℝ) :=
    integrable_one_add_norm (by simp)
  refine h1.congr (.of_forall fun x => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

/-- On the cell `(1+|x|)^{-d}` is integrable up to a small power of `1/h`. -/
theorem br_le (hℓ : 1 ≤ ℓ) (hh : 0 < h) (h1 : h ≤ 1) {A₀ a σ : ℝ} (hA : ℓ ≤ h ^ (-A₀))
    (ha : A₀ ≤ a) (hσ : 0 < σ) {x : Pos d} (hx : x ∈ centredCell d ℓ) :
    (1 + ‖x‖)⁻¹ ^ d ≤ (1 + d : ℝ) ^ σ * h ^ (-(a * σ)) * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
  have hx1 : 0 < 1 + ‖x‖ := by positivity
  have h2 : 1 + ‖x‖ ≤ (1 + d) * h ^ (-a) := by
    have h3 : ‖x‖ ≤ d * ℓ := by
      calc ‖x‖ ≤ ∑ i, |x i| := norm_le_sum x
        _ ≤ ∑ _i : Fin d, ℓ := Finset.sum_le_sum fun i _ => by
            have := hx i
            rw [abs_le]
            constructor <;> linarith [this.1, this.2]
        _ = _ := by simp
    have h4 : ℓ ≤ h ^ (-a) :=
      hA.trans (Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith))
    calc 1 + ‖x‖ ≤ ℓ + d * ℓ := by linarith
      _ = (1 + d) * ℓ := by ring
      _ ≤ _ := by gcongr
  have e1 : (1 + ‖x‖)⁻¹ ^ d = (1 + ‖x‖) ^ σ * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
    rw [← Real.rpow_add hx1, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx1.le]
    congr 1; ring
  rw [e1]
  gcongr
  refine (Real.rpow_le_rpow hx1.le h2 hσ.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le, neg_mul]

/-- The number of momenta: `C M₀ ≤ (hN/ℓ)^d` and `hN/ℓ ≤ C' M₀^{1/d}`. -/
theorem exists_N (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) (hh : 0 < h) (h1 : h ≤ 1) {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ C * M0 d h ≤ (h * N / ℓ) ^ d ∧
      h * N / ℓ ≤ (C ^ (1 / d : ℝ) + 1) * M0 d h ^ (1 / d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hM := M0_pos (d := d) hh
  have hℓ0 : 0 < ℓ := by linarith
  set s : ℝ := C ^ (1 / d : ℝ) * M0 d h ^ (1 / d : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hsd : s ^ d = C * M0 d h := by
    rw [hs, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hC.le,
      ← Real.rpow_mul hM.le, one_div, inv_mul_cancel₀ hd0, Real.rpow_one, Real.rpow_one]
  have hp : 0 < ℓ / h * s := by positivity
  refine ⟨⌈ℓ / h * s⌉₊, Nat.ceil_pos.2 hp, ?_, ?_⟩
  · rw [← hsd]
    refine pow_le_pow_left₀ hs0.le ?_ d
    rw [le_div_iff₀ hℓ0]
    calc s * ℓ = h * (ℓ / h * s) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  · calc h * ⌈ℓ / h * s⌉₊ / ℓ ≤ h * (ℓ / h * s + 1) / ℓ := by
          gcongr; exact (Nat.ceil_lt_add_one hp.le).le
      _ = s + h / ℓ := by field_simp
      _ ≤ s + M0 d h ^ (1 / d : ℝ) := by
          gcongr
          exact (div_le_self hh.le hℓ).trans (M0_pow hd hh h1).2.2.2
      _ = _ := by rw [hs]; ring

end E5

open E5

/-! ## 6. N8 -/

/-- **N8 (Lemma 3 and the variational principle).** -/
theorem n8 : N8 := by
  intro d hd ρ hρ ε r₀ hε hr
  refine ⟨1 / 8, by norm_num, fun δ hδ hδ1 A => ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set c : ℝ := 1 / (2 * (d + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 6 := by rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨c, hc0, fun R m ψ A₁ _ => ?_⟩
  -- the density
  have hin := hρ.inClass
  have hH1 : IsH1Density ρ := ⟨.of_forall fun x => (hρ.pos x).le, hin.geom.2⟩
  have hρi : Integrable ρ := by
    obtain ⟨ε', C, hε', hC, hu⟩ := hρ.upper
    have h1 : Integrable fun x : Pos d => (1 + ‖x‖) ^ (-(d + ε') : ℝ) :=
      integrable_one_add_norm (by simpa using hε')
    exact (h1.const_mul C).mono'
      hρ.smooth.continuous.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (hρ.pos x).le]; exact hu x)
  -- the constants
  obtain ⟨C₁, hC₁, B₁⟩ := tht_bound hd hρ
  set a : ℝ := |A 0| + |A 1| + 2 with ha
  have a2 : 2 ≤ a := by linarith [abs_nonneg (A 0), abs_nonneg (A 1)]
  have ap : 0 < a := by linarith
  have a0 : A 0 ≤ a := by linarith [le_abs_self (A 0), abs_nonneg (A 1)]
  set σ : ℝ := 1 / (a * (d + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσa : a * σ = 2 * c := by rw [hσ, hc]; field_simp
  set C₂ : ℝ := d * a ^ 5 * (2 * a) ^ (d + 2) with hC₂
  set C₄ : ℝ := a * (2 * a) ^ d with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set C₅ : ℝ := C₄ ^ (1 / d : ℝ) + 1 with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  set J₂ : ℝ := ∫ x : Pos d, (1 + ‖x‖)⁻¹ ^ (d + 2) with hJ₂
  have hJ₂0 : 0 ≤ J₂ := integral_nonneg fun x => by positivity
  set Js : ℝ := ∫ x : Pos d, (1 + ‖x‖) ^ (-(d + σ) : ℝ) with hJs
  have hJs0 : 0 ≤ Js := integral_nonneg fun x => by positivity
  set C₃ : ℝ := (2 * Real.pi) ^ 2 * d * C₅ ^ 2 * (C₄ * (1 + d : ℝ) ^ σ * Js) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set C₀ : ℝ := 3 * (C₁ * J₂) + C₂ * J₂ + C₃ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hlim : Tendsto (fun h : ℝ => C₀ * h ^ (c / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (c / 2) (.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul C₀
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h hsm (hh : 0 < h) hh1 ℓ f j F T c' V' e φ S G
  have h1 : h ≤ 1 := hh1.le
  have hℓ1 := T.side
  have hℓ : 0 < ℓ := by linarith
  have hM := M0_pos (d := d) hh
  have hq : 0 < h ^ d := pow_pos hh d
  have hQ := (isTiling_centredCell (d := d) hℓ).measurableSet
  have hf0 : ∀ x, 0 < f x := fun x => (T.pos x).1
  have hL0 : 0 < L0 d := Sphere.L0_pos d
  -- the potential
  have hu : ContDiff ℝ ∞ (pot d f h V') := by
    refine ((T.f_smooth.div_const _).rpow_const_of_ne fun x => ?_).add
      (contDiff_const.mul G.smooth)
    exact (div_pos (hf0 x) hL0).ne'
  have hup : Geom.Invariant (pot d f h V') (.periodic ℓ) := fun b x => by
    simp only [pot, T.f_per b x, G.per b x]
  -- the cut-off function
  have hθ := contDiff_tht hρ h
  have hr' : ℓ / 8 + ℓ / 8 < ℓ / 2 := by linarith
  have hθ0 : ∀ x : Pos d, ℓ / 8 + ℓ / 8 ≤ ‖x‖ → tht ρ h x = 0 := fun x hx =>
    tht_eq_zero hh (le_of_not_gt fun h2 => by
      have := T.inside x (by linarith)
      linarith)
  have hfρ : ∀ x, tht ρ h x ≠ 0 → f x = ρ x := fun x hx =>
    (T.eq x (le_of_not_ge fun h2 => hx (tht_eq_zero hh h2))).1
  have hcos : ∀ x, Real.cos (tht ρ h x) ≠ 0 → Mr ρ x < 2 * M0 d h := fun x hx =>
    lt_of_not_ge fun h2 => hx (cos_tht_eq_zero hh h2)
  have cb := fun x (hx : x ∈ centredCell d ℓ) (hz : Real.cos (tht ρ h x) ≠ 0) =>
    cell_bounds hd hδ hδ1 T hh h1 ha.ge hx (hcos x hz)
  obtain ⟨N, hN, N1, N2⟩ := exists_N (d := d) hd hℓ1 hh h1 hC₄0
  have hfN : ∀ x ∈ centredCell d ℓ, Real.cos (tht ρ h x) ≠ 0 → f x ≤ (h * N / ℓ) ^ d :=
    fun x hx hz => by
      refine ((cb x hx hz).1.trans (mul_le_of_le_one_right (by positivity) ?_)).trans N1
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg x]))
  -- the three error terms
  have i2 := integrable_br d
  have E₁ : ∫ x, Loc.gradSq (tht ρ h) x * ρ x ≤ C₁ * h * J₂ := by
    rw [hJ₂, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (gradSq_nonneg _ _)
      (hρ.pos x).le) (i2.const_mul _) (.of_forall fun x => (B₁ h hh h1 x).2)
  have E₂ : ∫ x in centredCell d ℓ, (2 * Loc.gradSq (tht ρ h) x * f x +
      Real.cos (tht ρ h x) ^ 2 * Loc.gradSq f x / (2 * f x)) ≤
        (2 * (C₁ * h) + C₂ * h ^ (1 / 4 : ℝ)) * J₂ := by
    rw [hJ₂, ← integral_const_mul]
    refine setIntegral_le_of hQ (fun x => ?_) (i2.const_mul _) (fun x => by positivity)
      fun x hx => ?_
    · have := gradSq_nonneg (tht ρ h) x
      have := gradSq_nonneg f x
      have := hf0 x
      positivity
    · rw [add_mul]
      refine add_le_add ?_ ?_
      · by_cases hz : Loc.gradSq (tht ρ h) x = 0
        · rw [hz]
          have : 0 ≤ 2 * (C₁ * h) * (1 + ‖x‖)⁻¹ ^ (d + 2) := by positivity
          simpa using this
        · obtain ⟨b1, b2⟩ := B₁ h hh h1 x
          rw [(T.eq x (b1 hz).le).1]
          linarith
      · by_cases hz : Real.cos (tht ρ h x) = 0
        · rw [hz]
          have : 0 ≤ C₂ * h ^ (1 / 4 : ℝ) * (1 + ‖x‖)⁻¹ ^ (d + 2) := by positivity
          simpa using this
        · rw [mul_div_assoc]
          refine (mul_le_of_le_one_left ?_ (Real.cos_sq_le_one _)).trans (cb x hx hz).2
          exact div_nonneg (gradSq_nonneg _ _) (by linarith [hf0 x])
  have E₃ : ∫ x in centredCell d ℓ, Real.cos (tht ρ h x) ^ 2 * f x ≤
      C₄ * M0 d h * ((1 + d : ℝ) ^ σ * h ^ (-(2 * c))) * Js := by
    rw [hJs, ← integral_const_mul]
    have i3 : Integrable fun x : Pos d => (1 + ‖x‖) ^ (-(d + σ) : ℝ) :=
      integrable_one_add_norm (by simpa using hσ0)
    refine setIntegral_le_of hQ (fun x => mul_nonneg (sq_nonneg _) (hf0 x).le) (i3.const_mul _)
      (fun x => by positivity) fun x hx => ?_
    by_cases hz : Real.cos (tht ρ h x) = 0
    · rw [hz]
      have : 0 ≤ C₄ * M0 d h * ((1 + d : ℝ) ^ σ * h ^ (-(2 * c))) *
        (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by positivity
      simpa using this
    · refine ((mul_le_of_le_one_left (hf0 x).le (Real.cos_sq_le_one _)).trans
        (cb x hx hz).1).trans ?_
      have b1 := br_le hℓ1 hh h1 T.side_le a0 hσ0 hx
      rw [hσa] at b1
      calc C₄ * M0 d h * (1 + ‖x‖)⁻¹ ^ d ≤ C₄ * M0 d h * ((1 + d : ℝ) ^ σ * h ^ (-(2 * c)) *
            (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by gcongr
        _ = _ := by ring
  -- the powers of `h`
  have P₁ : h ≤ h ^ (3 * c / 2) := by
    conv_lhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
  have P₂ : h ^ (1 / 4 : ℝ) ≤ h ^ (3 * c / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
  have P₃ : (M0 d h ^ (1 / d : ℝ)) ^ 2 * M0 d h * h ^ (-(2 * c)) ≤ h ^ 2 * h ^ (3 * c / 2) := by
    have e1 : (M0 d h ^ (1 / d : ℝ)) ^ 2 * M0 d h * h ^ (-(2 * c)) = h ^ 2 * h ^ (2 * c) := by
      rw [M0, ← Real.rpow_mul hh.le, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
        ← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_natCast h 2, ← Real.rpow_add hh]
      congr 1
      rw [hc]
      push_cast
      field_simp
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith))
      (sq_nonneg h)
  have P₄ : h ^ 2 * (C₀ * h ^ (3 * c / 2)) ≤ h ^ (2 + c) := by
    have e1 : h ^ (3 * c / 2) = h ^ (c / 2) * h ^ c := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have e2 : h ^ (2 + c) = h ^ 2 * h ^ c := by rw [Real.rpow_add hh, Real.rpow_two]
    rw [e1, e2, ← mul_assoc C₀]
    gcongr
    exact mul_le_of_le_one_left (by positivity) hsm.le
  -- the sum of the error terms
  have err : h ^ 2 * (∫ x, Loc.gradSq (tht ρ h) x * ρ x) +
      h ^ 2 * (∫ x in centredCell d ℓ, (2 * Loc.gradSq (tht ρ h) x * f x +
        Real.cos (tht ρ h x) ^ 2 * Loc.gradSq f x / (2 * f x))) +
      h ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2)) *
        ∫ x in centredCell d ℓ, Real.cos (tht ρ h x) ^ 2 * f x ≤ h ^ (2 + c) := by
    refine le_trans ?_ P₄
    have e1 : h ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2)) =
        (2 * Real.pi) ^ 2 * d * (h * N / ℓ) ^ 2 := by field_simp
    have b1 : h ^ 2 * (∫ x, Loc.gradSq (tht ρ h) x * ρ x) ≤
        h ^ 2 * (C₁ * h ^ (3 * c / 2) * J₂) := by
      gcongr
      exact E₁.trans (by gcongr)
    have b2 : h ^ 2 * (∫ x in centredCell d ℓ, (2 * Loc.gradSq (tht ρ h) x * f x +
        Real.cos (tht ρ h x) ^ 2 * Loc.gradSq f x / (2 * f x))) ≤
        h ^ 2 * ((2 * (C₁ * h ^ (3 * c / 2)) + C₂ * h ^ (3 * c / 2)) * J₂) := by
      gcongr
      exact E₂.trans (by gcongr)
    have b3 : h ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2)) *
        (∫ x in centredCell d ℓ, Real.cos (tht ρ h x) ^ 2 * f x) ≤
        C₃ * (h ^ 2 * h ^ (3 * c / 2)) := by
      have b4 : 0 ≤ ∫ x in centredCell d ℓ, Real.cos (tht ρ h x) ^ 2 * f x :=
        integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf0 x).le
      rw [e1]
      calc _ ≤ (2 * Real.pi) ^ 2 * d * (C₅ * M0 d h ^ (1 / d : ℝ)) ^ 2 *
            (C₄ * M0 d h * ((1 + d : ℝ) ^ σ * h ^ (-(2 * c))) * Js) := by gcongr
        _ = C₃ * ((M0 d h ^ (1 / d : ℝ)) ^ 2 * M0 d h * h ^ (-(2 * c))) := by rw [hC₃]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ _ := add_le_add (add_le_add b1 b2) b3
      _ = _ := by rw [hC₀]; ring
  -- a mixed state whose energy is almost minimal
  have hH1' : IsH1Density fun x => (h ^ d)⁻¹ * ρ x := hH1.const_mul (by positivity)
  obtain ⟨C, hC⟩ := Loc.exists_twoSidedWith hd
  have hfin := (hC _ hH1').1
  have hT : semiT .whole h ρ =
      h ^ (d + 2) * (kineticInf 1 fun x => (h ^ d)⁻¹ * ρ x).toReal := rfl
  rw [hT]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hq2 : 0 < h ^ (d + 2) := pow_pos hh _
  set η' : ℝ := η / h ^ (d + 2) with hη'
  have hη0 : 0 < η' := by positivity
  obtain ⟨γ, hγ, hγ2⟩ : ∃ γ, ∃ _ : Kinetic.Admissible (q := 1) γ fun x => (h ^ d)⁻¹ * ρ x,
      Kinetic.kinetic γ < kineticInf 1 (fun x => (h ^ d)⁻¹ * ρ x) + ENNReal.ofReal η' := by
    simpa only [kineticInf, iInf_lt_iff] using
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hη0).ne'
  have hsum : kineticInf 1 (fun x => (h ^ d)⁻¹ * ρ x) + ENNReal.ofReal η' ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
  obtain ⟨g, g1, g2, g3⟩ := hγ.exists_scalar_bessel le_rfl hH1'
  simp only [Nat.cast_one, inv_one, one_mul] at g2 g3
  have g4 : ∑' n, dirichlet (g n : Pos d → ℂ) ≠ ⊤ := by rw [g3]; exact ne_top_of_lt hγ2
  have key := ground_le hh G.eig hℓ hu hup G.neg G.nonpos T.f_smooth hf0 T.f_per
    (fun x => (hρ.pos x).le) hρi hr' hθ hθ0 hfρ hN hfN g1 g2 g4
  have g5 : (∑' n, dirichlet (g n : Pos d → ℂ)).toReal ≤
      (kineticInf 1 fun x => (h ^ d)⁻¹ * ρ x).toReal + η' := by
    rw [g3]
    have := ENNReal.toReal_mono hsum hγ2.le
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη0.le] at this
  have g6 := mul_le_mul_of_nonneg_left g5 hq2.le
  have g7 : h ^ (d + 2) * η' = η := by rw [hη']; field_simp
  rw [mul_add, g7] at g6
  linarith

end NextOrder.OneTheorem.Upper
