module

public import NextOrder.OneTheorem.Map.LatticeCount
public import NextOrder.Fourth.Gauss.TestDensity
public import NextOrder.Locality.IMS
public import NextOrder.Sphere.Duality

/-!
# The energy of cut-off orbitals as a sum over the eigenfunctions of the torus

The function `χ g`, `χ ∈ C_c^∞` with support in a ball of the open cell, `g ∈ H¹(ℝ^d)`, is a
function on the torus; `⟨φ_i, χ g⟩ = ∫_{ℝ^d} conj φ_i χ g`.

* `E5.form_cpt`: `∑_{i ∈ S} e_i |⟨φ_i, w⟩|² ≤ k² ∫|∇w|² - ∫ u|w|²` for `w ∈ C_c^∞`, if the finite
  set `S` contains all negative eigenvalues;
* `E5.h1_approx_complex`: test functions are dense in the complex space `H¹`;
* `E5.form_H1`: the same inequality for `w = χ g`.  For a finite set `S` both sides are continuous
  in `H¹`, so Fatou's lemma is not needed;
* `E5.bessel_le`, `E5.bessel_form`: sums over a Bessel family `(g_n)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos IsWeakGradient IsBessel MemH1 dirichlet mulFn)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ k : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

namespace E5

/-! ## 1. Smooth functions with compact support -/

/-- The integral over the cell of the periodic extension. -/
theorem integral_cell_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hℓ : 0 < ℓ)
    {F F' : Pos d → E} (hF : Continuous F) (hp : Geom.Invariant F (.periodic ℓ))
    (h : ∀ x ∈ centredCell d ℓ, F x = F' x) (h0 : ∀ x, x ∉ centredCell d ℓ → F' x = 0) :
    ∫ x in tcell d ℓ, F x = ∫ x, F' x := by
  have hQ := isTiling_centredCell (d := d) hℓ
  rw [← A3.setIntegral_cell_eq hℓ hQ hF hp, setIntegral_congr_fun hQ.measurableSet h]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero h0

theorem hasCompactSupport_of {E : Type*} [Zero E] {r : ℝ} {w : Pos d → E}
    (h0 : ∀ x, r ≤ ‖x‖ → w x = 0) : HasCompactSupport w :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx => h0 x (by
    rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

theorem form_cpt (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {S : Finset ℕ} (hS : ∀ i, e i < 0 → i ∈ S) {r : ℝ}
    (hr : r < ℓ / 2) {w : Pos d → ℂ} (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, r ≤ ‖x‖ → w x = 0) :
    ∑ i ∈ S, e i * ‖∫ x, conj (φ i x) * w x‖ ^ 2 ≤
      k ^ 2 * (∑ a, ∫ x, ‖fderiv ℝ w x (eb a)‖ ^ 2) - ∫ x, u x * ‖w x‖ ^ 2 := by
  obtain ⟨G, h1, h2, h3⟩ := exists_ext hℓ hr hw h0
  have hc := hasCompactSupport_of h0
  have out : ∀ x, x ∉ centredCell d ℓ → r < ‖x‖ := fun x hx =>
    lt_of_not_ge fun h => hx (ball_subset_cell hr h)
  have out' : ∀ x, x ∉ centredCell d ℓ → fderiv ℝ w x = 0 := fun x hx => by
    have : w =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt (out x hx)] with y hy
      exact h0 y hy.le
    rw [this.fderiv_eq]; simp
  have cG := h1.continuous
  have cw := hw.continuous
  have cu := hu.continuous
  have cG' : ∀ a, Continuous fun x => fderiv ℝ G x (eb a) := fun a =>
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have cw' : ∀ a, Continuous fun x => fderiv ℝ w x (eb a) := fun a =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have key := sum_le_form hE hℓ hu hup hS (h1.of_le (by simp)) h2
  have e1 : ∀ i, ec ℓ φ G i = ∫ x, conj (φ i x) * w x := fun i => by
    refine integral_cell_ext hℓ ((continuous_conj.comp (hE.smooth i).continuous).mul cG)
      (fun a x => by simp only [hE.per i a x, h2 a x]) (fun x hx => ?_) fun x hx => ?_
    · rw [(h3 x hx).eq_of_nhds]
    · rw [h0 x (out x hx).le, mul_zero]
  have e2 : ∫ x in tcell d ℓ, (k ^ 2 * (∑ a, ‖fderiv ℝ G x (eb a)‖ ^ 2) - u x * ‖G x‖ ^ 2) =
      ∫ x, (k ^ 2 * (∑ a, ‖fderiv ℝ w x (eb a)‖ ^ 2) - u x * ‖w x‖ ^ 2) := by
    refine integral_cell_ext hℓ (by fun_prop) (fun a x => ?_) (fun x hx => ?_) fun x hx => ?_
    · have := fun b => A1.per_fderiv h2 (eb b) a x
      simp only at this
      simp only [this, h2 a x, hup a x]
    · rw [(h3 x hx).eq_of_nhds, (h3 x hx).fderiv_eq]
    · rw [h0 x (out x hx).le, out' x hx]; simp
  have i1 : ∀ a, Integrable fun x => ‖fderiv ℝ w x (eb a)‖ ^ 2 := fun a => by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hc.fderiv_apply ℝ (eb a)).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have i2 : Integrable fun x => u x * ‖w x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  simp only [e1, e2] at key
  rwa [integral_sub ((integrable_finsetSum _ fun a _ => i1 a).const_mul _) i2, integral_const_mul,
    integral_finsetSum _ fun a _ => i1 a] at key

/-! ## 2. Test functions are dense in the complex `H¹` -/

theorem h1_approx_complex {f : Pos d → ℂ} {G : Fin d → Pos d → ℂ} (hf : IsWeakGradient f G)
    {ε : ℝ} (hε : 0 < ε) : ∃ w : Pos d → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∫ x, ‖f x - w x‖ ^ 2 ≤ ε ∧ ∀ j, ∫ x, ‖G j x - fderiv ℝ w x (eb j)‖ ^ 2 ≤ ε := by
  have h1 := hf.comp_clm reCLM
  have h2 := hf.comp_clm imCLM
  obtain ⟨a, ⟨ha, hac⟩, a1, a2⟩ := Fourth.Gauss.h1_approx h1 (half_pos hε)
  obtain ⟨b, ⟨hb, hbc⟩, b1, b2⟩ := Fourth.Gauss.h1_approx h2 (half_pos hε)
  have wa := Kinetic.isWeakGradient_of_contDiff ha hac
  have wb := Kinetic.isWeakGradient_of_contDiff hb hbc
  have hca : HasCompactSupport fun x => (a x : ℂ) := hac.comp_left ofReal_zero
  have hcb : HasCompactSupport fun x => (b x : ℂ) * I := (hbc.comp_left ofReal_zero).mul_right
  have hw : ContDiff ℝ ∞ fun x => (a x : ℂ) + (b x : ℂ) * I :=
    (ofRealCLM.contDiff.comp ha).add ((ofRealCLM.contDiff.comp hb).mul contDiff_const)
  have hd : ∀ j x, fderiv ℝ (fun x => (a x : ℂ) + (b x : ℂ) * I) x (eb j) =
      (fderiv ℝ a x (eb j) : ℂ) + (fderiv ℝ b x (eb j) : ℂ) * I := fun j x => by
    have e1 : HasFDerivAt (fun x => (a x : ℂ)) (ofRealCLM.comp (fderiv ℝ a x)) x :=
      ofRealCLM.hasFDerivAt.comp x (ha.differentiable (by simp) x).hasFDerivAt
    have e2 : HasFDerivAt (fun x => (b x : ℂ)) (ofRealCLM.comp (fderiv ℝ b x)) x :=
      ofRealCLM.hasFDerivAt.comp x (hb.differentiable (by simp) x).hasFDerivAt
    have e3 : HasFDerivAt (fun x => (a x : ℂ) + (b x : ℂ) * I) _ x := e1.add (e2.mul_const I)
    rw [e3.fderiv]
    simp [mul_comm I]
  have key : ∀ {z : Pos d → ℂ} {p q : Pos d → ℝ}, MemLp (fun x => reCLM (z x)) 2 volume →
      MemLp (fun x => imCLM (z x)) 2 volume → MemLp p 2 volume → MemLp q 2 volume →
      ∫ x, ‖z x - ((p x : ℂ) + (q x : ℂ) * I)‖ ^ 2 =
        (∫ x, (reCLM (z x) - p x) ^ 2) + ∫ x, (imCLM (z x) - q x) ^ 2 := fun h1 h2 h3 h4 => by
    have i1 := (h1.sub h3).integrable_sq
    have i2 := (h2.sub h4).integrable_sq
    simp only [Pi.sub_apply] at i1 i2
    rw [← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re,
      mul_im, ofReal_re, ofReal_im, I_re, I_im, reCLM_apply, imCLM_apply]
    ring
  refine ⟨fun x => (a x : ℂ) + (b x : ℂ) * I, hw, hca.add hcb, ?_, fun j => ?_⟩
  · rw [key h1.memLp h2.memLp wa.memLp wb.memLp]
    linarith
  · simp only [hd]
    rw [key (h1.memLp_grad j) (h2.memLp_grad j) (wa.memLp_grad j) (wb.memLp_grad j)]
    have a3 := Finset.single_le_sum (f := fun j => ∫ x, (reCLM (G j x) -
      fderiv ℝ a x (EuclideanSpace.single j 1)) ^ 2)
      (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ j)
    have b3 := Finset.single_le_sum (f := fun j => ∫ x, (imCLM (G j x) -
      fderiv ℝ b x (EuclideanSpace.single j 1)) ^ 2)
      (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ j)
    linarith

/-! ## 3. Functions in `H¹` -/

/-- An inequality between continuous quadratic forms holds on the closure of a set on which it
holds. -/
theorem closure_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Finset ℕ}
    (e : ℕ → ℝ) (c : ℝ) (b : ℕ → H) (M A : H →L[ℂ] H) (D : Fin d → H →L[ℂ] H)
    {Y : Set (H × (Fin d → H))} (hY : ∀ q ∈ Y, ∑ i ∈ S, e i * ‖⟪b i, q.1⟫_ℂ‖ ^ 2 ≤
      c * (∑ j, ‖M (q.2 j) + D j q.1‖ ^ 2) - (⟪A q.1, q.1⟫_ℂ).re) {q : H × (Fin d → H)}
    (hq : q ∈ closure Y) : ∑ i ∈ S, e i * ‖⟪b i, q.1⟫_ℂ‖ ^ 2 ≤
      c * (∑ j, ‖M (q.2 j) + D j q.1‖ ^ 2) - (⟪A q.1, q.1⟫_ℂ).re := by
  have h1 : Continuous fun q : H × (Fin d → H) => ∑ i ∈ S, e i * ‖⟪b i, q.1⟫_ℂ‖ ^ 2 := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (continuous_const.inner continuous_fst).norm.pow 2
  have h2 : Continuous fun q : H × (Fin d → H) =>
      c * (∑ j, ‖M (q.2 j) + D j q.1‖ ^ 2) - (⟪A q.1, q.1⟫_ℂ).re := by
    refine (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)).sub ?_
    · exact ((M.continuous.comp ((continuous_apply j).comp continuous_snd)).add
        ((D j).continuous.comp continuous_fst)).norm.pow 2
    · exact continuous_re.comp ((A.continuous.comp continuous_fst).inner continuous_fst)
  exact closure_minimal (t := {q | _}) hY (isClosed_le h1 h2) hq

section Cut

variable {r : ℝ} {χ : Pos d → ℝ}

theorem bdd_of_cpt {E : Type*} [NormedAddCommGroup E] {w : Pos d → E} (hw : Continuous w)
    (hc : HasCompactSupport w) : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C := hw.bounded_above_of_compact_support hc

theorem memTop {w : Pos d → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    MemLp (fun x => (w x : ℂ)) ∞ (volume : Measure (Pos d)) := by
  obtain ⟨C, hC⟩ := bdd_of_cpt hw hc
  exact Kinetic.memLp_top_ofReal hw.measurable hC

/-- The functions `χ φ_i` are in `L²(ℝ^d)`. -/
theorem memLp_cut (hE : Eig ℓ k u e φ) (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x, r ≤ ‖x‖ → χ x = 0) (i : ℕ) :
    MemLp (fun x => (χ x : ℂ) * φ i x) 2 volume := by
  refine Continuous.memLp_of_hasCompactSupport
    ((continuous_ofReal.comp hχ.continuous).mul (hE.smooth i).continuous) ?_
  exact ((hasCompactSupport_of h0).comp_left ofReal_zero).mul_right

theorem inner_cut (hE : Eig ℓ k u e φ) (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x, r ≤ ‖x‖ → χ x = 0) (i : ℕ)
    {f : L2 d} {w : Pos d → ℂ} (hf : f =ᵐ[volume] w) :
    ⟪(memLp_cut hE hχ h0 i).toLp, f⟫_ℂ = ∫ x, conj (φ i x) * ((χ x : ℂ) * w x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cut hE hχ h0 i).coeFn_toLp, hf] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, map_mul, conj_ofReal]
  ring

theorem norm_sq_L2 {f : L2 d} {w : Pos d → ℂ} (hf : f =ᵐ[volume] w) :
    ‖f‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 := by
  rw [Kinetic.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [hx]

/-- The two sides of the inequality in terms of vectors of `L²(ℝ^d)`. -/
theorem value (hu : Continuous u) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {f : L2 d} {F : Fin d → L2 d} {w : Pos d → ℂ} {W : Fin d → Pos d → ℂ}
    (hf : f =ᵐ[volume] w) (hF : ∀ j, F j =ᵐ[volume] W j) :
    k ^ 2 * (∑ j, ‖mulFn (fun x => (χ x : ℂ)) (F j) +
        mulFn (fun x => (pd j χ x : ℂ)) f‖ ^ 2) -
      (⟪mulFn (fun x => ((u x * χ x ^ 2 : ℝ) : ℂ)) f, f⟫_ℂ).re =
    k ^ 2 * (∑ j, ∫ x, ‖(χ x : ℂ) * W j x + (pd j χ x : ℂ) * w x‖ ^ 2) -
      ∫ x, u x * ‖(χ x : ℂ) * w x‖ ^ 2 := by
  have cχ := hχ.continuous
  have m1 := memTop cχ hc
  have m2 : ∀ j, MemLp (fun x => (pd j χ x : ℂ)) ∞ (volume : Measure (Pos d)) := fun j =>
    memTop ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (eb j))
  have m3 : MemLp (fun x => ((u x * χ x ^ 2 : ℝ) : ℂ)) ∞ (volume : Measure (Pos d)) :=
    memTop (by fun_prop) (hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => norm_sq_L2 ?_
    filter_upwards [Lp.coeFn_add (mulFn (fun x => (χ x : ℂ)) (F j))
      (mulFn (fun x => (pd j χ x : ℂ)) f), Kinetic.mulFn_ae m1 (F j), Kinetic.mulFn_ae (m2 j) f,
      hf, hF j] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5, smul_eq_mul, smul_eq_mul]
  · rw [L2.inner_def]
    have e1 : ∫ x, ⟪(mulFn (fun x => ((u x * χ x ^ 2 : ℝ) : ℂ)) f : L2 d) x, f x⟫_ℂ =
        ∫ x, ((u x * ‖(χ x : ℂ) * w x‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [Kinetic.mulFn_ae m3 f, hf] with x h1 h2
      rw [h1, h2, smul_eq_mul, RCLike.inner_apply, map_mul, conj_ofReal, mul_left_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ← ofReal_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1; ring
    rw [e1, integral_complex_ofReal, ofReal_re]

/-- **The form of `K = -k²Δ - u` for `χ g`**, `g ∈ H¹(ℝ^d)`. -/
theorem form_H1 (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {S : Finset ℕ} (hS : ∀ i, e i < 0 → i ∈ S)
    (hr : r < ℓ / 2) (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x, r ≤ ‖x‖ → χ x = 0) {g : L2 d}
    {G : Fin d → Pos d → ℂ} (hg : IsWeakGradient (g : Pos d → ℂ) G) :
    ∑ i ∈ S, e i * ‖∫ x, conj (φ i x) * ((χ x : ℂ) * g x)‖ ^ 2 ≤
      k ^ 2 * (∑ j, ∫ x, ‖(χ x : ℂ) * G j x + (pd j χ x : ℂ) * g x‖ ^ 2) -
        ∫ x, u x * ‖(χ x : ℂ) * g x‖ ^ 2 := by
  have hc := hasCompactSupport_of h0
  let Gv : Fin d → L2 d := fun j => (hg.memLp_grad j).toLp
  have hGv : ∀ j : Fin d, Gv j =ᵐ[volume] G j := fun j => (hg.memLp_grad j).coeFn_toLp
  let b : ℕ → L2 d := fun i => (memLp_cut hE hχ h0 i).toLp
  -- the pairs `(w, ∇w)` of test functions
  let Y : Set (L2 d × (Fin d → L2 d)) := {q | ∃ w : Pos d → ℂ, ContDiff ℝ ∞ w ∧
    q.1 =ᵐ[volume] w ∧ ∀ j, q.2 j =ᵐ[volume] fun x => fderiv ℝ w x (eb j)}
  have hY : ∀ q ∈ Y, ∑ i ∈ S, e i * ‖⟪b i, q.1⟫_ℂ‖ ^ 2 ≤
      k ^ 2 * (∑ j, ‖mulFn (fun x => (χ x : ℂ)) (q.2 j) +
        mulFn (fun x => (pd j χ x : ℂ)) q.1‖ ^ 2) -
      (⟪mulFn (fun x => ((u x * χ x ^ 2 : ℝ) : ℂ)) q.1, q.1⟫_ℂ).re := by
    rintro q ⟨w, hw, hq1, hq2⟩
    rw [value hu.continuous hχ hc hq1 hq2]
    simp only [b, inner_cut hE hχ h0 _ hq1]
    have h1 := form_cpt hE hℓ hu hup hS hr (w := fun x => (χ x : ℂ) * w x)
      ((ofRealCLM.contDiff.comp hχ).mul hw) fun x hx => by simp [h0 x hx]
    have h2 : ∀ j x, fderiv ℝ (fun x => (χ x : ℂ) * w x) x (eb j) =
        (χ x : ℂ) * fderiv ℝ w x (eb j) + (pd j χ x : ℂ) * w x := fun j x => by
      have e1 : HasFDerivAt (fun x => (χ x : ℂ)) (ofRealCLM.comp (fderiv ℝ χ x)) x :=
        ofRealCLM.hasFDerivAt.comp x (hχ.differentiable (by simp) x).hasFDerivAt
      have e2 := e1.mul (hw.differentiable (by simp) x).hasFDerivAt
      rw [show (fun x => (χ x : ℂ) * w x) = (fun x => (χ x : ℂ)) * w from rfl, e2.fderiv]
      simp [pd, mul_comm (w x)]
    simp only [h2] at h1
    exact h1
  have hq : ((g, Gv) : L2 d × (Fin d → L2 d)) ∈ closure Y := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨w, w1, w2, w3, w4⟩ := h1_approx_complex hg (by positivity : 0 < (ε / 2) ^ 2)
    have wg := Kinetic.isWeakGradient_of_contDiff w1 w2
    let wL : L2 d := wg.memLp.toLp
    let WL : Fin d → L2 d := fun j => (wg.memLp_grad j).toLp
    have a1 : wL =ᵐ[volume] w := wg.memLp.coeFn_toLp
    have a2 : ∀ j, WL j =ᵐ[volume] fun x => fderiv ℝ w x (eb j) := fun j =>
      (wg.memLp_grad j).coeFn_toLp
    have dist_le : ∀ {f₁ f₂ : L2 d} {v₁ v₂ : Pos d → ℂ}, f₁ =ᵐ[volume] v₁ → f₂ =ᵐ[volume] v₂ →
        ∫ x, ‖v₁ x - v₂ x‖ ^ 2 ≤ (ε / 2) ^ 2 → dist f₁ f₂ < ε := fun {f₁ f₂ _ _} h1 h2 h3 => by
      have h4 := norm_sq_L2 ((Lp.coeFn_sub f₁ f₂).trans (h1.sub h2))
      simp only [Pi.sub_apply] at h4
      rw [← h4] at h3
      rw [dist_eq_norm]
      linarith [abs_le_of_sq_le_sq' h3 (by positivity)]
    refine ⟨(wL, WL), ⟨w, w1, a1, a2⟩, max_lt ?_ ?_⟩
    · exact dist_le (Filter.EventuallyEq.refl _ _) a1 w3
    · exact (dist_pi_lt_iff hε).2 fun j => dist_le (hGv j) (a2 j) (w4 j)
  have h1 := closure_form e (k ^ 2) b (mulFn fun x => (χ x : ℂ))
    (mulFn fun x => ((u x * χ x ^ 2 : ℝ) : ℂ)) (fun j => mulFn fun x => (pd j χ x : ℂ)) hY hq
  simp only at h1
  rw [value hu.continuous hχ hc (Filter.EventuallyEq.refl _ _) hGv] at h1
  simpa only [b, inner_cut hE hχ h0 _ (Filter.EventuallyEq.refl _ (g : Pos d → ℂ))] using h1

/-! ## 4. Bessel families -/

/-- `∑_n |⟨φ_i, χ g_n⟩|² ≤ ∫ χ² |φ_i|²` for a Bessel family `(g_n)`. -/
theorem bessel_le (hE : Eig ℓ k u e φ) (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x, r ≤ ‖x‖ → χ x = 0)
    {g : ℕ → L2 d} (hg : IsBessel g) (i : ℕ) :
    Summable (fun n => ‖∫ x, conj (φ i x) * ((χ x : ℂ) * g n x)‖ ^ 2) ∧
      ∑' n, ‖∫ x, conj (φ i x) * ((χ x : ℂ) * g n x)‖ ^ 2 ≤ ∫ x, χ x ^ 2 * ‖φ i x‖ ^ 2 := by
  have h1 : ∀ n, ‖⟪g n, (memLp_cut hE hχ h0 i).toLp⟫_ℂ‖ ^ 2 =
      ‖∫ x, conj (φ i x) * ((χ x : ℂ) * g n x)‖ ^ 2 := fun n => by
    rw [norm_inner_symm, inner_cut hE hχ h0 i (Filter.EventuallyEq.refl _ (g n : Pos d → ℂ))]
  have h2 := hg.summable (memLp_cut hE hχ h0 i).toLp
  have h3 := h2.tsum_le_of_sum_le fun s => hg.sum_le s (memLp_cut hE hχ h0 i).toLp
  simp only [h1] at h2 h3
  refine ⟨h2, h3.trans_eq ?_⟩
  rw [norm_sq_L2 (memLp_cut hE hχ h0 i).coeFn_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The energies of the functions `χ g_n`** for a Bessel family `(g_n)` with the density `σ`. -/
theorem bessel_form (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {S : Finset ℕ} (hS : ∀ i, e i < 0 → i ∈ S)
    (hr : r < ℓ / 2) (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x, r ≤ ‖x‖ → χ x = 0)
    {g : ℕ → L2 d} (hg : IsBessel g) {σ : Pos d → ℝ} (hσ0 : ∀ x, 0 ≤ σ x) (hσi : Integrable σ)
    (hσ : ∀ᵐ x, ∑' n, ‖g n x‖ₑ ^ 2 = ENNReal.ofReal (σ x)) (hH : ∀ n, MemH1 (g n : Pos d → ℂ))
    (hfin : ∑' n, dirichlet (Loc.mulR χ (g n)) ≠ ⊤) :
    ∑ i ∈ S, e i * ∑' n, ‖∫ x, conj (φ i x) * ((χ x : ℂ) * g n x)‖ ^ 2 ≤
      k ^ 2 * (∑' n, dirichlet (Loc.mulR χ (g n))).toReal - ∫ x, u x * χ x ^ 2 * σ x := by
  have hc := hasCompactSupport_of h0
  choose G hG using hH
  obtain ⟨C, hC⟩ := bdd_of_cpt hχ.continuous hc
  have hd : ∀ j, ∃ C : ℝ, ∀ x, |pd j χ x| ≤ C := fun j => bdd_of_cpt
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (eb j))
  choose C' hC' using hd
  have hw : ∀ n, IsWeakGradient (Loc.mulR χ (g n))
      fun j x => (χ x : ℂ) * G n j x + (pd j χ x : ℂ) * g n x := fun n =>
    Loc.isWeakGradient_mulR hχ (c := C) (c' := ∑ j, |C' j|) hC (fun j x => (hC' j x).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C' j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))) (hG n)
  -- the energy as a real number
  have h1 : ∀ n, (dirichlet (Loc.mulR χ (g n))).toReal =
      ∑ j, ∫ x, ‖(χ x : ℂ) * G n j x + (pd j χ x : ℂ) * g n x‖ ^ 2 := fun n => by
    rw [Kinetic.dirichlet_eq (hw n), ENNReal.toReal_sum fun j _ =>
      (Kinetic.lintegral_sq_lt_top ((hw n).memLp_grad j)).ne]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Sphere.lintegral_enorm_sq_eq ((hw n).memLp_grad j),
      ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]
  have h2 : HasSum (fun n => (dirichlet (Loc.mulR χ (g n))).toReal)
      (∑' n, dirichlet (Loc.mulR χ (g n))).toReal := by
    rw [ENNReal.tsum_toReal_eq fun n => ne_top_of_tsum_ne_top hfin n]
    exact (ENNReal.summable_toReal hfin).hasSum
  -- the potential energy
  have h3 : HasSum (fun n => ∫ x, u x * ‖(χ x : ℂ) * g n x‖ ^ 2) (∫ x, u x * χ x ^ 2 * σ x) := by
    have cc : Continuous fun x => u x * χ x ^ 2 := hu.continuous.mul (hχ.continuous.pow 2)
    obtain ⟨B, hB⟩ := bdd_of_cpt cc (hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left
    have h4 := Kinetic.hasSum_integral_mul_norm_sq (hσ.mono fun x hx =>
      (Kinetic.tsum_enorm_sq_eq_ofReal_iff (hσ0 x)).1 hx) hσi cc.aestronglyMeasurable hB
    simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc] using h4
  have h5 : HasSum (fun n => ∑ i ∈ S, e i * ‖∫ x, conj (φ i x) * ((χ x : ℂ) * g n x)‖ ^ 2)
      (∑ i ∈ S, e i * ∑' n, ‖∫ x, conj (φ i x) * ((χ x : ℂ) * g n x)‖ ^ 2) :=
    hasSum_sum fun i _ => (bessel_le hE hχ h0 hg i).1.hasSum.mul_left (e i)
  refine hasSum_le (fun n => ?_) h5 ((h2.mul_left (k ^ 2)).sub h3)
  simp only [h1]
  exact form_H1 hE hℓ hu hup hS hr hχ h0 (hG n)

end Cut

end E5

end NextOrder.OneTheorem.Upper
