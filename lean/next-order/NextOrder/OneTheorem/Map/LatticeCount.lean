module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Stub.A1
public import NextOrder.OneTheorem.Stub.A3
public import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Plane waves with a weight on the torus (Lemma 3, the part outside the region `Ω`)

* `E5.exists_ext`: the periodic extension of a smooth function that vanishes outside a ball in the
  open cell;
* `E5.box`: the momenta `{0,…,N-1}^d`.  In `PROOF.md` it is a ball; a box has `N^d` elements, and
  no lattice points have to be counted;
* `E5.pw_energy`: `|∇(g e^{ipx})|² = |∇g|² + |p|² g²` for a real function `g`;
* `E5.pw_bessel`: Bessel's inequality for the functions `g e^{ipx}`;
* `E5.pw_form`: the sum of their energies, as an upper bound for a sum over eigenfunctions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ k : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

namespace E5

/-! ## 1. Periodic extension -/

theorem ball_subset_cell {r : ℝ} (hr : r < ℓ / 2) {x : Pos d} (hx : ‖x‖ ≤ r) :
    x ∈ centredCell d ℓ := fun i => by
  have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have h2 := abs_le.1 (h1.trans hx)
  constructor <;> linarith [h2.1, h2.2]

/-- Near a point of the centred cell the other translates of a small ball do not matter. -/
theorem le_norm_translate {r : ℝ} {x y : Pos d} (hx : x ∈ centredCell d ℓ)
    (hy : ‖y - x‖ < ℓ / 2 - r) {a : Fin d → ℤ} (ha : a ≠ 0) (hℓ : 0 < ℓ) :
    r ≤ ‖y + latt ℓ a‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h1 : |(y + latt ℓ a) i| ≤ ‖y + latt ℓ a‖ := by
    simpa using PiLp.norm_apply_le (y + latt ℓ a) i
  have h2 : |(y - x) i| ≤ ‖y - x‖ := by simpa using PiLp.norm_apply_le (y - x) i
  have e1 : (y + latt ℓ a) i = y i + ℓ * a i := rfl
  have e2 : (y - x) i = y i - x i := rfl
  rw [e1] at h1
  rw [e2] at h2
  have h3 : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h4 : ℓ ≤ |ℓ * a i| := by
    rw [abs_mul, abs_of_pos hℓ]; exact le_mul_of_one_le_right hℓ.le h3
  have h5 : |x i| ≤ ℓ / 2 := by
    have := hx i
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have h6 := abs_sub_abs_le_abs_sub (ℓ * a i) (-(y i))
  have h7 : ℓ * a i - -(y i) = y i + ℓ * a i := by ring
  have h8 := abs_sub_abs_le_abs_sub (y i) (x i)
  rw [h7, abs_neg] at h6
  linarith

/-- **The periodic extension** of a smooth function that vanishes for `|x| ≥ r`, `r < ℓ/2`.  It is
equal to the function in a neighbourhood of every point of the centred cell. -/
theorem exists_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hℓ : 0 < ℓ) {r : ℝ}
    (hr : r < ℓ / 2) {g : Pos d → E} (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, r ≤ ‖x‖ → g x = 0) :
    ∃ G : Pos d → E, ContDiff ℝ ∞ G ∧ Geom.Invariant G (.periodic ℓ) ∧
      ∀ x ∈ centredCell d ℓ, G =ᶠ[𝓝 x] g := by
  have hQ := isTiling_centredCell (d := d) hℓ
  refine ⟨fun x => ∑ᶠ a, g (x + latt ℓ a), ?_, fun b x => ?_, fun x hx => ?_⟩
  · rw [← contMDiff_iff_contDiff]
    have lf : LocallyFinite fun a => Function.support fun x => g (x + latt ℓ a) := fun x => by
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
        (hQ.finite (r + ‖x‖ + 1)).subset ?_⟩
      rintro a ⟨y, hy, hyx⟩
      have h1 : ‖y + latt ℓ a‖ < r := lt_of_not_ge fun h => hy (h0 _ h)
      have h2 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hyx
      have h3 : latt ℓ a = (y + latt ℓ a) - (y - x) - x := by abel
      change ‖latt ℓ a‖ ≤ _
      rw [h3]
      linarith [norm_sub_le ((y + latt ℓ a) - (y - x)) x, norm_sub_le (y + latt ℓ a) (y - x)]
    exact contMDiff_finsum (fun a => contMDiff_iff_contDiff.2
      (hg.comp (contDiff_id.add contDiff_const))) lf
  · refine Eq.trans (finsum_congr fun a => ?_)
      (finsum_comp_equiv (Equiv.addLeft b) (f := fun a => g (x + latt ℓ a)))
    change g (x + latt ℓ b + latt ℓ a) = g (x + latt ℓ (b + a))
    rw [map_add, add_assoc]
  · filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < ℓ / 2 - r)] with y hy
    rw [mem_ball_iff_norm] at hy
    have h1 := finsum_eq_single (fun a => g (y + latt ℓ a)) 0 fun a ha =>
      h0 _ (le_norm_translate hx hy ha hℓ)
    exact h1.trans (by simp)

/-! ## 2. The box of momenta -/

/-- The momenta `{0,…,N-1}^d`. -/
def box (d N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N

theorem card_box (d N : ℕ) : (box d N).card = N ^ d := by simp [box]

theorem nsq_nonneg (ℓ : ℝ) (p : Fin d → ℤ) : 0 ≤ nsq ℓ p := by unfold nsq; positivity

theorem nsq_le {N : ℕ} {p : Fin d → ℤ} (hp : p ∈ box d N) :
    nsq ℓ p ≤ (2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2) := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (Finset.sum_le_sum (g := fun _ => (N : ℝ) ^ 2) fun i _ => ?_).trans (by simp)
  have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hp i)
  have h2 : (0 : ℝ) ≤ p i := by exact_mod_cast h1.1
  have h3 : (p i : ℝ) ≤ N := by exact_mod_cast h1.2.le
  exact pow_le_pow_left₀ h2 h3 2

/-! ## 3. Plane waves with a real weight -/

/-- `|∇(g e^{ipx})|² = |∇g|² + |p|² g²`. -/
theorem pw_energy {g : Pos d → ℝ} (hg : ContDiff ℝ ∞ g) (p : Fin d → ℤ) (x : Pos d) :
    ∑ a, ‖fderiv ℝ (fun x => (g x : ℂ) * pw ℓ p x) x (eb a)‖ ^ 2 =
      ∑ a, pd a g x ^ 2 + nsq ℓ p * g x ^ 2 := by
  have h1 : HasFDerivAt (fun x => (g x : ℂ)) (ofRealCLM.comp (fderiv ℝ g x)) x :=
    ofRealCLM.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
  have h2 := h1.mul (A1.hasFDerivAt_pw ℓ p x)
  have h3 : ∀ a, ‖fderiv ℝ (fun x => (g x : ℂ) * pw ℓ p x) x (eb a)‖ ^ 2 =
      pd a g x ^ 2 + (2 * Real.pi / ℓ) ^ 2 * (p a : ℝ) ^ 2 * g x ^ 2 := fun a => by
    have h4 : fderiv ℝ (fun x => (g x : ℂ) * pw ℓ p x) x (eb a) =
        pw ℓ p x * ((pd a g x : ℝ) + (2 * Real.pi / ℓ * p a * g x : ℝ) * I) := by
      rw [show (fun x => (g x : ℂ) * pw ℓ p x) = (fun x => (g x : ℂ)) * pw ℓ p from rfl, h2.fderiv]
      simp only [add_apply, smul_apply, A1.lin_eb, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ofRealCLM_apply, pd]
      push_cast
      ring
    rw [h4, norm_mul, A1.norm_pw, one_mul, Complex.sq_norm, Complex.normSq_add_mul_I]
    ring
  simp only [h3, Finset.sum_add_distrib, nsq, Finset.mul_sum, Finset.sum_mul]

/-- **Bessel's inequality** for the functions `g e^{ipx}`, tested with one function. -/
theorem pw_bessel (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) {g : Pos d → ℝ} (hg : Continuous g)
    (P : Finset (Fin d → ℤ)) (i : ℕ) :
    ∑ p ∈ P, ‖ec ℓ φ (fun x => (g x : ℂ) * pw ℓ p x) i‖ ^ 2 ≤
      ℓ ^ d * ∫ x in tcell d ℓ, g x ^ 2 * ‖φ i x‖ ^ 2 := by
  have hc : Continuous fun x => (g x : ℂ) * φ i x :=
    (continuous_ofReal.comp hg).mul (hE.smooth i).continuous
  have h1 := fco_hasSum_sq hℓ (A3.memC hc ℓ)
  have hp : 0 < ℓ ^ d := pow_pos hℓ d
  have h2 : ∀ p, ‖ec ℓ φ (fun x => (g x : ℂ) * pw ℓ p x) i‖ ^ 2 =
      (ℓ ^ d) ^ 2 * ‖fco ℓ (fun x => (g x : ℂ) * φ i x) p‖ ^ 2 := fun p => by
    have h3 : ec ℓ φ (fun x => (g x : ℂ) * pw ℓ p x) i =
        conj (∫ x in tcell d ℓ, conj (pw ℓ p x) * ((g x : ℂ) * φ i x)) := by
      rw [ec, ← integral_conj]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [map_mul, conj_conj, conj_ofReal]
      ring
    rw [h3, fco, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul]
  simp only [h2, ← Finset.mul_sum]
  calc _ ≤ (ℓ ^ d) ^ 2 * ((ℓ ^ d)⁻¹ * ∫ x in tcell d ℓ, ‖(g x : ℂ) * φ i x‖ ^ 2) := by
        gcongr
        exact sum_le_hasSum P (fun _ _ => by positivity) h1
    _ = _ := by
        rw [sq, ← mul_assoc, mul_assoc (ℓ ^ d), mul_inv_cancel₀ hp.ne', mul_one]
        congr 1
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The value of the form is at least the sum over a finite set that contains all negative
eigenvalues. -/
theorem sum_le_form (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {S : Finset ℕ} (hS : ∀ i, e i < 0 → i ∈ S)
    {w : Pos d → ℂ} (hw : ContDiff ℝ 2 w) (hwp : Geom.Invariant w (.periodic ℓ)) :
    ∑ i ∈ S, e i * ‖ec ℓ φ w i‖ ^ 2 ≤ ∫ x in tcell d ℓ,
      (k ^ 2 * (∑ a, ‖fderiv ℝ w x (eb a)‖ ^ 2) - u x * ‖w x‖ ^ 2) :=
  sum_le_hasSum S (fun i hi => mul_nonneg (not_lt.1 fun h => hi (hS i h)) (by positivity))
    (hE.hasSum_form hℓ hu hup hw hwp)

/-- **The energies of the functions `g e^{ipx}`**, `p` in the box. -/
theorem pw_form (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {S : Finset ℕ} (hS : ∀ i, e i < 0 → i ∈ S)
    {g : Pos d → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : Geom.Invariant g (.periodic ℓ)) (N : ℕ) :
    ∑ i ∈ S, e i * ∑ p ∈ box d N, ‖ec ℓ φ (fun x => (g x : ℂ) * pw ℓ p x) i‖ ^ 2 ≤
      (N : ℝ) ^ d * (k ^ 2 * (∫ x in tcell d ℓ, ∑ a, pd a g x ^ 2) +
        k ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2)) * (∫ x in tcell d ℓ, g x ^ 2) -
        ∫ x in tcell d ℓ, u x * g x ^ 2) := by
  have cg := hg.continuous
  have cu := hu.continuous
  have cd : ∀ a, Continuous fun x => pd a g x := fun a =>
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : ∀ p, ContDiff ℝ 2 fun x => (g x : ℂ) * pw ℓ p x := fun p =>
    ((ofRealCLM.contDiff.comp hg).of_le (by simp)).mul (A1.contDiff_pw ℓ p (m := 2))
  have h2 : ∀ p, Geom.Invariant (fun x => (g x : ℂ) * pw ℓ p x) (.periodic ℓ) := fun p a x => by
    simp only [hgp a x, A1.per_pw hℓ p a x]
  have h3 : ∀ p ∈ box d N, ∑ i ∈ S, e i * ‖ec ℓ φ (fun x => (g x : ℂ) * pw ℓ p x) i‖ ^ 2 ≤
      k ^ 2 * (∫ x in tcell d ℓ, ∑ a, pd a g x ^ 2) +
        k ^ 2 * ((2 * Real.pi / ℓ) ^ 2 * (d * (N : ℝ) ^ 2)) * (∫ x in tcell d ℓ, g x ^ 2) -
        ∫ x in tcell d ℓ, u x * g x ^ 2 := fun p hp => by
    refine (sum_le_form hE hℓ hu hup hS (h1 p) (h2 p)).trans ?_
    have h4 : ∀ x, k ^ 2 * (∑ a, ‖fderiv ℝ (fun x => (g x : ℂ) * pw ℓ p x) x (eb a)‖ ^ 2) -
        u x * ‖(g x : ℂ) * pw ℓ p x‖ ^ 2 =
        k ^ 2 * (∑ a, pd a g x ^ 2) + k ^ 2 * nsq ℓ p * g x ^ 2 - u x * g x ^ 2 := fun x => by
      rw [pw_energy hg, norm_mul, A1.norm_pw, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp only [h4]
    rw [integral_sub (A3.intC (by fun_prop) ℓ) (A3.intC (by fun_prop) ℓ),
      integral_add (A3.intC (by fun_prop) ℓ) (A3.intC (by fun_prop) ℓ), integral_const_mul,
      integral_const_mul]
    have h5 : 0 ≤ ∫ x in tcell d ℓ, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h6 := nsq_le (ℓ := ℓ) hp
    gcongr
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_const, card_box, nsmul_eq_mul, Nat.cast_pow]

end E5

end NextOrder.OneTheorem.Upper
