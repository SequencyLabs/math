/-
The finite real vector field of a density matrix.
-/
module

public import Determinant.Energy.Basic
public import Kinetic.Sanity.Operators

/-!
# From a density matrix to a finite real vector field

Let `ψ_i ∈ L²(ℝ^d; ℂ¹)` be orthonormal, `0 ≤ w_i ≤ θ` with `∑ w_i < ∞`, and `F_i = √(w_i) ψ_i` with
`∑ |F_i|² = ρ`.  The field `field ψ w ρ m` has the components `Re F_i`, `Im F_i` for `i < m` and
`tail = (∑_{i ≥ m} |F_i|²)^{1/2}`.

* `norm_field`: its length is `√ρ`;
* `sum_diffSq_field_le`: its energy is at most `∑ w_i ∫ |∇ψ_i|²`;
* `integral_inner_field_sq_le`: its Gram form is at most `θ + τ` if `∑_{i ≥ m} w_i ≤ τ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
open Kinetic.Textbook

namespace Determinant

/-- The norm in `ℓ²` is a contraction. -/
theorem sq_sqrt_tsum_sub_le {a b : ℕ → ℂ} (ha : Summable fun i => ‖a i‖ ^ 2)
    (hb : Summable fun i => ‖b i‖ ^ 2) :
    (Summable fun i => ‖a i - b i‖ ^ 2) ∧
      (√(∑' i, ‖a i‖ ^ 2) - √(∑' i, ‖b i‖ ^ 2)) ^ 2 ≤ ∑' i, ‖a i - b i‖ ^ 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let A : lp (fun _ : ℕ => ℂ) 2 := ⟨a, memℓp_gen (by simpa using ha)⟩
  let B : lp (fun _ : ℕ => ℂ) 2 := ⟨b, memℓp_gen (by simpa using hb)⟩
  have hs (f : lp (fun _ : ℕ => ℂ) 2) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
    simpa using lp.hasSum_norm h2 f
  have hA : √(∑' i, ‖a i‖ ^ 2) = ‖A‖ := by
    have h : ∑' i, ‖a i‖ ^ 2 = ‖A‖ ^ 2 := (hs A).tsum_eq
    rw [h, Real.sqrt_sq (norm_nonneg _)]
  have hB : √(∑' i, ‖b i‖ ^ 2) = ‖B‖ := by
    have h : ∑' i, ‖b i‖ ^ 2 = ‖B‖ ^ 2 := (hs B).tsum_eq
    rw [h, Real.sqrt_sq (norm_nonneg _)]
  have hAB : HasSum (fun i => ‖a i - b i‖ ^ 2) (‖A - B‖ ^ 2) := hs (A - B)
  refine ⟨hAB.summable, ?_⟩
  rw [hA, hB, hAB.tsum_eq, ← sq_abs (‖A‖ - ‖B‖)]
  gcongr
  exact abs_norm_sub_norm_le A B

variable {d : ℕ}

/-- The function `F_i = √(w_i) ψ_i` with values in `ℂ`. -/
def orb (ψ : ℕ → Lp (Cq 1) 2 (volume : Measure (Rd d))) (w : ℕ → ℝ) (i : ℕ) (x : Rd d) : ℂ :=
  (√(w i) : ℂ) * ψ i x 0

/-- `(∑_{i ≥ m} |F_i|²)^{1/2}`, written as `(ρ - ∑_{i < m} |F_i|²)^{1/2}`. -/
def tail (ψ : ℕ → Lp (Cq 1) 2 (volume : Measure (Rd d))) (w : ℕ → ℝ) (ρ : Rd d → ℝ) (m : ℕ)
    (x : Rd d) : ℝ :=
  √(ρ x - ∑ i ∈ Finset.range m, ‖orb ψ w i x‖ ^ 2)

/-- The real vector field with components `Re F_i`, `Im F_i` (`i < m`) and `tail`. -/
def field (ψ : ℕ → Lp (Cq 1) 2 (volume : Measure (Rd d))) (w : ℕ → ℝ) (ρ : Rd d → ℝ) (m : ℕ)
    (x : Rd d) : EuclideanSpace ℝ ((Fin m ⊕ Fin m) ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim (Sum.elim (fun i => (orb ψ w i x).re) fun i => (orb ψ w i x).im)
    fun _ => tail ψ w ρ m x)

variable {ψ : ℕ → Lp (Cq 1) 2 (volume : Measure (Rd d))} {w : ℕ → ℝ} {ρ : Rd d → ℝ}

/-- The norm of a vector of `ℂ¹`. -/
theorem norm_cq_one (v : Cq 1) : ‖v 0‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

/-- `|F_i(x) - F_i(y)|² = w_i |ψ_i(x) - ψ_i(y)|²`. -/
theorem norm_orb_sub_sq (hw : ∀ i, 0 ≤ w i) (i : ℕ) (x y : Rd d) :
    ‖orb ψ w i x - orb ψ w i y‖ ^ 2 = w i * ‖ψ i x - ψ i y‖ ^ 2 := by
  rw [orb, orb, ← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hw i), ← norm_cq_one, PiLp.sub_apply]

/-- `|F_i(x)|² = w_i |ψ_i(x)|²`. -/
theorem norm_orb_sq (hw : ∀ i, 0 ≤ w i) (i : ℕ) (x : Rd d) :
    ‖orb ψ w i x‖ ^ 2 = w i * ‖ψ i x‖ ^ 2 := by
  rw [orb, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i),
    norm_cq_one]

/-- `F_i ∈ L²`. -/
theorem memLp_orb (ψ : ℕ → Lp (Cq 1) 2 (volume : Measure (Rd d))) (w : ℕ → ℝ) (i : ℕ) :
    MemLp (orb ψ w i) 2 volume :=
  ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).comp_memLp' (Lp.memLp (ψ i))).const_mul _

/-- `∫ |F_i|² = w_i`. -/
theorem lintegral_orb (hψ : Orthonormal ℂ ψ) (hw : ∀ i, 0 ≤ w i) (i : ℕ) :
    ∫⁻ x, ‖orb ψ w i x‖ₑ ^ 2 = ENNReal.ofReal (w i) := by
  have h1 : ∫⁻ x, ‖ψ i x‖ₑ ^ 2 = 1 := by
    rw [← Kinetic.enorm_sq_eq_lintegral, ← ofReal_norm, hψ.norm_eq_one]; simp
  rw [← mul_one (ENNReal.ofReal (w i)), ← h1, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun x => ?_
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul (hw i), norm_orb_sq hw]

/-- The difference quotients of `F_i`. -/
theorem sum_diffSq_orb_le (hw : ∀ i, 0 ≤ w i) (i : ℕ) (t : ℝ) :
    ∑ j, Kinetic.diffSq (orb ψ w i) (t • ev j) ≤
      ‖t‖ₑ ^ 2 * (ENNReal.ofReal (w i) * dirichlet (ψ i)) := by
  have h1 (z : Rd d) : Kinetic.diffSq (orb ψ w i) z =
      ENNReal.ofReal (w i) * Kinetic.diffSq (ψ i) z := by
    unfold Kinetic.diffSq
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun x => ?_
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_mul (hw i), norm_orb_sub_sq hw]
  simp_rw [h1]
  rw [← Finset.mul_sum, dirichlet_eq (Lp.memLp (ψ i)), mul_left_comm]
  gcongr
  exact Kinetic.sum_diffSq_le_dirichlet _ t

/-! ## Pointwise identities -/

/-- `∑_{i < m} |z_i|²` as a sum of squares of real and imaginary parts, plus one square. -/
theorem norm_toLp_sum_sq (m : ℕ) (z : Fin m → ℂ) (s : ℝ) :
    ‖(WithLp.toLp 2 (Sum.elim (Sum.elim (fun i => (z i).re) fun i => (z i).im) fun _ => s) :
      EuclideanSpace ℝ ((Fin m ⊕ Fin m) ⊕ Unit))‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs, Finset.univ_unique,
    Finset.sum_singleton]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- `tail² = ∑_{i ≥ m} |F_i|²` at the points where `∑ |F_i|² = ρ`. -/
theorem tail_eq {x : Rd d} (hx : HasSum (fun i => ‖orb ψ w i x‖ ^ 2) (ρ x)) (m : ℕ) :
    tail ψ w ρ m x = √(∑' i, ‖orb ψ w (i + m) x‖ ^ 2) := by
  rw [tail, ← hx.tsum_eq, ← hx.summable.sum_add_tsum_nat_add m, add_sub_cancel_left]

/-- The length of the field is `√ρ`. -/
theorem norm_field {x : Rd d} (hx : HasSum (fun i => ‖orb ψ w i x‖ ^ 2) (ρ x)) (m : ℕ) :
    ‖field ψ w ρ m x‖ = √(ρ x) := by
  rw [← Real.sqrt_sq (norm_nonneg (field ψ w ρ m x)), field, norm_toLp_sum_sq, tail_eq hx,
    Real.sq_sqrt (tsum_nonneg fun i => by positivity),
    Fin.sum_univ_eq_sum_range (fun i => ‖orb ψ w i x‖ ^ 2) m,
    hx.summable.sum_add_tsum_nat_add m, hx.tsum_eq]

/-- `|field(x) - field(y)|² ≤ ∑ |F_i(x) - F_i(y)|²`. -/
theorem enorm_field_sub_sq_le {x y : Rd d} (hx : HasSum (fun i => ‖orb ψ w i x‖ ^ 2) (ρ x))
    (hy : HasSum (fun i => ‖orb ψ w i y‖ ^ 2) (ρ y)) (m : ℕ) :
    ‖field ψ w ρ m x - field ψ w ρ m y‖ₑ ^ 2 ≤ ∑' i, ‖orb ψ w i x - orb ψ w i y‖ₑ ^ 2 := by
  obtain ⟨hs, -⟩ := sq_sqrt_tsum_sub_le hx.summable hy.summable
  obtain ⟨-, ht⟩ := sq_sqrt_tsum_sub_le ((summable_nat_add_iff m).2 hx.summable)
    ((summable_nat_add_iff m).2 hy.summable)
  rw [← tail_eq hx, ← tail_eq hy] at ht
  have e : field ψ w ρ m x - field ψ w ρ m y = WithLp.toLp 2 (Sum.elim (Sum.elim
      (fun i : Fin m => (orb ψ w i x - orb ψ w i y).re)
        fun i : Fin m => (orb ψ w i x - orb ψ w i y).im)
        fun _ : Unit => tail ψ w ρ m x - tail ψ w ρ m y) := by
    ext i
    rcases i with (i | i) | i <;> simp [field]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs, e, norm_toLp_sum_sq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hs.sum_add_tsum_nat_add m,
    Fin.sum_univ_eq_sum_range (fun i => ‖orb ψ w i x - orb ψ w i y‖ ^ 2) m]
  gcongr

/-! ## Measurability and energy -/

/-- `tail` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_tail (hρ : AEMeasurable ρ) (m : ℕ) :
    AEStronglyMeasurable (tail ψ w ρ m) := by
  have h1 : AEMeasurable fun x => ∑ i ∈ Finset.range m, ‖orb ψ w i x‖ ^ 2 :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (memLp_orb ψ w i).aestronglyMeasurable.norm.aemeasurable.pow_const 2
  exact (hρ.sub h1).sqrt.aestronglyMeasurable

/-- The field is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_field (hρ : AEMeasurable ρ) (m : ℕ) :
    AEStronglyMeasurable (field ψ w ρ m) := by
  have h1 : AEMeasurable fun x => (Sum.elim (Sum.elim (fun i : Fin m => (orb ψ w i x).re)
      fun i => (orb ψ w i x).im) fun _ => tail ψ w ρ m x : (Fin m ⊕ Fin m) ⊕ Unit → ℝ) := by
    refine AEMeasurable.of_eval fun i => ?_
    rcases i with (i | i) | i
    · exact Complex.measurable_re.comp_aemeasurable
        (memLp_orb ψ w i).aestronglyMeasurable.aemeasurable
    · exact Complex.measurable_im.comp_aemeasurable
        (memLp_orb ψ w i).aestronglyMeasurable.aemeasurable
    · exact (aestronglyMeasurable_tail hρ m).aemeasurable
  exact ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable h1).aestronglyMeasurable

/-- **Energy**: the difference quotients of the field are at most `t² ∑ w_i ∫ |∇ψ_i|²`. -/
theorem sum_diffSq_field_le (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ᵐ x, HasSum (fun i => ‖orb ψ w i x‖ ^ 2) (ρ x)) (m : ℕ) (t : ℝ) :
    ∑ j, Kinetic.diffSq (field ψ w ρ m) (t • ev j) ≤
      ‖t‖ₑ ^ 2 * ∑' i, ENNReal.ofReal (w i) * dirichlet (ψ i) := by
  calc _ ≤ ∑ j, ∑' i, Kinetic.diffSq (orb ψ w i) (t • ev j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold Kinetic.diffSq
        rw [← lintegral_tsum fun i =>
          Kinetic.aemeasurable_diff (memLp_orb ψ w i).aestronglyMeasurable _]
        refine lintegral_mono_ae ?_
        filter_upwards [Kinetic.ae_shift_and hs (t • ev j)] with x hx
        exact enorm_field_sub_sq_le hx.1 hx.2 m
    _ = ∑' i, ∑ j, Kinetic.diffSq (orb ψ w i) (t • ev j) :=
        (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    _ ≤ ∑' i, ‖t‖ₑ ^ 2 * (ENNReal.ofReal (w i) * dirichlet (ψ i)) :=
        tsum_le_tsum fun i => sum_diffSq_orb_le hw i t
    _ = _ := ENNReal.tsum_mul_left

/-! ## The Gram form -/

/-- `∫ tail² = ∑_{i ≥ m} w_i`. -/
theorem lintegral_tail_sq (hψ : Orthonormal ℂ ψ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ᵐ x, HasSum (fun i => ‖orb ψ w i x‖ ^ 2) (ρ x)) (m : ℕ) :
    ∫⁻ x, ‖tail ψ w ρ m x‖ₑ ^ 2 = ∑' i, ENNReal.ofReal (w (i + m)) := by
  simp_rw [← lintegral_orb hψ hw]
  rw [← lintegral_tsum fun i => (memLp_orb ψ w _).aestronglyMeasurable.eNorm.pow_const 2]
  refine lintegral_congr_ae (hs.mono fun x hx => ?_)
  have h1 : Summable fun i => ‖orb ψ w (i + m) x‖ ^ 2 := (summable_nat_add_iff m).2 hx.summable
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h1, tail_eq hx, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (tsum_nonneg fun i => by positivity)]

/-- A finite complex combination of the `F_i`: `∫ |∑ c_i F_i|² ≤ θ ∑ |c_i|²`. -/
theorem lintegral_sum_orb_le (hψ : Orthonormal ℂ ψ) (hw : ∀ i, 0 ≤ w i) {θ : ℝ}
    (hwθ : ∀ i, w i ≤ θ) {m : ℕ} (c : Fin m → ℂ) :
    ∫⁻ x, ‖∑ i, c i * orb ψ w i x‖ₑ ^ 2 ≤ ENNReal.ofReal (θ * ∑ i, ‖c i‖ ^ 2) := by
  have hψ' : Orthonormal ℂ fun i : Fin m => ψ i := hψ.comp _ Fin.val_injective
  set f : Lp (Cq 1) 2 (volume : Measure (Rd d)) := ∑ i : Fin m, (c i * (√(w i) : ℂ)) • ψ i
  have h1 : ∫⁻ x, ‖∑ i, c i * orb ψ w i x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    have h2 : ∀ᵐ x, ∀ i : Fin m, ((c i * (√(w i) : ℂ)) • ψ i : Lp (Cq 1) 2 volume) x =
        (c i * (√(w i) : ℂ)) • ψ i x := ae_all_iff.2 fun i => Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i : Fin m => (c i * (√(w i) : ℂ)) • ψ i, h2] with x h3 h4
    have h5 : ∑ i, c i * orb ψ w i x = f x 0 := by
      rw [h3, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h4 i, PiLp.smul_apply, orb, smul_eq_mul, mul_assoc]
    rw [h5, ← ofReal_norm, norm_cq_one, ofReal_norm]
  have h6 : ‖f‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * w i := by
    have h7 := hψ'.inner_sum (fun i => c i * (√(w i) : ℂ)) (fun i => c i * (√(w i) : ℂ))
      Finset.univ
    have h8 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖c i‖ ^ 2 * w i : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm.trans (h7.trans ?_)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_mul', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (hw i)]
    exact_mod_cast h8
  rw [h1, ← Kinetic.enorm_sq_eq_lintegral, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h6]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hwθ i) (by positivity)

/-- `(a + b)² ≤ (1 + τ/θ) a² + (1 + θ/τ) b²`. -/
theorem add_sq_le_weighted {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + τ / θ) * a ^ 2 + (1 + θ / τ) * b ^ 2 := by
  have h1 : 0 ≤ (τ * a - θ * b) ^ 2 / (θ * τ) := by positivity
  have h2 : (τ * a - θ * b) ^ 2 / (θ * τ) = τ / θ * a ^ 2 + θ / τ * b ^ 2 - 2 * a * b := by
    field_simp; ring
  nlinarith

/-- **Gram form**: `∫ ⟪field, u⟫² ≤ (θ + τ) |u|²` if `∑_{i ≥ m} w_i ≤ τ`. -/
theorem integral_inner_field_sq_le (hψ : Orthonormal ℂ ψ) (hw : ∀ i, 0 ≤ w i) {θ τ : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hwθ : ∀ i, w i ≤ θ)
    (hs : ∀ᵐ x, HasSum (fun i => ‖orb ψ w i x‖ ^ 2) (ρ x)) (hρ : AEMeasurable ρ) {m : ℕ}
    (hm : ∑' i, ENNReal.ofReal (w (i + m)) ≤ ENNReal.ofReal τ)
    (u : EuclideanSpace ℝ ((Fin m ⊕ Fin m) ⊕ Unit)) :
    ∫ x, ⟪field ψ w ρ m x, u⟫_ℝ ^ 2 ≤ (θ + τ) * ‖u‖ ^ 2 := by
  set c : Fin m → ℂ := fun i => ⟨u (.inl (.inl i)), -u (.inl (.inr i))⟩ with hc
  set s : ℝ := u (.inr ()) with hsdef
  have hu : ‖u‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 + s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs, Finset.univ_unique, Finset.sum_singleton]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hin (x : Rd d) : ⟪field ψ w ρ m x, u⟫_ℝ =
      (∑ i, c i * orb ψ w i x).re + s * tail ψ w ρ m x := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [field, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_add_distrib, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re]
    ring
  have hpt (x : Rd d) : ENNReal.ofReal (⟪field ψ w ρ m x, u⟫_ℝ ^ 2) ≤
      ENNReal.ofReal (1 + τ / θ) * ‖∑ i, c i * orb ψ w i x‖ₑ ^ 2 +
        ENNReal.ofReal ((1 + θ / τ) * s ^ 2) * ‖tail ψ w ρ m x‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hin, Real.norm_eq_abs (tail ψ w ρ m x), sq_abs]
    refine (add_sq_le_weighted hθ hτ _ _).trans ?_
    rw [mul_pow, ← mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    exact sq_le_sq' (neg_le_of_abs_le (Complex.abs_re_le_norm _)) (Complex.re_le_norm _)
  have htm : AEMeasurable (fun x => ‖tail ψ w ρ m x‖ₑ ^ 2) :=
    (aestronglyMeasurable_tail hρ m).eNorm.pow_const 2
  have hmeas : AEStronglyMeasurable fun x => ⟪field ψ w ρ m x, u⟫_ℝ ^ 2 :=
    ((aestronglyMeasurable_field hρ m).inner aestronglyMeasurable_const).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _) hmeas]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (1 + τ / θ) * ‖∑ i, c i * orb ψ w i x‖ₑ ^ 2 +
        ENNReal.ofReal ((1 + θ / τ) * s ^ 2) * ‖tail ψ w ρ m x‖ₑ ^ 2) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + τ / θ) * (∫⁻ x, ‖∑ i, c i * orb ψ w i x‖ₑ ^ 2) +
        ENNReal.ofReal ((1 + θ / τ) * s ^ 2) * ∫⁻ x, ‖tail ψ w ρ m x‖ₑ ^ 2 := by
        rw [lintegral_add_right' _ (htm.const_mul _), lintegral_const_mul' _ _ (by finiteness),
          lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ ENNReal.ofReal (1 + τ / θ) * ENNReal.ofReal (θ * ∑ i, ‖c i‖ ^ 2) +
        ENNReal.ofReal ((1 + θ / τ) * s ^ 2) * ENNReal.ofReal τ := by
        gcongr
        · exact lintegral_sum_orb_le hψ hw hwθ c
        · rw [lintegral_tail_sq hψ hw hs]; exact hm
    _ = ENNReal.ofReal ((θ + τ) * ‖u‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hu]
        congr 1
        field_simp
        ring

end Determinant
