import Results.Wall.Defs

/-! Cross integrals `Σ_s ∫ f · conj Φ · Ψ` against weights that are integrable for all states. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.TwoSidedAux

variable {n : ℕ}

/-- A function of the positions that is integrable against `|Φ(·,s)|²` for every state. -/
structure Wt (f : Pos n → ℝ) : Prop where
  meas : AEStronglyMeasurable f volume
  int : ∀ (Φ : H1State n) (s : Spin n), Integrable fun x => f x * ‖Φ.ψ s x‖ ^ 2

/-- `Σ_s ∫ f · conj Φ₁ · Φ₂`. -/
def cr (f : Pos n → ℝ) (Φ Ψ : H1State n) : ℂ :=
  ∑ s, ∫ x, (f x : ℂ) * (conj (Φ.ψ s x) * Ψ.ψ s x)

/-- Sum of two weights. -/
theorem Wt.add {f g : Pos n → ℝ} (hf : Wt f) (hg : Wt g) : Wt fun x => f x + g x :=
  ⟨hf.meas.add hg.meas, fun Φ s => by
    refine ((hf.int Φ s).add (hg.int Φ s)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring⟩

/-- A multiple of a weight. -/
theorem Wt.const_mul {f : Pos n → ℝ} (hf : Wt f) (c : ℝ) : Wt fun x => c * f x :=
  ⟨hf.meas.const_mul c, fun Φ s => by
    refine ((hf.int Φ s).const_mul c).congr (Eventually.of_forall fun x => ?_)
    ring⟩

/-- Difference of two weights. -/
theorem Wt.sub {f g : Pos n → ℝ} (hf : Wt f) (hg : Wt g) : Wt fun x => f x - g x :=
  ⟨hf.meas.sub hg.meas, fun Φ s => by
    refine ((hf.int Φ s).sub (hg.int Φ s)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring⟩

/-- A bounded measurable function is a weight. -/
theorem Wt.of_bounded {f : Pos n → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Wt f :=
  ⟨hf, fun Φ s => (Φ.ψ_memLp s).norm.integrable_sq.bdd_mul hf
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC x))⟩

/-- A function dominated a.e. by `w₁ + w₂` with form weights is a weight. -/
theorem Wt.of_sub_formWeight {f w₁ w₂ : Pos n → ℝ} (h₁ : D69N.IsFormWeight w₁)
    (h₂ : D69N.IsFormWeight w₂) (h : ∀ᵐ x, f x = w₁ x - w₂ x) : Wt f := by
  have h1 : Wt w₁ := ⟨h₁.measurable.aestronglyMeasurable, h₁.integrable⟩
  have h2 : Wt w₂ := ⟨h₂.measurable.aestronglyMeasurable, h₂.integrable⟩
  have h3 := h1.sub h2
  have h' : (fun x => w₁ x - w₂ x) =ᵐ[volume] f := h.mono fun x hx => hx.symm
  exact ⟨h3.meas.congr h', fun Φ s => (h3.int Φ s).congr (h'.mono fun x hx => by
    simp only at hx ⊢; rw [hx])⟩

/-- The bound `|f conj a b| ≤ |f| |a|² + |f| |b|²`. -/
theorem norm_cross_le (r : ℝ) (a b : ℂ) :
    ‖(r : ℂ) * (conj a * b)‖ ≤ ‖r * ‖a‖ ^ 2‖ + ‖r * ‖b‖ ^ 2‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj, norm_mul, norm_mul,
    norm_pow, norm_pow, norm_norm, norm_norm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

/-- The integrand of the cross term is integrable. -/
theorem Wt.integrable_cross {f : Pos n → ℝ} (hf : Wt f) (Φ Ψ : H1State n) (s : Spin n) :
    Integrable fun x => (f x : ℂ) * (conj (Φ.ψ s x) * Ψ.ψ s x) := by
  refine Integrable.mono' ((hf.int Φ s).norm.add (hf.int Ψ s).norm) ?_
    (Eventually.of_forall fun x => norm_cross_le (f x) (Φ.ψ s x) (Ψ.ψ s x))
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.meas).mul
    ((Complex.continuous_conj.comp_aestronglyMeasurable (Φ.ψ_memLp s).aestronglyMeasurable).mul
      (Ψ.ψ_memLp s).aestronglyMeasurable)

/-- `cr` is additive in the weight. -/
theorem cr_add {f g : Pos n → ℝ} (hf : Wt f) (hg : Wt g) (Φ Ψ : H1State n) :
    cr (fun x => f x + g x) Φ Ψ = cr f Φ Ψ + cr g Φ Ψ := by
  unfold cr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (hf.integrable_cross Φ Ψ s) (hg.integrable_cross Φ Ψ s)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_add, add_mul]

/-- `cr` of a difference of weights. -/
theorem cr_sub {f g : Pos n → ℝ} (hf : Wt f) (hg : Wt g) (Φ Ψ : H1State n) :
    cr (fun x => f x - g x) Φ Ψ = cr f Φ Ψ - cr g Φ Ψ := by
  unfold cr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_sub (hf.integrable_cross Φ Ψ s) (hg.integrable_cross Φ Ψ s)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_sub, sub_mul]

/-- `cr` is homogeneous in the weight. -/
theorem cr_const_mul (c : ℝ) (f : Pos n → ℝ) (Φ Ψ : H1State n) :
    cr (fun x => c * f x) Φ Ψ = (c : ℂ) * cr f Φ Ψ := by
  unfold cr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_mul, mul_assoc]

/-- On the diagonal the cross term is the expectation. -/
theorem cr_self_re (f : Pos n → ℝ) (Φ : H1State n) : (cr f Φ Φ).re = avg f Φ.ψ := by
  unfold cr avg
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ x, (f x : ℂ) * (conj (Φ.ψ s x) * Φ.ψ s x) = ((f x * ‖Φ.ψ s x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.conj_mul']; push_cast; ring
  simp only [h]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- Dominated convergence for the cross term. -/
theorem tendsto_cr {F : ℕ → Pos n → ℝ} {f b : Pos n → ℝ} (hF : ∀ K, Wt (F K)) (hb : Wt b)
    (hle : ∀ K, ∀ᵐ x, |F K x| ≤ |b x|) (hlim : ∀ x, Tendsto (fun K => F K x) atTop (𝓝 (f x)))
    (Φ Ψ : H1State n) : Tendsto (fun K => cr (F K) Φ Ψ) atTop (𝓝 (cr f Φ Ψ)) := by
  unfold cr
  refine tendsto_finsetSum _ fun s _ => ?_
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖b x * ‖Φ.ψ s x‖ ^ 2‖ + ‖b x * ‖Ψ.ψ s x‖ ^ 2‖)
    (fun K => ((hF K).integrable_cross Φ Ψ s).1) ((hb.int Φ s).norm.add (hb.int Ψ s).norm)
    (fun K => ?_) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hle K] with x hx
    refine (norm_cross_le _ _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (b x)]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  · exact ((Complex.continuous_ofReal.tendsto _).comp (hlim x)).mul_const _

/-- The inner product of `Sec n` as a sum of integrals. -/
theorem inner_sec (a b : Sec n) :
    inner ℂ a b = ∑ s, ∫ x, conj (wf a s x) * wf b s x := by
  rw [Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [wf, RCLike.inner_apply, mul_comm]

/-- The representative of the class of a state. -/
theorem wf_toL2 (Φ : H1State n) (s : Spin n) : wf Φ.toL2 s =ᵐ[volume] Φ.ψ s :=
  Φ.coeFn_toL2 s

/-- `⟨Φ, B Ψ⟩ = Σ ∫ f conj Φ Ψ` if `B` is multiplication by `f`. -/
theorem inner_mul_eq_cr {f : Pos n → ℝ} {B : Sec n →L[ℂ] Sec n}
    (hB : IsMul (fun x => (f x : ℂ)) B) (Φ Ψ : H1State n) :
    inner ℂ Φ.toL2 (B Ψ.toL2) = cr f Φ Ψ := by
  rw [inner_sec]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  have h : wf (B Ψ.toL2) s =ᵐ[volume] fun x => (f x : ℂ) * wf Ψ.toL2 s x := hB Ψ.toL2 s
  filter_upwards [h, wf_toL2 Φ s, wf_toL2 Ψ s] with x h1 h2 h3
  rw [h1, h2, h3]
  ring

/-- `⟨Φ, Ψ⟩ = Σ ∫ conj Φ Ψ`. -/
theorem inner_eq_cr_one (Φ Ψ : H1State n) :
    inner ℂ Φ.toL2 Ψ.toL2 = cr (fun _ => 1) Φ Ψ := by
  rw [inner_sec]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [wf_toL2 Φ s, wf_toL2 Ψ s] with x h2 h3
  rw [h2, h3, Complex.ofReal_one, one_mul]

/-- Two electrons are almost never at the same point. -/
theorem ae_ne_pair {i j : Fin n} (hij : i ≠ j) : ∀ᵐ x : Pos n, x i ≠ x j := by
  let L : Pos n →ₗ[ℝ] E3 :=
    (LinearMap.proj i : (Fin n → E3) →ₗ[ℝ] E3) - LinearMap.proj j
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro h
    have h1 : (Pi.single i (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) : Pos n) ∈ LinearMap.ker L := by
      rw [h]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at h1
    simp only [L, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij.symm, sub_zero] at h1
    exact one_ne_zero (α := ℝ) (by simpa using congrArg (fun v : E3 => v 0) h1)
  have h0 := Measure.addHaar_submodule (volume : Measure (Pos n)) _ hL
  refine measure_mono_null (fun x hx => ?_) h0
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  simp only [SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.sub_apply, LinearMap.proj_apply, hx,
    sub_self]

/-- An electron is almost never at a given point. -/
theorem ae_ne_point (i : Fin n) (c : E3) : ∀ᵐ x : Pos n, x i ≠ c :=
  Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure E3)) i c

end Results.Wall.TwoSidedAux
