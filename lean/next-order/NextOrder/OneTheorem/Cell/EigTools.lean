module

public import NextOrder.OneTheorem.Stub.A1
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.Short.CellEnergy

/-!
# Eigenbases on the torus: expansions

Nodes N3 and N4 of `notes/onetheorem/PROOF.md`; `notes/onetheorem/LEAN-ROUTE.md`, Section 2, A3.

* `A3.exists_rep`: the map that takes a point to its representative in another cell preserves the
  measure; so the expansions hold on every cell (`A3.hasSum_cell`), also for functions that are not
  periodic;
* `lintegral_ball_le`, `Eig.ball_le`, `Eig.hasSum_ball`: balls that embed into the torus;
* `Eig.hasSum_inner`, `Eig.ec_Kop`, `Eig.hasSum_form`, `Eig.neg_le`: expansions of functions and of
  the quadratic form;
* `Eig.lapl_sq`: the identity (6.6) for one eigenfunction;
* `Eig.dilate`: dilations.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ k : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

namespace A3

/-! ## Cells -/

theorem isBounded_tcell (d : ℕ) (ℓ : ℝ) : Bornology.IsBounded (tcell d ℓ) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨d * |ℓ|, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff]
  refine (norm_le_sum x).trans
    ((Finset.sum_le_sum (g := fun _ => |ℓ|) fun i _ => ?_).trans (by simp))
  have h4 := hx i
  rw [abs_of_nonneg h4.1]
  exact h4.2.le.trans (le_abs_self ℓ)

instance instIsFiniteMeasureTcell (ℓ : ℝ) : IsFiniteMeasure (volume.restrict (tcell d ℓ)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_tcell d ℓ).measure_lt_top⟩

theorem integrableOn_of_isBounded {E : Type*} [NormedAddCommGroup E] {F : Pos d → E}
    {Q : Set (Pos d)} (hF : Continuous F) (hQ : Bornology.IsBounded Q) : IntegrableOn F Q :=
  (hF.continuousOn.integrableOn_compact hQ.isCompact_closure).mono_set subset_closure

theorem intC {E : Type*} [NormedAddCommGroup E] {F : Pos d → E} (hF : Continuous F) (ℓ : ℝ) :
    IntegrableOn F (tcell d ℓ) := integrableOn_of_isBounded hF (isBounded_tcell d ℓ)

theorem memLp_of_isBounded {f : Pos d → ℂ} {Q : Set (Pos d)} (hf : Continuous f)
    (hQ : Bornology.IsBounded Q) : MemLp f 2 (volume.restrict Q) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    (integrableOn_of_isBounded (hf.norm.pow 2) hQ)

theorem memC {f : Pos d → ℂ} (hf : Continuous f) (ℓ : ℝ) :
    MemLp f 2 (volume.restrict (tcell d ℓ)) := memLp_of_isBounded hf (isBounded_tcell d ℓ)

theorem integrable_conj_mul {μ : Measure (Pos d)} {f g : Pos d → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => conj (f x) * g x) μ :=
  hf.star.integrable_mul hg

/-- The representative of a point in another cell: a map that preserves the measure. -/
theorem exists_rep {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q Q' : Set (Pos d)}
    (hQ : IsTiling v Q) (hQ' : IsTiling v Q') : ∃ r : Pos d → Pos d,
      MeasurePreserving r (volume.restrict Q) (volume.restrict Q') ∧
      (∀ x, ∃ a, r x = x + v a) := by
  have hc : Countable A := (isTiling_iff_loc.1 hQ).countable
  let _ : MeasurableSpace A := ⊤
  have : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩
  choose a ha hu using hQ'.existsUnique
  have hm : Measurable a := measurable_to_countable' fun b => by
    have : a ⁻¹' {b} = {x | x + v b ∈ Q'} := by
      ext x
      exact ⟨fun h => by rw [← (h : a x = b)]; exact ha x, fun h => (hu x b h).symm⟩
    rw [this]
    exact measurable_add_const (v b) hQ'.measurableSet
  have hr : Measurable fun x => x + v (a x) :=
    measurable_id.add ((Measurable.of_discrete (f := v)).comp hm)
  refine ⟨fun x => x + v (a x), ⟨hr, ?_⟩, fun x => ⟨a x, rfl⟩⟩
  ext S hS
  rw [Measure.map_apply hr hS, ← lintegral_indicator_one hS, ← lintegral_indicator_one (hr hS)]
  have h1 : ∀ x, a x = 0 ↔ x ∈ Q' := fun x =>
    ⟨fun h => by simpa [h] using ha x, fun h => (hu x 0 (by simpa using h)).symm⟩
  have h2 : ∀ b x, x + v b + v (a (x + v b)) = x + v (a x) := fun b x => by
    have h3 := hu x (b + a (x + v b)) (by
      simp only [map_add, ← add_assoc]; exact ha (x + v b))
    rw [← h3, map_add, add_assoc]
  have h3 : ∀ y, ((fun x => x + v (a x)) ⁻¹' S).indicator (1 : Pos d → ℝ≥0∞) y =
    S.indicator 1 (y + v (a y)) := fun y => rfl
  simp only [h3]
  refine (hQ.setLIntegral_eq hQ' fun b x => by rw [h2]).trans
    (setLIntegral_congr_fun hQ'.measurableSet fun x hx => ?_)
  simp only [(h1 x).2 hx, map_zero, add_zero]

theorem continuous_lapl {w : Pos d → ℂ} (hw : ContDiff ℝ 2 w) : Continuous (Δ w) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (hw.continuous_iteratedFDeriv (m := 2) le_rfl).eval_const _

theorem lapl_apply (w : Pos d → ℂ) (x : Pos d) :
    Δ w x = ∑ a, fderiv ℝ (fderiv ℝ w) x (eb a) (eb a) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [iteratedFDeriv_two_apply]

theorem polar (a b : ℂ) : conj a * b = 1 / 4 * (((‖a + 1 * b‖ ^ 2 : ℝ) - (‖a + -1 * b‖ ^ 2 : ℝ)) -
    I * ((‖a + I * b‖ ^ 2 : ℝ) - (‖a + -I * b‖ ^ 2 : ℝ))) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

theorem integral_norm_sq {μ : Measure (Pos d)} (f : Pos d → ℂ) :
    ∫ x, conj (f x) * f x ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_comm (conj (f x)), Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem conj_mul_self (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem integral_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure (Pos d)}
    {r : Pos d → Pos d} (hr : MeasurePreserving r μ ν) {F : Pos d → E}
    (hF : AEStronglyMeasurable F ν) : ∫ x, F (r x) ∂μ = ∫ x, F x ∂ν := by
  have h3 := integral_map hr.measurable.aemeasurable (f := F) (by rwa [hr.map_eq])
  rw [hr.map_eq] at h3
  exact h3.symm

/-- Integrals of periodic functions do not depend on the cell. -/
theorem setIntegral_cell_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hℓ : 0 < ℓ)
    {Q : Set (Pos d)} (hQ : IsTiling (latt (d := d) ℓ) Q) {F : Pos d → E} (hF : Continuous F)
    (hp : Geom.Invariant F (.periodic ℓ)) : ∫ x in Q, F x = ∫ x in tcell d ℓ, F x := by
  obtain ⟨r, hr, hv⟩ := exists_rep (isTiling_statementCell (d := d) hℓ) hQ
  rw [← integral_rep hr hF.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨a, ha⟩ := hv x
  simp only [ha]; exact hp a x

/-- The cell around `z`. -/
theorem isTiling_around (hℓ : 0 < ℓ) (z : Pos d) :
    IsTiling (latt (d := d) ℓ) {x | x + -z ∈ centredCell d ℓ} :=
  Op.Cell.isTiling_translate (isTiling_centredCell hℓ) (-z)

theorem isBounded_around (ℓ : ℝ) (z : Pos d) :
    Bornology.IsBounded {x | x + -z ∈ centredCell d ℓ} :=
  Op.Cell.isBounded_preimage_add (NextOrder.Fourth.Rods.R10.isBounded_centredCell d ℓ) (-z)

theorem ball_subset (z : Pos d) {r : ℝ} (hr : 2 * r ≤ ℓ) :
    Metric.ball z r ⊆ {x | x + -z ∈ centredCell d ℓ} := fun x hx i => by
  have h1 : |(x + -z) i| ≤ ‖x + -z‖ := by simpa using PiLp.norm_apply_le (x + -z) i
  rw [mem_ball_iff_norm, sub_eq_add_neg] at hx
  have h2 := abs_lt.1 (h1.trans_lt hx)
  constructor <;> linarith [h2.1, h2.2]

end A3

open A3

/-! ## 1. Integrals of periodic functions -/

/-- The integral of a non-negative periodic function over a ball that embeds into the torus is at
most the integral over the cell. -/
theorem lintegral_ball_le (hℓ : 0 < ℓ) {g : Pos d → ℝ≥0∞} (_hg : Measurable g)
    (hp : Geom.Invariant g (.periodic ℓ)) (z : Pos d) {r : ℝ} (hr : 2 * r ≤ ℓ) :
    ∫⁻ x in Metric.ball z r, g x ≤ ∫⁻ x in tcell d ℓ, g x :=
  (lintegral_mono_set (ball_subset z hr)).trans
    ((isTiling_around hℓ z).setLIntegral_eq (isTiling_statementCell hℓ) hp).le

/-- An eigenfunction has norm at most `1` on every ball that embeds into the torus. -/
theorem Eig.ball_le (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (i : ℕ) (z : Pos d) {r : ℝ} (hr : 2 * r ≤ ℓ) :
    ∫ x in Metric.ball z r, ‖φ i x‖ ^ 2 ≤ 1 := by
  have h1 : IntegrableOn (fun x => ‖φ i x‖ ^ 2) {x | x + -z ∈ centredCell d ℓ} :=
    integrableOn_of_isBounded (hE.cont_sq i) (isBounded_around ℓ z)
  refine (setIntegral_mono_set h1 (.of_forall fun x => by positivity)
    (.of_forall (ball_subset z hr))).trans_eq ?_
  rw [Op.Cell.setIntegral_eq (isTiling_around hℓ z) (isTiling_statementCell hℓ)
    (fun a x => by rw [show latt ℓ a = latticeVec ℓ a from rfl, hE.per i a x]) h1
    (intC (hE.cont_sq i) ℓ), hE.integral_sq]

/-! ## 2. Expansions -/

/-- Parseval's identity for two functions. -/
theorem Eig.hasSum_inner (hE : Eig ℓ k u e φ) {f g : Pos d → ℂ}
    (hf : MemLp f 2 (volume.restrict (tcell d ℓ))) (hg : MemLp g 2 (volume.restrict (tcell d ℓ))) :
    HasSum (fun i => conj (ec ℓ φ f i) * ec ℓ φ g i) (∫ x in tcell d ℓ, conj (f x) * g x) := by
  have h1 : ∀ c : ℂ, MemLp (fun x => f x + c * g x) 2 (volume.restrict (tcell d ℓ)) := fun c =>
    hf.add (hg.const_mul c)
  have h2 : ∀ (c : ℂ) i, ec ℓ φ (fun x => f x + c * g x) i = ec ℓ φ f i + c * ec ℓ φ g i :=
    fun c i => by
    have hφ := memC (hE.smooth i).continuous ℓ
    simp only [ec, mul_add, mul_left_comm _ c]
    rw [integral_add (integrable_conj_mul hφ hf) ((integrable_conj_mul hφ hg).const_mul c),
      integral_const_mul]
  have h3 : ∀ c : ℂ, HasSum (fun i => ((‖ec ℓ φ f i + c * ec ℓ φ g i‖ ^ 2 : ℝ) : ℂ))
      ((∫ x in tcell d ℓ, ‖f x + c * g x‖ ^ 2 : ℝ) : ℂ) := fun c => by
    have := hE.complete _ (h1 c)
    simp only [← h2]
    exact_mod_cast this
  have h4 : ∀ c : ℂ, Integrable (fun x => ((‖f x + c * g x‖ ^ 2 : ℝ) : ℂ))
      (volume.restrict (tcell d ℓ)) := fun c =>
    ((memLp_two_iff_integrable_sq_norm (h1 c).aestronglyMeasurable).1 (h1 c)).ofReal
  have h5 := (((h3 1).sub (h3 (-1))).sub (((h3 I).sub (h3 (-I))).mul_left I)).mul_left (1 / 4 : ℂ)
  simp only [polar]
  convert h5 using 1
  simp only [← integral_complex_ofReal]
  rw [integral_const_mul, integral_sub (f := fun x => ((‖f x + 1 * g x‖ ^ 2 : ℝ) : ℂ) -
      ((‖f x + -1 * g x‖ ^ 2 : ℝ) : ℂ)) (g := fun x => I * (((‖f x + I * g x‖ ^ 2 : ℝ) : ℂ) -
      ((‖f x + -I * g x‖ ^ 2 : ℝ) : ℂ))) ((h4 1).sub (h4 (-1)))
    (((h4 I).sub (h4 (-I))).const_mul I), integral_sub (h4 1) (h4 (-1)), integral_const_mul,
    integral_sub (h4 I) (h4 (-I))]

/-- Parseval's identity on an arbitrary cell of the lattice, for functions that need not be
periodic. -/
theorem A3.hasSum_cell (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) {Q : Set (Pos d)}
    (hQ : IsTiling (latt (d := d) ℓ) Q) {f g : Pos d → ℂ} (hf : MemLp f 2 (volume.restrict Q))
    (hg : MemLp g 2 (volume.restrict Q)) :
    HasSum (fun i => conj (∫ x in Q, conj (φ i x) * f x) * ∫ x in Q, conj (φ i x) * g x)
      (∫ x in Q, conj (f x) * g x) := by
  obtain ⟨r, hr, hv⟩ := exists_rep (isTiling_statementCell (d := d) hℓ) hQ
  have h1 : ∀ i x, φ i (r x) = φ i x := fun i x => by
    obtain ⟨a, ha⟩ := hv x
    rw [ha]; exact hE.per i a x
  have h3 : ∀ F : Pos d → ℂ, MemLp F 2 (volume.restrict Q) → ∀ i,
      ec ℓ φ (F ∘ r) i = ∫ x in Q, conj (φ i x) * F x := fun F hF i => by
    rw [← integral_rep hr (F := fun x => conj (φ i x) * F x)
      ((continuous_conj.comp (hE.smooth i).continuous).aestronglyMeasurable.mul
        hF.aestronglyMeasurable)]
    simp only [ec, h1, Function.comp]
  have h4 := hE.hasSum_inner (hf.comp_measurePreserving hr) (hg.comp_measurePreserving hr)
  simp only [h3 f hf, h3 g hg] at h4
  convert h4 using 1
  exact (integral_rep hr (integrable_conj_mul hf hg).aestronglyMeasurable).symm

/-- **Parseval's identity for functions on `ℝ^d` that vanish outside a ball which embeds into the
torus.** Here `⟨φ_i, f⟩ = ∫_{ℝ^d} conj φ_i f`: the integral over the cell of the periodic extension
of `f`. -/
theorem Eig.hasSum_ball (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) {z : Pos d} {r : ℝ} (hr : 2 * r ≤ ℓ)
    {f g : Pos d → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hf0 : ∀ᵐ x, x ∉ Metric.ball z r → f x = 0) (hg0 : ∀ᵐ x, x ∉ Metric.ball z r → g x = 0) :
    HasSum (fun i => conj (∫ x, conj (φ i x) * f x) * ∫ x, conj (φ i x) * g x)
      (∫ x, conj (f x) * g x) := by
  have h1 := A3.hasSum_cell hE hℓ (isTiling_around hℓ z) (hf.mono_measure Measure.restrict_le_self)
    (hg.mono_measure Measure.restrict_le_self)
  have h2 : ∀ F G : Pos d → ℂ, (∀ᵐ x, x ∉ Metric.ball z r → G x = 0) →
      ∫ x in {x | x + -z ∈ centredCell d ℓ}, F x * G x = ∫ x, F x * G x := fun F G hG =>
    setIntegral_eq_integral_of_ae_compl_eq_zero (hG.mono fun x hx hxQ => by
      rw [hx fun h => hxQ (ball_subset z hr h), mul_zero])
  simp only [h2 _ f hf0, h2 _ g hg0] at h1
  exact h1

theorem A3.integrable_ec (hE : Eig ℓ k u e φ) {f : Pos d → ℂ}
    (hf : MemLp f 2 (volume.restrict (tcell d ℓ))) (i : ℕ) :
    IntegrableOn (fun x => conj (φ i x) * f x) (tcell d ℓ) :=
  integrable_conj_mul (memC (hE.smooth i).continuous ℓ) hf

theorem A3.continuous_Kop (hu : Continuous u) {w : Pos d → ℂ} (hw : ContDiff ℝ 2 w) :
    Continuous (Kop k u w) := by
  have h1 := continuous_lapl hw
  have h2 := hw.continuous
  unfold Kop
  fun_prop

/-- `⟨φ_i, Kw⟩ = e_i ⟨φ_i, w⟩` for periodic `C²` functions. -/
theorem Eig.ec_Kop (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (_hup : Geom.Invariant u (.periodic ℓ)) {w : Pos d → ℂ} (hw : ContDiff ℝ 2 w)
    (hwp : Geom.Invariant w (.periodic ℓ)) (i : ℕ) :
    ec ℓ φ (Kop k u w) i = e i * ec ℓ φ w i := by
  have hφ2 : ContDiff ℝ 2 (φ i) := (hE.smooth i).of_le (by simp)
  have c1 : Continuous fun x => conj (φ i x) := continuous_conj.comp (hE.smooth i).continuous
  have c2 : Continuous fun x => conj (Δ (φ i) x) := continuous_conj.comp (continuous_lapl hφ2)
  have c3 := continuous_lapl hw
  have c4 := hw.continuous
  have c5 : Continuous fun x => ((u x : ℝ) : ℂ) := continuous_ofReal.comp hu.continuous
  have h1 := (integral_lapl_mul hℓ hφ2 hw (hE.per i) hwp).1
  have h2 : ∀ x, (e i : ℂ) * (conj (φ i x) * w x) =
      -(k ^ 2 : ℂ) * (conj (Δ (φ i) x) * w x) - u x * (conj (φ i x) * w x) := fun x => by
    have h3 := congrArg conj (hE.eig i x)
    simp only [map_sub, map_mul, map_neg, map_pow, conj_ofReal] at h3
    rw [← mul_assoc, ← h3]; ring
  have h4 : ∀ x, conj (φ i x) * Kop k u w x =
      -(k ^ 2 : ℂ) * (conj (φ i x) * Δ w x) - u x * (conj (φ i x) * w x) := fun x => by
    rw [Kop]; ring
  simp only [ec]
  rw [← integral_const_mul]
  simp only [h2, h4]
  rw [integral_sub (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ),
    integral_sub (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ), integral_const_mul,
    integral_const_mul, h1]

/-- The quadratic form of `K` on smooth periodic functions, as a sum over the eigenfunctions. -/
theorem Eig.hasSum_form (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {w : Pos d → ℂ} (hw : ContDiff ℝ 2 w)
    (hwp : Geom.Invariant w (.periodic ℓ)) :
    HasSum (fun i => e i * ‖ec ℓ φ w i‖ ^ 2) (∫ x in tcell d ℓ,
      (k ^ 2 * (∑ a, ‖fderiv ℝ w x (eb a)‖ ^ 2) - u x * ‖w x‖ ^ 2)) := by
  have c1 : Continuous fun x => conj (w x) := continuous_conj.comp hw.continuous
  have c3 := continuous_lapl hw
  have c4 := hw.continuous
  have c6 := hu.continuous
  have c5 : Continuous fun x => ((u x : ℝ) : ℂ) := continuous_ofReal.comp hu.continuous
  have c7 : ∀ a, Continuous fun x => fderiv ℝ w x (eb a) := fun a =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := hE.hasSum_inner (memC c4 ℓ) (memC (A3.continuous_Kop (k := k) c6 hw) ℓ)
  simp only [hE.ec_Kop hℓ hu hup hw hwp, mul_left_comm _ (e _ : ℂ), conj_mul_self,
    ← ofReal_mul] at h1
  rw [← Complex.hasSum_ofReal]
  convert h1 using 1
  have h4 : ∀ x, conj (w x) * Kop k u w x =
      -(k ^ 2 : ℂ) * (conj (w x) * Δ w x) - ((u x * ‖w x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Kop, ofReal_mul, ← conj_mul_self]; ring
  simp only [h4]
  rw [integral_sub (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ), integral_const_mul,
    integral_sub (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ), integral_const_mul,
    (integral_lapl_mul hℓ hw hw hwp hwp).2]
  simp only [conj_mul_self, ← ofReal_sum, integral_complex_ofReal]
  push_cast
  ring

theorem A3.ec_self (hE : Eig ℓ k u e φ) (i j : ℕ) : ec ℓ φ (φ i) j = if j = i then 1 else 0 :=
  hE.orth j i

/-- The eigenvalue as the value of the form. -/
theorem A3.form_self (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) (i : ℕ) : e i = ∫ x in tcell d ℓ,
      (k ^ 2 * (∑ a, ‖fderiv ℝ (φ i) x (eb a)‖ ^ 2) - u x * ‖φ i x‖ ^ 2) := by
  have h1 := hE.hasSum_form hℓ hu hup ((hE.smooth i).of_le (by simp)) (hE.per i)
  have h2 : HasSum (fun j => e j * ‖ec ℓ φ (φ i) j‖ ^ 2) (e i) := by
    convert hasSum_ite_eq i (e i) using 2 with j
    rw [A3.ec_self hE]
    split_ifs with h <;> simp [h]
  exact h2.unique h1

/-! ## 3. The lower bound of the spectrum -/

/-- The spectrum is bounded from below by `-sup u`. -/
theorem Eig.neg_le (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u)
    (hup : Geom.Invariant u (.periodic ℓ)) {M : ℝ} (hM : ∀ x, u x ≤ M) (i : ℕ) : -M ≤ e i := by
  have c4 := (hE.smooth i).continuous
  have c6 := hu.continuous
  have c7 : ∀ a, Continuous fun x => fderiv ℝ (φ i) x (eb a) := fun a =>
    ((hE.smooth i).continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : -M = ∫ x in tcell d ℓ, -M * ‖φ i x‖ ^ 2 := by
    rw [integral_const_mul, hE.integral_sq, mul_one]
  rw [A3.form_self hE hℓ hu hup i, h1]
  refine integral_mono (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ) fun x => ?_
  have h2 : 0 ≤ k ^ 2 * ∑ a, ‖fderiv ℝ (φ i) x (eb a)‖ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right (hM x) (sq_nonneg ‖φ i x‖)
  linarith

/-! ## 4. The identity (6.6) -/

/-- The identity (6.6) for one eigenfunction: `(k²/2)Δ|φ_i|² = k²|∇φ_i|² - (u+e_i)|φ_i|²`. -/
theorem Eig.lapl_sq (hE : Eig ℓ k u e φ) (i : ℕ) (x : Pos d) :
    k ^ 2 / 2 * lapl (fun x => ‖φ i x‖ ^ 2) x =
      k ^ 2 * (∑ a, ‖fderiv ℝ (φ i) x (eb a)‖ ^ 2) - (u x + e i) * ‖φ i x‖ ^ 2 := by
  have hs := hE.smooth i
  have h1 : ∀ x, HasFDerivAt (φ i) (fderiv ℝ (φ i) x) x := fun x =>
    (hs.differentiable (by simp) x).hasFDerivAt
  have h2 : ∀ x, HasFDerivAt (fderiv ℝ (φ i)) (fderiv ℝ (fderiv ℝ (φ i)) x) x := fun x =>
    ((hs.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h3 : ∀ a, pd a (fun x => ‖φ i x‖ ^ 2) = fun x => 2 * ⟪φ i x, fderiv ℝ (φ i) x (eb a)⟫_ℝ :=
    fun a => by
    funext x
    rw [pd, (h1 x).norm_sq.fderiv]
    simp
    ring
  have h4 : ∀ a, pd a (pd a fun x => ‖φ i x‖ ^ 2) x = 2 * (‖fderiv ℝ (φ i) x (eb a)‖ ^ 2 +
      ⟪φ i x, fderiv ℝ (fderiv ℝ (φ i)) x (eb a) (eb a)⟫_ℝ) := fun a => by
    have h5 : HasFDerivAt (fun x => fderiv ℝ (φ i) x (eb a))
        ((fderiv ℝ (fderiv ℝ (φ i)) x).flip (eb a)) x := by
      simpa using (h2 x).clm_apply (hasFDerivAt_const (eb a) x)
    rw [h3, pd, (((h1 x).inner ℝ h5).const_mul 2).fderiv]
    simp
    ring
  have h6 : ⟪φ i x, Δ (φ i) x⟫_ℝ * k ^ 2 = -(u x + e i) * ‖φ i x‖ ^ 2 := by
    have h7 : ((k ^ 2 : ℝ) • Δ (φ i) x : ℂ) = (-(u x + e i) : ℝ) • φ i x := by
      have := hE.eig i x
      simp only [real_smul]; push_cast
      linear_combination -this
    have h8 := congrArg (fun z => ⟪φ i x, z⟫_ℝ) h7
    simp only [inner_smul_right, real_inner_self_eq_norm_sq] at h8
    linarith
  simp only [lapl, h4, ← Finset.mul_sum, Finset.sum_add_distrib, ← inner_sum]
  rw [← lapl_apply]
  linear_combination h6

/-! ## 5. Dilations -/

namespace A3

theorem measurableSet_tcell (d : ℕ) (ℓ : ℝ) : MeasurableSet (tcell d ℓ) := by
  have : tcell d ℓ = ⋂ i, (fun x : Pos d => x i) ⁻¹' Ico 0 ℓ := by ext x; simp [Geom.cell]
  rw [this]
  exact .iInter fun i => (by fun_prop : Measurable fun x : Pos d => x i) measurableSet_Ico

theorem mem_dilate {l₀ : ℝ} (hl : 0 < l₀) (x₀ y : Pos d) :
    y ∈ tcell d (ℓ / l₀) ↔ x₀ + l₀ • y ∈ {x | x + -x₀ ∈ tcell d ℓ} := by
  simp only [mem_ofPred_eq, add_neg_cancel_comm, Geom.cell, PiLp.smul_apply, smul_eq_mul,
    lt_div_iff₀ hl, mul_comm l₀, mul_nonneg_iff_of_pos_right hl]

/-- Substitution `x = x₀ + l₀y` in an integral over the cell. -/
theorem integral_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l₀ : ℝ}
    (hl : 0 < l₀) (x₀ : Pos d) (F : Pos d → E) :
    ∫ y in tcell d (ℓ / l₀), F (x₀ + l₀ • y) =
      (l₀ ^ d)⁻¹ • ∫ x in {x | x + -x₀ ∈ tcell d ℓ}, F x := by
  have m3 : MeasurableSet {x | x + -x₀ ∈ tcell d ℓ} :=
    measurable_add_const (-x₀) (measurableSet_tcell d ℓ)
  rw [← integral_indicator (measurableSet_tcell _ _), ← integral_indicator m3]
  have h1 : (tcell d (ℓ / l₀)).indicator (fun y => F (x₀ + l₀ • y)) =
      fun y => {x | x + -x₀ ∈ tcell d ℓ}.indicator F (x₀ + l₀ • y) := by
    funext y
    have := mem_dilate (ℓ := ℓ) hl x₀ y
    by_cases h : y ∈ tcell d (ℓ / l₀)
    · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.2 h')]
  rw [h1, Measure.integral_comp_smul volume
    (fun y => {x | x + -x₀ ∈ tcell d ℓ}.indicator F (x₀ + y)) l₀,
    integral_add_left_eq_self ({x | x + -x₀ ∈ tcell d ℓ}.indicator F) x₀,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

/-- The function `x ↦ f((x-x₀)/l₀)` is in `L²` of the image of the cell. -/
theorem memLp_dilate {l₀ : ℝ} (hl : 0 < l₀) (x₀ : Pos d) {f : Pos d → ℂ}
    (hf : MemLp f 2 (volume.restrict (tcell d (ℓ / l₀)))) :
    MemLp (fun x => f (l₀⁻¹ • (x + -x₀))) 2 (volume.restrict {x | x + -x₀ ∈ tcell d ℓ}) := by
  have h1 := (memLp_indicator_iff_restrict (measurableSet_tcell d (ℓ / l₀)).nullMeasurableSet).2 hf
  have h2 : MemLp ((tcell d (ℓ / l₀)).indicator f) 2 (Measure.map (l₀⁻¹ • ·) volume) := by
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hl.ne')]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  have h3 := (h2.comp_of_map (by fun_prop)).comp_measurePreserving
    (measurePreserving_add_right volume (-x₀))
  refine (h3.mono_measure Measure.restrict_le_self).ae_eq ?_
  refine (ae_restrict_iff' (measurable_add_const (-x₀) (measurableSet_tcell d ℓ))).2
    (.of_forall fun x hx => ?_)
  refine indicator_of_mem ((mem_dilate hl x₀ _).2 ?_) f
  simpa [smul_smul, mul_inv_cancel₀ hl.ne'] using hx

theorem lapl_dilate {w : Pos d → ℂ} (hw : ContDiff ℝ 2 w) (c : ℂ) (l₀ : ℝ) (x₀ y : Pos d) :
    Δ (fun y => c * w (x₀ + l₀ • y)) y = c * l₀ ^ 2 * Δ w (x₀ + l₀ • y) := by
  have h1 : ContDiff ℝ 2 fun z => w (x₀ + z) := hw.comp (by fun_prop)
  have h2 : ContDiff ℝ 2 fun z => w (x₀ + l₀ • z) := hw.comp (by fun_prop)
  have h3 := InnerProductSpace.laplacian_smul c (h2.contDiffAt (x := y))
  refine h3.trans ?_
  rw [smul_eq_mul, mul_assoc]
  congr 1
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_const_smul l₀ h1, iteratedFDeriv_comp_add_left, Finset.mul_sum]
  simp

end A3

/-- **Dilation** `x = x₀ + l₀y`, with a change of the unit of energy: `-h²Δ - U` becomes `W₀` times
`-k²Δ - u`, `k = h/(√W₀ l₀)`, `u(y) = U(x₀+l₀y)/W₀`. -/
theorem Eig.dilate {h : ℝ} {U : Pos d → ℝ} (hE : Eig ℓ h U e φ) (hℓ : 0 < ℓ) {l₀ W₀ : ℝ}
    (hl : 0 < l₀) (hW : 0 < W₀) (x₀ : Pos d) :
    Eig (ℓ / l₀) (h / (√W₀ * l₀)) (fun y => U (x₀ + l₀ • y) / W₀) (fun i => e i / W₀)
      (fun i y => ((l₀ ^ (d / 2 : ℝ) : ℝ) : ℂ) * φ i (x₀ + l₀ • y)) := by
  have hc : (l₀ ^ (d / 2 : ℝ)) ^ 2 = l₀ ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hc0 : 0 < l₀ ^ d := pow_pos hl d
  generalize hcc : l₀ ^ (d / 2 : ℝ) = c at hc ⊢
  have hQ : IsTiling (latt (d := d) ℓ) {x | x + -x₀ ∈ tcell d ℓ} :=
    Op.Cell.isTiling_translate (isTiling_statementCell hℓ) (-x₀)
  refine ⟨fun i => ?_, fun i a y => ?_, fun i j => ?_, fun i y => ?_, fun f hf => ?_, ?_⟩
  · exact contDiff_const.mul ((hE.smooth i).comp (by fun_prop))
  · have h1 : x₀ + l₀ • (y + latticeVec (ℓ / l₀) a) = x₀ + l₀ • y + latticeVec ℓ a := by
      ext j
      simp only [latticeVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    simp only [h1, hE.per i a]
  · have h1 := integral_dilate (ℓ := ℓ) hl x₀ fun x => conj (φ i x) * φ j x
    have h2 := setIntegral_cell_eq hℓ hQ (F := fun x => conj (φ i x) * φ j x)
      ((continuous_conj.comp (hE.smooth i).continuous).mul (hE.smooth j).continuous)
      fun a x => by simp only [hE.per i a x, hE.per j a x]
    have h3 : ∀ y, conj ((c : ℂ) * φ i (x₀ + l₀ • y)) * (c * φ j (x₀ + l₀ • y)) =
        ((l₀ ^ d : ℝ) : ℂ) * (conj (φ i (x₀ + l₀ • y)) * φ j (x₀ + l₀ • y)) := fun y => by
      rw [← hc]; simp only [map_mul, conj_ofReal]; push_cast; ring
    simp only [h3]
    rw [integral_const_mul, h1, h2, hE.orth, real_smul, ← mul_assoc, ← ofReal_mul,
      mul_inv_cancel₀ hc0.ne', ofReal_one, one_mul]
  · rw [lapl_dilate ((hE.smooth i).of_le (by simp))]
    have h1 := hE.eig i (x₀ + l₀ • y)
    have h2 : ((√W₀ : ℝ) : ℂ) ^ 2 = W₀ := by exact_mod_cast Real.sq_sqrt hW.le
    have h3 : (W₀ : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    have h4 : (l₀ : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    push_cast
    rw [div_pow, mul_pow, h2]
    field_simp
    linear_combination (c : ℂ) * h1
  · set g : Pos d → ℂ := fun x => f (l₀⁻¹ • (x + -x₀)) with hg
    have h1 : ∀ y, g (x₀ + l₀ • y) = f y := fun y => by
      simp only [hg, add_neg_cancel_comm, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    have h2 := A3.hasSum_cell hE hℓ hQ (memLp_dilate hl x₀ hf) (memLp_dilate hl x₀ hf)
    simp only [conj_mul_self, integral_complex_ofReal, Complex.hasSum_ofReal] at h2
    have h3 : ∀ i, ‖∫ y in tcell d (ℓ / l₀), conj ((c : ℂ) * φ i (x₀ + l₀ • y)) * f y‖ ^ 2 =
        (l₀ ^ d)⁻¹ * ‖∫ x in {x | x + -x₀ ∈ tcell d ℓ}, conj (φ i x) * g x‖ ^ 2 := fun i => by
      have h4 := integral_dilate (ℓ := ℓ) hl x₀ fun x => conj ((c : ℂ) * φ i x) * g x
      simp only [h1, map_mul, conj_ofReal, mul_assoc] at h4
      simp only [map_mul, conj_ofReal, mul_assoc]
      rw [h4, integral_const_mul, norm_smul, norm_mul, norm_real, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hc]
      field_simp
    have h5 : ∫ y in tcell d (ℓ / l₀), ‖f y‖ ^ 2 =
        (l₀ ^ d)⁻¹ * ∫ x in {x | x + -x₀ ∈ tcell d ℓ}, ‖g x‖ ^ 2 := by
      simpa only [h1, smul_eq_mul] using integral_dilate (ℓ := ℓ) hl x₀ fun x => ‖g x‖ ^ 2
    simp only [h3, h5]
    exact h2.mul_left _
  · exact hE.tendsto.atTop_div_const hW

end NextOrder.OneTheorem.Upper
