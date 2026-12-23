module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Locality.Nodes
public import NextOrder.Stub.A2
public import NextOrder.Stub.A6
public import NextOrder.Stub.A7
public import NextOrder.Stub.C1
public import NextOrder.Stub.D1
public import NextOrder.Stub.D7
public import NextOrder.Stub.K1
public import NextOrder.Stub.R7
public import NextOrder.Stub.T4

/-!
# Theorem 6.1 and Theorem 1.2

* `tendsto_expErr_periodic`: the expansion for periodic densities.  Here all inputs of `Asm.lower`
  and `Asm.upper` meet: the kernel, the cut-offs, the density theorem, the short times, the lower
  bound of the periods, and the two descriptions of periodic operators.
* `tendsto_expErr_whole`: Section 7, Step 3.
* `expansion`, `expansionInN`: the two theorems.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

/-- `B(cρ) = c^{1+2/d} B(ρ)`. -/
theorem energyB_mult (hρ : InClass g ρ) {c : ℝ} (hc : 0 < c) :
    energyB g (mult c ρ) = c ^ (1 + 2 / d : ℝ) * energyB g ρ := by
  have e : (fun x => mult c ρ x ^ (1 + 2 / d : ℝ)) = fun x => c ^ (1 + 2 / d : ℝ) *
      ρ x ^ (1 + 2 / d : ℝ) := funext fun x => Real.mul_rpow hc.le (hρ.pos x).le
  rw [energyB_eq_bulkR (hρ.mult hc), energyB_eq_bulkR hρ, bulkR, bulkR, e, integral_const_mul]
  ring

/-- `h^{-2}(T_h(ρ) - B(ρ)) = h^d ℰ(h^{-d}ρ)`. -/
theorem semiT_sub (hd : 1 ≤ d) (hρ : InClass g ρ) {h : ℝ} (hh : 0 < h) :
    (h⁻¹) ^ 2 * (semiT g h ρ - energyB g ρ) = h ^ d * excess g (mult (h ^ d)⁻¹ ρ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have e : ((h ^ d)⁻¹ : ℝ) ^ (1 + 2 / d : ℝ) = (h ^ (d + 2))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le, ← Real.rpow_natCast,
      ← Real.rpow_neg hh.le]
    congr 1; push_cast; field_simp
  rw [excess, energyB_mult hρ (by positivity), e, semiT]
  have : h ≠ 0 := hh.ne'
  field_simp
  ring

/-- The error in the expansion. -/
def expErr (g : Geom) (ρ : Pos d → ℝ) (h : ℝ) : ℝ :=
  (h⁻¹) ^ 2 * (semiT g h ρ - energyB g ρ) - (expectedCoeff d * energyP g ρ + mh g (potential ρ) h)

/-- **Theorem 6.1, periodic case.**  Here all inputs of `Asm.lower` and `Asm.upper` meet: the
kernel, the cut-offs, the density theorem, the short times, the lower bound of the periods, and the
two descriptions of periodic operators. -/
theorem tendsto_expErr_periodic (hd : 2 ≤ d) {Λ : ℝ} (hρ : InClass (.periodic Λ) ρ) :
    Tendsto (expErr (.periodic Λ) ρ) (𝓝[>] 0) (𝓝 0) := by
  have hA := hρ.adm hd
  obtain ⟨κ, hκ⟩ := Op.exists_kernel
  obtain ⟨B, hB⟩ := hA.bdd
  obtain ⟨C⟩ := Op.exists_cut d ((hA.pos 0).le.trans (hB 0))
  obtain ⟨t₂, ht₂, hτ⟩ := Dyn.exists_period_ge hA
  obtain ⟨t₁, ht₁, hS⟩ := Op.short_input hd hρ hB C hκ
  have ht₀ : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hD : ∀ V, SmoothPer (latt Λ) V → ∀ f, Band f →
      DensityInput (.periodic Λ) (potential ρ) C V f :=
    fun V hV f hf => Ret.density_input hd hA hB C hV hf
  have hlow := fun δ (hδ : 0 < δ) => Asm.lower hd hρ hκ hB C ht₀
    (fun z hz => (min_le_right _ _).trans (hτ z hz)) hD (hS _ ht₀ (min_le_left _ _)) hδ
  have hupp := fun δ (hδ : 0 < δ) => Asm.upper hd hρ hκ hB C ht₀
    (fun z hz => (min_le_right _ _).trans (hτ z hz)) hD (hS _ ht₀ (min_le_left _ _)) hδ
  have hT (h : ℝ) (hh : 0 < h) : semiT (.periodic Λ) h ρ =
      h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal := by
    have hm := hρ.mult (N := (h ^ d)⁻¹) (by positivity)
    rw [semiT, energyT, kineticE_periodic (by omega) hm]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlow (ε / 2) (by positivity), hupp (ε / 2) (by positivity), self_mem_nhdsWithin]
    with h h1 h2 hh
  rw [← hT h hh, ← energyP_eq_gradR hρ, ← energyB_eq_bulkR hρ] at h1 h2
  rw [Real.dist_eq, sub_zero, expErr, abs_lt]
  constructor <;> linarith

/-- A limit that is uniform in `h`. -/
theorem tendsto_transfer {F : ℝ → ℝ} {F' : ℝ → ℝ → ℝ}
    (hF : ∀ ε > 0, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ h, 0 < h → |F' R h - F h| ≤ ε)
    (hE : ∀ R, 1 ≤ R → Tendsto (F' R) (𝓝[>] 0) (𝓝 0)) : Tendsto F (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR1, hR⟩ := hF (ε / 3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 (hE R hR1)) (ε / 2) (by positivity), self_mem_nhdsWithin]
    with h h1 hh
  have h2 := hR R le_rfl h hh
  rw [Real.dist_eq, sub_zero, abs_lt] at *
  rw [abs_le] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Theorem 6.1, whole space** (Section 7, Step 3). -/
theorem tendsto_expErr_whole (hd : 2 ≤ d) (hρ : InClass .whole ρ) :
    Tendsto (expErr .whole ρ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ, hσ⟩ := exists_periodicApprox hd hρ
  refine tendsto_transfer (F' := fun R => expErr (.periodic (8 * R)) (σ R)) (fun ε hε => ?_)
    fun R hR => tendsto_expErr_periodic hd (hσ.inClass R hR).1
  obtain ⟨R₁, h1, h1'⟩ := hσ.excess (ε / 3) (by positivity)
  obtain ⟨R₂, h2, h2'⟩ := mh_approx hd hρ hσ (ε / 3) (by positivity)
  have h3 : Tendsto (fun R => |expectedCoeff d| * |energyP (.periodic (8 * R)) (σ R) -
      energyP .whole ρ|) atTop (𝓝 0) := by
    have := ((hσ.grad.sub_const (energyP .whole ρ)).abs).const_mul |expectedCoeff d|
    simpa using this
  obtain ⟨R₃, h3'⟩ := eventually_atTop.1 (h3.eventually_le_const (show 0 < ε / 3 by positivity))
  refine ⟨max R₁ (max R₂ R₃), h1.trans (le_max_left _ _), fun R hR h hh => ?_⟩
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR2 : R₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR3 : R₃ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hc : (0 : ℝ) < h ^ d := by positivity
  have e1 := h1' R hR1 (h ^ d)⁻¹ (by positivity)
  have e2 := h2' R hR2 h hh
  have e5 := h3' R hR3
  rw [expErr, expErr, semiT_sub (by omega) (hσ.inClass R (h1.trans hR1)).1 hh,
    semiT_sub (by omega) hρ hh]
  have e3 : |h ^ d * excess (.periodic (8 * R)) (mult (h ^ d)⁻¹ (σ R)) -
      h ^ d * excess .whole (mult (h ^ d)⁻¹ ρ)| ≤ ε / 3 := by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    simpa using e1
  have e4 : |expectedCoeff d * energyP (.periodic (8 * R)) (σ R) - expectedCoeff d *
      energyP .whole ρ| ≤ ε / 3 := by rw [← mul_sub, abs_mul]; exact e5
  rw [abs_le] at *
  constructor <;> linarith [e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

theorem tendsto_expErr (hd : 2 ≤ d) (hρ : InClass g ρ) :
    Tendsto (expErr g ρ) (𝓝[>] 0) (𝓝 0) := by
  cases g with
  | whole => exact tendsto_expErr_whole hd hρ
  | periodic Λ => exact tendsto_expErr_periodic hd hρ

/-- **Theorem 6.1.** -/
theorem expansion : Expansion := fun d hd g ρ hρ => by
  refine ⟨(finiteEnergies d hd).2 g ρ hρ, fun h hh => (finiteEnergies d hd).2 g _
    (hρ.mult (by positivity)), ?_, fun h hh => Dyn.mh_bounds hd (hρ.adm hd) h⟩
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) h0
    exact absurd h0 (by positivity))]
  refine (tendsto_expErr hd hρ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [expErr]; field_simp; ring

theorem tendsto_rpow_neg (hd : 1 ≤ d) :
    Tendsto (fun N : ℝ => N ^ (-(1 / d) : ℝ)) atTop (𝓝[>] 0) := by
  have : (0 : ℝ) < 1 / d := by positivity
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_rpow_neg_atTop this,
    (eventually_gt_atTop 0).mono fun N hN => Real.rpow_pos_of_pos hN _⟩

/-- **Theorem 1.2.** -/
theorem expansionInN : ExpansionInN := fun d hd g ρ hρ => by
  obtain ⟨h1, -, h3, h4⟩ := expansion d hd g ρ hρ
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  refine ⟨h1, fun N hN => (finiteEnergies d hd).2 _ _ (hρ.slow hd1 hN), ?_, h4, ?_⟩
  · have h5 := (Asymptotics.isBigO_refl (fun N : ℝ => N) atTop).mul_isLittleO
      (h3.comp_tendsto (tendsto_rpow_neg hd1))
    refine h5.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      obtain ⟨e1, e2, -⟩ := scalingRelations d hd g ρ (.inr hρ) N hN
      have e3 : N ^ (1 - 2 / d : ℝ) = N * (N ^ (-(1 / d) : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        nth_rewrite 2 [← Real.rpow_one N]
        rw [← Real.rpow_add hN]; congr 1; push_cast; ring
      rw [e1, e2, e3]; simp only [Function.comp]; ring
    · filter_upwards [eventually_gt_atTop 0] with N hN
      simp only [Function.comp]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      nth_rewrite 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]; congr 1; push_cast; ring
  · obtain ⟨-, h6, -, -⟩ := closedOrbitWeight d hd g ρ hρ
    have h7 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.2.2) h6
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h7

end NextOrder
