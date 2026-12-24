/-
Energies of vector valued functions: Lipschitz maps, random matrices.
-/
module

public import Determinant.Energy.Realization
public import Determinant.Energy.Normalize

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Kinetic.Textbook

namespace Determinant

/-- **Choice of a realization.**  If `renorm (L ω)` changes squared distances in the mean by a
factor at most `A`, up to `C` times the change of the length, then some `L ω` with `ω` in a given
event of probability at least `1 - p` satisfies the corresponding energy bound. -/
theorem exists_realization {d n N : ℕ} {Y : Rd d → Vec n} (hY : MemLp Y 2 volume)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → Vec n →L[ℝ] Vec N} (hL : Measurable L) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ y y' : Vec n, ∫⁻ ω, ‖renorm (L ω) y - renorm (L ω) y'‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (A * ‖y - y'‖ ^ 2 + C * (‖y‖ - ‖y'‖) ^ 2))
    {good : Set Ω} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1) (hgood : P goodᶜ ≤ ENNReal.ofReal p) :
    ∃ ω ∈ good, energy (fun x => renorm (L ω) (Y x)) ≤
      ENNReal.ofReal (1 - p)⁻¹ *
        (ENNReal.ofReal A * energy Y + ENNReal.ofReal C * dirichlet fun x => ‖Y x‖) := by
  have hae := hY.aestronglyMeasurable.ae_eq_mk
  set Y₀ := hY.aestronglyMeasurable.mk Y
  have hYm : Measurable Y₀ := hY.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hY₀ : MemLp Y₀ 2 volume := (memLp_congr_ae hae).1 hY
  obtain ⟨ω, hω, hle⟩ := exists_realization_of_measurable hYm hY₀ hL hA hC h hp0 hp hgood
  refine ⟨ω, hω, ?_⟩
  have e1 : energy (fun x => renorm (L ω) (Y x)) = energy fun x => renorm (L ω) (Y₀ x) :=
    energy_congr (memLp_renorm hY _) (hae.mono fun x hx => congrArg (renorm (L ω)) hx)
  have e2 : (dirichlet fun x => ‖Y x‖) = dirichlet fun x => ‖Y₀ x‖ := by
    rw [dirichlet_eq hY.norm, dirichlet_eq hY₀.norm]
    exact Kinetic.dirichlet_congr (hae.mono fun x hx => congrArg norm hx)
  rw [e1, e2, energy_congr hY hae]
  exact hle

/-- The length has at most the energy of the vector. -/
theorem dirichlet_norm_le {d n : ℕ} {Y : Rd d → Vec n} (hY : MemLp Y 2 volume) :
    dirichlet (fun x => ‖Y x‖) ≤ energy Y := by
  rw [dirichlet_eq hY.norm]
  refine (Kinetic.dirichlet_le_iff_real hY.norm).2 fun t => ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_diffSq_le_energy hY t)
  refine lintegral_mono fun x => ?_
  gcongr
  exact eNorm_le_iff_norm_le.2 (by
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (Y (x + t • ev j)) (Y x))

/-- The energy of the corrected field `|U| z/|z|`, `z = U + HU + TV`, where `|V| ≤ |U|`. -/
theorem energy_correction_le : ∃ C : ℝ, ∀ (d N : ℕ) (U V : Rd d → Vec N), MemLp U 2 volume →
    MemLp V 2 volume → (∀ x, ‖V x‖ ≤ ‖U x‖) → ∀ H T : Vec N →L[ℝ] Vec N, ‖H‖ ≤ 1 / 4 →
      ‖T‖ ≤ 1 / 4 →
      energy (fun x => (‖U x‖ / ‖U x + H (U x) + T (V x)‖) • (U x + H (U x) + T (V x))) ≤
        ENNReal.ofReal C * (energy U + energy V) :=
  ⟨72, fun _ _ _ _ hU hV h H T hH hT =>
    energy_le_of_sq_le (memLp_correction hU hV H T) hU hV (by norm_num) fun x y =>
      norm_correction_sub_sq_le hH hT (h x) (h y)⟩

/-- The energy of a complex combination of two real functions. -/
theorem dirichlet_combine_le {d : ℕ} {f g : Rd d → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (a b : ℝ) :
    dirichlet (fun x => (a * f x : ℂ) + Complex.I * (b * g x : ℂ)) ≤
      ENNReal.ofReal (a ^ 2) * dirichlet f + ENNReal.ofReal (b ^ 2) * dirichlet g := by
  have h1 : MemLp (fun x => (a * f x : ℂ) + Complex.I * (b * g x : ℂ)) 2 volume :=
    (hf.ofReal.const_mul (a : ℂ)).add ((hg.ofReal.const_mul (b : ℂ)).const_mul Complex.I)
  have h2 (x y : Rd d) : ‖((a * f x : ℂ) + Complex.I * (b * g x : ℂ)) -
      ((a * f y : ℂ) + Complex.I * (b * g y : ℂ))‖ ^ 2 ≤
        a ^ 2 * ‖f x - f y‖ ^ 2 + b ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    refine le_of_eq ?_
    simp
    ring
  rw [dirichlet_eq h1]
  refine (Kinetic.dirichlet_le_iff h1).2 fun t => ?_
  calc _ ≤ ∑ j, (ENNReal.ofReal (a ^ 2) * Kinetic.diffSq f (t • ev j) +
        ENNReal.ofReal (b ^ 2) * Kinetic.diffSq g (t • ev j)) :=
        Finset.sum_le_sum fun j _ =>
          diffSq_le_of_sq_le hf.aestronglyMeasurable (sq_nonneg a) (sq_nonneg b) h2 _
    _ = ENNReal.ofReal (a ^ 2) * ∑ j, Kinetic.diffSq f (t • ev j) +
        ENNReal.ofReal (b ^ 2) * ∑ j, Kinetic.diffSq g (t • ev j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (a ^ 2) * (‖t‖ₑ ^ 2 * dirichlet f) +
        ENNReal.ofReal (b ^ 2) * (‖t‖ₑ ^ 2 * dirichlet g) := by
        gcongr
        exacts [sum_diffSq_le_dirichlet hf t, sum_diffSq_le_dirichlet hg t]
    _ = _ := by ring

/-- `dirichlet` of a function with values in `ℂ¹`. -/
theorem dirichlet_single {d : ℕ} {f : Rd d → ℂ} (hf : MemLp f 2 volume) :
    dirichlet (fun x => (EuclideanSpace.single 0 (f x) : Cq 1)) ≤ dirichlet f := by
  have hi : Isometry fun c : ℂ => (EuclideanSpace.single 0 c : Cq 1) :=
    Isometry.of_dist_eq fun a b => PiLp.dist_single_same 2 (fun _ : Fin 1 => ℂ) 0 a b
  have h1 : MemLp (fun x => (EuclideanSpace.single 0 (f x) : Cq 1)) 2 volume :=
    MemLp.mono hf (hi.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun x => by simp)
  rw [dirichlet_eq h1, dirichlet_eq hf]
  refine (Kinetic.dirichlet_le_iff h1).2 fun t => ?_
  refine le_trans (le_of_eq ?_) (Kinetic.sum_diffSq_le_dirichlet f t)
  exact Finset.sum_congr rfl fun j _ => Kinetic.diffSq_isometry hi f _

end Determinant
