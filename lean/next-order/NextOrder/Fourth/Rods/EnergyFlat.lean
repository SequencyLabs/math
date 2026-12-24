module

public import NextOrder.Short.ShortInput
public import NextOrder.Fourth.Rods.SplittingFlat
public import NextOrder.Fourth.Rods.ExplicitFlat

/-!
# The energy per cell for a flat smoother, up to `O(h^{15/4})`

Node M4 of `notes/plan4/PERIODIC.md`.  With M2 (`splitting_flat`) and M3 (`explicit_flat`) the
energy density is known up to `O(h^{15/4})`, uniformly in `x` and in the potential.  The integral
over the cell and an integration by parts give the Thomas-Fermi term and the gradient term with the
coefficient `β_d = (d-2)/(3d)`, as in `Op.energy_cell`; there is no term with the variance.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Fourth

open Op Rods

variable {d : ℕ} {B : ℕ → ℝ} {K v₀ t₀ : ℝ} {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {k : ℝ → ℝ}

namespace R3

/-- The energy density for a flat smoother. -/
theorem energy_density_flat (hF : IsFrame B K v₀ t₀ m χ k) (hme : ∀ p, m (-p) = m p)
    (hχ : ∀ p, χ (-p) = χ p) (hflat : ∀ᶠ t in 𝓝 0, k t = 1) (hd : 1 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d, |eneSm k m χ U h x -
      (-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) - h ^ 2 * (lapl U x / 6 * dos d (U x) +
          ‖gradient U x‖ ^ 2 / 12 * dos' d (U x)))| ≤ A * h ^ (15 / 4 : ℝ) := by
  obtain ⟨A₁, hA₁, h1⟩ := splitting_flat hF hme hχ
  obtain ⟨A₂, hA₂, h2⟩ := explicit_flat hF hflat hd
  refine ⟨A₁ + A₂, by positivity, fun U hU h hh hh1 x => ?_⟩
  have h5 : h ^ 4 ≤ h ^ (15 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  calc _ ≤ A₁ * h ^ (15 / 4 : ℝ) + A₂ * h ^ 4 :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (h1 U hU h hh hh1 x) (h2 U hU h hh hh1 x))
    _ ≤ _ := by rw [add_mul]; gcongr

/-- The integral over a cell of the energy density, with the error `ε` of the density. -/
theorem cell_of_density (hd : 1 ≤ d) {A : Type} [AddCommGroup A] {v : A →+ Pos d}
    {Q : Set (Pos d)} (hQ : IsTiling v Q) (hQb : Bornology.IsBounded Q) {U : Pos d → ℝ}
    (hs : ContDiff ℝ ∞ U) (h0 : ∀ x, 0 < U x) (hp : ∀ a x, U (x + v a) = U x) {E : Pos d → ℝ}
    (cE : Continuous E) {h ε : ℝ} (hE : ∀ x, |E x -
      (-(2 / (d + 2)) * volB d * U x ^ (1 + d / 2 : ℝ) - h ^ 2 * (lapl U x / 6 * dos d (U x) +
          ‖gradient U x‖ ^ 2 / 12 * dos' d (U x)))| ≤ ε) :
    |(∫ x in Q, E x) + (∫ x in Q, 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ)) -
      h ^ 2 * (expectedCoeff d *
        ∫ x in Q, d ^ 2 / 16 * volB d * U x ^ (d / 2 - 2 : ℝ) * ‖gradient U x‖ ^ 2)| ≤
      ε * volume.real Q := by
  have cG : Continuous fun x => ‖gradient U x‖ ^ 2 := by
    simp only [Op.norm_gradient]
    exact (hs.continuous_fderiv (by simp)).norm.pow 2
  have c1 : Continuous fun x => 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ) :=
    continuous_const.mul (hs.continuous.rpow_const fun x => .inl (h0 x).ne')
  have c3 : Continuous fun x => lapl U x * dos d (U x) :=
    (Cell.continuous_lapl hs).mul (Cell.continuous_dos_comp hs.continuous h0)
  have c4 : Continuous fun x => ‖gradient U x‖ ^ 2 * dos' d (U x) :=
    cG.mul (Cell.continuous_dos'_comp hs.continuous h0)
  have iE := Cell.integrableOn_of_isBounded cE hQb
  have i1 := Cell.integrableOn_of_isBounded c1 hQb
  have i3 := (Cell.integrableOn_of_isBounded c3 hQb).const_mul (1 / 6)
  have i4 := (Cell.integrableOn_of_isBounded c4 hQb).const_mul (1 / 12)
  have i6 : IntegrableOn (fun x => 1 / 6 * (lapl U x * dos d (U x)) +
      1 / 12 * (‖gradient U x‖ ^ 2 * dos' d (U x))) Q := i3.add i4
  have i7 : IntegrableOn (fun x => E x + 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ)) Q :=
    iE.add i1
  let D : Pos d → ℝ := fun x => E x + 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ) +
    h ^ 2 * (1 / 6 * (lapl U x * dos d (U x)) + 1 / 12 * (‖gradient U x‖ ^ 2 * dos' d (U x)))
  have hD : ∀ x ∈ Q, ‖D x‖ ≤ ε := fun x _ => by
    refine le_of_eq_of_le (congrArg abs ?_) (hE x)
    simp only [D]; ring
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) hQb.measure_lt_top hD
  have h2 : ∫ x in Q, D x = (∫ x in Q, E x) +
      (∫ x in Q, 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ)) +
      h ^ 2 * (1 / 6 * (∫ x in Q, lapl U x * dos d (U x)) +
        1 / 12 * ∫ x in Q, ‖gradient U x‖ ^ 2 * dos' d (U x)) := by
    simp only [D]
    rw [integral_add i7 (i6.const_mul _), integral_add iE i1, integral_const_mul (h ^ 2),
      integral_add i3 i4, integral_const_mul (1 / 6 : ℝ), integral_const_mul (1 / 12 : ℝ)]
  have h3 : expectedCoeff d *
      (∫ x in Q, d ^ 2 / 16 * volB d * U x ^ (d / 2 - 2 : ℝ) * ‖gradient U x‖ ^ 2) =
      1 / 12 * ∫ x in Q, ‖gradient U x‖ ^ 2 * dos' d (U x) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← Cell.coefficient hd]; ring
  rw [h2, Cell.cell_ibp hQ hQb hs h0 hp, Real.norm_eq_abs] at h1
  rw [h3]
  refine le_of_eq_of_le (congrArg abs ?_) h1
  ring

end R3

/-- **M4.**  The energy per cell for a flat smoother: no term with the variance, and the error is
`O(h^{15/4})`, uniformly for the potentials of one class. -/
theorem Rods.energy_cell_flat (hF : IsFrame B K v₀ t₀ m χ k) (hme : ∀ p, m (-p) = m p)
    (hχ : ∀ p, χ (-p) = χ p) (hflat : ∀ᶠ t in 𝓝 0, k t = 1) (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → (∀ a x, U (x + latt Λ a) = U x) → ∀ h, 0 < h → h ≤ 1 →
      |(∫ x in Geom.cell d (.periodic Λ), h ^ (d + 1) * dens h m U χ (fun ε => ε * gSm k ε) x) +
        (∫ x in Geom.cell d (.periodic Λ), eTF d (U x)) -
          h ^ 2 * (expectedCoeff d * gradR (Geom.cell d (.periodic Λ)) (densityOf U))| ≤
            A * h ^ (15 / 4 : ℝ) := by
  obtain ⟨A, hA, hE⟩ := R3.energy_density_flat hF hme hχ hflat hd
  have hQ := isTiling_cell (d := d) hΛ
  have hQb := Loc.isBounded_geomCell (d := d) Λ
  set Q := Geom.cell d (.periodic Λ)
  have hc := Cell.cPi_pos d
  refine ⟨cPi d * (A * volume.real Q), by positivity, fun U hU hp h hh hh1 => ?_⟩
  have h0 : ∀ x, 0 < U x := fun x => hF.hv.trans_le (hU.lower x)
  have hs := hU.cb.smooth
  have cE : Continuous (eneSm k m χ U h) :=
    continuous_const.mul (continuous_const.mul (Cell.continuous_dens _ _ _ _ _))
  have h1 := R3.cell_of_density hd hQ hQb hs h0 hp cE (hE U hU h hh hh1)
  have hpot : potential (densityOf U) = U := potential_densityOf hd h0
  have e1 : ∫ x in Q, h ^ (d + 1) * dens h m U χ (fun ε => ε * gSm k ε) x =
      cPi d * ∫ x in Q, eneSm k m χ U h x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [eneSm, cPi, mul_pow (2 * Real.pi) h]
    field_simp
    ring
  have e2 : ∫ x in Q, eTF d (U x) =
      cPi d * ∫ x in Q, 2 / (d + 2) * volB d * U x ^ (1 + d / 2 : ℝ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => Cell.eTF_eq (h0 x).le)
  have e3 := Cell.gradR_eq_potential hd (ρ := densityOf U)
    (fun x => mul_pos (Dyn.L0_pos d) (Real.rpow_pos_of_pos (h0 x) _))
    (by rw [hpot]; exact hs.differentiable (by simp)) (by rw [hpot]; exact h0) Q
  rw [hpot] at e3
  rw [e1, e2, e3, ← mul_add, show ∀ a b c e f : ℝ, a * b - c * (e * (a * f)) =
    a * (b - c * (e * f)) from fun a b c e f => by ring, abs_mul, abs_of_pos hc, mul_assoc (cPi d)]
  exact mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) hc.le

end NextOrder.Fourth
