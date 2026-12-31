import Results.Exchange.SlabSize.Geometry

/-! The integral of a kernel of the longitudinal and transverse coordinates of the moving
electrons (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The other electrons. -/
def others (p q : Fin n) : Finset (Fin n) := (Finset.univ.erase p).erase q


/-- The bound for the integral of a kernel which vanishes unless `|l_q - l_p| ≤ 2`, times a
product of weights of the other electrons. -/
theorem kernel_le {a : ℝ} {C : Fin n → E3} {p q : Fin n} (F : Frame C a p q) (hpq : p ≠ q)
    {G : E3 → E3 → ℝ≥0∞} (Gm : Measurable (Function.uncurry G)) (Q : ℝ → E2 → ℝ≥0∞)
    (h0 : ∀ z z' : Cyl, 2 < |z'.1 - z.1| → G (F.φ z) (F.φ z') = 0)
    (hQ : ∀ (z : Cyl) (l' : ℝ), |l' - z.1| ≤ 2 →
      ∫⁻ ρ' : E2, G (F.φ z) (F.φ (l', ρ')) ≤ Q z.1 z.2)
    (g : Fin n → E3 → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Pos n, G (x p) (x q) * ∏ i ∈ others p q, g i (x i)
      ≤ (∫⁻ l, ∫⁻ ρ : E2, 4 * Q l ρ) * ∏ i ∈ others p q, ∫⁻ y, g i y := by
  have h := lintegral_two hpq G Gm g hg
  refine le_of_eq_of_le h (mul_le_mul_left ?_ _)
  have e1 : ∀ y, ∫⁻ y', G y y' = ∫⁻ l', ∫⁻ ρ', G y (F.φ (l', ρ')) := fun y =>
    lintegral_frame F.mp (Gm.comp measurable_prodMk_left)
  have hm : Measurable (fun y => ∫⁻ y', G y y') := Gm.lintegral_prod_right'
  rw [lintegral_frame F.mp hm]
  simp only [e1]
  exact pair_le (fun z z' => G (F.φ z) (F.φ z')) (fun z => Q z.1 z.2) h0 hQ

/-- The coordinates of the two moving electrons are measurable. -/
theorem measurable_lon_rad (C : Fin n → E3) (a : ℝ) (p q : Fin n) :
    Measurable (fun w : E3 × E3 => (lon C a p q w.1, rad C a p q w.1,
      lon C a p q w.2, rad C a p q w.2)) := by
  have hl := (continuous_lon C a p q).measurable
  have hr := (continuous_rad C a p q).measurable
  have m1 : Measurable (fun w : E3 × E3 => lon C a p q w.1) := hl.comp measurable_fst
  have m2 : Measurable (fun w : E3 × E3 => rad C a p q w.1) := hr.comp measurable_fst
  have m3 : Measurable (fun w : E3 × E3 => lon C a p q w.2) := hl.comp measurable_snd
  have m4 : Measurable (fun w : E3 × E3 => rad C a p q w.2) := hr.comp measurable_snd
  exact m1.prodMk (m2.prodMk (m3.prodMk m4))

/-- The longitudinal coordinate of a point of the frame. -/
theorem Frame.lon_eq {C : Fin n → E3} {a : ℝ} {p q : Fin n} (F : Frame C a p q) (z : Cyl) :
    Slab.lon C a p q (F.φ z) = z.1 := by
  unfold Slab.lon; exact F.lon z

/-- The transverse distance of a point of the frame. -/
theorem Frame.rad_eq {C : Fin n → E3} {a : ℝ} {p q : Fin n} (F : Frame C a p q) (z : Cyl) :
    rad C a p q (F.φ z) = ‖z.2‖ := by
  unfold rad; exact F.per z

end Slab
end Results.Exchange
