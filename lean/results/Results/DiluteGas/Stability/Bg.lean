import Results.DiluteGas.Defs

/-! The background potential as a nonnegative integral, and a sum over pairs. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal
open D69N (E3 Pos)

noncomputable section

namespace Results.DiluteGas.Stab

/-- The Coulomb kernel with values in `[0,∞]`. -/
def gk (x y : E3) : ℝ≥0∞ := (‖x - y‖ₑ)⁻¹

/-- The potential of the uniform charge on `S`, with values in `[0,∞]`. -/
def pot (S : Set E3) (y : E3) : ℝ≥0∞ := ∫⁻ z in S, gk y z

/-- The kernel is jointly measurable. -/
theorem measurable_gk : Measurable fun p : E3 × E3 => gk p.1 p.2 := by
  unfold gk; fun_prop

/-- The potential is measurable. -/
theorem measurable_pot (S : Set E3) : Measurable (pot S) :=
  Measurable.lintegral_prod_right' (ν := volume.restrict S) measurable_gk

/-- The kernel is finite off the diagonal. -/
theorem gk_ne_top {x y : E3} (h : x ≠ y) : gk x y ≠ ⊤ := by
  simp [gk, sub_eq_zero, h]

/-- The real value of the kernel. -/
theorem toReal_gk (x y : E3) : (gk x y).toReal = 1 / ‖x - y‖ := by
  rw [gk, ENNReal.toReal_inv, toReal_eNorm, one_div]

/-- Off the diagonal the real kernel gives the `[0,∞]` kernel. -/
theorem ofReal_one_div {x y : E3} (h : x ≠ y) : ENNReal.ofReal (1 / ‖x - y‖) = gk x y := by
  rw [← toReal_gk, ENNReal.ofReal_toReal (gk_ne_top h)]

/-- In a ball, the potential of a bounded set is at most `2πr²`. -/
theorem pot_le {S : Set E3} {r : ℝ} (hr : 0 < r) (hS : S ⊆ Metric.ball 0 r) {y : E3}
    (hy : y ∈ Metric.ball (0 : E3) r) : pot S y ≤ ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
  refine (lintegral_mono_set hS).trans ?_
  have hae : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : E3) r),
      gk y z = ENNReal.ofReal (1 / ‖y - z‖) := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ z : E3, z ≠ y := by simp [ae_iff, measure_singleton]
    exact this.mono fun z hz => (ofReal_one_div hz.symm).symm
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_dist r y)
      (.of_forall fun z => by positivity),
    integral_inv_dist hr (mem_ball_zero_iff.1 hy).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ 2 * Real.pi / 3 * ‖y‖ ^ 2 := by positivity
  linarith

/-- The potential of a bounded set is finite everywhere. -/
theorem pot_ne_top {S : Set E3} (hb : Bornology.IsBounded S) (y : E3) : pot S y ≠ ⊤ := by
  obtain ⟨r, hr, h⟩ := (hb.insert y).subset_ball_lt 0 0
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (pot_le hr ((subset_insert _ _).trans h) (h (mem_insert _ _)))

/-- The integral of the potential of `S` over `S` is finite. -/
theorem lintegral_pot_ne_top {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S) :
    ∫⁻ y in S, pot S y ≠ ⊤ := by
  obtain ⟨r, hr, h⟩ := hb.subset_ball_lt 0 0
  refine ne_top_of_le_ne_top ?_
    (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (2 * Real.pi * r ^ 2)) hm
      fun y hy => pot_le hr h (h hy))
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne

/-- `bg` is the real value of `pot`. -/
theorem bg_eq {S : Set E3} (_hb : Bornology.IsBounded S) (y : E3) : bg S y = (pot S y).toReal := by
  have hae : ∀ᵐ z ∂volume.restrict S, ENNReal.ofReal (1 / ‖y - z‖) = gk y z := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ z : E3, z ≠ y := by simp [ae_iff, measure_singleton]
    exact this.mono fun z hz => ofReal_one_div hz.symm
  rw [bg, integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => by positivity)
    (by fun_prop : Measurable fun z => 1 / ‖y - z‖).aestronglyMeasurable,
    lintegral_congr_ae hae, pot]

/-- `bg` is measurable. -/
theorem measurable_bg {S : Set E3} (hb : Bornology.IsBounded S) : Measurable (bg S) := by
  rw [show bg S = fun y => (pot S y).toReal from funext (bg_eq hb)]
  exact (measurable_pot S).ennreal_toReal

/-- The self-energy of the background as a `[0,∞]` integral. -/
theorem integral_bg {S : Set E3} (hb : Bornology.IsBounded S) :
    ∫ y in S, bg S y = (∫⁻ y in S, pot S y).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun y => by rw [bg_eq hb]; exact ENNReal.toReal_nonneg)
    (measurable_bg hb).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [bg_eq hb, ENNReal.ofReal_toReal (pot_ne_top hb y)]

/-- Twice the sum over pairs `i < j` of a symmetric function is the sum over pairs `i ≠ j`. -/
theorem two_mul_pairs {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j with i < j, f i j = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  have h : ∀ i j : Fin N, f i j
      = (if i < j then f i j else 0) + (if j < i then f j i else 0)
        + (if i = j then f i i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, hf i j]
  have e : ∑ i, ∑ j, f i j = (∑ i, ∑ j with i < j, f i j) + (∑ i, ∑ j with i < j, f i j)
      + ∑ i, f i i := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
    simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
  rw [e]
  ring

end Results.DiluteGas.Stab
