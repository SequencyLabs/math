module

public import NextOrder.Locality.Nodes
public import NextOrder.Stub.A5

/-!
# Correction of the density (node A19 of ASSEMBLY)

A trial family has the density `r = h^{-d}(ρ + s)`, `s` small, and not `h^{-d}ρ`.  For `0 < t < 1`
let `ρ' = ρ - ((1-t)/t) s`.  Then `h^{-d}ρ = (1-t) r + t h^{-d}ρ'`, and the lowest energy per cell
is a convex function of the density.  For `h^{-d}ρ'` the upper half of Lemma 6.2 is used
(`percell_upper`), and `B(ρ')` is expanded around `ρ` (`Asm.bulkR_le_expansion`).  The result is
`Asm.correction`:

`T_h(ρ) ≤ (1-t) h^{d+2} E + t B(ρ) - (1-t) ∫ W s + A (t⁻¹ ∫ s² + h² (t + t⁻¹ ∫ |∇s|²))`,

where `E` is the energy of the family, `T_h(ρ) = h^{d+2} T_per(h^{-d}ρ)`, and `A` depends on `ρ`
only.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos IsBessel dirichlet)
open scoped ENNReal ContDiff

namespace NextOrder

variable {d : ℕ} {ρ : Pos d → ℝ} {Λ : ℝ}

namespace Asm

/-- The gradient term of a density `ρ' = ρ - q s ≥ c > 0`. -/
theorem gradR_sub_le {c : ℝ} (hc : 0 < c) {s ρ' : Pos d → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hs : ContDiff ℝ 1 s) (q : ℝ) (e : ρ' = fun x => ρ x - q * s x) (h0 : ∀ x, c ≤ ρ' x) :
    gradR (Geom.cell d (.periodic Λ)) ρ' ≤ (2 * c)⁻¹ *
      ((∫ x in Geom.cell d (.periodic Λ), ‖fderiv ℝ ρ x‖ ^ 2) +
        q ^ 2 * ∫ x in Geom.cell d (.periodic Λ), ‖fderiv ℝ s x‖ ^ 2) := by
  have c1 : Continuous fun x => ‖fderiv ℝ ρ x‖ ^ 2 := (hρ.continuous_fderiv one_ne_zero).norm.pow 2
  have c2 : Continuous fun x => ‖fderiv ℝ s x‖ ^ 2 := (hs.continuous_fderiv one_ne_zero).norm.pow 2
  have hρ' : ContDiff ℝ 1 ρ' := by rw [e]; exact hρ.sub (contDiff_const.mul hs)
  have c3 : Continuous fun x => ‖fderiv ℝ ρ' x‖ ^ 2 / (4 * ρ' x) :=
    ((hρ'.continuous_fderiv one_ne_zero).norm.pow 2).div (continuous_const.mul hρ'.continuous)
      fun x => (mul_pos four_pos (hc.trans_le (h0 x))).ne'
  rw [gradR, ← integral_const_mul, ← integral_add (integrableOn_cell c1)
    ((integrableOn_cell c2).const_mul _), ← integral_const_mul]
  refine integral_mono (integrableOn_cell c3)
    (((integrableOn_cell c1).add ((integrableOn_cell c2).const_mul _)).const_mul _) fun x => ?_
  have h1 : fderiv ℝ ρ' x = fderiv ℝ ρ x - q • fderiv ℝ s x := by
    have d1 := (hρ.differentiable one_ne_zero x).hasFDerivAt
    have d2 := (hs.differentiable one_ne_zero x).hasFDerivAt
    rw [e]
    exact (d1.sub (d2.const_mul q)).fderiv
  have h2 : ‖fderiv ℝ ρ' x‖ ^ 2 ≤ 2 * (‖fderiv ℝ ρ x‖ ^ 2 + q ^ 2 * ‖fderiv ℝ s x‖ ^ 2) := by
    have h3 : ‖fderiv ℝ ρ' x‖ ≤ ‖fderiv ℝ ρ x‖ + |q| * ‖fderiv ℝ s x‖ := by
      rw [h1]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs]
    calc ‖fderiv ℝ ρ' x‖ ^ 2 ≤ (‖fderiv ℝ ρ x‖ + |q| * ‖fderiv ℝ s x‖) ^ 2 := by gcongr
      _ ≤ 2 * (‖fderiv ℝ ρ x‖ ^ 2 + (|q| * ‖fderiv ℝ s x‖) ^ 2) := add_sq_le
      _ = _ := by rw [mul_pow, sq_abs]
  have h4 := h0 x
  calc ‖fderiv ℝ ρ' x‖ ^ 2 / (4 * ρ' x)
      ≤ 2 * (‖fderiv ℝ ρ x‖ ^ 2 + q ^ 2 * ‖fderiv ℝ s x‖ ^ 2) / (4 * c) := by gcongr
    _ = (2 * c)⁻¹ * (‖fderiv ℝ ρ x‖ ^ 2 + q ^ 2 * ‖fderiv ℝ s x‖ ^ 2) := by
      field_simp; ring

/-- A19.  From a trial family with the density `r`, `h^d r` close to `ρ`, to the density
`h^{-d}ρ`. -/
theorem correction (hd : 2 ≤ d) (hρ : InClass (.periodic Λ) ρ) :
    ∃ A c, 0 ≤ A ∧ 0 < c ∧ ∀ h, 0 < h → ∀ t, 0 < t → t < 1 → ∀ (g : ℕ → L2 d) (r : Pos d → ℝ),
      IsBessel (orbit (latt Λ) g) → ContDiff ℝ 1 r → (∀ x, 0 ≤ r x) →
      (∀ a x, r (x + latt Λ a) = r x) →
      (∀ᵐ x, ∑' p, ‖orbit (latt Λ) g p x‖ₑ ^ 2 = ENNReal.ofReal (r x)) →
      ∑' n, dirichlet (g n : Pos d → ℂ) ≠ ⊤ → (∀ x, |h ^ d * r x - ρ x| ≤ c * t) →
      h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal ≤
        (1 - t) * (h ^ (d + 2) * (∑' n, dirichlet (g n : Pos d → ℂ)).toReal) +
          t * bulkR (Geom.cell d (.periodic Λ)) ρ -
          (1 - t) * (∫ x in Geom.cell d (.periodic Λ), potential ρ x * (h ^ d * r x - ρ x)) +
          A * (t⁻¹ * (∫ x in Geom.cell d (.periodic Λ), (h ^ d * r x - ρ x) ^ 2) +
            h ^ 2 * (t + t⁻¹ * ∫ x in Geom.cell d (.periodic Λ),
              ‖h ^ d • fderiv ℝ r x - fderiv ℝ ρ x‖ ^ 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hΛ : 0 < Λ := hρ.geom.1
  have hper : ∀ a x, ρ (x + latt Λ a) = ρ x := hρ.geom.2
  have hρ1 : ContDiff ℝ 1 ρ := hρ.smooth.of_le (by norm_cast)
  obtain ⟨A₁, c, hA₁, hc, HB⟩ := bulkR_le_expansion hd1 hρ
  obtain ⟨C₂, hC₂, HP⟩ := percell_upper hd
  set Q := Geom.cell d (.periodic Λ) with hQ
  set G := ∫ x in Q, ‖fderiv ℝ ρ x‖ ^ 2 with hG
  have hG0 : 0 ≤ G := integral_nonneg fun x => by positivity
  set A₂ := C₂ * (2 * c)⁻¹ with hA₂
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂ * (G + 1), c, by positivity, hc,
    fun h hh t ht ht1 g r hg hr hr0 hrp hgr hE hclose => ?_⟩
  set s : Pos d → ℝ := fun x => h ^ d * r x - ρ x with hs
  have hs1 : ContDiff ℝ 1 s := (contDiff_const.mul hr).sub hρ1
  have hsd (x : Pos d) : fderiv ℝ s x = h ^ d • fderiv ℝ r x - fderiv ℝ ρ x :=
    (((hr.differentiable one_ne_zero x).hasFDerivAt.const_mul (h ^ d)).sub
      (hρ1.differentiable one_ne_zero x).hasFDerivAt).fderiv
  simp_rw [← hsd]
  change _ ≤ _ - (1 - t) * (∫ x in Q, potential ρ x * s x) +
    _ * (t⁻¹ * (∫ x in Q, s x ^ 2) + _)
  set S₀ := ∫ x in Q, s x ^ 2
  set S₁ := ∫ x in Q, ‖fderiv ℝ s x‖ ^ 2
  set I := ∫ x in Q, potential ρ x * s x with hI
  have hS₀ : 0 ≤ S₀ := integral_nonneg fun x => by positivity
  have hS₁ : 0 ≤ S₁ := integral_nonneg fun x => by positivity
  set q := (1 - t) / t with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) ht.le
  have htq : t * q = 1 - t := by rw [hq]; field_simp
  have htq2 : t * q ^ 2 ≤ t⁻¹ := by
    have e : t * q ^ 2 = (1 - t) ^ 2 * t⁻¹ := by rw [hq]; field_simp
    rw [e]
    exact mul_le_of_le_one_left (inv_nonneg.2 ht.le) (pow_le_one₀ (by linarith) (by linarith))
  -- the density `ρ'`
  set ρ' : Pos d → ℝ := fun x => ρ x - q * s x with hρ'
  have hρ'1 : ContDiff ℝ 1 ρ' := hρ1.sub (contDiff_const.mul hs1)
  have e1 (x : Pos d) : ρ' x - ρ x = -q * s x := by simp only [hρ']; ring
  obtain ⟨hpos, hbulk⟩ := HB ρ' hρ'1.continuous fun x => by
    rw [e1, abs_mul, abs_neg, abs_of_nonneg hq0]
    calc q * |s x| ≤ q * (c * t) := by gcongr; exact hclose x
      _ = (1 - t) * c := by rw [← htq]; ring
      _ ≤ c := mul_le_of_le_one_left hc.le (by linarith)
  have hbulk' : bulkR Q ρ' ≤ bulkR Q ρ - q * I + A₁ * (q ^ 2 * S₀) := by
    refine hbulk.trans_eq ?_
    have i1 : ∫ x in Q, potential ρ x * (ρ' x - ρ x) = -q * I := by
      rw [hI, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by simp only [e1]; ring)
    have i2 : ∫ x in Q, (ρ' x - ρ x) ^ 2 = q ^ 2 * S₀ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by simp only [e1]; ring)
    rw [i1, i2]; ring
  have hgrad : gradR Q ρ' ≤ (2 * c)⁻¹ * (G + q ^ 2 * S₁) := gradR_sub_le hc hρ1 hs1 q hρ' hpos
  -- the energy of `h^{-d} ρ'`
  have hN : (0 : ℝ) < (h ^ d)⁻¹ := by positivity
  obtain ⟨hT', hT⟩ := HP Λ (mult (h ^ d)⁻¹ ρ') hΛ (contDiff_const.mul hρ'1)
    (fun x => mul_pos hN (hc.trans_le (hpos x))) fun a x => by
      simp only [mult, hρ', hs, hper, hrp]
  have hT2 : h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ')).toReal ≤
      bulkR Q ρ' + h ^ 2 * (C₂ * gradR Q ρ') := by
    calc _ ≤ h ^ (d + 2) * (bulkR Q (mult (h ^ d)⁻¹ ρ') + C₂ * gradR Q (mult (h ^ d)⁻¹ ρ')) := by
          gcongr
      _ = h ^ (d + 2) * bulkR Q (mult (h ^ d)⁻¹ ρ') +
          C₂ * (h ^ (d + 2) * gradR Q (mult (h ^ d)⁻¹ ρ')) := by ring
      _ = _ := by
          rw [pow_mul_bulkR_mult hd1 Q (fun x => hc.le.trans (hpos x)) hh,
            pow_mul_gradR_mult Q ρ' hh]
          ring
  -- convexity
  have hmix : mult (h ^ d)⁻¹ ρ = fun x => (1 - t) * r x + t * mult (h ^ d)⁻¹ ρ' x := by
    funext x
    have e2 : (h ^ d)⁻¹ * h ^ d = 1 := inv_mul_cancel₀ (by positivity)
    simp only [mult, hρ', hs]
    linear_combination (h ^ d)⁻¹ * (h ^ d * r x - ρ x) * htq + (1 - t) * r x * e2
  have hconv := latInf_convex (Λ := Λ) (r := r) (r' := mult (h ^ d)⁻¹ ρ') (.of_forall hr0)
    (.of_forall fun x => (mul_pos hN (hc.trans_le (hpos x))).le) (a := 1 - t) (b := t)
    (by linarith) ht.le (by ring)
  rw [← hmix] at hconv
  have hfam : latInf (latt Λ) r ≤ ∑' n, dirichlet (g n : Pos d → ℂ) :=
    iInf_le_of_le g (iInf_le_of_le hg (iInf_le _ hgr))
  have hconv' : (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal ≤
      (1 - t) * (∑' n, dirichlet (g n : Pos d → ℂ)).toReal +
        t * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ')).toReal := by
    have f1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - t)) hE
    have f2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t)) hT'
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩)
      (hconv.trans (by gcongr))
    rwa [ENNReal.toReal_add f1 f2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht.le] at h1
  -- the sum
  set E := (∑' n, dirichlet (g n : Pos d → ℂ)).toReal
  set T' := (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ')).toReal
  have hA₂' : C₂ * gradR Q ρ' ≤ A₂ * (G + q ^ 2 * S₁) := by
    rw [hA₂, mul_assoc]; gcongr
  calc h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal
      ≤ h ^ (d + 2) * ((1 - t) * E + t * T') := by gcongr
    _ = (1 - t) * (h ^ (d + 2) * E) + t * (h ^ (d + 2) * T') := by ring
    _ ≤ (1 - t) * (h ^ (d + 2) * E) + t * ((bulkR Q ρ - q * I + A₁ * (q ^ 2 * S₀)) +
        h ^ 2 * (A₂ * (G + q ^ 2 * S₁))) := by
        gcongr
        exact hT2.trans (by gcongr)
    _ = (1 - t) * (h ^ (d + 2) * E) + t * bulkR Q ρ - (1 - t) * I +
        (A₁ * (t * q ^ 2 * S₀) + A₂ * (h ^ 2 * (t * G + t * q ^ 2 * S₁))) := by
        linear_combination -I * htq
    _ ≤ (1 - t) * (h ^ (d + 2) * E) + t * bulkR Q ρ - (1 - t) * I +
        (A₁ * (t⁻¹ * S₀) + A₂ * (h ^ 2 * (t * G + t⁻¹ * S₁))) := by gcongr
    _ ≤ _ := by
        have t0 : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
        have g1 : 0 ≤ A₂ * (G + 1) * (t⁻¹ * S₀) := by positivity
        have g2 : 0 ≤ A₁ * (h ^ 2 * (t + t⁻¹ * S₁)) := by positivity
        have g3 : 0 ≤ A₂ * (h ^ 2 * (t + G * (t⁻¹ * S₁))) := by positivity
        linear_combination g1 + g2 + g3

end Asm

end NextOrder
