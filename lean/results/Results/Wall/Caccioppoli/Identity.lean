import Results.Wall.Caccioppoli.Tools
import D69N.Route.OperatorCoreAuxHardy

/-! Package A40, helpers: the energy identity with a cut-off. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Molecule HasWeakPartial)

noncomputable section

namespace Results.Wall.Cacc

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-! ### Hardy's inequality in `x` -/

/-- Hardy's inequality in the variable `x = z 0`. -/
theorem hardy_x (V : H1Fun (n + 2)) :
    Integrable (fun z => ‖V.u z‖ ^ 2 / ‖z 0‖ ^ 2) ∧
      ∫ z, ‖V.u z‖ ^ 2 / ‖z 0‖ ^ 2 ≤ 4 * ∑ a, ∫ z, ‖V.d 0 a z‖ ^ 2 := by
  refine D69N.integral_norm_sq_div_norm_sq_le_of_hasWeakPartial V.u (fun a => V.d 0 a) 0
    V.u_memLp (fun a => V.d_memLp 0 a) (fun a => V.weak 0 a) (r := fun z => z 0)
    (differentiable_apply 0) fun z a => ?_
  rw [(hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 2)) z).fderiv]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same]

/-- The Coulomb energy of the pair is finite. -/
theorem integrable_cou_x (V : H1Fun (n + 2)) :
    Integrable fun z => cou (z 0) * ‖V.u z‖ ^ 2 := by
  have h0 : Integrable fun z => ‖V.u z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm V.u_memLp.aestronglyMeasurable).1 V.u_memLp
  have mc : Measurable fun z : Pos (n + 2) => cou (z 0) :=
    measurable_const.div (measurable_pi_apply 0).norm
  refine (h0.add (hardy_x V).1).mono'
    (mc.aestronglyMeasurable.mul (V.u_memLp.aestronglyMeasurable.norm.pow 2))
    (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, cou]
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  set t := ‖z 0‖
  have ht : 1 / t ≤ 1 + 1 / t ^ 2 := by
    have : 1 / t ^ 2 = (1 / t) ^ 2 := by rw [div_pow, one_pow]
    rw [this]
    nlinarith [sq_nonneg (1 / t - 1)]
  calc 1 / t * ‖V.u z‖ ^ 2 ≤ (1 + 1 / t ^ 2) * ‖V.u z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = ‖V.u z‖ ^ 2 + ‖V.u z‖ ^ 2 / t ^ 2 := by ring

/-! ### The cut amplitude -/

/-- `ϖ u` as an `H²` function. -/
def cutH (A : PairSys ρ R C₁ K₀ ε u) {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ) (l : Lab r n) :
    H2Fun (n + 2) :=
  Reg.mulH2 (A.h2 l) ϖ h1

/-- `ϖ u`. -/
theorem cutH_u (A : PairSys ρ R C₁ K₀ ε u) {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ)
    (l : Lab r n) (z : Pos (n + 2)) : (cutH A h1 l).u z = (ϖ z : ℂ) * u l z := by
  change (ϖ z : ℂ) * (A.h2 l).u z = _
  rw [A.h2u]

/-- The derivatives of `ϖ u`. -/
theorem cutH_d (A : PairSys ρ R C₁ K₀ ε u) {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ)
    (l : Lab r n) (j : Fin (n + 2)) (a : Fin 3) (z : Pos (n + 2)) :
    (cutH A h1 l).d j a z = (ϖ z : ℂ) * (A.h2 l).d j a z + (pd ϖ j a z : ℂ) * u l z := by
  change (ϖ z : ℂ) * (A.h2 l).d j a z + (pd ϖ j a z : ℂ) * (A.h2 l).u z = _
  rw [A.h2u]

/-- `ϖ u` as a `ZState`. -/
def cutZ (A : PairSys ρ R C₁ K₀ ε u) {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ) (h2 : Blind ρ ϖ) :
    ZState r n where
  w l := (cutH A h1 l).u
  g j a l := (cutH A h1 l).d j.succ a
  w_memLp l := (cutH A h1 l).u_memLp
  g_memLp j a l := (cutH A h1 l).d_memLp j.succ a
  weak j a l := (cutH A h1 l).weak j.succ a
  anti π a s := by
    filter_upwards [A.anti π a s] with z hz
    simp only [cutH_u]
    rw [h2.1 π z, hz]
    ring

/-! ### The identity -/

/-- The energy identity for one label; `a` is `u` in the Hilbert space. -/
theorem label_identity (A : PairSys ρ R C₁ K₀ ε u) {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ)
    (h2 : Blind ρ ϖ) (h3 : ∀ z, ϖ z ≠ 0 → z ∈ pairJ ρ n) (a : ZL r n)
    (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] u l) (l : Lab r n) :
    (∑ i, ∫ z, ‖(cutH A h1 l).d 0 i z‖ ^ 2)
      + (∑ i, ((1 / 4) * (∫ z, ‖(cutH A h1 l).d (Fin.succ 0) i z‖ ^ 2)
          + ∑ j : Fin n, (1 / 2) * ∫ z, ‖(cutH A h1 l).d j.succ.succ i z‖ ^ 2))
      + (∫ z, cou (z 0) * ‖(cutH A h1 l).u z‖ ^ 2)
      + (∫ z, (zpot A.mol A.E (z 0) (z 1) (spec z) + C₁) * ‖(cutH A h1 l).u z‖ ^ 2)
      + (∫ z, ((ϖ z : ℂ) * ((ϖ z : ℂ) * conj (u l z))) * A.𝔇 a l z).re
      = ∫ z, ((gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
          + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re) := by
  set U := A.h2 l with hU
  have eU : U.u = u l := A.h2u l
  set D := cutH A h1 l with hD
  set T : Pos (n + 2) → ℂ := fun z => (ϖ z : ℂ) * ((ϖ z : ℂ) * conj (u l z)) with hT
  obtain ⟨B, hB⟩ := Reg.bdd_of_smoothBdd h1
  have Du : ∀ z, D.u z = (ϖ z : ℂ) * u l z := fun z => cutH_u A h1 l z
  have Tm : MemLp T 2 volume := by
    have h := (Reg.memLp_real_mul h1.1.continuous hB D.u_memLp).star
    refine (memLp_congr_ae (ae_of_all _ fun z => ?_)).1 h
    simp only [hT, Pi.star_apply, Du, RCLike.star_def, map_mul, Complex.conj_ofReal]
  have iTf : Integrable fun z => T z * A.f l z := Tm.integrable_mul (A.f_memLp l)
  have iTD : Integrable fun z => T z * A.𝔇 a l z := Tm.integrable_mul (Lp.memLp (A.𝔇 a l))
  have iw : Integrable fun z => ‖D.u z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm D.u_memLp.aestronglyMeasurable).1 D.u_memLp
  have icou : Integrable fun z => cou (z 0) * ‖D.u z‖ ^ 2 := integrable_cou_x D.toH1Fun
  have ipot : Integrable fun z => zpot A.mol A.E (z 0) (z 1) (spec z) * ‖D.u z‖ ^ 2 :=
    zpot_integrable A.mol A.E (T := id) measurable_id (cutZ A h1 h2) l
  have V : ∀ j i, Integrable (fun z => T z * U.dd j i j i z) ∧
      Integrable (fun z => pd ϖ j i z ^ 2 * ‖u l z‖ ^ 2) ∧
      (∫ z, ‖D.d j i z‖ ^ 2) = (∫ z, pd ϖ j i z ^ 2 * ‖u l z‖ ^ 2)
        - (∫ z, T z * U.dd j i j i z).re := by
    intro j i
    have h := one_var U h1 j i
    rw [eU] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have e : (fun z => ‖D.d j i z‖ ^ 2)
        = fun z => ‖(ϖ z : ℂ) * U.d j i z + (pd ϖ j i z : ℂ) * u l z‖ ^ 2 := by
      funext z
      rw [hD, cutH_d]
    rw [e]
    exact h.2.2
  have W : ∀ j : Fin (n + 2), (∑ i, ∫ z, ‖D.d j i z‖ ^ 2)
      = (∑ i, ∫ z, pd ϖ j i z ^ 2 * ‖u l z‖ ^ 2) - ∑ i, (∫ z, T z * U.dd j i j i z).re := by
    intro j
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (V j i).2.2
  -- the kinetic energy of all variables
  have kin : (∑ i, ∫ z, ‖D.d 0 i z‖ ^ 2)
      + (∑ i, ((1 / 4) * (∫ z, ‖D.d (Fin.succ 0) i z‖ ^ 2)
          + ∑ j : Fin n, (1 / 2) * ∫ z, ‖D.d j.succ.succ i z‖ ^ 2))
      = ∑ j : Fin (n + 2), wt j * ∑ i, ∫ z, ‖D.d j i z‖ ^ 2 := by
    rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
    have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
    have w1 : wt (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 / 4 := rfl
    have w2 : ∀ j : Fin n, wt j.succ.succ = 1 / 2 := fun j => rfl
    simp only [w0, w1, w2, one_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
      (t := (Finset.univ : Finset (Fin n)))]
  -- the gradient of the cut-off
  have grad : (∑ j : Fin (n + 2), wt j * ∑ i, ∫ z, pd ϖ j i z ^ 2 * ‖u l z‖ ^ 2)
        = ∫ z, gradSq ϖ z * ‖u l z‖ ^ 2 ∧ Integrable fun z => gradSq ϖ z * ‖u l z‖ ^ 2 := by
    have e : (fun z => gradSq ϖ z * ‖u l z‖ ^ 2)
        = fun z => ∑ j, wt j * ∑ i, pd ϖ j i z ^ 2 * ‖u l z‖ ^ 2 := by
      funext z
      simp only [gradSq, Finset.sum_mul, mul_assoc]
    have i1 : ∀ j : Fin (n + 2),
        Integrable fun z => wt j * ∑ i, pd ϖ j i z ^ 2 * ‖u l z‖ ^ 2 := fun j =>
      (integrable_finsetSum _ fun i _ => (V j i).2.1).const_mul _
    rw [e]
    refine ⟨?_, integrable_finsetSum _ fun j _ => i1 j⟩
    rw [integral_finsetSum _ fun j _ => i1 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (V j i).2.1]
  -- the equation, tested with `ϖ² u`
  have test : (∑ j : Fin (n + 2), wt j * ∑ i, -(∫ z, T z * U.dd j i j i z).re)
      = (∫ z, T z * A.f l z).re - (∫ z, cou (z 0) * ‖D.u z‖ ^ 2)
        - (∫ z, zpot A.mol A.E (z 0) (z 1) (spec z) * ‖D.u z‖ ^ 2)
        - (∫ z, T z * A.𝔇 a l z).re := by
    set S : Pos (n + 2) → ℂ := fun z =>
      ∑ j, (wt j : ℂ) * ∑ i, T z * U.dd j i j i z with hS
    have iS1 : ∀ j : Fin (n + 2),
        Integrable fun z => (wt j : ℂ) * ∑ i, T z * U.dd j i j i z := fun j =>
      (integrable_finsetSum _ fun i _ => (V j i).1).const_mul _
    have iS : Integrable S := integrable_finsetSum _ fun j _ => iS1 j
    have intS : ∫ z, S z = ∑ j, (wt j : ℂ) * ∑ i, ∫ z, T z * U.dd j i j i z := by
      simp only [hS]
      rw [integral_finsetSum _ fun j _ => iS1 j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (V j i).1]
    have e1 : (∑ j : Fin (n + 2), wt j * ∑ i, -(∫ z, T z * U.dd j i j i z).re)
        = ∫ z, -(S z).re := by
      have h : ∫ z, (S z).re = (∫ z, S z).re := integral_re iS
      rw [integral_neg, h, intS]
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Finset.sum_neg_distrib, mul_neg]
    have pt : ∀ᵐ z, -(S z).re = (T z * A.f l z).re - cou (z 0) * ‖D.u z‖ ^ 2
        - zpot A.mol A.E (z 0) (z 1) (spec z) * ‖D.u z‖ ^ 2 - (T z * A.𝔇 a l z).re := by
      filter_upwards [A.eq a ha l] with z hz
      by_cases h0 : ϖ z = 0
      · have t0 : T z = 0 := by simp [hT, h0]
        have d0 : D.u z = 0 := by simp [Du, h0]
        simp [hS, t0, d0]
      have E := hz (h3 z h0)
      have eS : S z = T z * ((∑ i, U.dd 0 i 0 i z) + (1 / 4 : ℂ) * (∑ i, U.dd 1 i 1 i z)
          + (1 / 2 : ℂ) * ∑ j : Fin n, ∑ i, U.dd j.succ.succ i j.succ.succ i z) := by
        simp only [hS]
        rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
        have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
        have w1 : wt (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 / 4 := rfl
        have w2 : ∀ j : Fin n, wt j.succ.succ = 1 / 2 := fun j => rfl
        have s1 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 := Fin.succ_zero_eq_one
        simp only [w0, w1, w2]
        simp only [s1, ← Finset.mul_sum]
        push_cast
        ring
      have eq' : (∑ i, U.dd 0 i 0 i z) + (1 / 4 : ℂ) * (∑ i, U.dd 1 i 1 i z)
          + (1 / 2 : ℂ) * (∑ j : Fin n, ∑ i, U.dd j.succ.succ i j.succ.succ i z)
          = ((cou (z 0) + zpot A.mol A.E (z 0) (z 1) (spec z) : ℝ) : ℂ) * u l z
            + A.𝔇 a l z - A.f l z := by
        linear_combination -E
      have sq : T z * u l z = ((‖D.u z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Du, Complex.sq_norm, ← Complex.mul_conj]
        simp only [hT, map_mul, Complex.conj_ofReal]
        ring
      have eS' : S z = ((cou (z 0) * ‖D.u z‖ ^ 2 : ℝ) : ℂ)
          + ((zpot A.mol A.E (z 0) (z 1) (spec z) * ‖D.u z‖ ^ 2 : ℝ) : ℂ)
          + T z * A.𝔇 a l z - T z * A.f l z := by
        rw [eS, eq', Complex.ofReal_mul (cou (z 0)),
          Complex.ofReal_mul (zpot A.mol A.E (z 0) (z 1) (spec z)), ← sq]
        push_cast
        ring
      rw [eS']
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      ring
    have j1 : Integrable fun z => (T z * A.f l z).re := iTf.re
    have j2 : Integrable fun z => (T z * A.𝔇 a l z).re := iTD.re
    have k1 : Integrable fun z => (T z * A.f l z).re - cou (z 0) * ‖D.u z‖ ^ 2 := j1.sub icou
    have k2 : Integrable fun z => (T z * A.f l z).re - cou (z 0) * ‖D.u z‖ ^ 2
        - zpot A.mol A.E (z 0) (z 1) (spec z) * ‖D.u z‖ ^ 2 := k1.sub ipot
    have r1 : ∫ z, (T z * A.f l z).re = (∫ z, T z * A.f l z).re := integral_re iTf
    have r2 : ∫ z, (T z * A.𝔇 a l z).re = (∫ z, T z * A.𝔇 a l z).re := integral_re iTD
    rw [e1, integral_congr_ae pt, integral_sub k2 j2, integral_sub k1 ipot,
      integral_sub j1 icou, r1, r2]
  -- assembly
  have pot : ∫ z, (zpot A.mol A.E (z 0) (z 1) (spec z) + C₁) * ‖D.u z‖ ^ 2
      = (∫ z, zpot A.mol A.E (z 0) (z 1) (spec z) * ‖D.u z‖ ^ 2) + C₁ * ∫ z, ‖D.u z‖ ^ 2 := by
    simp only [add_mul]
    rw [integral_add ipot (iw.const_mul _), integral_const_mul]
  have rhs : ∫ z, ((gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
        + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re)
      = (∫ z, gradSq ϖ z * ‖u l z‖ ^ 2) + C₁ * (∫ z, ‖D.u z‖ ^ 2)
        + (∫ z, T z * A.f l z).re := by
    have e : (fun z => (gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
          + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re)
        = fun z => gradSq ϖ z * ‖u l z‖ ^ 2 + C₁ * ‖D.u z‖ ^ 2 + (T z * A.f l z).re := by
      funext z
      have n1 : ‖D.u z‖ ^ 2 = ϖ z ^ 2 * ‖u l z‖ ^ 2 := by
        rw [Du, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have n2 : (T z * A.f l z).re = ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re := by
        have e : T z * A.f l z
            = ((ϖ z ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (u l z) * A.f l z) := by
          simp only [hT]
          push_cast
          ring
        rw [e, Complex.re_ofReal_mul]
      rw [n1, n2]
      ring
    have j1 : Integrable fun z => (T z * A.f l z).re := iTf.re
    have k1 : Integrable fun z => gradSq ϖ z * ‖u l z‖ ^ 2 + C₁ * ‖D.u z‖ ^ 2 :=
      grad.2.add (iw.const_mul _)
    have r1 : ∫ z, (T z * A.f l z).re = (∫ z, T z * A.f l z).re := integral_re iTf
    rw [e, integral_add k1 j1, integral_add grad.2 (iw.const_mul _), integral_const_mul, r1]
  have total : (∑ j : Fin (n + 2), wt j * ∑ i, ∫ z, ‖D.d j i z‖ ^ 2)
      = (∫ z, gradSq ϖ z * ‖u l z‖ ^ 2)
        + ∑ j : Fin (n + 2), wt j * ∑ i, -(∫ z, T z * U.dd j i j i z).re := by
    rw [← grad.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [W j, Finset.sum_neg_distrib]
    ring
  rw [kin, total, test, pot, rhs]
  ring

/-- The energy identity with a cut-off, with the cut amplitude named. -/
theorem cut_identity (A : PairSys ρ R C₁ K₀ ε u) {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ)
    (h2 : Blind ρ ϖ) (h3 : ∀ z, ϖ z ≠ 0 → z ∈ pairJ ρ n) :
    (∑ l, ∑ i, ∫ z, ‖(cutH A h1 l).d 0 i z‖ ^ 2)
      + (∑ l, ∫ z, cou (z 0) * ‖(cutZ A h1 h2).w l z‖ ^ 2) + A.q id (cutZ A h1 h2)
      = ∑ l, ∫ z, ((gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
          + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re) := by
  set w := cutZ A h1 h2 with hw
  have um : ∀ l, MemLp (u l) 2 volume := fun l => A.h2u l ▸ (A.h2 l).u_memLp
  set a : ZL r n := WithLp.toLp 2 fun l => (um l).toLp (u l) with haa
  have ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] u l := fun l => (um l).coeFn_toLp
  have aanti : TailAnti fun l => (a l : Pos (n + 2) → ℂ) := by
    intro π b s
    have q : MeasurePreserving (fun z : Pos (n + 2) => z ∘ liftP π) volume volume := by
      have hbij : Function.Bijective (liftP π) := by
        refine (Finite.injective_iff_bijective).1 ?_
        intro i j hij
        have key : ∀ k, liftP π.symm (liftP π k) = k := by
          intro k
          refine Fin.cases ?_ (fun k => ?_) k
          · rfl
          refine Fin.cases ?_ (fun k => ?_) k
          · rfl
          · simp [liftP]
        rw [← key i, ← key j, hij]
      have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 2) => E3)
        (Equiv.ofBijective _ hbij).symm)
      have e : (fun z : Pos (n + 2) => z ∘ liftP π)
          = MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 2) => E3)
            (Equiv.ofBijective _ hbij).symm := by
        funext z i
        have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + 2) => E3)
          (Equiv.ofBijective _ hbij).symm (x := z) (Equiv.ofBijective _ hbij i)
        rw [Equiv.symm_apply_apply] at this
        rw [this]
        rfl
      rw [e]
      exact h
    filter_upwards [A.anti π b s, q.quasiMeasurePreserving.ae (ha (b, s ∘ liftP π)),
      ha (b, s)] with z h0 e1 e2
    rw [e1, e2, h0]
  have hb : ∀ l, (w.toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => (ϖ z : ℂ) * a l z := by
    intro l
    filter_upwards [(w.w_memLp l).coeFn_toLp, ha l] with z e1 e2
    change ((w.w_memLp l).toLp (w.w l) : Pos (n + 2) → ℂ) z = _
    rw [e1, e2]
    exact cutH_u A h1 l z
  obtain ⟨B, hB⟩ := Reg.bdd_of_smoothBdd h1
  have comm := A.remote.comm_mul (fun z => (ϖ z : ℂ))
    (Complex.continuous_ofReal.comp h1.1.continuous).measurable
    ⟨B, fun z => by simpa using hB z⟩
    ⟨fun π z => by simp only [h2.1 π z], fun z z' h => by simp only [h2.2 z z' h]⟩
    a w.toZL aanti hb
  have rem : (inner ℂ w.toZL (A.𝔇 w.toZL)).re
      = ∑ l, (∫ z, ((ϖ z : ℂ) * ((ϖ z : ℂ) * conj (u l z))) * A.𝔇 a l z).re := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [comm l, hb l, ha l] with z e1 e2 e3
    rw [e1, e2, e3, RCLike.inner_apply]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have L := fun l => label_identity A h1 h2 h3 a ha l
  unfold PairSys.q ZState.q ZState.kin
  rw [rem, ← Finset.sum_congr rfl fun l _ => L l]
  simp only [Finset.sum_add_distrib]
  have ew : ∀ l z, w.w l z = (cutH A h1 l).u z := fun _ _ => rfl
  have eg : ∀ j i l z, w.g j i l z = (cutH A h1 l).d j.succ i z := fun _ _ _ _ => rfl
  simp only [ew, eg, id_eq]
  ring

end Results.Wall.Cacc
