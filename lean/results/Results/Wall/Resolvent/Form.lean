import Results.Wall.Resolvent.Hardy
import Results.Wall.Resolvent.Space

/-! Package A57, helpers: the polar form `qf`, its properties and the form on the Hilbert space. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- The polar form of `A.q (fun _ => 0)`. -/
def PairSys.qf {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}
    (A : PairSys ρ R C₁ K₀ ε u) (w w' : ZState r n) : ℂ :=
  (∑ l, ∑ a, ((1 / 4 : ℂ) * (∫ z, starRingEnd ℂ (w.g 0 a l z) * w'.g 0 a l z)
      + ∑ j : Fin n, (1 / 2 : ℂ) * ∫ z, starRingEnd ℂ (w.g j.succ a l z) * w'.g j.succ a l z))
    + (∑ l, ∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ)
        * (starRingEnd ℂ (w.w l z) * w'.w l z))
    + inner ℂ w.toZL (A.𝔇 w'.toZL)

namespace Res

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The complex integral of `conj f * f` is the real integral of `‖f‖²`. -/
theorem integral_conj_self {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℂ) :
    ∫ z, conj (f z) * f z ∂μ = ((∫ z, ‖f z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Complex.conj_mul']
  push_cast
  rfl

/-- `qf` is Hermitian. -/
theorem conj_qf (A : PairSys ρ R C₁ K₀ ε u) (w w' : ZState r n) :
    conj (A.qf w w') = A.qf w' w := by
  have h : ∀ f g : Pos (n + 2) → ℂ, conj (∫ z, conj (f z) * g z) = ∫ z, conj (g z) * f z := by
    intro f g
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [map_mul, Complex.conj_conj, mul_comm]
  have hv : ∀ l, conj (∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ)
        * (conj (w.w l z) * w'.w l z))
      = ∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ)
        * (conj (w'.w l z) * w.w l z) := by
    intro l
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, map_mul, Complex.conj_conj, mul_comm (w.w l z)]
  have hd : conj (inner ℂ w.toZL (A.𝔇 w'.toZL) : ℂ) = inner ℂ w'.toZL (A.𝔇 w.toZL) := by
    rw [inner_conj_symm]
    exact A.remote.sa.isSymmetric w'.toZL w.toZL
  have h4 : conj (1 / 4 : ℂ) = 1 / 4 := by simp [map_ofNat]
  have h2 : conj (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
  unfold PairSys.qf
  simp only [map_add, map_sum, map_mul, h, hv, hd, h4, h2]

/-- The real part of `qf w w` is the form `q(0)`. -/
theorem qf_self (A : PairSys ρ R C₁ K₀ ε u) (w : ZState r n) :
    A.qf w w = (A.q (fun _ => 0) w : ℂ) := by
  have him : conj (A.qf w w) = A.qf w w := conj_qf A w w
  rw [← Complex.conj_eq_iff_re.1 him]
  congr 1
  have hv : ∀ l, ∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ)
        * (conj (w.w l z) * w.w l z)
      = ((∫ z, (zpot A.mol A.E 0 (z 1) (spec z) + C₁) * ‖w.w l z‖ ^ 2 : ℝ) : ℂ) := by
    intro l
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Complex.conj_mul']
    push_cast
    rfl
  have h4 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by simp
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
  unfold PairSys.qf PairSys.q ZState.q ZState.kin
  simp only [integral_conj_self, hv, h4, h2, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_add, Complex.add_re, Complex.ofReal_re]

/-- Positivity (7.3) at `x = 0`. -/
theorem q_nonneg (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) (hK : 0 < K₀) (w : ZState r n)
    (hs : ∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) : 0 ≤ A.q (fun _ => 0) w := by
  have h := A.pos (fun _ => 0) measurable_const w fun l z hz =>
    ⟨by rw [norm_zero]; linarith, hs l z hz⟩
  have h0 : 0 ≤ w.nrm R := by
    unfold ZState.nrm
    refine Finset.sum_nonneg fun l _ => add_nonneg (Finset.sum_nonneg fun a _ =>
      add_nonneg (integral_nonneg fun z => by positivity) (Finset.sum_nonneg fun j _ =>
        integral_nonneg fun z => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (by positivity))) (integral_nonneg fun z => by positivity)
  exact nonneg_of_mul_nonneg_right (h0.trans h) hK

/-! ### The form on the Hilbert space -/

/-- The bound for the potential with the norm of the space. -/
theorem vpot_bound (mol : Molecule) (E C₁ : ℝ) (ρ : ℝ) (r n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (X : Sp ρ r n) (l : Lab r n),
      Integrable (fun z => |vpot mol E C₁ z| * ‖(X : Amb r n) none l z‖ ^ 2) ∧
        ∫ z, |vpot mol E C₁ z| * ‖(X : Amb r n) none l z‖ ^ 2 ≤ K * ‖X‖ ^ 2 := by
  obtain ⟨K₁, K₂, h1, h2, h⟩ := good_vpot (n := n) mol E C₁
  refine ⟨K₁ * (1 / 4 + 4 * (((n : ℝ) + 1) * 3)) + K₂, by positivity, fun X l => ?_⟩
  have hw := (mem_Sp.1 X.2).1
  obtain ⟨i, b⟩ := h (fun z => (X : Amb r n) none l z)
    (fun j a z => (X : Amb r n) (some (j, a)) l z) (Lp.memLp _) (fun j a => Lp.memLp _)
    (fun j a => hw j a l) 1 one_pos
  refine ⟨i, b.trans ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖X‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have hc : ∀ (i : Idx n), ∫ z, ‖(X : Amb r n) i l z‖ ^ 2 ≤ N := by
    intro i
    have e : ∫ z, ‖(X : Amb r n) i l z‖ ^ 2 = ‖(X : Amb r n) i l‖ ^ 2 := by
      rw [← D69N.norm_toLp_sq (Lp.memLp ((X : Amb r n) i l)), Lp.toLp_coeFn]
    have e' : ‖X‖ = ‖(X : Amb r n)‖ := rfl
    rw [e, hN, e']
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((PiLp.norm_apply_le _ l).trans (PiLp.norm_apply_le _ i)) 2
  have hg : ∑ j : Fin (n + 1), ∑ a : Fin 3, ∫ z, ‖(X : Amb r n) (some (j, a)) l z‖ ^ 2
      ≤ (((n : ℝ) + 1) * 3) * N := by
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => hc (some (j, a))).trans_eq ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have h0 := hc none
  have p : 0 ≤ ∫ z, ‖(X : Amb r n) none l z‖ ^ 2 := integral_nonneg fun z => by positivity
  have s1 : (∫ z, ‖(X : Amb r n) none l z‖ ^ 2) / (4 * 1)
      + 1 * (4 * ∑ j : Fin (n + 1), ∑ a : Fin 3, ∫ z, ‖(X : Amb r n) (some (j, a)) l z‖ ^ 2)
      ≤ (1 / 4 + 4 * (((n : ℝ) + 1) * 3)) * N := by
    linarith
  have s2 := mul_le_mul_of_nonneg_left s1 h1
  have s3 := mul_le_mul_of_nonneg_left h0 h2
  linarith

/-- Multiplication of the function component by a weight whose square is at most `|V|`. -/
theorem exists_mulV (mol : Molecule) (E C₁ : ℝ) (ρ : ℝ) (r n : ℕ) {h : Pos (n + 2) → ℝ}
    (hm : Measurable h) (hle : ∀ z, h z ^ 2 ≤ |vpot mol E C₁ z|) (l : Lab r n) :
    ∃ M : Sp ρ r n →L[ℂ] L2 n, ∀ X : Sp ρ r n,
      M X =ᵐ[volume] fun z => (h z : ℂ) * (X : Amb r n) none l z := by
  obtain ⟨K, hK, hb⟩ := vpot_bound mol E C₁ ρ r n
  have key : ∀ X : Sp ρ r n,
      MemLp (fun z => (h z : ℂ) * (X : Amb r n) none l z) 2 volume ∧
        ∫ z, ‖(h z : ℂ) * (X : Amb r n) none l z‖ ^ 2 ≤ K * ‖X‖ ^ 2 := by
    intro X
    obtain ⟨i, b⟩ := hb X l
    have mm : AEStronglyMeasurable (fun z => (h z : ℂ) * (X : Amb r n) none l z) volume :=
      (Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have le : ∀ z, ‖(h z : ℂ) * (X : Amb r n) none l z‖ ^ 2
        ≤ |vpot mol E C₁ z| * ‖(X : Amb r n) none l z‖ ^ 2 := by
      intro z
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hle z) (sq_nonneg _)
    have j : Integrable fun z => ‖(h z : ℂ) * (X : Amb r n) none l z‖ ^ 2 := by
      refine i.mono' (mm.norm.pow 2) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le z
    exact ⟨(memLp_two_iff_integrable_sq_norm mm).2 j, (integral_mono j i le).trans b⟩
  have ae : ∀ X : Sp ρ r n, (((key X).1.toLp _ : L2 n) : Pos (n + 2) → ℂ)
      =ᵐ[volume] fun z => (h z : ℂ) * (X : Amb r n) none l z := fun X => (key X).1.coeFn_toLp
  let T : Sp ρ r n →ₗ[ℂ] L2 n :=
    { toFun := fun X => (key X).1.toLp _
      map_add' := fun X Y => by
        refine Lp.ext ?_
        filter_upwards [ae (X + Y), Lp.coeFn_add ((key X).1.toLp _) ((key Y).1.toLp _), ae X, ae Y,
          Lp.coeFn_add ((X : Amb r n) none l) ((Y : Amb r n) none l)] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        have e : ((X + Y : Sp ρ r n) : Amb r n) none l
            = (X : Amb r n) none l + (Y : Amb r n) none l := rfl
        rw [e, h5, Pi.add_apply, mul_add]
      map_smul' := fun c X => by
        refine Lp.ext ?_
        filter_upwards [ae (c • X), Lp.coeFn_smul c ((key X).1.toLp _), ae X,
          Lp.coeFn_smul c ((X : Amb r n) none l)] with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        have e : ((c • X : Sp ρ r n) : Amb r n) none l = c • (X : Amb r n) none l := rfl
        rw [e, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  refine ⟨T.mkContinuous (Real.sqrt K) fun X => ?_, ae⟩
  have h2 : ‖T X‖ ^ 2 ≤ (Real.sqrt K * ‖X‖) ^ 2 := by
    change ‖(key X).1.toLp _‖ ^ 2 ≤ _
    rw [D69N.norm_toLp_sq, mul_pow, Real.sq_sqrt hK]
    exact (key X).2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2

/-- A component on the space. -/
def cS (ρ : ℝ) (i : Idx n) (l : Lab r n) : Sp ρ r n →L[ℂ] L2 n :=
  cp i l ∘L (Sp ρ r n).subtypeL

/-- `lam` times `qf` is a bounded form on the Hilbert space. -/
theorem exists_form (A : PairSys ρ R C₁ K₀ ε u) (lam : ℝ) :
    ∃ a : Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ, ∀ (X Y : Sp ρ r n) (w w' : ZState r n),
      Rep X w → Rep Y w' → a X Y = (lam : ℂ) * A.qf w w' := by
  set V := vpot (n := n) A.mol A.E C₁ with hV
  have mV : Measurable V := meas_vpot A.mol A.E C₁
  set h₁ : Pos (n + 2) → ℝ := fun z => Real.sqrt |V z| with hh₁
  set h₂ : Pos (n + 2) → ℝ := fun z => V z / Real.sqrt |V z| with hh₂
  have m1 : Measurable h₁ := mV.norm.sqrt
  have m2 : Measurable h₂ := mV.div m1
  have sq1 : ∀ z, h₁ z ^ 2 = |V z| := fun z => Real.sq_sqrt (abs_nonneg _)
  have sq2 : ∀ z, h₂ z ^ 2 ≤ |V z| := by
    intro z
    simp only [hh₂]
    rw [div_pow, Real.sq_sqrt (abs_nonneg _), ← sq_abs]
    rw [pow_two, mul_self_div_self]
  have prod : ∀ z, h₁ z * h₂ z = V z := by
    intro z
    simp only [hh₁, hh₂]
    by_cases h : V z = 0
    · simp [h]
    · have : Real.sqrt |V z| ≠ 0 := (Real.sqrt_ne_zero (abs_nonneg _)).2 (abs_ne_zero.2 h)
      rw [mul_div_cancel₀ _ this]
  choose M₁ hM₁ using fun l => exists_mulV A.mol A.E C₁ ρ r n m1 (fun z => (sq1 z).le) l
  choose M₂ hM₂ using fun l => exists_mulV A.mol A.E C₁ ρ r n m2 sq2 l
  set B : Idx n → Lab r n → (Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ) := fun i l =>
    (innerSL ℂ).bilinearComp (cS ρ i l) (cS ρ i l) with hB
  set P : Lab r n → (Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ) := fun l =>
    (innerSL ℂ).bilinearComp (M₁ l) (M₂ l) with hP
  set D : Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ :=
    (innerSL ℂ).bilinearComp (iota ρ r n) (A.𝔇 ∘L iota ρ r n) with hD
  set kin : Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ := ∑ l, ∑ a,
    ((1 / 4 : ℂ) • B (some (0, a)) l + ∑ j : Fin n, (1 / 2 : ℂ) • B (some (j.succ, a)) l) with hkin
  refine ⟨(lam : ℂ) • (kin + (∑ l, P l) + D), fun X Y w w' hX hY => ?_⟩
  have sum1 : ∀ (F : Lab r n → (Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ)),
      (∑ l, F l) X Y = ∑ l, F l X Y := by
    intro F
    rw [sum_apply, sum_apply]
  have sum2 : ∀ (F : Fin 3 → (Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ)),
      (∑ a, F a) X Y = ∑ a, F a X Y := by
    intro F
    rw [sum_apply, sum_apply]
  have sum3 : ∀ (F : Fin n → (Sp ρ r n →L⋆[ℂ] Sp ρ r n →L[ℂ] ℂ)),
      (∑ j, F j) X Y = ∑ j, F j X Y := by
    intro F
    rw [sum_apply, sum_apply]
  have eB : ∀ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n),
      B (some (j, a)) l X Y = ∫ z, conj (w.g j a l z) * w'.g j a l z := by
    intro j a l
    change (inner ℂ ((X : Amb r n) (some (j, a)) l) ((Y : Amb r n) (some (j, a)) l) : ℂ) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hX.2 j a l, hY.2 j a l] with z e e'
    rw [e, e', RCLike.inner_apply, mul_comm]
  have eP : ∀ l, P l X Y = ∫ z, ((zpot A.mol A.E 0 (z 1) (spec z) + C₁ : ℝ) : ℂ)
      * (conj (w.w l z) * w'.w l z) := by
    intro l
    change (inner ℂ (M₁ l X) (M₂ l Y) : ℂ) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hM₁ l X, hM₂ l Y, hX.1 l, hY.1 l] with z e e' f f'
    change _ = (V z : ℂ) * _
    rw [e, e', f, f', RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← prod z]
    push_cast
    ring
  have eD : D X Y = inner ℂ w.toZL (A.𝔇 w'.toZL) := by
    change (inner ℂ (iota ρ r n X) (A.𝔇 (iota ρ r n Y)) : ℂ) = _
    rw [hX.toZL, hY.toZL]
  rw [smul_apply, smul_apply, smul_eq_mul]
  congr 1
  unfold PairSys.qf
  rw [add_apply, add_apply, add_apply, add_apply, eD, sum1 P]
  simp only [eP]
  congr 2
  rw [hkin, sum1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_apply, add_apply, sum3, smul_apply, smul_apply, smul_eq_mul, eB]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_apply, smul_apply, smul_eq_mul, eB]

end Res

end Results.Wall
