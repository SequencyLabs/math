import Results.Wall.SmoothStep.Cou

/-! The identity (13.4): the form of `a(x) ∫ b₀ Ξ` against `ζ u`, and the equation. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The form, after the integrations by parts in `c` and `y`. -/
theorem expand (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) {I i : ℕ} (hi : i ≤ I) {h : ℝ}
    {a : E3 → ℂ} (ma : MemLp a 2 volume) (Ξ : ZState r n) (zu : ZState r n)
    (zu1 : ∀ l z, zu.w l z = (zet ρ I i z : ℂ) * u l z)
    (zu2 : ∀ j b l z, zu.g j b l z = (zet ρ I i z : ℂ) * (A.h2 l).d j.succ b z
      + (pd (zet ρ I i) j.succ b z : ℂ) * u l z) :
    A.qf (tenZ a (bb h) ma (memLp_bb h) Ξ) zu
      = (∑ l, (-(∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
            * ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd j.succ b j.succ b z)
          + (∫ z, conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z)
          + ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.𝔇 (uz A).toZL l : Pos (n + 2) → ℂ) z))
        + ∑ l, ∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
          * ((∫ z, conj ((pd (pd (zet ρ I i) j.succ b) j.succ b z : ℂ)
                * ten a (bb h) (Ξ.w l) z) * u l z)
            + 2 * ∫ z, conj ((pd (zet ρ I i) j.succ b z : ℂ)
                * ten a (bb h) (Ξ.g j b l) z) * u l z) := by
  obtain ⟨sZ, bZ, pZ⟩ := zet_props hρ hi n
  set Z : Pos (n + 2) → ℝ := zet ρ I i with hZ
  have mZ : Measurable Z := sZ.1.continuous.measurable
  have aZ : ∀ z, |Z z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have um : ∀ l, MemLp (u l) 2 volume := fun l => (uz A).w_memLp l
  have hee := memLp_bb h
  set P := tenZ a (bb h) ma hee Ξ with hP
  obtain ⟨psi, psi1, psi2⟩ := ZState.exists_mul P (θ := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) sZ bZ.1
  simp only [one_mul] at psi1 psi2
  replace psi1 : ∀ l z, psi.w l z = (Z z : ℂ) * P.w l z := psi1
  have psiP : ∀ l, psi.w l = Psi ρ I i h a Ξ l := fun l => funext fun z => psi1 l z
  set D : Lab r n → Pos (n + 2) → ℂ := fun l => (A.𝔇 (uz A).toZL l : Pos (n + 2) → ℂ) with hD
  have Dz : ∀ l, (A.𝔇 zu.toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => (Z z : ℂ) * D l z := by
    refine A.remote.comm_mul (fun z => (Z z : ℂ)) (Complex.measurable_ofReal.comp mZ)
      ⟨1, fun z => ?_⟩ ⟨fun π z => ?_, fun z z' hz => ?_⟩ (uz A).toZL zu.toZL
      (tailAnti_toZL (uz A)) (fun l => ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact aZ z
    · exact congrArg (fun t : ℝ => (t : ℂ)) (bZ.1 π z)
    · exact congrArg (fun t : ℝ => (t : ℂ)) (bZ.2 z z' hz)
    · filter_upwards [toZL_ae zu l, toZL_ae (uz A) l] with z h1 h2
      rw [h1, h2, zu1]
      rfl
  have Dterm : (inner ℂ P.toZL (A.𝔇 zu.toZL) : ℂ) = ∑ l, ∫ z, conj (psi.w l z) * D l z := by
    rw [inner_toZL]
    refine Finset.sum_congr rfl fun l _ => integral_congr_ae ?_
    filter_upwards [Dz l] with z hz
    rw [hz, psi1, map_mul, Complex.conj_ofReal]
    ring
  have Vterm : ∀ l, ∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (P.w l z) * zu.w l z)
      = ∫ z, conj (psi.w l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z := by
    intro l
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [psi1, zu1, map_mul, Complex.conj_ofReal]
    ring
  have gid : ∀ l b (j : Fin (n + 1)), ∫ z, conj (P.g j b l z) * zu.g j b l z
      = -(∫ z, conj (psi.w l z) * (A.h2 l).dd j.succ b j.succ b z)
        + (∫ z, conj ((pd (pd Z j.succ b) j.succ b z : ℂ) * P.w l z) * u l z)
        + 2 * ∫ z, conj ((pd Z j.succ b z : ℂ) * P.g j b l z) * u l z := by
    intro l b j
    have eψ : ∀ z, psi.g j b l z
        = (Z z : ℂ) * P.g j b l z + (pd Z j.succ b z : ℂ) * P.w l z := fun z => psi2 j b l z
    have wψ := psi.weak j b l
    rw [show psi.w l = fun z => (Z z : ℂ) * P.w l z from funext (psi1 l)] at wψ
    have h1 := grad_ident (A.h2 l) sZ (P.w_memLp l) (P.g_memLp j b l) j.succ b (P.weak j b l)
      (psi.g_memLp j b l) eψ wψ aZ (zg := zu.g j b l) (fun z => by
        rw [A.h2u]
        exact zu2 j b l z)
    rw [h1, A.h2u]
    simp only [psi1]
  rw [qf_eq, Dterm]
  simp only [Vterm, gid, psiP]
  simp only [hP, tenZ]
  simp only [hD, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- The equation (11.1) on the support of `ψ`. -/
theorem eqn (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) {I i : ℕ} (hi : i ≤ I) {h : ℝ}
    (hhρ : h ≤ ρ / 2) {a : E3 → ℂ} (ma : MemLp a 2 volume) (has : ∀ x, a x ≠ 0 → ‖x‖ < h)
    (hcou : MemLp (fun x => a x * (cou x : ℂ)) 2 volume) (Ξ : ZState r n) (l : Lab r n) :
    -(∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
          * ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd j.succ b j.succ b z)
        + (∫ z, conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z)
        + (∫ z, conj (Psi ρ I i h a Ξ l z) * (A.𝔇 (uz A).toZL l : Pos (n + 2) → ℂ) z)
      = (∫ z, conj (Psi ρ I i h a Ξ l z) * A.f l z)
        + (∑ b, ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd 0 b 0 b z)
        - (∫ z, conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z))
        - (∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
            * (conj (Psi ρ I i h a Ξ l z) * u l z))
        + (C₁ : ℂ) * ∫ z, conj (Psi ρ I i h a Ξ l z) * u l z := by
  obtain ⟨sZ, bZ, pZ⟩ := zet_props hρ hi n
  have mZ : Measurable (zet ρ I i : Pos (n + 2) → ℝ) := sZ.1.continuous.measurable
  have aZ : ∀ z : Pos (n + 2), |zet ρ I i z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have um : ∀ l, MemLp (u l) 2 volume := fun l => (uz A).w_memLp l
  have hee := memLp_bb h
  obtain ⟨psi, psi1, _⟩ := ZState.exists_mul (tenZ a (bb h) ma hee Ξ) (θ := fun _ => 1)
    measurable_const (C := 1) (fun _ => by simp) sZ bZ.1
  simp only [one_mul] at psi1
  replace psi1 : ∀ l, psi.w l = Psi ρ I i h a Ξ l := fun l => funext fun z => psi1 l z
  have mP : MemLp (Psi ρ I i h a Ξ l) 2 volume := psi1 l ▸ psi.w_memLp l
  set D : Lab r n → Pos (n + 2) → ℂ := fun l => (A.𝔇 (uz A).toZL l : Pos (n + 2) → ℂ) with hD
  have mD : MemLp (D l) 2 volume := Lp.memLp _
  have Iv : Integrable fun z =>
      conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z :=
    int_weight mP.aestronglyMeasurable (um l).aestronglyMeasurable
      (aesm_V0 A.mol A.E C₁) (psi1 l ▸ V0_int _ _ _ psi l) (V0_int _ _ _ (uz A) l)
  have mcou : MemLp (fun z => conj ((cou (z 0) : ℂ)) * Psi ρ I i h a Ξ l z) 2 volume := by
    have e : (fun z => conj ((cou (z 0) : ℂ)) * Psi ρ I i h a Ξ l z)
        = fun z => (zet ρ I i z : ℂ) * ten (fun x => a x * (cou x : ℂ)) (bb h) (Ξ.w l) z := by
      funext z
      rw [Complex.conj_ofReal]
      unfold Psi ten
      ring
    rw [e]
    exact memLp_rmul mZ aZ (ten_bound hcou hee (Ξ.w_memLp l)).1
  set X : Pos (n + 2) → ℂ := fun z => ∑ b, ∑ j : Fin (n + 1),
    ((wt j.succ : ℝ) : ℂ) * (A.h2 l).dd j.succ b j.succ b z with hX
  set Y : Pos (n + 2) → ℂ := fun z => ∑ b, (A.h2 l).dd 0 b 0 b z with hY
  have mX : MemLp X 2 volume :=
    memLp_finsetSum _ fun b _ => memLp_finsetSum _ fun j _ =>
      ((A.h2 l).dd_memLp _ _ _ _).const_mul _
  have mY : MemLp Y 2 volume := memLp_finsetSum _ fun b _ => (A.h2 l).dd_memLp _ _ _ _
  have IX := int_conj_mul mP mX
  have IY := int_conj_mul mP mY
  have ID := int_conj_mul mP mD
  have If := int_conj_mul mP (A.f_memLp l)
  have IU := int_conj_mul mP (um l)
  have IC : Integrable fun z => conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z) := by
    refine (int_conj_mul mcou (um l)).congr (Eventually.of_forall fun z => ?_)
    simp only [map_mul, Complex.conj_conj]
    ring
  have eX : (∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
      * ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd j.succ b j.succ b z)
      = ∫ z, conj (Psi ρ I i h a Ξ l z) * X z := by
    have i1 : ∀ (b : Fin 3) (j : Fin (n + 1)), Integrable fun z =>
        conj (Psi ρ I i h a Ξ l z) * (((wt j.succ : ℝ) : ℂ) * (A.h2 l).dd j.succ b j.succ b z) :=
      fun b j => int_conj_mul mP (((A.h2 l).dd_memLp _ _ _ _).const_mul _)
    simp only [hX, Finset.mul_sum]
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun j _ => i1 b j]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun j _ => i1 b j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  have eY : (∑ b, ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd 0 b 0 b z)
      = ∫ z, conj (Psi ρ I i h a Ξ l z) * Y z := by
    simp only [hY, Finset.mul_sum]
    exact (integral_finsetSum _ fun b _ =>
      int_conj_mul mP ((A.h2 l).dd_memLp _ _ _ _)).symm
  have IU' := IU.const_mul (C₁ : ℂ)
  have I1 : Integrable fun z => -(conj (Psi ρ I i h a Ξ l z) * X z)
      + conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z
      + conj (Psi ρ I i h a Ξ l z) * D l z :=
    (IX.neg.add Iv).add ID
  have I2 : Integrable fun z => conj (Psi ρ I i h a Ξ l z) * A.f l z
      + conj (Psi ρ I i h a Ξ l z) * Y z
      - conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z)
      + (C₁ : ℂ) * (conj (Psi ρ I i h a Ξ l z) * u l z) :=
    ((If.add IY).sub IC).add IU'
  have ae : ∀ᵐ z,
      ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
        * (conj (Psi ρ I i h a Ξ l z) * u l z)
      = (conj (Psi ρ I i h a Ξ l z) * A.f l z + conj (Psi ρ I i h a Ξ l z) * Y z
          - conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z)
          + (C₁ : ℂ) * (conj (Psi ρ I i h a Ξ l z) * u l z))
        - (-(conj (Psi ρ I i h a Ξ l z) * X z)
          + conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z
          + conj (Psi ρ I i h a Ξ l z) * D l z) := by
    filter_upwards [A.eq (uz A).toZL (fun l => toZL_ae (uz A) l) l] with z hz
    by_cases h1 : Psi ρ I i h a Ξ l z = 0
    · simp [h1]
    have h2 := hz (psi_supp hρ hi hhρ has h1).2.2
    have e1 : (∑ b, (A.h2 l).dd 1 b 1 b z) * (1 / 4 : ℂ)
        + (1 / 2 : ℂ) * (∑ j : Fin n, ∑ b, (A.h2 l).dd j.succ.succ b j.succ.succ b z)
        = X z := by
      have w1 : wt (1 : Fin (n + 2)) = 1 / 4 := rfl
      have w2 : ∀ j : Fin n, wt (Fin.succ j.succ : Fin (n + 2)) = 1 / 2 := fun _ => rfl
      have s1 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 := rfl
      simp only [hX]
      conv_rhs => rw [Finset.sum_comm, Fin.sum_univ_succ]
      simp only [s1, w1, w2, ← Finset.mul_sum]
      push_cast
      ring
    have e2 : (V0 A.mol A.E C₁ z : ℝ)
        = zpot A.mol A.E (z 0) (z 1) (spec z) + C₁
          - (wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z)) := by
      simp only [V0, zpot]
      ring
    have h3 : -(Y z) - X z
        + ((cou (z 0) : ℂ) + (zpot A.mol A.E (z 0) (z 1) (spec z) : ℂ)) * u l z + D l z
        = A.f l z := by
      rw [← h2, ← e1]
      simp only [hY, hD, Complex.ofReal_add]
      ring
    rw [e2, ← h3]
    push_cast
    ring
  have eW : (∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
        * (conj (Psi ρ I i h a Ξ l z) * u l z))
      = (∫ z, conj (Psi ρ I i h a Ξ l z) * A.f l z + conj (Psi ρ I i h a Ξ l z) * Y z
          - conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z)
          + (C₁ : ℂ) * (conj (Psi ρ I i h a Ξ l z) * u l z))
      - ∫ z, -(conj (Psi ρ I i h a Ξ l z) * X z)
        + conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z
        + conj (Psi ρ I i h a Ξ l z) * D l z := by
    rw [← integral_sub I2 I1]
    exact integral_congr_ae ae
  have J1 : Integrable fun z => -(conj (Psi ρ I i h a Ξ l z) * X z)
      + conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z := IX.neg.add Iv
  have J2 : Integrable fun z => conj (Psi ρ I i h a Ξ l z) * A.f l z
      + conj (Psi ρ I i h a Ξ l z) * Y z :=
    If.add IY
  have J3 : Integrable fun z => conj (Psi ρ I i h a Ξ l z) * A.f l z
      + conj (Psi ρ I i h a Ξ l z) * Y z
      - conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z) := J2.sub IC
  have Jn : Integrable fun z => -(conj (Psi ρ I i h a Ξ l z) * X z) := IX.neg
  have s1 : ∫ z, -(conj (Psi ρ I i h a Ξ l z) * X z)
        + conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z
        + conj (Psi ρ I i h a Ξ l z) * D l z
      = -(∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
            * ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd j.succ b j.succ b z)
          + (∫ z, conj (Psi ρ I i h a Ξ l z) * ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * u l z)
          + ∫ z, conj (Psi ρ I i h a Ξ l z) * D l z := by
    rw [integral_add J1 ID, integral_add Jn Iv, integral_neg, ← eX]
  have s2 : ∫ z, conj (Psi ρ I i h a Ξ l z) * A.f l z + conj (Psi ρ I i h a Ξ l z) * Y z
        - conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z)
        + (C₁ : ℂ) * (conj (Psi ρ I i h a Ξ l z) * u l z)
      = (∫ z, conj (Psi ρ I i h a Ξ l z) * A.f l z)
          + (∑ b, ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd 0 b 0 b z)
          - (∫ z, conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z))
          + (C₁ : ℂ) * ∫ z, conj (Psi ρ I i h a Ξ l z) * u l z := by
    rw [integral_add J3 IU', integral_sub J2 IC, integral_add If IY, integral_const_mul, ← eY]
  rw [eW, s1, s2]
  ring

end Results.Wall.SS
