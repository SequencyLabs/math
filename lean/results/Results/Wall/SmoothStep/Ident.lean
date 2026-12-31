import Results.Wall.SmoothStep.Pre

/-! The integrations by parts behind the identity (13.4). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- A bounded real multiplier keeps `L²`. -/
theorem memLp_rmul {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ} {f : α → ℂ}
    (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) (hf : MemLp f 2 μ) :
    MemLp (fun x => (F x : ℂ) * f x) 2 μ := by
  refine hf.of_le_mul (c := B) ((Complex.measurable_ofReal.comp hF).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- The complex derivative of a real function. -/
theorem partialDeriv_ofReal {m : ℕ} {F : Pos m → ℝ} (hF : Differentiable ℝ F) (j : Fin m)
    (a : Fin 3) (x : Pos m) :
    partialDeriv (fun y => (F y : ℂ)) j a x = (pd F j a x : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x (hF x).hasFDerivAt
  have e : fderiv ℝ (fun y => (F y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ F x) := h.fderiv
  unfold partialDeriv pd
  rw [e]
  rfl

/-- Product rule for a smooth real multiplier. -/
theorem weak_rmul {m : ℕ} {F : Pos m → ℝ} (hF : ContDiff ℝ ∞ F) {f f' : Pos m → ℂ} {j : Fin m}
    {a : Fin 3} (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) (h : HasWeakPartial f f' j a) :
    HasWeakPartial (fun x => (F x : ℂ) * f x)
      (fun x => (F x : ℂ) * f' x + (pd F j a x : ℂ) * f x) j a := by
  have hc : ContDiff ℝ ∞ fun y => (F y : ℂ) := Complex.ofRealCLM.contDiff.comp hF
  have h1 := HasWeakPartial.smooth_mul (fun y => (F y : ℂ)) hc (hf.locallyIntegrable one_le_two)
    (hf'.locallyIntegrable one_le_two) h
  simpa only [partialDeriv_ofReal (hF.differentiable (by simp))] using h1

/-- One direction `(j, a)` of the term `∫ ∇P · ∇(Z u)`. -/
theorem grad_ident (H : H2Fun (n + 2)) {Z : Pos (n + 2) → ℝ} (sZ : SmoothBdd Z)
    {P Pg : Pos (n + 2) → ℂ} (hP : MemLp P 2 volume) (hPg : MemLp Pg 2 volume)
    (j : Fin (n + 2)) (a : Fin 3) (hw : HasWeakPartial P Pg j a)
    {ψg : Pos (n + 2) → ℂ} (hψg : MemLp ψg 2 volume)
    (eψ : ∀ z, ψg z = (Z z : ℂ) * Pg z + (pd Z j a z : ℂ) * P z)
    (wψ : HasWeakPartial (fun z => (Z z : ℂ) * P z) ψg j a) (hZ1 : ∀ z, |Z z| ≤ 1)
    {zg : Pos (n + 2) → ℂ}
    (ez : ∀ z, zg z = (Z z : ℂ) * H.d j a z + (pd Z j a z : ℂ) * H.u z) :
    ∫ z, conj (Pg z) * zg z
      = -(∫ z, conj ((Z z : ℂ) * P z) * H.dd j a j a z)
        + (∫ z, conj ((pd (pd Z j a) j a z : ℂ) * P z) * H.u z)
        + 2 * ∫ z, conj ((pd Z j a z : ℂ) * Pg z) * H.u z := by
  obtain ⟨C, c1, c2, c3⟩ := pd_bounds sZ
  have mZ : Measurable Z := sZ.1.continuous.measurable
  have m1 : Measurable (pd Z j a) := (c2 j a).continuous.measurable
  have m2 : Measurable (pd (pd Z j a) j a) := by
    obtain ⟨_, _, d2, _⟩ := pd_bounds (F := Z) sZ
    have h := (d2 j a).continuous_fderiv (by simp)
    exact (h.clm_apply continuous_const).measurable
  have hZP : MemLp (fun z => (Z z : ℂ) * P z) 2 volume := memLp_rmul mZ hZ1 hP
  have h1P : MemLp (fun z => (pd Z j a z : ℂ) * P z) 2 volume := memLp_rmul m1 (c1 j a) hP
  have h1Pg : MemLp (fun z => (pd Z j a z : ℂ) * Pg z) 2 volume := memLp_rmul m1 (c1 j a) hPg
  have h2P : MemLp (fun z => (pd (pd Z j a) j a z : ℂ) * P z) 2 volume :=
    memLp_rmul m2 (c3 j a j a) hP
  have hZd : MemLp (fun z => (Z z : ℂ) * Pg z) 2 volume := memLp_rmul mZ hZ1 hPg
  -- first integration by parts
  have A1 : ∫ z, conj (ψg z) * H.d j a z
      = -∫ z, conj ((Z z : ℂ) * P z) * H.dd j a j a z :=
    ibp hZP hψg wψ (H.d_memLp j a) (H.dd_memLp j a) (H.weak2 j a)
  -- second integration by parts
  have w2 := weak_rmul (c2 j a) hP hPg hw
  have A2 : ∫ z, conj ((pd Z j a z : ℂ) * Pg z + (pd (pd Z j a) j a z : ℂ) * P z) * H.u z
      = -∫ z, conj ((pd Z j a z : ℂ) * P z) * H.d j a z :=
    ibp h1P (h1Pg.add h2P) w2 H.u_memLp H.d_memLp H.weak
  have S2 : ∫ z, conj ((pd Z j a z : ℂ) * Pg z + (pd (pd Z j a) j a z : ℂ) * P z) * H.u z
      = (∫ z, conj ((pd Z j a z : ℂ) * Pg z) * H.u z)
        + ∫ z, conj ((pd (pd Z j a) j a z : ℂ) * P z) * H.u z := by
    rw [← integral_add (int_conj_mul h1Pg H.u_memLp) (int_conj_mul h2P H.u_memLp)]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      dsimp only
      rw [map_add, add_mul])
  have S1 : ∫ z, conj (ψg z) * H.d j a z
      = (∫ z, conj ((Z z : ℂ) * Pg z) * H.d j a z)
        + ∫ z, conj ((pd Z j a z : ℂ) * P z) * H.d j a z := by
    rw [← integral_add (int_conj_mul hZd (H.d_memLp j a)) (int_conj_mul h1P (H.d_memLp j a))]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      dsimp only
      rw [eψ, map_add, add_mul])
  have S0 : ∫ z, conj (Pg z) * zg z
      = (∫ z, conj ((Z z : ℂ) * Pg z) * H.d j a z)
        + ∫ z, conj ((pd Z j a z : ℂ) * Pg z) * H.u z := by
    rw [← integral_add (int_conj_mul hZd (H.d_memLp j a)) (int_conj_mul h1Pg H.u_memLp)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ez, map_mul, Complex.conj_ofReal]
    ring
  linear_combination S0 - S1 + A1 + S2 - A2

/-- Two integrations by parts in a coordinate of `x`, with a factor `Z` that does not see `x`. -/
theorem lap_x (H : H2Fun (n + 2)) {Z : Pos (n + 2) → ℝ} (sZ : SmoothBdd Z)
    (hZ1 : ∀ z, |Z z| ≤ 1) (b : Fin 3) (hZx : ∀ z, pd Z 0 b z = 0)
    {a χ : E3 → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (hχ : MemLp χ 2 volume)
    {X : Pos (n + 2) → ℂ} (hX : MemLp X 2 volume) :
    ∫ z, conj ((Z z : ℂ) * ten a χ X z) * H.dd 0 b 0 b z
      = ∫ z, conj ((Z z : ℂ) * ten (fun x => fderiv ℝ (fun y => fderiv ℝ a y
          (EuclideanSpace.single b 1)) x (EuclideanSpace.single b 1)) χ X z) * H.u z := by
  have mZ : Measurable Z := sZ.1.continuous.measurable
  have key : ∀ c : E3 → ℂ, ContDiff ℝ ∞ c → HasCompactSupport c →
      MemLp (fun z => (Z z : ℂ) * ten c χ X z) 2 volume
      ∧ HasWeakPartial (fun z => (Z z : ℂ) * ten c χ X z)
        (fun z => (Z z : ℂ) * ten (fun x => fderiv ℝ c x (EuclideanSpace.single b 1)) χ X z)
        0 b := by
    intro c hc hcc
    have hd : Continuous fun x => fderiv ℝ c x (EuclideanSpace.single b 1) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    have m0 : MemLp c 2 volume := hc.continuous.memLp_of_hasCompactSupport hcc
    have m1 : MemLp (fun x => fderiv ℝ c x (EuclideanSpace.single b 1)) 2 volume :=
      hd.memLp_of_hasCompactSupport (hcc.fderiv_apply ℝ _)
    have t0 := (ten_bound m0 hχ hX).1
    have t1 := (ten_bound m1 hχ hX).1
    refine ⟨memLp_rmul mZ hZ1 t0, ?_⟩
    have w := weak_rmul sZ.1 t0 t1 (weak_x (a := b) hc hcc hχ hX)
    simpa only [hZx, Complex.ofReal_zero, zero_mul, add_zero] using w
  have hd : ContDiff ℝ ∞ fun x => fderiv ℝ a x (EuclideanSpace.single b 1) :=
    (ha.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hdc : HasCompactSupport fun x => fderiv ℝ a x (EuclideanSpace.single b 1) :=
    hac.fderiv_apply ℝ _
  obtain ⟨k0, w0⟩ := key a ha hac
  obtain ⟨k1, w1⟩ := key _ hd hdc
  have k2 := (key _ ((hd.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := EuclideanSpace.single b (1 : ℝ)))) (hdc.fderiv_apply ℝ _)).1
  have A1 := ibp k0 k1 w0 (H.d_memLp 0 b) (H.dd_memLp 0 b) (H.weak2 0 b)
  have A2 := ibp k1 k2 w1 H.u_memLp H.d_memLp H.weak
  rw [A2, A1, neg_neg]

end Results.Wall.SS
