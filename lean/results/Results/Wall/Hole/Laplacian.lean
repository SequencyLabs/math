import Results.Wall.Hole.Deriv
import Results.Wall.Hole.Mean
import Results.Wall.Hole.Nice

/-! Package A25, part 4: the Laplacian of the energy in the added place. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2)

noncomputable section

namespace Results.Wall.Hole

/-- `F` is `C²` and its Laplacian is `L`. -/
def HasLap (F L : E3 → ℝ) : Prop := ContDiff ℝ 2 F ∧ ∀ z, Laplacian.laplacian F z = L z

/-- A constant has Laplacian zero. -/
theorem HasLap.const (c : ℝ) : HasLap (fun _ => c) (fun _ => 0) := by
  have h : ContDiff ℝ 2 (fun _ : E3 => c) := contDiff_const
  refine ⟨h, fun z => ?_⟩
  have e : ∀ a, pdv a (fun _ : E3 => c) = fun _ => 0 := fun a => by
    funext x
    simp [pdv]
  rw [laplacian_eq_sum h]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [e]
  simp [pdv]

/-- Laplacians add. -/
theorem HasLap.add {F G L M : E3 → ℝ} (hF : HasLap F L) (hG : HasLap G M) :
    HasLap (fun z => F z + G z) (fun z => L z + M z) := by
  refine ⟨hF.1.add hG.1, fun z => ?_⟩
  have h := ContDiffAt.laplacian_add (x := z) hF.1.contDiffAt hG.1.contDiffAt
  rw [hF.2, hG.2] at h
  exact h

/-- Laplacians of multiples. -/
theorem HasLap.const_mul {F L : E3 → ℝ} (hF : HasLap F L) (c : ℝ) :
    HasLap (fun z => c * F z) (fun z => c * L z) := by
  refine ⟨contDiff_const.mul hF.1, fun z => ?_⟩
  have h := InnerProductSpace.laplacian_smul (x := z) c hF.1.contDiffAt
  rw [hF.2] at h
  exact h

/-- Laplacians of finite sums. -/
theorem HasLap.sum {ι : Type*} (t : Finset ι) {F L : ι → E3 → ℝ}
    (h : ∀ i, HasLap (F i) (L i)) :
    HasLap (fun z => ∑ i ∈ t, F i z) (fun z => ∑ i ∈ t, L i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using HasLap.const 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- A translate of the smeared potential. -/
theorem HasLap.shift_g (σ : Smear) (c : E3) :
    HasLap (fun z => σ.g (z - c)) (fun z => -(4 * Real.pi) * σ.s (z - c)) := by
  have h2 : ContDiff ℝ 2 σ.g := contDiff_infty.1 σ.g_smooth 2
  have e : (fun z => σ.g (z - c)) = fun z => σ.g (-c + z) := by
    funext z
    rw [sub_eq_neg_add]
  refine ⟨h2.comp (contDiff_id.sub contDiff_const), fun z => ?_⟩
  rw [e, laplacian_shift h2, ← sub_eq_neg_add, σ.laplacian_g]

/-- Differentiation of `∫ h(z - a x) ρ(x)` under the integral sign. -/
theorem hasFDerivAt_conv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → E3} (ha : Measurable a) {ρ : X → ℝ} (hρ : Integrable ρ μ) {h : E3 → ℝ}
    (h1 : ContDiff ℝ 1 h) {M : ℝ} (b0 : ∀ x, ‖h x‖ ≤ M) (b1 : ∀ x, ‖fderiv ℝ h x‖ ≤ M) :
    (∀ z, HasFDerivAt (fun z => ∫ x, h (z - a x) * ρ x ∂μ)
        (∫ x, ρ x • fderiv ℝ h (z - a x) ∂μ) z) ∧
      (∀ z v, (∫ x, ρ x • fderiv ℝ h (z - a x) ∂μ) v
        = ∫ x, fderiv ℝ h (z - a x) v * ρ x ∂μ) ∧
      Continuous fun z => ∫ x, h (z - a x) * ρ x ∂μ := by
  have hd : Differentiable ℝ h := h1.differentiable (by norm_num)
  have c0 : Continuous h := h1.continuous
  have c1 : Continuous (fderiv ℝ h) := h1.continuous_fderiv (by norm_num)
  have hρa := hρ.aestronglyMeasurable
  have hz : ∀ z : E3, Measurable fun x => z - a x := fun z => measurable_const.sub ha
  have m0 : ∀ z, AEStronglyMeasurable (fun x => h (z - a x) * ρ x) μ := fun z =>
    (c0.measurable.comp (hz z)).aestronglyMeasurable.mul hρa
  have m1 : ∀ z, AEStronglyMeasurable (fun x => ρ x • fderiv ℝ h (z - a x)) μ := fun z =>
    hρa.smul (c1.comp_aestronglyMeasurable (hz z).aestronglyMeasurable)
  have n0 : ∀ z x, ‖h (z - a x) * ρ x‖ ≤ M * ‖ρ x‖ := fun z x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (b0 _) (norm_nonneg _)
  have n1 : ∀ z x, ‖ρ x • fderiv ℝ h (z - a x)‖ ≤ M * ‖ρ x‖ := fun z x => by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (b1 _) (norm_nonneg _)
  have hbi : Integrable (fun x => M * ‖ρ x‖) μ := hρ.norm.const_mul M
  have i0 : ∀ z, Integrable (fun x => h (z - a x) * ρ x) μ := fun z =>
    hbi.mono' (m0 z) (.of_forall (n0 z))
  have i1 : ∀ z, Integrable (fun x => ρ x • fderiv ℝ h (z - a x)) μ := fun z =>
    hbi.mono' (m1 z) (.of_forall (n1 z))
  have dG : ∀ z, HasFDerivAt (fun z => ∫ x, h (z - a x) * ρ x ∂μ)
      (∫ x, ρ x • fderiv ℝ h (z - a x) ∂μ) z := by
    intro z
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
      (bound := fun x => M * ‖ρ x‖) (F' := fun z x => ρ x • fderiv ℝ h (z - a x))
      univ_mem (.of_forall m0) (i0 z) (m1 z) (.of_forall fun x y _ => n1 y x) hbi
      (.of_forall fun x y _ => ?_)
    have h' := (hd (y - a x)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (a x))
    exact h'.mul_const (ρ x)
  refine ⟨dG, fun z v => ?_, continuous_iff_continuousAt.2 fun z => (dG z).continuousAt⟩
  rw [ContinuousLinearMap.integral_apply (i1 z)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ρ x * fderiv ℝ h (z - a x) v = fderiv ℝ h (z - a x) v * ρ x
  ring

/-- The potential of an integrable density placed at the points `a x`. -/
theorem HasLap.integral_g (σ : Smear) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → E3} (ha : Measurable a) {ρ : X → ℝ} (hρ : Integrable ρ μ) :
    HasLap (fun z => ∫ x, σ.g (z - a x) * ρ x ∂μ)
      (fun z => ∫ x, -(4 * Real.pi) * σ.s (z - a x) * ρ x ∂μ) := by
  obtain ⟨M, b0, b1, b2⟩ := bounded_derivs σ.g_smooth σ.η0 (fun x hx => by
    rw [σ.g_eq hx]; rfl)
  have h2 : ContDiff ℝ 2 σ.g := contDiff_infty.1 σ.g_smooth 2
  have hd1 : Differentiable ℝ (fderiv ℝ σ.g) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hM : 0 ≤ M := (norm_nonneg _).trans (b0 0)
  set G : E3 → ℝ := fun z => ∫ x, σ.g (z - a x) * ρ x ∂μ with hG
  have q1 : ∀ b, ContDiff ℝ 1 (pdv b σ.g) := fun b => contDiff_pdv (m := 1) h2 (by norm_num) b
  have p0 : ∀ b x, ‖pdv b σ.g x‖ ≤ M := fun b x => by
    refine ((fderiv ℝ σ.g x).le_opNorm (bv b)).trans ?_
    have : ‖bv b‖ = 1 := by simp [bv]
    rw [this, mul_one]
    exact b1 x
  have p1 : ∀ b x, ‖fderiv ℝ (pdv b σ.g) x‖ ≤ M := fun b x => by
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun w => ?_
    have e : fderiv ℝ (pdv b σ.g) x w = fderiv ℝ (fderiv ℝ σ.g) x w (bv b) := by
      change fderiv ℝ (fun y => fderiv ℝ σ.g y (bv b)) x w = _
      rw [fderiv_clm_apply (hd1 x) (differentiableAt_const _)]
      simp
    have : ‖bv b‖ = 1 := by simp [bv]
    rw [e]
    refine (ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ σ.g) x) w (bv b)).trans ?_
    rw [this, mul_one]
    exact mul_le_mul_of_nonneg_right (b2 x) (norm_nonneg _)
  have base := hasFDerivAt_conv ha hρ (h2.of_le (by norm_num)) b0 b1
  have first : ∀ b, pdv b G = fun z => ∫ x, pdv b σ.g (z - a x) * ρ x ∂μ := by
    intro b
    funext z
    change fderiv ℝ G z (bv b) = _
    rw [(base.1 z).fderiv, base.2.1]
    rfl
  have second : ∀ b, (∀ z, DifferentiableAt ℝ (pdv b G) z)
      ∧ Continuous (fun z => fderiv ℝ (pdv b G) z)
      ∧ ∀ z, pdv b (pdv b G) z = ∫ x, pdv b (pdv b σ.g) (z - a x) * ρ x ∂μ := by
    intro b
    have h := hasFDerivAt_conv ha hρ (q1 b) (p0 b) (p1 b)
    rw [← first b] at h
    refine ⟨fun z => (h.1 z).differentiableAt, ?_, fun z => ?_⟩
    · have e : (fun z => fderiv ℝ (pdv b G) z)
          = fun z => ∑ c, (∫ x, pdv c (pdv b σ.g) (z - a x) * ρ x ∂μ)
              • (innerSL ℝ (bv c)) := by
        funext z
        refine ContinuousLinearMap.ext fun w => ?_
        rw [(h.1 z).fderiv]
        have hw : w = ∑ c, w c • bv c := by
          have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
          simpa [bv] using this.symm
        conv_lhs => rw [hw]
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, h.2.1]
        have : inner ℝ (bv c) w = w c := by
          simp [bv, EuclideanSpace.inner_single_left]
        rw [smul_apply, innerSL_apply_apply, this, smul_eq_mul, smul_eq_mul, mul_comm]
        rfl
      rw [e]
      refine continuous_finsetSum _ fun c _ => ?_
      suffices hs : Continuous fun z => ∫ x, pdv c (pdv b σ.g) (z - a x) * ρ x ∂μ by
        exact hs.smul continuous_const
      have q0 : Continuous (pdv c (pdv b σ.g)) :=
        (contDiff_pdv (m := 0) (q1 b) (by norm_num) c).continuous
      refine continuous_of_dominated (bound := fun x => M * ‖ρ x‖) (fun z => ?_)
        (fun z => .of_forall fun x => ?_) (hρ.norm.const_mul M) (.of_forall fun x => ?_)
      · exact (q0.measurable.comp (measurable_const.sub ha)).aestronglyMeasurable.mul
          hρ.aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine ((fderiv ℝ (pdv b σ.g) (z - a x)).le_opNorm (bv c)).trans ?_
        have : ‖bv c‖ = 1 := by simp [bv]
        rw [this, mul_one]
        exact p1 b _
      · exact (q0.comp (continuous_id.sub continuous_const)).mul continuous_const
    · change fderiv ℝ (pdv b G) z (bv b) = _
      rw [(h.1 z).fderiv, h.2.1]
      rfl
  have hG2 : ContDiff ℝ 2 G := by
    have hfd : (fun z => fderiv ℝ G z) = fun z => ∑ b, pdv b G z • (innerSL ℝ (bv b)) := by
      funext z
      refine ContinuousLinearMap.ext fun w => ?_
      have hw : w = ∑ c, w c • bv c := by
        have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
        simpa [bv] using this.symm
      conv_lhs => rw [hw]
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : inner ℝ (bv c) w = w c := by
        simp [bv, EuclideanSpace.inner_single_left]
      rw [map_smul, smul_apply, innerSL_apply_apply, this, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (base.1 z).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [show fderiv ℝ G = fun z => fderiv ℝ G z from rfl, hfd]
    refine ContDiff.sum fun b _ => ?_
    have hb : ContDiff ℝ 1 (pdv b G) := contDiff_one_iff_fderiv.2 ⟨(second b).1, (second b).2.1⟩
    exact hb.smul contDiff_const
  refine ⟨hG2, fun z => ?_⟩
  rw [laplacian_eq_sum hG2]
  have i3 : ∀ b, Integrable (fun x => pdv b (pdv b σ.g) (z - a x) * ρ x) μ := fun b => by
    have q0 : Continuous (pdv b (pdv b σ.g)) :=
      (contDiff_pdv (m := 0) (q1 b) (by norm_num) b).continuous
    refine (hρ.norm.const_mul M).mono' ((q0.measurable.comp
      (measurable_const.sub ha)).aestronglyMeasurable.mul hρ.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine ((fderiv ℝ (pdv b σ.g) (z - a x)).le_opNorm (bv b)).trans ?_
    have : ‖bv b‖ = 1 := by simp [bv]
    rw [this, mul_one]
    exact p1 b _
  rw [Finset.sum_congr rfl fun b _ => (second b).2.2 z, ← integral_finsetSum _ fun b _ => i3 b]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [← Finset.sum_mul, ← laplacian_eq_sum h2, σ.laplacian_g]

/-- `Σ_i s(z - x_i)` is measurable and bounded. -/
theorem sum_s_props (σ : Smear) (z : E3) (n : ℕ) :
    Measurable (fun x : Pos n => ∑ i, σ.s (z - x i)) ∧
      ∃ C : ℝ, ∀ x : Pos n, ‖∑ i, σ.s (z - x i)‖ ≤ C := by
  have hs := σ.s_props.1.continuous
  refine ⟨Finset.measurable_sum _ fun i _ =>
    hs.measurable.comp (measurable_const.sub (measurable_pi_apply i)), ?_⟩
  obtain ⟨C, hC⟩ := hs.bounded_above_of_compact_support (compact_s σ)
  exact ⟨∑ _i : Fin n, C, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC _)⟩

/-- At most one nucleus is near a given point: the density of the nuclei is bounded. -/
theorem npot_s_bound (P : Par) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Adm P) (z : E3),
    npot P.σ.s A.mol z ≤ C := by
  have hs := P.σ.s_props.1.continuous
  obtain ⟨M, hM⟩ := hs.bounded_above_of_compact_support (compact_s P.σ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨P.c.z * M, mul_nonneg (Nat.cast_nonneg _) hM0, fun A z => ?_⟩
  have hsm : ∀ x, P.σ.s x ≤ M := fun x => (le_abs_self _).trans (hM x)
  have hsupp : ∀ l, P.σ.s (z - A.mol.pos l) ≠ 0 → ‖z - A.mol.pos l‖ < P.σ.η := fun l h => by
    by_contra h'
    exact h (P.σ.s_props.2.2.2.1 _ (not_lt.1 h'))
  have huniq : ∀ l m, P.σ.s (z - A.mol.pos l) ≠ 0 → P.σ.s (z - A.mol.pos m) ≠ 0 → l = m := by
    intro l m hl hm
    by_contra hlm
    have h1 := A.sepa l m hlm
    have h2 := hsupp l hl
    have h3 := hsupp m hm
    have h4 : ‖A.mol.pos l - A.mol.pos m‖ ≤ ‖z - A.mol.pos l‖ + ‖z - A.mol.pos m‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (A.mol.pos l) z (A.mol.pos m)
      rwa [norm_sub_rev (A.mol.pos l) z] at this
    have h5 := P.ηδ
    have h6 := P.c.δ0
    linarith
  unfold npot
  by_cases h : ∃ l, P.σ.s (z - A.mol.pos l) ≠ 0
  · obtain ⟨l, hl⟩ := h
    rw [Finset.sum_eq_single l]
    · exact mul_le_mul (Nat.cast_le.2 (A.charge l)) (hsm _) (P.σ.s_props.2.1 _)
        (Nat.cast_nonneg _)
    · intro m _ hm
      have : P.σ.s (z - A.mol.pos m) = 0 := by
        by_contra h0
        exact hm (huniq m l h0 hl)
      rw [this, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · push Not at h
    rw [Finset.sum_eq_zero fun l _ => by rw [h l, mul_zero]]
    exact mul_nonneg (Nat.cast_nonneg _) hM0

/-- The Laplacian of the extra constant of `A_z` is nonpositive. -/
theorem exc_lap {P : Par} (A : Adm P) : ∃ L : E3 → ℝ, HasLap (exc A) L ∧ ∀ z, L z ≤ 0 := by
  unfold exc
  cases A.extra with
  | none => exact ⟨fun _ => 0, HasLap.const 0, fun _ => le_rfl⟩
  | some e =>
    have hs : Integrable P.σ.s :=
      P.σ.s_props.1.continuous.integrable_of_hasCompactSupport (compact_s _)
    have h := HasLap.integral_g P.σ (a := fun y : E3 => e + y)
      (measurable_const.add measurable_id) hs
    have e1 : (fun z => P.σ.gg (z - e)) = fun z => ∫ y, P.σ.g (z - (e + y)) * P.σ.s y := by
      funext z
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only
      rw [sub_sub, mul_comm]
    refine ⟨_, by simpa only [Option.elim_some, e1] using h, fun z => ?_⟩
    refine integral_nonpos fun y => ?_
    have h1 := P.σ.s_props.2.1 (z - (e + y))
    have h2 := P.σ.s_props.2.1 y
    have h3 : 0 ≤ 4 * Real.pi * P.σ.s (z - (e + y)) * P.σ.s y := by positivity
    simp only [Pi.zero_apply]
    linarith

/-- The energy as a function of the added place `z`. -/
theorem laplacian_hamAt' (P : Par) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Adm P) (n : ℕ) (Φ : H1State n),
    ContDiff ℝ 2 (fun z => (A.hamAt z n).en Φ) ∧
      ∀ z, Laplacian.laplacian (fun z => (A.hamAt z n).en Φ) z
        ≤ C * Φ.normSq - 4 * Real.pi * avg (fun x => ∑ i, P.σ.s (z - x i)) Φ.ψ := by
  obtain ⟨C, hC, hn⟩ := npot_s_bound P
  have hpi := Real.pi_pos
  refine ⟨4 * Real.pi * C, by positivity, fun A n Φ => ?_⟩
  set ρ : Spin n → Pos n → ℝ := fun s x => ‖Φ.ψ s x‖ ^ 2 with hρ
  have hρi : ∀ s, Integrable (ρ s) := fun s => Φ.integrable_norm_sq s
  obtain ⟨w, hw, hV⟩ := ham_split A n
  have iV : ∀ s, Integrable fun x => (A.ham n).V x * ρ s x := by
    intro s
    refine ((hw.integrable Φ s).sub
      ((D69N.isFormWeight_attractionWeight A.mol n).integrable Φ s)).congr ?_
    filter_upwards [hV] with x hx
    simp only [Pi.sub_apply, hρ, hx]
    ring
  have ig : ∀ z s (i : Fin n), Integrable fun x => P.σ.g (z - x i) * ρ s x := by
    intro z s i
    refine (hρi s).bdd_mul (c := P.σ.g 0) ?_ (.of_forall fun x => ?_)
    · exact (P.σ.g_smooth.continuous.measurable.comp
        (measurable_const.sub (measurable_pi_apply i))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (P.σ.g_bounds _).1]
      exact (P.σ.g_bounds _).2
  set c₀ : ℝ := kin A.α Φ + (∑ s, ∫ x, (A.ham n).V x * ρ s x)
    + (inner ℂ Φ.toL2 (((A.γ : ℂ) • A.W.tot n) Φ.toL2) : ℂ).re with hc₀
  have eF : (fun z => (A.hamAt z n).en Φ) = fun z =>
      c₀ + (∑ s, ∑ i, ∫ x, P.σ.g (z - x i) * ρ s x)
        + (exc A z + (-1) * npot P.σ.g A.mol z) * Φ.normSq := by
    funext z
    have key : ∀ s, ∫ x, (A.hamAt z n).V x * ‖Φ.ψ s x‖ ^ 2
        = (∫ x, (A.ham n).V x * ρ s x) + (∑ i, ∫ x, P.σ.g (z - x i) * ρ s x)
          + (exc A z + (-1) * npot P.σ.g A.mol z) * ∫ x, ρ s x := by
      intro s
      have i2 : Integrable fun x => ∑ i, P.σ.g (z - x i) * ρ s x :=
        integrable_finsetSum _ fun i _ => ig z s i
      have i3 : Integrable fun x => (A.ham n).V x * ρ s x + ∑ i, P.σ.g (z - x i) * ρ s x :=
        (iV s).add i2
      rw [← integral_finsetSum _ fun i _ => ig z s i, ← integral_const_mul,
        ← integral_add (iV s) i2, ← integral_add i3 ((hρi s).const_mul _)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hamAt_V, hρ, ← Finset.sum_mul]
      ring
    rw [en_eq]
    have e1 : (A.hamAt z n).α = A.α := rfl
    have e2 : (A.hamAt z n).B = (A.γ : ℂ) • A.W.tot n := rfl
    have e3 : ∑ s, ∫ x, ρ s x = Φ.normSq := rfl
    rw [e1, e2]
    unfold avg
    simp only [key]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e3, hc₀]
    ring
  obtain ⟨Lx, hLx, hLx0⟩ := exc_lap A
  have h1 : HasLap (fun z => ∑ s, ∑ i, ∫ x, P.σ.g (z - x i) * ρ s x)
      (fun z => ∑ s, ∑ i : Fin n, ∫ x, -(4 * Real.pi) * P.σ.s (z - x i) * ρ s x) :=
    HasLap.sum _ fun s => HasLap.sum _ fun i =>
      HasLap.integral_g P.σ (measurable_pi_apply i) (hρi s)
  have h2 : HasLap (npot P.σ.g A.mol)
      (fun z => ∑ m, (A.mol.charge m : ℝ) * (-(4 * Real.pi) * P.σ.s (z - A.mol.pos m))) :=
    HasLap.sum _ fun m => (HasLap.shift_g P.σ (A.mol.pos m)).const_mul _
  have h3 := ((HasLap.const c₀).add h1).add ((hLx.add (h2.const_mul (-1))).const_mul Φ.normSq)
  have eF' : (fun z => (A.hamAt z n).en Φ) = fun z =>
      c₀ + (∑ s, ∑ i, ∫ x, P.σ.g (z - x i) * ρ s x)
        + Φ.normSq * (exc A z + (-1) * npot P.σ.g A.mol z) := by
    rw [eF]
    funext z
    rw [mul_comm Φ.normSq]
  rw [eF']
  refine ⟨h3.1, fun z => ?_⟩
  rw [h3.2]
  simp only [zero_add]
  have hN : 0 ≤ Φ.normSq := Φ.normSq_nonneg
  have e4 : ∑ s, ∑ i : Fin n, ∫ x, -(4 * Real.pi) * P.σ.s (z - x i) * ρ s x
      = -(4 * Real.pi) * avg (fun x => ∑ i, P.σ.s (z - x i)) Φ.ψ := by
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have i4 : ∀ i : Fin n, Integrable fun x => P.σ.s (z - x i) * ρ s x := by
      intro i
      obtain ⟨M, hM⟩ := P.σ.s_props.1.continuous.bounded_above_of_compact_support
        (compact_s P.σ)
      refine (hρi s).bdd_mul (c := M) ?_ (.of_forall fun x => hM _)
      exact (P.σ.s_props.1.continuous.measurable.comp
        (measurable_const.sub (measurable_pi_apply i))).aestronglyMeasurable
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => i4 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hρ]
    ring
  have e5 : ∑ m, (A.mol.charge m : ℝ) * (-(4 * Real.pi) * P.σ.s (z - A.mol.pos m))
      = -(4 * Real.pi) * npot P.σ.s A.mol z := by
    unfold npot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e4, e5]
  have h5 : Φ.normSq * (Lx z + -1 * (-(4 * Real.pi) * npot P.σ.s A.mol z))
      ≤ Φ.normSq * (4 * Real.pi * C) := by
    refine mul_le_mul_of_nonneg_left ?_ hN
    have h6 := mul_le_mul_of_nonneg_left (hn A z) (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    linarith [hLx0 z]
  linarith

end Results.Wall.Hole
