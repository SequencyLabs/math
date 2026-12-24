module

public import NextOrder.OneTheorem.Defs
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The choice of the test space (Lemma 11)

`smallness`: for a compact operator `KK` on `L²(B_R)` and `η > 0` there is a finite orthonormal
system `ψ` in `C_c^∞(B_R)` such that every `e` that is orthogonal to `ψ` and satisfies (8.4) and
(7.1) has `‖e‖ ≤ η`.  The system is chosen from `KK` and `χ₀/n₀` in one step; there are no
sequences.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- The classes of functions in `C_c^∞(B_R)`. -/
def SB (d : ℕ) (R : ℝ) : Submodule ℝ (LR d R) where
  carrier := {u | ∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ BR d R ∧
    u =ᵐ[volume.restrict (BR d R)] ψ}
  zero_mem' :=
    ⟨fun _ => 0, contDiff_const, by simp [tsupport, Function.support], Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro u v ⟨a, a1, a2, a3⟩ ⟨b, b1, b2, b3⟩
    exact ⟨a + b, a1.add b1, (tsupport_add a b).trans (union_subset a2 b2),
      (Lp.coeFn_add u v).trans (a3.add b3)⟩
  smul_mem' := by
    rintro c u ⟨a, a1, a2, a3⟩
    exact ⟨c • a, a1.const_smul c, (tsupport_smul_subset_right (fun _ => c) a).trans a2,
      (Lp.coeFn_smul c u).trans (a3.const_smul c)⟩

theorem memLp_test {R : ℝ} {ψ : Pos d → ℝ} (h1 : ContDiff ℝ ∞ ψ) (h2 : tsupport ψ ⊆ BR d R) :
    MemLp ψ 2 (volume.restrict (BR d R)) := by
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall (0 : Pos d) R).of_isClosed_subset (isClosed_tsupport _)
      (h2.trans Metric.ball_subset_closedBall)
  exact (h1.continuous.memLp_of_hasCompactSupport hc).restrict _

theorem dense_SB (R : ℝ) : (SB d R).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  have h1 : LocallyIntegrableOn u (BR d R) volume := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have h2 : IntegrableOn u (BR d R) := (Lp.memLp u).integrable (by norm_num)
    exact h2.locallyIntegrableOn
  have h2 := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun g g1 g2 g3 => by
    have h4 := memLp_test g1 g3
    have h5 := (Submodule.mem_orthogonal _ _).1 hu (h4.toLp g) ⟨g, g1, g3, h4.coeFn_toLp⟩
    rw [L2.inner_def] at h5
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := BR d R), ← h5]
    · refine integral_congr_ae ?_
      filter_upwards [h4.coeFn_toLp] with x hx
      rw [hx]; simp [mul_comm]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (g3 h), zero_smul]
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [h2] with x hx h using hx h

/-- **The test space.**  For finitely many elements of `L²(B_R)` and `ε > 0` there is an orthonormal
system in `C_c^∞(B_R)` whose span contains approximations. -/
theorem exists_test (R : ℝ) (T : Finset (LR d R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ψ : Fin m → Pos d → ℝ), Test R ψ ∧
      (∀ i j, ∫ x in BR d R, ψ i x * ψ j x = if i = j then 1 else 0) ∧
      ∀ u ∈ T, ∃ c : Fin m → ℝ, ∃ v : LR d R, v =ᵐ[volume.restrict (BR d R)]
        (fun x => ∑ i, c i * ψ i x) ∧ ‖u - v‖ ≤ ε := by
  classical
  have h1 : ∀ u : LR d R, ∃ v ∈ SB d R, ‖u - v‖ ≤ ε := fun u => by
    have h2 : u ∈ closure (SB d R : Set (LR d R)) := by
      rw [← Submodule.topologicalClosure_coe, dense_SB]; trivial
    obtain ⟨v, hv, h3⟩ := Metric.mem_closure_iff.1 h2 ε hε
    exact ⟨v, hv, by rw [← dist_eq_norm]; exact h3.le⟩
  choose a a1 a2 using h1
  let VV : Submodule ℝ (LR d R) := Submodule.span ℝ (T.image a : Set (LR d R))
  have hle : VV ≤ SB d R := Submodule.span_le.2 fun v hv => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact a1 u
  have : FiniteDimensional ℝ VV := FiniteDimensional.span_finset ℝ _
  let b := stdOrthonormalBasis ℝ VV
  have hb : ∀ i, ∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ BR d R ∧
      (b i : LR d R) =ᵐ[volume.restrict (BR d R)] ψ := fun i => hle (b i).2
  choose ψ p1 p2 p3 using hb
  refine ⟨_, ψ, ⟨p1, p2⟩, fun i j => ?_, fun u hu => ?_⟩
  · have h3 := orthonormal_iff_ite.1 b.orthonormal i j
    rw [Submodule.coe_inner, L2.inner_def] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [p3 i, p3 j] with x h4 h5
    rw [h4, h5]; simp [mul_comm]
  · have hav : a u ∈ VV := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem a hu))
    refine ⟨fun i => b.repr ⟨a u, hav⟩ i, a u, ?_, a2 u⟩
    have h4 := congrArg (Submodule.subtype VV) (b.sum_repr ⟨a u, hav⟩)
    rw [map_sum] at h4
    simp only [Submodule.subtype_apply, Submodule.coe_smul] at h4
    refine (Lp.ext_iff.1 h4.symm).trans ((Lp.coeFn_finsetSum _ _).trans ?_)
    filter_upwards [ae_all_iff.2 fun i => Lp.coeFn_smul (b.repr ⟨a u, hav⟩ i) (b i : LR d R),
      ae_all_iff.2 p3] with x h5 h6
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h5, Pi.smul_apply, h6, smul_eq_mul]

/-- The Hilbert space part of Lemma 11. -/
theorem small_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {KK : E →L[ℝ] E}
    {e g v p Y r : E} {c₁ C₁ ε AR ε' μ q : ℝ} (hC : 0 ≤ C₁) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (h1 : c₁ * ‖e‖ ^ 2 ≤ ⟪e, g⟫_ℝ) (h2 : ‖g‖ ≤ C₁ * ‖e‖)
    (h3 : ⟪e, g⟫_ℝ = -(μ * ⟪e, p⟫_ℝ) + ⟪g, Y⟫_ℝ + ⟪g, r⟫_ℝ)
    (h5 : ⟪e, v⟫_ℝ = 0) (h5' : ‖p - v‖ ≤ ε)
    (h6 : ⟪g, Y⟫_ℝ ^ 2 ≤ AR * ⟪g, KK g⟫_ℝ + ε' * ‖g‖ ^ 2)
    (h7 : |⟪g, KK g⟫_ℝ| ≤ ε * ‖g‖ * (‖e‖ + ‖g‖)) (h8 : ‖r‖ ≤ q) (hμ : |μ| ≤ 1) :
    c₁ * ‖e‖ ≤ ε + √(|AR| * ε * C₁ * (1 + C₁) + ε' * C₁ ^ 2) + C₁ * q := by
  set X := ‖e‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have hq : 0 ≤ q := (norm_nonneg _).trans h8
  have hg0 := norm_nonneg g
  set S := |AR| * ε * C₁ * (1 + C₁) + ε' * C₁ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have a1 : |μ * ⟪e, p⟫_ℝ| ≤ ε * X := by
    have b1 : ⟪e, p⟫_ℝ = ⟪e, p - v⟫_ℝ := by rw [inner_sub_right, h5, sub_zero]
    rw [abs_mul, b1]
    calc |μ| * |⟪e, p - v⟫_ℝ| ≤ 1 * (‖e‖ * ε) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = _ := by rw [hX]; ring
  have a2 : |⟪g, Y⟫_ℝ| ≤ √S * X := by
    have b1 : ⟪g, Y⟫_ℝ ^ 2 ≤ S * X ^ 2 := by
      calc _ ≤ |AR| * (ε * ‖g‖ * (X + ‖g‖)) + ε' * ‖g‖ ^ 2 := by
            refine h6.trans (add_le_add ?_ le_rfl)
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            gcongr
        _ ≤ |AR| * (ε * (C₁ * X) * (X + C₁ * X)) + ε' * (C₁ * X) ^ 2 := by gcongr
        _ = _ := by rw [hS]; ring
    have b2 := Real.sqrt_le_sqrt b1
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hS0, Real.sqrt_sq hX0] at b2
  have a3 : |⟪g, r⟫_ℝ| ≤ C₁ * q * X := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖g‖ * ‖r‖ ≤ C₁ * X * q := by gcongr
      _ = _ := by ring
  have a4 : c₁ * X ^ 2 ≤ (ε + √S + C₁ * q) * X := by
    have := (abs_le.1 a1).1
    have := (abs_le.1 a2).2
    have := (abs_le.1 a3).2
    nlinarith
  rcases hX0.eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc _ = c₁ * X ^ 2 := by ring
      _ ≤ _ := a4

/-- A compact operator maps the unit ball into a neighbourhood of finitely many points. -/
theorem exists_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {KK : E →L[ℝ] E}
    (hK : IsCompactOperator KK) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset E, ∀ g : E, ∃ y ∈ t, ‖KK g - ‖g‖ • y‖ ≤ ε * ‖g‖ := by
  classical
  obtain ⟨K, hK1, hK2⟩ := IsCompactOperator.image_subset_compact_of_bounded
    (f := (KK : E →ₗ[ℝ] E)) hK
    (Metric.isBounded_closedBall (x := (0 : E)) (r := 1))
  obtain ⟨t, ht, htK⟩ := Metric.totallyBounded_iff.1 hK1.totallyBounded ε hε
  refine ⟨insert 0 ht.toFinset, fun g => ?_⟩
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, Finset.mem_insert_self _ _, by simp⟩
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 hg
  have h1 : KK (‖g‖⁻¹ • g) ∈ K := hK2 ⟨_, by simp [norm_smul, hg0.ne'], rfl⟩
  obtain ⟨y, hy, h2⟩ := mem_iUnion₂.1 (htK h1)
  refine ⟨y, Finset.mem_insert_of_mem (ht.mem_toFinset.2 hy), ?_⟩
  have h3 : KK g - ‖g‖ • y = ‖g‖ • (KK (‖g‖⁻¹ • g) - y) := by
    rw [smul_sub, map_smul, smul_smul, mul_inv_cancel₀ hg0.ne', one_smul]
  rw [h3, norm_smul, norm_norm, mul_comm]
  gcongr
  rw [← dist_eq_norm]
  exact (show dist _ _ < ε from h2).le

/-- **Lemma 11, direct form.**  The test space `ψ` is chosen from the compact operator `KK` and
`χ₀/n₀` in one step; `KK`, `AR` do not depend on it. -/
theorem smallness {R : ℝ} {n0 χ₀ : Pos d → ℝ} {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC : 0 < C₁)
    (hn : Measurable n0) (h1 : ∀ x ∈ BR d R, c₁ ≤ (n0 x)⁻¹ ∧ (n0 x)⁻¹ ≤ C₁)
    (hχ : MemLp χ₀ 2 (volume.restrict (BR d R))) {KK : LR d R →L[ℝ] LR d R}
    (hK : IsCompactOperator KK) (AR : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (ψ : Fin m → Pos d → ℝ) (ε' q : ℝ), 0 < ε' ∧ 0 < q ∧ Test R ψ ∧
      (∀ i j, ∫ x in BR d R, ψ i x * ψ j x = if i = j then 1 else 0) ∧
      ∀ (c : Fin m → ℝ) (μ : ℝ) (e Y r : Pos d → ℝ), |μ| ≤ 1 →
        MemLp e 2 (volume.restrict (BR d R)) → MemLp Y 2 (volume.restrict (BR d R)) →
        MemLp r 2 (volume.restrict (BR d R)) →
        (∀ i, ∫ x in BR d R, ψ i x * e x = 0) →
        (∀ x ∈ BR d R, e x = n0 x * ∑ i, c i * ψ i x - μ * χ₀ x + Y x + r x) →
        ∫ x in BR d R, r x ^ 2 ≤ q ^ 2 →
        (∀ g : LR d R, (∫ x in BR d R, g x * Y x) ^ 2 ≤ AR * ⟪g, KK g⟫_ℝ + ε' * ‖g‖ ^ 2) →
        ∫ x in BR d R, e x ^ 2 ≤ η ^ 2 := by
  classical
  set ν := volume.restrict (BR d R) with hν
  -- multiplication by `1/n₀`
  have hinv : ∀ {f : Pos d → ℝ}, MemLp f 2 ν → MemLp (fun x => (n0 x)⁻¹ * f x) 2 ν := by
    intro f hf
    refine (hf.const_mul C₁).mono (hn.inv.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    rw [hν, ae_restrict_iff' measurableSet_ball]
    refine .of_forall fun x hx => ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hc.le.trans (h1 x hx).1),
      Real.norm_of_nonneg hC.le]
    exact mul_le_mul_of_nonneg_right (h1 x hx).2 (norm_nonneg _)
  have hin : ∀ {f g : Pos d → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν),
      ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂ν := fun hf hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
    rw [a, b]; simp [mul_comm]
  have hnsq : ∀ {f : Pos d → ℝ} (hf : MemLp f 2 ν), ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
    intro f hf
    rw [← real_inner_self_eq_norm_sq, hin hf hf]
    simp only [sq]
  -- the parameters
  obtain ⟨ε, hε, ε', hε', q, hq, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧ ∃ ε' : ℝ, 0 < ε' ∧ ∃ q : ℝ, 0 < q ∧
      ε + √(|AR| * ε * C₁ * (1 + C₁) + ε' * C₁ ^ 2) + C₁ * q ≤ c₁ * η := by
    have h2 : Tendsto (fun t : ℝ => t + √(|AR| * t * C₁ * (1 + C₁) + t * C₁ ^ 2) + C₁ * t)
        (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t + √(|AR| * t * C₁ * (1 + C₁) + t * C₁ ^ 2) + C₁ * t)
        (𝓝 0) (𝓝 (0 + √(|AR| * 0 * C₁ * (1 + C₁) + 0 * C₁ ^ 2) + C₁ * 0)) :=
        (by fun_prop : Continuous fun t : ℝ =>
          t + √(|AR| * t * C₁ * (1 + C₁) + t * C₁ ^ 2) + C₁ * t).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h3, h4⟩ := ((h2.eventually (gt_mem_nhds (mul_pos hc hη))).and
      self_mem_nhdsWithin).exists
    exact ⟨t, h4, t, h4, t, h4, h3.le⟩
  obtain ⟨t, ht⟩ := exists_net hK hε
  -- the finite set that `VV` has to approximate: `χ₀/n₀` and `y/n₀`
  let T : Finset (LR d R) := insert ((hinv hχ).toLp _) (t.image fun y => (hinv (Lp.memLp y)).toLp _)
  obtain ⟨m, ψ, p1, p2, p3⟩ := exists_test R T hε
  refine ⟨m, ψ, ε', q, hε', hq, p1, p2, fun c μ e Y r hμ he hY hr o1 o2 o3 o4 => ?_⟩
  set E := he.toLp e with hE
  set g := (hinv he).toLp _ with hg
  have hψm : ∀ i, MemLp (ψ i) 2 ν := fun i => memLp_test (p1.1 i) (p1.2 i)
  have hspan : ∀ c' : Fin m → ℝ, ∫ x, e x * ∑ i, c' i * ψ i x ∂ν = 0 := fun c' => by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_zero (c' i), ← o1 i, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by ring)
    · have := (he.integrable_mul (hψm i)).const_mul (c' i)
      refine this.congr (.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
  have horth : ∀ (v : LR d R) (c' : Fin m → ℝ), v =ᵐ[ν] (fun x => ∑ i, c' i * ψ i x) →
      ⟪E, v⟫_ℝ = 0 := fun v c' hv => by
    rw [← hspan c', L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he.coeFn_toLp, hv] with x a b
    rw [hE, a, b]; simp [mul_comm]
  have hb : ∀ᵐ x ∂ν, x ∈ BR d R := by
    rw [hν, ae_restrict_iff' measurableSet_ball]; exact .of_forall fun x hx => hx
  have hgn : ‖g‖ ≤ C₁ * ‖E‖ := by
    rw [hE, ← Real.norm_of_nonneg hC.le, ← norm_smul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(hinv he).coeFn_toLp, he.coeFn_toLp, hb, Lp.coeFn_smul C₁ (he.toLp e)]
      with x a b hx hs
    rw [hs, a, Pi.smul_apply, b, norm_mul, Real.norm_of_nonneg (hc.le.trans (h1 x hx).1),
      norm_smul, Real.norm_of_nonneg hC.le]
    exact mul_le_mul_of_nonneg_right (h1 x hx).2 (norm_nonneg _)
  -- pairing with `1/n₀`
  have hpair : ∀ y : LR d R, ⟪g, y⟫_ℝ = ⟪E, (hinv (Lp.memLp y)).toLp _⟫_ℝ := fun y => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hinv he).coeFn_toLp, he.coeFn_toLp, (hinv (Lp.memLp y)).coeFn_toLp]
      with x a b c
    rw [hg, a, hE, b, c]; simp; ring
  obtain ⟨cv, v, hv1, hv2⟩ := p3 _ (Finset.mem_insert_self _ _)
  have fin : c₁ * ‖E‖ ≤ ε + √(|AR| * ε * C₁ * (1 + C₁) + ε' * C₁ ^ 2) + C₁ * q →
      ∫ x in BR d R, e x ^ 2 ≤ η ^ 2 := fun key => by
    have h10 := le_of_mul_le_mul_left (key.trans hsmall) hc
    rw [← hnsq he]
    exact pow_le_pow_left₀ (norm_nonneg _) h10 2
  refine fin (small_core (E := LR d R) (KK := KK) (e := E) (g := g) (v := v)
    (p := (hinv hχ).toLp _) (Y := hY.toLp Y) (r := hr.toLp r) (μ := μ) hC.le hε.le hε'.le ?_ hgn ?_
    (horth v cv hv1) hv2 ?_ ?_ ?_ hμ)
  · rw [hnsq he, ← integral_const_mul, hg, hE, hin he (hinv he)]
    refine integral_mono_ae ((he.integrable_sq).const_mul _) (he.integrable_mul (hinv he)) ?_
    filter_upwards [hb] with x hx
    have := (h1 x hx).1
    nlinarith [sq_nonneg (e x)]
  · rw [hg, hE, hin he (hinv he), hin he (hinv hχ), hin (hinv he) hY, hin (hinv he) hr]
    have i1 := he.integrable_mul (hinv hχ)
    have i2 := (hinv he).integrable_mul hY
    have i3 := (hinv he).integrable_mul hr
    have i4 : Integrable (fun x => e x * ∑ i, c i * ψ i x) ν := by
      simp_rw [Finset.mul_sum]
      refine integrable_finsetSum _ fun i _ => ?_
      refine ((he.integrable_mul (hψm i)).const_mul (c i)).congr (.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
    have h11 : ∫ x, e x * ((n0 x)⁻¹ * e x) ∂ν = ∫ x, (e x * ∑ i, c i * ψ i x) -
        μ * (e x * ((n0 x)⁻¹ * χ₀ x)) + (n0 x)⁻¹ * e x * Y x + (n0 x)⁻¹ * e x * r x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hb] with x hx
      have hne : n0 x ≠ 0 := fun h0 => by
        have := (h1 x hx).1; rw [h0, inv_zero] at this; linarith
      have h12 := o2 x hx
      calc e x * ((n0 x)⁻¹ * e x) =
          e x * ((n0 x)⁻¹ * (n0 x * ∑ i, c i * ψ i x - μ * χ₀ x + Y x + r x)) := by
            conv_lhs => rw [h12]
            rw [← h12]
        _ = _ := by field_simp
    rw [h11, integral_add, integral_add, integral_sub, hspan c, integral_const_mul]
    · ring
    · exact i4
    · exact i1.const_mul μ
    · exact i4.sub (i1.const_mul μ)
    · exact i2
    · exact (i4.sub (i1.const_mul μ)).add i2
    · exact i3
  · have := o4 g
    rwa [show ∫ x in BR d R, g x * Y x = ⟪g, hY.toLp Y⟫_ℝ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hY.coeFn_toLp] with x a
      rw [a]; simp [mul_comm]] at this
  · -- `⟨g, KK g⟩` is small
    obtain ⟨y, hy, h3⟩ := ht g
    obtain ⟨cw, w, hw1, hw2⟩ := p3 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
    have h4 : ⟪g, KK g⟫_ℝ = ⟪g, KK g - ‖g‖ • y⟫_ℝ +
        ‖g‖ * ⟪E, (hinv (Lp.memLp y)).toLp _ - w⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right, horth w cw hw1, sub_zero, ← hpair, inner_smul_right]
      ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (norm_nonneg g)]
    calc _ ≤ ‖g‖ * (ε * ‖g‖) + ‖g‖ * (‖E‖ * ε) := by
          gcongr
          · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
          · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = _ := by ring
  · have := hnsq hr
    exact abs_le_of_sq_le_sq' (by rw [this]; exact o3) hq.le |>.2

end NextOrder.OneTheorem.Upper
