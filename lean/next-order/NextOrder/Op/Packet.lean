module

public import NextOrder.Op.Ball
public import NextOrder.Op.Classes

/-!
# Packets

The packet `pkt c v` with the centre `c = (q,ξ,a,b)` is the Schwartz function
`a^{-d/2} e^{iξ·(x-q)/(ab)} v((x-q)/a)`.

* `pkt_coe`: it is a Schwartz function with these values.
* `op_pkt`, `op_inl_pkt`, `op_inr_pkt`, `word_pkt`: the centred operators of `c` act on `pkt c v`
  like `y_j` and `-i∂_j` on `v`.
* `inner_pkt`, `norm_pkt`: `v ↦ pkt c v` keeps scalar products.
* `InW_pkt`: packets are in the weighted balls of their centre, uniformly in the centre and for `v`
  in a bounded set of `𝓢`.
* `continuous_toLp_pkt`: the packet depends continuously on `(q,ξ)`, in the norm of `L²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate LineDeriv

namespace NextOrder

variable {d : ℕ}

namespace Op

/-! ## Packets are Schwartz functions -/

theorem temp_char (ξ : Pos d) (r : ℝ) :
    (fun x : Pos d => cexp (I * ((⟪ξ, x⟫_ℝ / r : ℝ) : ℂ))).HasTemperateGrowth := by
  have h1 : (fun x : Pos d => ⟪ξ, x⟫_ℝ / r).HasTemperateGrowth := by
    simp_rw [div_eq_mul_inv]
    exact (Function.hasTemperateGrowth_inner_right ξ).mul (.const _)
  have h2 := Complex.hasTemperateGrowth_exp_mul_I.comp h1
  refine (congrArg Function.HasTemperateGrowth (funext fun x => ?_)).mp h2
  simp [mul_comm]

/-- Packets are given by Schwartz functions. -/
theorem exists_pkt {c : Cen d} (ha : 0 < c.a) (v : 𝓢(Pos d, ℂ)) :
    ∃ g : 𝓢(Pos d, ℂ), (g : Pos d → ℂ) = pktFn c v := by
  let e : Pos d ≃L[ℝ] Pos d :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 c.a⁻¹ (inv_ne_zero ha.ne'))
  refine ⟨((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) • SchwartzMap.compSubConstCLM ℂ c.q
    (SchwartzMap.smulLeftCLM ℂ (fun x : Pos d => cexp (I * ((⟪c.ξ, x⟫_ℝ / (c.a * c.b) : ℝ) : ℂ)))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e v)), funext fun x => ?_⟩
  rw [smul_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temp_char _ _),
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, smul_eq_mul, smul_eq_mul, pktFn, mul_assoc]
  rfl

/-- P08.  Packets are Schwartz functions. -/
theorem pkt_coe {c : Cen d} (ha : 0 < c.a) (v : 𝓢(Pos d, ℂ)) :
    (pkt c v : Pos d → ℂ) = pktFn c v := asSchwartz_coe (exists_pkt ha v)

theorem pkt_apply {c : Cen d} (ha : 0 < c.a) (v : 𝓢(Pos d, ℂ)) (x : Pos d) :
    pkt c v x = ((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) *
      cexp (I * ((⟪c.ξ, x - c.q⟫_ℝ / (c.a * c.b) : ℝ) : ℂ)) * v (c.a⁻¹ • (x - c.q)) := by
  rw [pkt_coe ha, pktFn]

theorem pkt_add {c : Cen d} (ha : 0 < c.a) (v w : 𝓢(Pos d, ℂ)) :
    pkt c (v + w) = pkt c v + pkt c w := by
  ext x
  simp only [add_apply, pkt_apply ha, mul_add]

theorem pkt_smul {c : Cen d} (ha : 0 < c.a) (s : ℂ) (v : 𝓢(Pos d, ℂ)) :
    pkt c (s • v) = s • pkt c v := by
  ext x
  simp only [smul_apply, pkt_apply ha, smul_eq_mul]
  ring

theorem pkt_neg {c : Cen d} (ha : 0 < c.a) (v : 𝓢(Pos d, ℂ)) : pkt c (-v) = -pkt c v := by
  simpa using pkt_smul ha (-1) v

theorem pkt_sub {c : Cen d} (ha : 0 < c.a) (v w : 𝓢(Pos d, ℂ)) :
    pkt c (v - w) = pkt c v - pkt c w := by
  rw [sub_eq_add_neg, pkt_add ha, pkt_neg ha, sub_eq_add_neg]

theorem norm_pkt_apply {c : Cen d} (ha : 0 < c.a) (v : 𝓢(Pos d, ℂ)) (x : Pos d) :
    ‖pkt c v x‖ = c.a ^ (-(d / 2 : ℝ)) * ‖v (c.a⁻¹ • (x - c.q))‖ := by
  rw [pkt_apply ha, norm_mul, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]

/-! ## The centred operators -/

/-- The centre `(0,0)` with the scales `1`: its operators are `y_j` and `-i∂_j`. -/
def unitCen (d : ℕ) : Cen d := ⟨0, 0, 1, 1⟩

/-- `(x_j - q_j)/a` acts on the packet like `y_j` on its profile. -/
theorem op_inl_pkt {c : Cen d} (ha : 0 < c.a) (j : Fin d) (v : 𝓢(Pos d, ℂ)) :
    c.op (.inl j) (pkt c v) = pkt c (mulp j v) := by
  ext x
  have h : (fun p : Pos d => ((p j : ℝ) : ℂ)).HasTemperateGrowth := by
    simpa [unitCen] using temp_pos (unitCen d) j
  rw [op_inl_apply, pkt_apply ha, pkt_apply ha, mulp, SchwartzMap.smulLeftCLM_apply_apply h]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_inv_mul]
  ring

/-- The derivative of a packet. -/
theorem fderiv_pkt {c : Cen d} (ha : 0 < c.a) (j : Fin d) (v : 𝓢(Pos d, ℂ)) (x : Pos d) :
    fderiv ℝ (pkt c v) x (eb j) = I * ((c.ξ j / (c.a * c.b) : ℝ) : ℂ) * pkt c v x +
      ((c.a⁻¹ : ℝ) : ℂ) * pkt c (∂_{eb j} v) x := by
  have hl : HasDerivAt (fun t : ℝ => x + t • eb j) (eb j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb j)).const_add x
  have h1 : HasDerivAt (fun t : ℝ => pkt c v (x + t • eb j)) (fderiv ℝ (pkt c v) x (eb j)) 0 := by
    have h := ((pkt c v).differentiableAt (x := x + (0 : ℝ) • eb j)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hl
    rw [zero_smul, add_zero] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => v (c.a⁻¹ • (x + t • eb j - c.q)))
      (c.a⁻¹ • fderiv ℝ v (c.a⁻¹ • (x - c.q)) (eb j)) 0 := by
    have h0 := (v.differentiableAt (x := c.a⁻¹ • (x + (0 : ℝ) • eb j - c.q))).hasFDerivAt
    have h := h0.comp_hasDerivAt (0 : ℝ) ((hl.sub_const c.q).const_smul c.a⁻¹)
    rw [zero_smul, add_zero, map_smul] at h
    exact h
  have h3 : HasDerivAt
      (fun t : ℝ => cexp (I * ((⟪c.ξ, x + t • eb j - c.q⟫_ℝ / (c.a * c.b) : ℝ) : ℂ)))
      (cexp (I * ((⟪c.ξ, x - c.q⟫_ℝ / (c.a * c.b) : ℝ) : ℂ)) *
        (I * ((c.ξ j / (c.a * c.b) : ℝ) : ℂ))) 0 := by
    have e1 : ∀ t : ℝ, ⟪c.ξ, x + t • eb j - c.q⟫_ℝ = ⟪c.ξ, x - c.q⟫_ℝ + t * c.ξ j := fun t => by
      rw [add_sub_right_comm, inner_add_right, inner_smul_right, inner_eb]
    simp_rw [e1]
    have h : HasDerivAt (fun t : ℝ => (⟪c.ξ, x - c.q⟫_ℝ + t * c.ξ j) / (c.a * c.b))
        (c.ξ j / (c.a * c.b)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (c.ξ j)).const_add
        ⟪c.ξ, x - c.q⟫_ℝ).div_const (c.a * c.b)
    simpa using (h.ofReal_comp.const_mul I).cexp
  have h4 := ((h3.const_mul ((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ)).mul h2)
  have e : (fun t : ℝ => pkt c v (x + t • eb j)) = _ := funext fun t => pkt_apply ha v _
  rw [e] at h1
  rw [h1.unique h4, pkt_apply ha, pkt_apply ha, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp only [zero_smul, add_zero, real_smul]
  ring

/-- `(hD_j - ξ_j)/b` acts on the packet like `-i∂_j` on its profile. -/
theorem op_inr_pkt {c : Cen d} (ha : 0 < c.a) (j : Fin d) (v : 𝓢(Pos d, ℂ)) :
    c.op (.inr j) (pkt c v) = pkt c (-(I • ∂_{eb j} v)) := by
  ext x
  have h1 : (c.a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have h2 : (c.a : ℂ) * ((c.ξ j / (c.a * c.b) : ℝ) : ℂ) = ((c.ξ j / c.b : ℝ) : ℂ) := by
    rw [← ofReal_mul]
    congr 1
    rw [mul_div_assoc', mul_div_mul_left _ _ ha.ne']
  rw [op_inr_apply, fderiv_pkt ha, pkt_neg ha, pkt_smul ha, ← h2, neg_apply,
    smul_apply, smul_eq_mul, ofReal_inv]
  field_simp
  linear_combination (-(c.a : ℂ) * ((c.ξ j / (c.a * c.b) : ℝ) : ℂ) * pkt c v x) * I_sq

/-- The operators of the centre `c` act on `pkt c v` like the operators of `(0,0,1,1)` on `v`. -/
theorem op_pkt {c : Cen d} (ha : 0 < c.a) (i : Fin d ⊕ Fin d) (v : 𝓢(Pos d, ℂ)) :
    c.op i (pkt c v) = pkt c ((unitCen d).op i v) := by
  rcases i with j | j
  · rw [op_inl_pkt ha]
    congr 1
    simp [mulp, Cen.op, unitCen]
  · rw [op_inr_pkt ha]
    congr 1
    simp [op_inr_eq, unitCen]

theorem word_pkt {c : Cen d} (ha : 0 < c.a) (l : List (Fin d ⊕ Fin d)) (v : 𝓢(Pos d, ℂ)) :
    c.word l (pkt c v) = pkt c ((unitCen d).word l v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (congrArg (c.op i) ih).trans (op_pkt ha i _)

/-! ## Scalar products -/

/-- `v ↦ pkt c v` keeps scalar products. -/
theorem inner_pkt {c : Cen d} (ha : 0 < c.a) (v w : 𝓢(Pos d, ℂ)) :
    ⟪(pkt c v).toLp 2 (volume : Measure (Pos d)), (pkt c w).toLp 2 volume⟫_ℂ =
      ⟪v.toLp 2 (volume : Measure (Pos d)), w.toLp 2 volume⟫_ℂ := by
  rw [inner_toLp, inner_toLp]
  let G : Pos d → ℂ := fun y => conj (v y) * w y
  have h1 : ∀ x, conj (pkt c v x) * pkt c w x =
      (((c.a ^ d)⁻¹ : ℝ) : ℂ) * G (c.a⁻¹ • (x - c.q)) := fun x => by
    have e1 : conj (cexp (I * ((⟪c.ξ, x - c.q⟫_ℝ / (c.a * c.b) : ℝ) : ℂ))) *
        cexp (I * ((⟪c.ξ, x - c.q⟫_ℝ / (c.a * c.b) : ℝ) : ℂ)) = 1 := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, mul_comm I, norm_exp_ofReal_mul_I]
      simp
    have e2 : ((c.a ^ d)⁻¹ : ℝ) = c.a ^ (-(d / 2 : ℝ)) * c.a ^ (-(d / 2 : ℝ)) := by
      rw [← Real.rpow_add ha, ← Real.rpow_natCast, ← Real.rpow_neg ha.le]
      congr 1; ring
    rw [pkt_apply ha, pkt_apply ha, map_mul, map_mul, conj_ofReal, e2, ofReal_mul]
    linear_combination (((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) * ((c.a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) *
      G (c.a⁻¹ • (x - c.q))) * e1
  simp_rw [h1]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => G (c.a⁻¹ • x)) c.q,
    Measure.integral_comp_inv_smul_of_nonneg _ _ ha.le, finrank_euclideanSpace_fin, real_smul,
    ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), ofReal_one, one_mul]

/-- P08. -/
theorem norm_pkt {c : Cen d} (ha : 0 < c.a) (v : 𝓢(Pos d, ℂ)) :
    ‖(pkt c v).toLp 2 (volume : Measure (Pos d))‖ = ‖v.toLp 2 (volume : Measure (Pos d))‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_pkt ha, ← norm_eq_sqrt_re_inner]

/-! ## The weighted balls -/

/-- A continuous seminorm is bounded on the bounded set `|y|^i |D^j v| ≤ β_{ij}` of `𝓢`. -/
theorem exists_bound_of_continuous {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : 𝓢(Pos d, ℂ) →L[ℂ] G) (β : ℕ → ℕ → ℝ) : ∃ A, 0 ≤ A ∧ ∀ v : 𝓢(Pos d, ℂ),
      (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) → ‖T v‖ ≤ A := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Pos d) ℂ)
    ((normSeminorm ℂ G).comp T.toLinearMap) (T.continuous.norm)
  refine ⟨C * ∑ p ∈ s, |β p.1 p.2|, by positivity, fun v hv => (hC v).trans ?_⟩
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (by positivity) fun p hp => ?_)
    C.coe_nonneg
  refine le_trans ?_ (Finset.single_le_sum (f := fun p : ℕ × ℕ => |β p.1 p.2|)
    (fun _ _ => abs_nonneg _) hp)
  exact SchwartzMap.seminorm_le_bound ℂ p.1 p.2 v (abs_nonneg _)
    fun x => (hv p.1 p.2 x).trans (le_abs_self _)

/-- P08.  Packets are in the weighted balls of their centre.  The constant depends on the bounds of
the profile only, not on the centre. -/
theorem InW_pkt (k : ℕ) (β : ℕ → ℕ → ℝ) : ∃ A, 0 ≤ A ∧ ∀ v : 𝓢(Pos d, ℂ),
    (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) → ∀ c : Cen d, 0 < c.a → 0 < c.b →
      c.InW k A ((pkt c v).toLp 2) := by
  choose A hA0 hA using fun l : List (Fin d ⊕ Fin d) =>
    exists_bound_of_continuous ((sL d).comp ((unitCen d).word l)) β
  let s := (List.finite_length_le (Fin d ⊕ Fin d) k).toFinset
  refine ⟨∑ l ∈ s, A l, Finset.sum_nonneg fun l _ => hA0 l, fun v hv c ha _ =>
    InW_toLp fun l hl => ?_⟩
  rw [word_pkt ha, norm_pkt ha]
  exact (hA l v hv).trans (Finset.single_le_sum (fun l _ => hA0 l) (by simpa [s] using hl))

/-! ## Continuity in the centre -/

/-- The packet is jointly continuous in the centre and the point. -/
theorem continuous_pkt_apply {a b : ℝ} (ha : 0 < a) (v : 𝓢(Pos d, ℂ)) :
    Continuous fun p : Phase d × Pos d => pkt ⟨p.1.1, p.1.2, a, b⟩ v p.2 := by
  have h : ∀ p : Phase d × Pos d, pkt ⟨p.1.1, p.1.2, a, b⟩ v p.2 =
      ((a ^ (-(d / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (I * ((⟪p.1.2, p.2 - p.1.1⟫_ℝ / (a * b) : ℝ) : ℂ)) * v (a⁻¹ • (p.2 - p.1.1)) :=
    fun p => pkt_apply (c := ⟨p.1.1, p.1.2, a, b⟩) ha v p.2
  simp_rw [h]
  have := v.continuous
  fun_prop

theorem continuous_inner_toLp {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (g : 𝓢(Pos d, ℂ)) (P : Z → 𝓢(Pos d, ℂ)) (hP : ∀ x, Continuous fun z => P z x) {M : ℝ}
    (hM : ∀ z x, ‖P z x‖ ≤ M) :
    Continuous fun z => ⟪g.toLp 2 (volume : Measure (Pos d)), (P z).toLp 2 volume⟫_ℂ := by
  simp_rw [inner_toLp]
  have h1 : Integrable fun x => ‖g x‖ * M := g.integrable.norm.mul_const M
  have h2 : ∀ z, AEStronglyMeasurable (fun x => conj (g x) * P z x) volume := fun z =>
    ((continuous_conj.comp g.continuous).mul (P z).continuous).aestronglyMeasurable
  have h3 : ∀ z x, ‖conj (g x) * P z x‖ ≤ ‖g x‖ * M := fun z x => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hM z x) (norm_nonneg _)
  exact continuous_of_dominated h2 (fun z => .of_forall (h3 z)) h1
    (.of_forall fun x => continuous_const.mul (hP x))

/-- Weak continuity and constant norms give continuity in the norm. -/
theorem continuous_of_inner {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace Z] {f : Z → H} {r : ℝ} (hr : ∀ z, ‖f z‖ = r)
    (h : ∀ z₀, Continuous fun z => ⟪f z₀, f z⟫_ℂ) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have e : ∀ z, ‖f z - f z₀‖ = √(2 * r ^ 2 - 2 * (⟪f z₀, f z⟫_ℂ).re) := fun z => by
    rw [← Real.sqrt_sq (norm_nonneg (f z - f z₀)), norm_sub_rev, @norm_sub_sq ℂ, hr, hr]
    simp only [RCLike.re_to_complex]
    ring_nf
  have h2 : Continuous fun z => ‖f z - f z₀‖ := by
    simp_rw [e]
    exact (continuous_const.sub (continuous_const.mul (continuous_re.comp (h z₀)))).sqrt
  simpa using h2.tendsto z₀

/-- The packet depends continuously on `(q,ξ)`, in the norm of `L²`. -/
theorem continuous_toLp_pkt {a b : ℝ} (ha : 0 < a) (v : 𝓢(Pos d, ℂ)) :
    Continuous fun z : Phase d => (pkt ⟨z.1, z.2, a, b⟩ v).toLp 2 (volume : Measure (Pos d)) := by
  obtain ⟨C, -, hC⟩ := v.decay 0 0
  refine continuous_of_inner (fun z => norm_pkt (c := ⟨z.1, z.2, a, b⟩) ha v) fun z₀ =>
    continuous_inner_toLp _ (fun z : Phase d => pkt ⟨z.1, z.2, a, b⟩ v)
      (fun x => (continuous_pkt_apply (b := b) ha v).comp (g := fun p : Phase d × Pos d =>
        pkt ⟨p.1.1, p.1.2, a, b⟩ v p.2) (f := fun z => (z, x)) (by fun_prop))
      (M := a ^ (-(d / 2 : ℝ)) * C) fun z x => ?_
  rw [norm_pkt_apply (c := ⟨z.1, z.2, a, b⟩) ha]
  exact mul_le_mul_of_nonneg_left (by simpa using hC (a⁻¹ • (x - z.1))) (Real.rpow_nonneg ha.le _)

end Op

end NextOrder
