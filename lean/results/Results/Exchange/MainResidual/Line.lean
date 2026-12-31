import Results.Exchange.Defs

/-! Second order calculus along lines, and sums in `L3`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff InnerProductSpace

namespace Results.Exchange.MR

section Jet

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `φ` has a derivative near `0`, with value `v1` at `0` and derivative `v2` there. -/
def Jet (φ : ℝ → F) (v1 v2 : F) : Prop :=
  ∃ φ1 : ℝ → F, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt φ (φ1 s) s) ∧ φ1 0 = v1 ∧ HasDerivAt φ1 v2 0

/-- The jet of a constant. -/
theorem Jet.const (c : F) : Jet (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun s => hasDerivAt_const s c, rfl, hasDerivAt_const _ _⟩

/-- The jet of a line. -/
theorem Jet.line (w v : F) : Jet (fun s : ℝ => w + s • v) v 0 := by
  refine ⟨fun _ => v, Eventually.of_forall fun s => ?_, rfl, hasDerivAt_const _ _⟩
  simpa using ((hasDerivAt_id s).smul_const v).const_add w

/-- Jet of a sum. -/
theorem Jet.add {φ ψ : ℝ → F} {a1 a2 b1 b2 : F} (h : Jet φ a1 a2) (k : Jet ψ b1 b2) :
    Jet (fun s => φ s + ψ s) (a1 + b1) (a2 + b2) := by
  obtain ⟨φ1, h1, h0, h2⟩ := h
  obtain ⟨ψ1, k1, k0, k2⟩ := k
  refine ⟨fun s => φ1 s + ψ1 s, ?_, by simp [h0, k0], h2.add k2⟩
  filter_upwards [h1, k1] with s hs ks using hs.add ks

/-- Jet of a difference. -/
theorem Jet.sub {φ ψ : ℝ → F} {a1 a2 b1 b2 : F} (h : Jet φ a1 a2) (k : Jet ψ b1 b2) :
    Jet (fun s => φ s - ψ s) (a1 - b1) (a2 - b2) := by
  obtain ⟨φ1, h1, h0, h2⟩ := h
  obtain ⟨ψ1, k1, k0, k2⟩ := k
  refine ⟨fun s => φ1 s - ψ1 s, ?_, by simp [h0, k0], h2.sub k2⟩
  filter_upwards [h1, k1] with s hs ks using hs.sub ks

/-- Jet of a product with a scalar function. -/
theorem Jet.smul {β : ℝ → ℝ} {ψ : ℝ → F} {b1 b2 : ℝ} {a1 a2 : F} (h : Jet β b1 b2)
    (k : Jet ψ a1 a2) :
    Jet (fun s => β s • ψ s) (β 0 • a1 + b1 • ψ 0)
      (β 0 • a2 + (2 : ℝ) • (b1 • a1) + b2 • ψ 0) := by
  obtain ⟨β1, h1, h0, h2⟩ := h
  obtain ⟨ψ1, k1, k0, k2⟩ := k
  refine ⟨fun s => β s • ψ1 s + β1 s • ψ s, ?_, by simp [h0, k0], ?_⟩
  · filter_upwards [h1, k1] with s hs ks using hs.smul ks
  · have hb := h1.self_of_nhds
    have hp := k1.self_of_nhds
    rw [h0] at hb
    rw [k0] at hp
    have := (hb.smul k2).add (h2.smul hp)
    refine this.congr_deriv ?_
    rw [h0, k0, two_smul]
    abel

/-- Jet of a product of scalar functions. -/
theorem Jet.mul {β ψ : ℝ → ℝ} {b1 b2 a1 a2 : ℝ} (h : Jet β b1 b2) (k : Jet ψ a1 a2) :
    Jet (fun s => β s * ψ s) (β 0 * a1 + b1 * ψ 0) (β 0 * a2 + 2 * (b1 * a1) + b2 * ψ 0) := by
  simpa only [smul_eq_mul] using h.smul k

/-- Jet of a composition with a scalar function. -/
theorem Jet.comp {φ f f1 : ℝ → ℝ} {v1 v2 f2 : ℝ} (h : Jet φ v1 v2)
    (hf : ∀ᶠ t in 𝓝 (φ 0), HasDerivAt f (f1 t) t) (hf2 : HasDerivAt f1 f2 (φ 0)) :
    Jet (fun s => f (φ s)) (f1 (φ 0) * v1) (f2 * v1 ^ 2 + f1 (φ 0) * v2) := by
  obtain ⟨φ1, h1, h0, h2⟩ := h
  have hp := h1.self_of_nhds
  rw [h0] at hp
  have hc : Tendsto φ (𝓝 0) (𝓝 (φ 0)) := hp.continuousAt
  refine ⟨fun s => f1 (φ s) * φ1 s, ?_, by simp [h0], ?_⟩
  · filter_upwards [h1, hc.eventually hf] with s hs hfs using hfs.comp s hs
  · have := (HasDerivAt.comp (0 : ℝ) hf2 hp).mul h2
    refine this.congr_deriv ?_
    rw [h0, Function.comp_apply]
    ring

end Jet

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Jet of an inner product. -/
theorem Jet.inner {φ ψ : ℝ → F} {a1 a2 b1 b2 : F} (h : Jet φ a1 a2) (k : Jet ψ b1 b2) :
    Jet (fun s => ⟪φ s, ψ s⟫_ℝ) (⟪φ 0, b1⟫_ℝ + ⟪a1, ψ 0⟫_ℝ)
      (⟪φ 0, b2⟫_ℝ + 2 * ⟪a1, b1⟫_ℝ + ⟪a2, ψ 0⟫_ℝ) := by
  obtain ⟨φ1, h1, h0, h2⟩ := h
  obtain ⟨ψ1, k1, k0, k2⟩ := k
  refine ⟨fun s => ⟪φ s, ψ1 s⟫_ℝ + ⟪φ1 s, ψ s⟫_ℝ, ?_, by simp [h0, k0], ?_⟩
  · filter_upwards [h1, k1] with s hs ks using hs.inner ℝ ks
  · have hp := h1.self_of_nhds
    have hq := k1.self_of_nhds
    rw [h0] at hp
    rw [k0] at hq
    have := (hp.inner ℝ k2).add (h2.inner ℝ hq)
    refine this.congr_deriv ?_
    rw [h0, k0]
    ring

/-- Jet of a norm, away from zero. -/
theorem Jet.norm {ψ : ℝ → F} {a1 a2 : F} (h : Jet ψ a1 a2) (h0 : ψ 0 ≠ 0) :
    Jet (fun s => ‖ψ s‖) (⟪ψ 0, a1⟫_ℝ / ‖ψ 0‖)
      ((‖a1‖ ^ 2 + ⟪ψ 0, a2⟫_ℝ) / ‖ψ 0‖ - ⟪ψ 0, a1⟫_ℝ ^ 2 / ‖ψ 0‖ ^ 3) := by
  have hN : 0 < ‖ψ 0‖ := norm_pos_iff.2 h0
  have hI := h.inner h
  have hv : ⟪ψ 0, ψ 0⟫_ℝ = ‖ψ 0‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hpos : 0 < ⟪ψ 0, ψ 0⟫_ℝ := by rw [hv]; positivity
  have hf : ∀ᶠ t in 𝓝 ⟪ψ 0, ψ 0⟫_ℝ, HasDerivAt Real.sqrt (1 / (2 * √t)) t := by
    filter_upwards [eventually_gt_nhds hpos] with t ht using Real.hasDerivAt_sqrt ht.ne'
  have hf2 : HasDerivAt (fun t : ℝ => 1 / (2 * √t)) (-(1 / (4 * ‖ψ 0‖ ^ 3)))
      ⟪ψ 0, ψ 0⟫_ℝ := by
    have hs : √⟪ψ 0, ψ 0⟫_ℝ = ‖ψ 0‖ := by rw [hv, Real.sqrt_sq hN.le]
    have h1 := ((Real.hasDerivAt_sqrt hpos.ne').const_mul 2).inv
      (by rw [hs]; positivity)
    simp only [one_div]
    refine h1.congr_deriv ?_
    rw [hs]
    field_simp
    ring
  have := hI.comp (f := Real.sqrt) (f1 := fun t => 1 / (2 * √t)) hf hf2
  have hs : √⟪ψ 0, ψ 0⟫_ℝ = ‖ψ 0‖ := by rw [hv, Real.sqrt_sq hN.le]
  have hfun : (fun s => √⟪ψ s, ψ s⟫_ℝ) = fun s => ‖ψ s‖ := by
    funext s
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have e1 : 1 / (2 * √⟪ψ 0, ψ 0⟫_ℝ) * (⟪ψ 0, a1⟫_ℝ + ⟪a1, ψ 0⟫_ℝ)
      = ⟪ψ 0, a1⟫_ℝ / ‖ψ 0‖ := by
    rw [hs, real_inner_comm (ψ 0) a1]; field_simp; ring
  have e2 : -(1 / (4 * ‖ψ 0‖ ^ 3)) * (⟪ψ 0, a1⟫_ℝ + ⟪a1, ψ 0⟫_ℝ) ^ 2
      + 1 / (2 * √⟪ψ 0, ψ 0⟫_ℝ) * (⟪ψ 0, a2⟫_ℝ + 2 * ⟪a1, a1⟫_ℝ + ⟪a2, ψ 0⟫_ℝ)
      = (‖a1‖ ^ 2 + ⟪ψ 0, a2⟫_ℝ) / ‖ψ 0‖ - ⟪ψ 0, a1⟫_ℝ ^ 2 / ‖ψ 0‖ ^ 3 := by
    rw [hs, real_inner_comm (ψ 0) a1, real_inner_comm (ψ 0) a2, real_inner_self_eq_norm_sq a1]
    field_simp
    ring
  rw [hfun, e1, e2] at this
  exact this

/-- Bounds for the jet of a norm. -/
theorem norm_jet_bound {w a1 a2 : F} {b1 b2 L : ℝ} (hL : 0 < L) (hw : L ≤ ‖w‖)
    (h1 : ‖a1‖ ≤ b1) (h2 : ‖a2‖ ≤ b2) :
    |⟪w, a1⟫_ℝ / ‖w‖| ≤ b1 ∧
    |(‖a1‖ ^ 2 + ⟪w, a2⟫_ℝ) / ‖w‖ - ⟪w, a1⟫_ℝ ^ 2 / ‖w‖ ^ 3| ≤ b1 ^ 2 / L + b2 := by
  have hN : 0 < ‖w‖ := hL.trans_le hw
  have c1 : |⟪w, a1⟫_ℝ| ≤ ‖w‖ * ‖a1‖ := abs_real_inner_le_norm _ _
  have c2 : |⟪w, a2⟫_ℝ| ≤ ‖w‖ * ‖a2‖ := abs_real_inner_le_norm _ _
  have d1 : |⟪w, a1⟫_ℝ / ‖w‖| ≤ ‖a1‖ := by
    rw [abs_div, abs_norm, div_le_iff₀ hN, mul_comm]; exact c1
  have d2 : |⟪w, a2⟫_ℝ / ‖w‖| ≤ b2 := by
    rw [abs_div, abs_norm, div_le_iff₀ hN, mul_comm]
    exact c2.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  refine ⟨d1.trans h1, ?_⟩
  set X := ⟪w, a1⟫_ℝ / ‖w‖ with hX
  have e : (‖a1‖ ^ 2 + ⟪w, a2⟫_ℝ) / ‖w‖ - ⟪w, a1⟫_ℝ ^ 2 / ‖w‖ ^ 3
      = (‖a1‖ ^ 2 - X ^ 2) / ‖w‖ + ⟪w, a2⟫_ℝ / ‖w‖ := by
    rw [hX]; field_simp; ring
  rw [e]
  have hX2 : X ^ 2 ≤ ‖a1‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d1 2
  have h3 : |(‖a1‖ ^ 2 - X ^ 2) / ‖w‖| ≤ b1 ^ 2 / L := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hN.le)]
    refine div_le_div₀ (sq_nonneg _) ?_ hL hw
    have : ‖a1‖ ^ 2 ≤ b1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg X]
  exact (abs_add_le _ _).trans (add_le_add h3 d2)

end Inner

/-- A jet along a line gives the first two derivatives of a `C²` function. -/
theorem jet_apply {u : E3 → ℝ} {y v : E3} {a1 a2 : ℝ} (hu : ContDiffAt ℝ 2 u y)
    (h : Jet (fun s : ℝ => u (y + s • v)) a1 a2) :
    fderiv ℝ u y v = a1 ∧ iteratedFDeriv ℝ 2 u y ![v, v] = a2 := by
  obtain ⟨φ1, h1, h0, h2⟩ := h
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hc : Tendsto (fun s : ℝ => y + s • v) (𝓝 0) (𝓝 y) := by
    have := (hl 0).continuousAt
    simpa [ContinuousAt] using this
  have he : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u z := by
    filter_upwards [hu.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have hφ : ∀ᶠ s in 𝓝 (0 : ℝ), φ1 s = fderiv ℝ u (y + s • v) v := by
    filter_upwards [h1, hc.eventually he] with s hs hd
    exact hs.unique (hd.hasFDerivAt.comp_hasDerivAt s (hl s))
  have hf : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ u (y + s • v) v)
      (fderiv ℝ (fderiv ℝ u) y v v) 0 := by
    have h6 : HasFDerivAt (fun z => fderiv ℝ u z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hf.hasFDerivAt
    have h7 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
    rw [← h7] at h6
    have h8 := h6.comp_hasDerivAt (0 : ℝ) (hl 0)
    rw [h7] at h8
    exact h8
  refine ⟨?_, ?_⟩
  · have h4 : φ1 0 = fderiv ℝ u (y + (0 : ℝ) • v) v := hφ.self_of_nhds
    have h5 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
    exact ((congrArg (fun z => fderiv ℝ u z v) h5).symm.trans h4.symm).trans h0
  · rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact h3.unique (h2.congr_of_eventuallyEq (hφ.mono fun s hs => hs.symm))

/-- Bounds along all unit vectors bound the gradient and the Laplacian. -/
theorem grad_lap_bound {u : E3 → ℝ} {y : E3} {B1 B2 : ℝ} (hu : ContDiffAt ℝ 2 u y)
    (h : ∀ v : E3, ‖v‖ = 1 → ∃ a1 a2 : ℝ,
      Jet (fun s : ℝ => u (y + s • v)) a1 a2 ∧ |a1| ≤ B1 ∧ |a2| ≤ B2) :
    ‖gradient u y‖ ≤ B1 ∧ |Laplacian.laplacian u y| ≤ 3 * B2 := by
  have hb : ∀ i, ‖(EuclideanSpace.basisFun (Fin 3) ℝ) i‖ = 1 := fun i =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
  have hB1 : 0 ≤ B1 := by
    obtain ⟨a1, a2, _, h1, _⟩ := h _ (hb 0)
    exact (abs_nonneg _).trans h1
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne (gradient u y) 0 with h0 | h0
    · simpa [h0] using hB1
    have hn : ‖gradient u y‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hv : ‖‖gradient u y‖⁻¹ • gradient u y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    obtain ⟨a1, a2, hj, h1, _⟩ := h _ hv
    have e := (jet_apply hu hj).1
    rw [← inner_gradient_left, inner_smul_right, real_inner_self_eq_norm_sq] at e
    have e' : ‖gradient u y‖ = a1 := by
      rw [← e]; field_simp
    rw [e']
    exact (le_abs_self _).trans h1
  · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    have : ∀ i : Fin 3, |iteratedFDeriv ℝ 2 u y
        ![(EuclideanSpace.basisFun (Fin 3) ℝ) i, (EuclideanSpace.basisFun (Fin 3) ℝ) i]| ≤ B2 := by
      intro i
      obtain ⟨a1, a2, hj, _, h2⟩ := h _ (hb i)
      rw [(jet_apply hu hj).2]
      exact h2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => this i).trans ?_)
    simp

/-- The gradient of a sum. -/
theorem gradient_add' {u v : E3 → ℝ} {y : E3} (hu : DifferentiableAt ℝ u y)
    (hv : DifferentiableAt ℝ v y) :
    gradient (fun z => u z + v z) y = gradient u y + gradient v y := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_add, toDual_gradient, toDual_gradient]
  exact hu.hasFDerivAt.add hv.hasFDerivAt

/-- `L3` of a sum. -/
theorem L3_add {u v : E3 → ℝ} {c y : E3} (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    L3 c (fun z => u z + v z) y
      = L3 c u y + L3 c v y - ⟪gradient u y, gradient v y⟫_ℝ := by
  have e1 := gradient_add' (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))
  have e2 : Laplacian.laplacian (fun z => u z + v z) y
      = Laplacian.laplacian u y + Laplacian.laplacian v y := hu.laplacian_add hv
  unfold L3
  rw [e1, e2, inner_add_right, norm_add_sq_real]
  ring

/-- `L3` ignores an added constant. -/
theorem L3_add_const (u : E3 → ℝ) (c y : E3) (k : ℝ) :
    L3 c (fun z => u z + k) y = L3 c u y := by
  have h : fderiv ℝ (fun z => u z + k) = fderiv ℝ u := funext fun z => fderiv_add_const k
  have g : gradient (fun z => u z + k) y = gradient u y := by
    unfold gradient; rw [h]
  have l : Laplacian.laplacian (fun z => u z + k) y = Laplacian.laplacian u y := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply, h]
  unfold L3
  rw [g, l]

/-- `L3` of a constant. -/
theorem L3_const (c y : E3) (k : ℝ) : L3 c (fun _ => k) y = 0 := by
  have h : (fun _ : E3 => k) = fun _ => (0 : ℝ) + k := by simp
  rw [h, L3_add_const (fun _ => (0 : ℝ))]
  have g : gradient (fun _ : E3 => (0 : ℝ)) y = 0 := (hasGradientAt_const (𝕜 := ℝ) y 0).gradient
  have l : Laplacian.laplacian (fun _ : E3 => (0 : ℝ)) y = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp
  simp [L3, g, l]

end Results.Exchange.MR
