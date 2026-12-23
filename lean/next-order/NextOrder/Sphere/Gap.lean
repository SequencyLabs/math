module

public import NextOrder.Sphere.Ladder
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! completeness -/

noncomputable def zB (i : Fin (d + 1)) : BoundedContinuousFunction (Pos d) ℝ :=
  .ofNormedAddCommGroup (fun x => zeta x i) (contDiff_zeta i).continuous 1 fun x => abs_zeta_le x i

theorem aeval_zB (p : Poly d) (x : Pos d) : (aeval (zB (d := d)) p) x = ev p x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => rw [map_add, add_apply, hp, hq, ev_add]
  | mul_X p i hp => rw [map_mul, mul_apply, hp, aeval_X, ev_mul, ev_X]; rfl

noncomputable def algB (d : ℕ) : StarSubalgebra ℝ (BoundedContinuousFunction (Pos d) ℝ) where
  toSubalgebra := (aeval (zB (d := d))).range
  star_mem' {a} h := by
    have : star a = a := by ext x; simp
    rw [this]; exact h

theorem algB_separates : ((algB d).map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  have h : ∃ i, zeta x i ≠ zeta y i := by
    by_contra h
    push Not at h
    have h0 := h 0
    rw [zeta_zero, zeta_zero] at h0
    refine hxy (PiLp.ext fun j => ?_)
    have h1 := h j.succ
    rw [zeta_succ, zeta_succ, show om y = om x by linarith] at h1
    exact mul_left_cancel₀ (om_pos x).ne' h1
  obtain ⟨i, hi⟩ := h
  exact ⟨zB i, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (zB i), ⟨zB i, ⟨X i, by simp⟩, rfl⟩, rfl⟩, hi⟩

/-- **Completeness.** -/
theorem ae_zero_of_orth {h : Pos d → ℝ} (hi : Integrable h) (h0 : ∀ p : Poly d, ∫ x, ev p x * h x = 0) : h =ᵐ[volume] 0 := by
  let m₁ : Measure (Pos d) := volume.withDensity fun x => ENNReal.ofReal (h x)
  let m₂ : Measure (Pos d) := volume.withDensity fun x => ENNReal.ofReal (-h x)
  have a1 : AEMeasurable (fun x => ENNReal.ofReal (h x)) volume := hi.aemeasurable.ennreal_ofReal
  have a2 : AEMeasurable (fun x => ENNReal.ofReal (-h x)) volume := hi.neg.aemeasurable.ennreal_ofReal
  have f1 : IsFiniteMeasure m₁ := isFiniteMeasure_withDensity_ofReal hi.2
  have f2 : IsFiniteMeasure m₂ := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have e : m₁ = m₂ := by
    refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := algB d) algB_separates ?_
    rintro _ ⟨p, rfl⟩
    have h1 : ∀ x, (aeval (zB (d := d)) p) x = ev p x := aeval_zB p
    have i1 : Integrable fun x => max (h x) 0 * ev p x := by
      obtain ⟨C, -, hC⟩ := ev_bounded p
      exact hi.pos_part.mul_bdd (c := C) (continuous_ev p).aestronglyMeasurable (.of_forall hC)
    have i2 : Integrable fun x => max (-h x) 0 * ev p x := by
      obtain ⟨C, -, hC⟩ := ev_bounded p
      exact hi.neg.pos_part.mul_bdd (c := C) (continuous_ev p).aestronglyMeasurable (.of_forall hC)
    rw [integral_withDensity_eq_integral_toReal_smul₀ a1 (.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ a2 (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change ∫ x, (ENNReal.ofReal (h x)).toReal • (aeval (zB (d := d)) p) x = ∫ x, (ENNReal.ofReal (-h x)).toReal • (aeval (zB (d := d)) p) x
    simp_rw [h1, ENNReal.toReal_ofReal', smul_eq_mul]
    rw [← sub_eq_zero, ← integral_sub i1 i2]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h0 p)
    simp only
    rcases le_total 0 (h x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have e2 := (withDensity_eq_iff_of_sigmaFinite a1 a2).1 e
  filter_upwards [e2] with x hx
  rcases le_total 0 (h x) with h1 | h1
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -h x ≤ 0)] at hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) h1
  · rw [ENNReal.ofReal_of_nonpos h1] at hx
    have := ENNReal.ofReal_eq_zero.1 hx.symm
    simp only [Pi.zero_apply]; linarith

namespace HBasis
variable (B : HBasis d)

theorem span_top (hd : 2 ≤ d) (p : Poly d) : psi (by omega) p ∈
    Submodule.span ℝ (Set.range fun s : Σ k, Fin (B.D k) => psi (by omega : 1 ≤ d) (B.P s.1 s.2)) := by
  have hd1 : 1 ≤ d := by omega
  rw [← sum_homogeneousComponent p, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  have h := B.expand hd n _ (homogeneousComponent_isHomogeneous n p)
  have h1 : psi hd1 (homogeneousComponent n p) = psi hd1 (∑ j ∈ Finset.range (n + 1), ∑ b, mom (homogeneousComponent n p * B.P j b) • B.P j b) :=
    (psi_eq_iff hd1).2 fun x => by rw [h x]; simp only [ev_sum, ev_smul]
  rw [h1, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, b⟩, rfl⟩)

theorem orthonormal (hd : 2 ≤ d) : Orthonormal ℝ fun s : Σ k, Fin (B.D k) => psi (by omega : 1 ≤ d) (B.P s.1 s.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨k, a⟩ ⟨j, b⟩
  rw [inner_psi]
  by_cases h : k = j
  · subst h; rw [B.orth]; simp
  · rw [harm_orth hd (B.harm k a) (B.harm j b) h, ite_eq_right]
    rintro ⟨⟩; exact h rfl

noncomputable def basis (hd : 2 ≤ d) : HilbertBasis (Σ k, Fin (B.D k)) ℝ (Lp ℝ 2 (volume : Measure (Pos d))) :=
  .mkOfOrthogonalEqBot (B.orthonormal hd) <| by
    have hd1 : 1 ≤ d := by omega
    rw [Submodule.eq_bot_iff]
    intro g hg
    have h1 (p : Poly d) : inner ℝ (psi hd1 p) g = 0 := (Submodule.mem_orthogonal _ _).1 hg _ (B.span_top hd p)
    have h2 : Integrable fun x => om x * br (1 : Poly d) x * g x := (memLp_om_br hd1 1).integrable_mul (Lp.memLp g)
    have h3 := ae_zero_of_orth h2 fun p => by
      rw [← h1 p, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [psi_ae hd1 p] with x hx
      rw [hx]; simp [br, ev]; ring
    refine Lp.ext ?_
    filter_upwards [h3, Lp.coeFn_zero ℝ 2 (volume : Measure (Pos d))] with x hx h0
    rw [h0]
    have : om x * br (1 : Poly d) x ≠ 0 := by
      simp only [br, ev, map_one, mul_one]
      exact (mul_pos (om_pos x) (Real.rpow_pos_of_pos (om_pos x) _)).ne'
    exact (mul_eq_zero.1 hx).resolve_left this

theorem basis_apply (hd : 2 ≤ d) (s : Σ k, Fin (B.D k)) : B.basis hd s = psi (by omega : 1 ≤ d) (B.P s.1 s.2) := by
  rw [basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- coefficient of `f` -/
noncomputable def cc (f : Pos d → ℝ) (k : ℕ) (a : Fin (B.D k)) : ℝ := ∫ x, om x ^ 2 * br (B.P k a) x * f x

theorem memLp_om_mul {f : Pos d → ℝ} (hf : MemLp f 2 volume) : MemLp (fun x => om x * f x) 2 volume := by
  refine (hf.const_mul 2).mono (continuous_om.aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall fun x => ?_)
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (om_pos x), abs_two]
  exact mul_le_mul_of_nonneg_right (om_le_two x) (abs_nonneg _)

/-- **Parseval.** -/
theorem hasSum_cc (hd : 2 ≤ d) {f : Pos d → ℝ} (hf : MemLp f 2 volume) :
    HasSum (fun s : Σ k, Fin (B.D k) => B.cc f s.1 s.2 ^ 2) (∫ x, om x ^ 2 * f x ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have h := (B.basis hd).hasSum_norm_inner_sq (memLp_om_mul hf).toLp
  have h1 (s : Σ k, Fin (B.D k)) : inner ℝ (B.basis hd s) (memLp_om_mul hf).toLp = B.cc f s.1 s.2 := by
    rw [basis_apply, L2.inner_def, cc]
    refine integral_congr_ae ?_
    filter_upwards [psi_ae hd1 (B.P s.1 s.2), (memLp_om_mul hf).coeFn_toLp] with x hx hy
    rw [hx, hy]; simp; ring
  simp_rw [h1, Real.norm_eq_abs, sq_abs] at h
  convert h using 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_om_mul hf).coeFn_toLp] with x hy
  rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **Bessel's inequality for the Dirichlet form.** -/
theorem bessel_form (hd : 2 ≤ d) {f : Pos d → ℝ} {g : Fin d → Pos d → ℝ} (hf : IsWeakGradient f g) (S : Finset (Σ k, Fin (B.D k))) :
    ∑ s ∈ S, lam d s.1 * B.cc f s.1 s.2 ^ 2 ≤ ∑ j, ∫ x, g j x ^ 2 := by
  classical
  have hd1 : 1 ≤ d := by omega
  let G (j : Fin d) : Lp ℝ 2 (volume : Measure (Pos d)) := (hf.memLp_grad j).toLp
  let W (s : Σ k, Fin (B.D k)) (j : Fin d) : Lp ℝ 2 (volume : Measure (Pos d)) := (memLp_pd_br hd (B.P s.1 s.2) j).toLp
  let c (s : Σ k, Fin (B.D k)) : ℝ := B.cc f s.1 s.2
  have h1 (s : Σ k, Fin (B.D k)) : ∑ j, inner ℝ (W s j) (G j) = lam d s.1 * c s := by
    have e := weak_eq hd (euler_of_homogeneous (B.harm s.1 s.2).1) hf
    have : ∀ j, inner ℝ (W s j) (G j) = ∫ x, pd (br (B.P s.1 s.2)) j x * g j x := fun j => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_pd_br hd (B.P s.1 s.2) j).coeFn_toLp, (hf.memLp_grad j).coeFn_toLp] with x hx hy
      rw [hx, hy]; simp; ring
    simp_rw [this, e, c, cc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : br (lap (B.P s.1 s.2)) x = 0 := by rw [br, (B.harm s.1 s.2).2 x, mul_zero]
    simp only [this]; ring
  have h2 (s t : Σ k, Fin (B.D k)) : ∑ j, inner ℝ (W s j) (W t j) = if s = t then lam d s.1 else 0 := by
    have e := form_br hd (euler_of_homogeneous (B.harm s.1 s.2).1) (B.P t.1 t.2)
    rw [mom_T hd1 (B.harm s.1 s.2), ← inner_psi hd1, orthonormal_iff_ite.1 (B.orthonormal hd) s t] at e
    rw [mul_ite, mul_one, mul_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pd_br hd (B.P s.1 s.2) j).coeFn_toLp, (memLp_pd_br hd (B.P t.1 t.2) j).coeFn_toLp] with x hx hy
    rw [hx, hy]; simp; ring
  have h3 : 0 ≤ ∑ j, ‖G j - ∑ s ∈ S, c s • W s j‖ ^ 2 := by positivity
  have h4 (j : Fin d) : ‖G j - ∑ s ∈ S, c s • W s j‖ ^ 2 = ‖G j‖ ^ 2 - 2 * ∑ s ∈ S, c s * inner ℝ (W s j) (G j)
      + ∑ s ∈ S, ∑ t ∈ S, c s * (c t * inner ℝ (W s j) (W t j)) := by
    have a1 : inner ℝ (G j) (∑ s ∈ S, c s • W s j) = ∑ s ∈ S, c s * inner ℝ (W s j) (G j) := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [real_inner_smul_right, real_inner_comm]
    have a2 : inner ℝ (∑ s ∈ S, c s • W s j) (∑ t ∈ S, c t • W t j) = ∑ s ∈ S, ∑ t ∈ S, c s * (c t * inner ℝ (W s j) (W t j)) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [real_inner_smul_left, real_inner_smul_right]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ s ∈ S, c s • W s j), a1, a2]
  have e1 : ∑ j, ∑ s ∈ S, c s * inner ℝ (W s j) (G j) = ∑ s ∈ S, c s * (lam d s.1 * c s) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, h1]
  have e2 : ∑ j, ∑ s ∈ S, ∑ t ∈ S, c s * (c t * inner ℝ (W s j) (W t j)) = ∑ s ∈ S, c s * (lam d s.1 * c s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h2]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
    rw [ite_eq_left hs]; ring
  simp_rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
  simp_rw [← Finset.mul_sum] at e2
  rw [e1, e2] at h3
  have h6 : ∑ j, ‖G j‖ ^ 2 = ∑ j, ∫ x, g j x ^ 2 := Finset.sum_congr rfl fun j _ => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hf.memLp_grad j).coeFn_toLp] with x hx
    rw [hx]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have h7 : ∑ s ∈ S, c s * (lam d s.1 * c s) = ∑ s ∈ S, lam d s.1 * B.cc f s.1 s.2 ^ 2 :=
    Finset.sum_congr rfl fun s _ => by simp only [c]; ring
  rw [h6, h7] at h3
  linarith

theorem lam_nonneg (hd : 2 ≤ d) (k : ℕ) : 0 ≤ lam d k := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold lam nu; positivity [show (0 : ℝ) ≤ (d - 2) / 2 by linarith]

/-- **The gap inequality.** -/
theorem gap (hd : 2 ≤ d) {f : Pos d → ℝ} {g : Fin d → Pos d → ℝ} (hf : IsWeakGradient f g) (K : Finset ℕ) {L : ℝ}
    (hK : ∀ k ∉ K, L ≤ lam d k) :
    L * (∫ x, om x ^ 2 * f x ^ 2) + ∑ k ∈ K, (lam d k - L) * ∑ a, B.cc f k a ^ 2 ≤ ∑ j, ∫ x, g j x ^ 2 := by
  classical
  have h1 := (B.hasSum_cc hd hf.memLp).mul_left L
  let S0 : Finset (Σ k, Fin (B.D k)) := K.sigma fun _ => Finset.univ
  have h2 : ∑ k ∈ K, (lam d k - L) * ∑ a, B.cc f k a ^ 2 = ∑ s ∈ S0, (lam d s.1 - L) * B.cc f s.1 s.2 ^ 2 := by
    rw [Finset.sum_sigma]; simp_rw [Finset.mul_sum]
  rw [h2, ← le_sub_iff_add_le]
  refine le_of_tendsto h1 ?_
  filter_upwards [Filter.eventually_ge_atTop S0] with S hS
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (B.bessel_form hd hf S)
  have h3 : ∑ s ∈ S0, (lam d s.1 - L) * B.cc f s.1 s.2 ^ 2 ≤ ∑ s ∈ S, (lam d s.1 - L) * B.cc f s.1 s.2 ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hS fun s _ hs => ?_
    have : s.1 ∉ K := fun h => hs (Finset.mem_sigma.2 ⟨h, Finset.mem_univ _⟩)
    exact mul_nonneg (sub_nonneg.2 (hK _ this)) (sq_nonneg _)
  have h4 : ∑ s ∈ S, L * B.cc f s.1 s.2 ^ 2 + ∑ s ∈ S, (lam d s.1 - L) * B.cc f s.1 s.2 ^ 2 = ∑ s ∈ S, lam d s.1 * B.cc f s.1 s.2 ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
  linarith

end HBasis

end NextOrder.Sphere
