import Results.Wall.Tight.Bessel
import Results.Wall.Tight.Grid

/-! The estimate for fields with values in an arbitrary Hilbert space: few orbitals on the window
carry almost all of the window's mass, up to the gradient in the ball of radius `5ρ`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate
open D69N (E3)

noncomputable section

namespace Results.Wall.TightAux

/-- The squared norm of an orbital is the sum of the integrals of its two components. -/
theorem norm_sq_orbital (f : Orbital) : ∑ σ, ∫ x, ‖(f x) σ‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ∀ σ : Fin 2, ∫ x, starRingEnd ℂ ((f x) σ) * (f x) σ
      = ((∫ x, ‖(f x) σ‖ ^ 2 : ℝ) : ℂ) := by
    intro σ
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  have h2 := sum_integral_component f f
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, inner_self_eq_norm_sq_to_K] at h2
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_pow]
  exact h2

variable {E : Type*} [NormedAddCommGroup E]

/-- Integrals over disjoint subsets of `B` add up to at most the integral over `B`. -/
theorem sum_setIntegral_le {N : ℕ} {S : Fin N → Set E3} (hS : ∀ k, MeasurableSet (S k))
    (hd : Pairwise (Function.onFun Disjoint S)) {B : Set E3} (hB : MeasurableSet B)
    (hsub : ∀ k, S k ⊆ B) {g : E3 → ℝ} (hg : Integrable g) (h0 : ∀ x, 0 ≤ g x) :
    ∑ k, ∫ x in S k, g x ≤ ∫ x, B.indicator (fun _ => (1 : ℝ)) x * g x := by
  have e : (fun x => B.indicator (fun _ => (1 : ℝ)) x * g x) = B.indicator g := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [e, integral_indicator hB, ← integral_iUnion_fintype hS hd fun k => hg.integrableOn]
  exact setIntegral_mono_set hg.integrableOn (Eventually.of_forall h0)
    (Eventually.of_forall (Set.iUnion_subset hsub))

/-- A constant on a set of finite positive measure, compared with a function on it and on a larger
set. -/
theorem norm_sq_const_le {F : E3 → E} (hF : MemLp F 2 volume) (c : E) {S Q : Set E3}
    (_hS : MeasurableSet S) (hQ : volume Q ≠ ⊤) (hSQ : S ⊆ Q) (h0 : 0 < volume.real S) :
    ‖c‖ ^ 2 ≤ (volume.real S)⁻¹ *
      (2 * (∫ x in S, ‖F x‖ ^ 2) + 2 * ∫ x in Q, ‖F x - c‖ ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQ
  have hdiff : MemLp (fun x => F x - c) 2 (volume.restrict Q) :=
    (hF.restrict _).sub (memLp_const c)
  have i1 : Integrable (fun x => ‖F x - c‖ ^ 2) (volume.restrict Q) :=
    (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
  have i1S : IntegrableOn (fun x => ‖F x - c‖ ^ 2) S := IntegrableOn.mono_set i1 hSQ
  have i2 : Integrable (fun x => ‖F x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hQ (measure_mono hSQ)
  have i3 : IntegrableOn (fun _ : E3 => ‖c‖ ^ 2) S := integrableOn_const hSfin
  have h1 : ∫ _ in S, ‖c‖ ^ 2 ≤ ∫ x in S, (2 * ‖F x‖ ^ 2 + 2 * ‖F x - c‖ ^ 2) := by
    refine integral_mono i3 ((i2.integrableOn.const_mul 2).add (i1S.const_mul 2)) fun x => ?_
    have h := norm_sub_le (F x) (F x - c)
    rw [sub_sub_cancel] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (add_sq_le.trans (le_of_eq ?_))
    ring
  rw [setIntegral_const, smul_eq_mul, integral_add (i2.integrableOn.const_mul 2)
    (i1S.const_mul 2), integral_const_mul, integral_const_mul] at h1
  have h2 : ∫ x in S, ‖F x - c‖ ^ 2 ≤ ∫ x in Q, ‖F x - c‖ ^ 2 :=
    setIntegral_mono_set i1 (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hSQ)
  rw [inv_mul_eq_div, le_div_iff₀ h0, mul_comm]
  linarith

/-- The main estimate, for any field with values in a Hilbert space that satisfies Poincaré's
inequality on cubes. -/
theorem core {ρ ε CP : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hCP : 0 ≤ CP) :
    ∃ (m : ℕ) (v : Fin m → Orbital) (ε₁ : ℝ),
      (∀ i, SuppIn (Metric.ball (0 : E3) (4 * ρ)) (v i)) ∧ 0 < ε₁ ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → Orbital), Orthonormal ℂ e →
        (∀ i, SuppIn (Metric.ball (0 : E3) (4 * ρ)) (e i)) →
        (∀ i, ∃ v' ∈ Submodule.span ℂ (Set.range e), ‖v i - v'‖ ≤ ε₁) →
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
          (F : Fin 2 → E3 → E) (G : Fin 3 → Fin 2 → E3 → E),
          (∀ σ, MemLp (F σ) 2 volume) → (∀ a σ, MemLp (G a σ) 2 volume) →
          (∀ σ (s : ℝ) (q : E3), 0 < s →
            ∫ x in cell s q, ‖F σ x - (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in cell s q, F σ y‖ ^ 2
              ≤ CP * s ^ 2 * ∑ a, ∫ x in cell s q, ‖G a σ x‖ ^ 2) →
          (∑ σ, ∫ x, (Metric.ball (0 : E3) (4 * ρ)).indicator (fun _ => (1 : ℝ)) x * ‖F σ x‖ ^ 2)
              - ∑ i, ‖∑ σ, ∫ x, conj ((e i x) σ) • F σ x‖ ^ 2
            ≤ ε * ((∑ σ, ∑ a, ∫ x, (Metric.ball (0 : E3) (5 * ρ)).indicator (fun _ => (1 : ℝ)) x
                  * ‖G a σ x‖ ^ 2)
              + ∑ σ, ∫ x, (Metric.ball (0 : E3) (4 * ρ)).indicator (fun _ => (1 : ℝ)) x
                  * ‖F σ x‖ ^ 2) := by
  classical
  -- the side of the cubes
  set β : ℝ := min ε 1 / (4 * (CP + 1)) with hβ
  have hβ0 : 0 < β := div_pos (lt_min hε one_pos) (by positivity)
  set s : ℝ := min (ρ / 2) (Real.sqrt β) with hs
  have hs0 : 0 < s := lt_min (by positivity) (Real.sqrt_pos.2 hβ0)
  have hsβ : s ^ 2 ≤ β := by
    have h := pow_le_pow_left₀ hs0.le (min_le_right (ρ / 2) (Real.sqrt β)) 2
    rwa [Real.sq_sqrt hβ0.le] at h
  have hCs : CP * s ^ 2 ≤ min ε 1 / 4 := by
    have h1 : CP * s ^ 2 ≤ (CP + 1) * β := by
      exact mul_le_mul (by linarith) hsβ (sq_nonneg _) (by positivity)
    have h2 : (CP + 1) * β = min ε 1 / 4 := by
      rw [hβ]
      field_simp
    exact h1.trans_eq h2
  obtain ⟨N, q, hsub, hpos, hdisj, hcov⟩ := exists_grid hρ hs0 (min_le_left _ _)
  set J : Set E3 := Metric.ball 0 (4 * ρ) with hJ
  set B : Set E3 := Metric.ball 0 (5 * ρ) with hB
  have hJm : MeasurableSet J := measurableSet_ball
  set Q : Fin N → Set E3 := fun k => cell s (q k) with hQ
  have hQm : ∀ k, MeasurableSet (Q k) := fun k => SlicesAux.measurableSet_cell _ _
  have hQf : ∀ k, volume (Q k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (hsub k))
  set S : Fin N → Set E3 := fun k => J ∩ Q k with hS
  have hSm : ∀ k, MeasurableSet (S k) := fun k => hJm.inter (hQm k)
  have hSf : ∀ k, volume (S k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (hQf k) (measure_mono Set.inter_subset_right)
  set vv : Fin N × Fin 2 → Orbital := fun p =>
    indicatorConstLp 2 (hSm p.1) (hSf p.1) (EuclideanSpace.single p.2 (1 : ℂ)) with hvv
  have hvvae : ∀ p, ∀ᵐ x, vv p x
      = (S p.1).indicator (fun _ => EuclideanSpace.single p.2 (1 : ℂ)) x := fun p =>
    indicatorConstLp_coeFn
  set M : ℝ := ∑ k, (volume.real (S k))⁻¹ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => inv_nonneg.2 measureReal_nonneg
  have hNM : 0 ≤ (N : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM0
  set ε₁ : ℝ := Real.sqrt (ε / (16 * ((N : ℝ) * M + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := Real.sqrt_pos.2 (div_pos hε (by linarith))
  have hε₁2 : 8 * ((N : ℝ) * M) * ε₁ ^ 2 ≤ ε / 2 := by
    rw [hε₁, Real.sq_sqrt (div_nonneg hε.le (by linarith)), ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨N * 2, fun i => vv (finProdFinEquiv.symm i), ε₁, fun i => ?_, hε₁0, ?_⟩
  · refine (hvvae (finProdFinEquiv.symm i)).mono fun x hx hxJ => ?_
    rw [hx]
    exact Set.indicator_of_notMem (fun h => hxJ (Set.inter_subset_left (s := J) (t := Q _) h)) _
  intro ι _ _ e he hsupp happ E _ _ _ F G hF hG hP
  -- approximants of the cube functions in the span of the orbitals
  have happ' : ∀ p : Fin N × Fin 2, ∃ α : ι → ℂ, ‖vv p - ∑ i, α i • e i‖ ≤ ε₁ := by
    intro p
    obtain ⟨v', hv', h⟩ := happ (finProdFinEquiv p)
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv'
    refine ⟨α, ?_⟩
    rw [hα]
    simpa only [Equiv.symm_apply_apply] using h
  choose α hα using happ'
  set w : Fin N × Fin 2 → Orbital := fun p => ∑ i, α p i • e i with hw
  set δ : Fin N × Fin 2 → Orbital := fun p => vv p - w p with hδ
  -- the means
  set c : Fin N × Fin 2 → E := fun p =>
    (((s ^ 3)⁻¹ : ℝ) : ℂ) • ∫ y in Q p.1, F p.2 y with hc
  set d : ι → E := fun i => ∑ p, α p i • c p with hd
  set Fj : Fin 2 → E3 → E := fun σ => J.indicator (F σ) with hFj
  have hFjL : ∀ σ, MemLp (Fj σ) 2 volume := fun σ => (hF σ).indicator hJm.nullMeasurableSet
  have hnJ : ∀ σ, ∫ x, ‖Fj σ x‖ ^ 2 = ∫ x, J.indicator (fun _ => (1 : ℝ)) x * ‖F σ x‖ ^ 2 := by
    intro σ
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ J
    · simp only [hFj, Set.indicator_of_mem hx, one_mul]
    · simp [hFj, Set.indicator_of_notMem hx]
  have hcoef : ∀ i σ, ∫ x, conj ((e i x) σ) • Fj σ x = ∫ x, conj ((e i x) σ) • F σ x := by
    intro i σ
    refine integral_congr_ae ((hsupp i).mono fun x hx => ?_)
    by_cases hxJ : x ∈ J
    · simp only [hFj, Set.indicator_of_mem hxJ]
    · have h0 : (e i x) σ = 0 := by rw [hx hxJ]; rfl
      simp only [h0, map_zero, zero_smul]
  have horth : ∀ i j, ∑ σ, ∫ x, conj ((e i x) σ) * (e j x) σ = if i = j then 1 else 0 := by
    intro i j
    rw [sum_integral_component]
    exact orthonormal_iff_ite.1 he i j
  have hbes := bessel_dist (μ := volume) (fun i σ x => (e i x) σ)
    (fun i σ => memLp_component (e i) σ) horth Fj hFjL d
  simp only [hcoef] at hbes
  rw [Finset.sum_congr rfl fun σ _ => hnJ σ] at hbes
  -- the two parts of the error
  set A : Fin 2 → E3 → E := fun σ x => Fj σ x - ∑ k, (S k).indicator (fun _ => c (k, σ)) x
    with hA
  set D : Fin 2 → E3 → E := fun σ x => ∑ p, ((δ p x) σ) • c p with hD
  have hAL : ∀ σ, MemLp (A σ) 2 volume := fun σ =>
    (hFjL σ).sub (memLp_finsetSum _ fun k _ =>
      memLp_indicator_const 2 (hSm k).nullMeasurableSet (c (k, σ)) (Or.inr (hSf k)))
  have hDL : ∀ σ, MemLp (D σ) 2 volume := fun σ =>
    memLp_finsetSum _ fun p _ => memLp_smul_vec (memLp_component (δ p) σ) (c p)
  have hsplit : ∀ σ, ∀ᵐ x, Fj σ x - ∑ i, (e i x) σ • d i = A σ x + D σ x := by
    intro σ
    have h1 : ∀ᵐ x, ∀ p, (δ p x) σ = (vv p x) σ - ∑ i, α p i * (e i x) σ := by
      refine ae_all_iff.2 fun p => ?_
      have h2 : ∀ᵐ x, w p x = ∑ i, α p i • e i x := by
        have h3 : ∀ᵐ x, ∀ i, (α p i • e i : Orbital) x = α p i • e i x :=
          ae_all_iff.2 fun i => Lp.coeFn_smul _ _
        filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => α p i • e i, h3] with x h4 h5
        simp only [hw]
        rw [h4, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => h5 i
      filter_upwards [Lp.coeFn_sub (vv p) (w p), h2] with x h4 h5
      simp only [hδ]
      rw [h4, Pi.sub_apply, h5, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    filter_upwards [h1, ae_all_iff.2 hvvae] with x hx hv
    have h2 : ∑ p, ((vv p x) σ) • c p = ∑ k, (S k).indicator (fun _ => c (k, σ)) x := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hxS : x ∈ S k
      · have h3 : ∀ τ : Fin 2, (vv (k, τ) x) σ = if σ = τ then 1 else 0 := by
          intro τ
          rw [hv (k, τ), Set.indicator_of_mem hxS, PiLp.single_apply]
        simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Set.indicator_of_mem hxS]
      · have h3 : ∀ τ : Fin 2, (vv (k, τ) x) σ = 0 := by
          intro τ
          rw [hv (k, τ), Set.indicator_of_notMem hxS]
          rfl
        simp only [h3, zero_smul, Finset.sum_const_zero, Set.indicator_of_notMem hxS]
    have h3 : ∑ i, (e i x) σ • d i = ∑ p, (∑ i, α p i * (e i x) σ) • c p := by
      simp only [hd, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    simp only [hA, hD, hx, sub_smul, Finset.sum_sub_distrib]
    rw [h2, h3]
    abel
  have i2 : ∀ {f : E3 → E}, MemLp f 2 volume → Integrable fun x => ‖f x‖ ^ 2 := fun hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have herr : ∀ σ, ∫ x, ‖Fj σ x - ∑ i, (e i x) σ • d i‖ ^ 2
      ≤ 2 * (∫ x, ‖A σ x‖ ^ 2) + 2 * ∫ x, ‖D σ x‖ ^ 2 := by
    intro σ
    have i3 := (i2 (hAL σ)).const_mul 2
    have i4 := (i2 (hDL σ)).const_mul 2
    have i5 : Integrable fun x => 2 * ‖A σ x‖ ^ 2 + 2 * ‖D σ x‖ ^ 2 := i3.add i4
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i3 i4]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) i5 ?_
    filter_upwards [hsplit σ] with x hx
    rw [hx]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (add_sq_le.trans (le_of_eq ?_))
    ring
  -- the Poincare part
  set Er : ℝ := ∑ σ, ∑ k, ∫ x in Q k, ‖F σ x - c (k, σ)‖ ^ 2 with hEr
  have hAle : ∀ σ, ∫ x, ‖A σ x‖ ^ 2 ≤ ∑ k, ∫ x in Q k, ‖F σ x - c (k, σ)‖ ^ 2 := by
    intro σ
    have hi : ∀ k, Integrable ((Q k).indicator fun x => ‖F σ x - c (k, σ)‖ ^ 2) := by
      intro k
      have hfin : IsFiniteMeasure (volume.restrict (Q k)) := isFiniteMeasure_restrict.2 (hQf k)
      have h : MemLp (fun x => F σ x - c (k, σ)) 2 (volume.restrict (Q k)) :=
        ((hF σ).restrict _).sub (memLp_const _)
      exact (integrable_indicator_iff (hQm k)).2
        ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h)
    rw [Finset.sum_congr rfl fun k _ => (integral_indicator (hQm k)).symm,
      ← integral_finsetSum _ fun k _ => hi k]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      (integrable_finsetSum _ fun k _ => hi k) ?_
    filter_upwards [hcov] with x hx
    have h0 : ∀ k, 0 ≤ (Q k).indicator (fun x => ‖F σ x - c (k, σ)‖ ^ 2) x := fun k =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
    by_cases hxJ : x ∈ J
    · obtain ⟨k₀, hk₀⟩ := hx hxJ
      have h1 : ∑ k, (S k).indicator (fun _ => c (k, σ)) x = c (k₀, σ) := by
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem (show x ∈ S k₀ from Set.mem_inter hxJ hk₀) _
        · intro k _ hk
          refine Set.indicator_of_notMem (fun h => ?_) _
          exact Set.disjoint_left.1 (hdisj hk) (Set.inter_subset_right (s := J) (t := Q k) h) hk₀
        · simp
      have h2 : A σ x = F σ x - c (k₀, σ) := by
        simp only [hA, h1]
        simp only [hFj, Set.indicator_of_mem hxJ]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k₀))
      rw [h2, Set.indicator_of_mem (show x ∈ Q k₀ from hk₀)]
    · have h1 : A σ x = 0 := by
        have h2 : ∀ k, (S k).indicator (fun _ => c (k, σ)) x = 0 := fun k =>
          Set.indicator_of_notMem (fun h => hxJ (Set.inter_subset_left (s := J) (t := Q k) h)) _
        simp only [hA, h2, Finset.sum_const_zero, sub_zero]
        simp only [hFj, Set.indicator_of_notMem hxJ]
      rw [h1, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun k _ => h0 k
  set Kin : ℝ := ∑ σ, ∑ a, ∫ x, B.indicator (fun _ => (1 : ℝ)) x * ‖G a σ x‖ ^ 2 with hKin
  have hKin0 : 0 ≤ Kin :=
    Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun a _ => integral_nonneg fun x =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (sq_nonneg _)
  have hErK : Er ≤ CP * s ^ 2 * Kin := by
    rw [hEr, hKin, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    refine (Finset.sum_le_sum fun k _ => hP σ s (q k) hs0).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_)
      (mul_nonneg hCP (sq_nonneg _))
    exact sum_setIntegral_le hQm hdisj measurableSet_ball hsub (i2 (hG a σ))
      fun x => sq_nonneg _
  have hEr0 : 0 ≤ Er :=
    Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
  -- the means are controlled by the window and the Poincare part
  set nJ : ℝ := ∑ σ, ∫ x, J.indicator (fun _ => (1 : ℝ)) x * ‖F σ x‖ ^ 2 with hnJdef
  have hnJ0 : 0 ≤ nJ :=
    Finset.sum_nonneg fun σ _ => integral_nonneg fun x =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (sq_nonneg _)
  have hcsum : ∑ p, ‖c p‖ ^ 2 ≤ M * (2 * nJ + 2 * Er) := by
    have h1 : ∀ k σ, ‖c (k, σ)‖ ^ 2
        ≤ M * (2 * (∫ x in S k, ‖F σ x‖ ^ 2) + 2 * ∫ x in Q k, ‖F σ x - c (k, σ)‖ ^ 2) := by
      intro k σ
      refine (norm_sq_const_le (hF σ) (c (k, σ)) (hSm k) (hQf k) Set.inter_subset_right
        (hpos k)).trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · exact Finset.single_le_sum (f := fun k => (volume.real (S k))⁻¹)
          (fun k _ => inv_nonneg.2 measureReal_nonneg) (Finset.mem_univ k)
      · have h1 : 0 ≤ ∫ x in S k, ‖F σ x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
        have h2 : 0 ≤ ∫ x in Q k, ‖F σ x - c (k, σ)‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
        linarith
    have h2 : ∀ σ, ∑ k, ∫ x in S k, ‖F σ x‖ ^ 2
        ≤ ∫ x, J.indicator (fun _ => (1 : ℝ)) x * ‖F σ x‖ ^ 2 := fun σ =>
      sum_setIntegral_le hSm
        (fun i j h => (hdisj h).mono Set.inter_subset_right Set.inter_subset_right)
        hJm (fun k => Set.inter_subset_left) (i2 (hF σ)) fun x => sq_nonneg _
    rw [Fintype.sum_prod_type_right]
    refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun k _ => h1 k σ).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [← hEr]
    have h3 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h2 σ
    rw [← hnJdef] at h3
    linarith
  -- the part from the approximation of the cube functions
  have hDle : ∑ σ, ∫ x, ‖D σ x‖ ^ 2 ≤ ((N : ℝ) * 2) * ε₁ ^ 2 * ∑ p, ‖c p‖ ^ 2 := by
    have hδi : ∀ p σ, Integrable fun x => ‖(δ p x) σ‖ ^ 2 := fun p σ =>
      (memLp_two_iff_integrable_sq_norm (memLp_component (δ p) σ).aestronglyMeasurable).1
        (memLp_component (δ p) σ)
    set C : ℝ := ∑ p, ‖c p‖ ^ 2 with hC
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun p _ => sq_nonneg _
    have h1 : ∀ σ, ∫ x, ‖D σ x‖ ^ 2 ≤ (∑ p, ∫ x, ‖(δ p x) σ‖ ^ 2) * C := by
      intro σ
      rw [← integral_finsetSum _ fun p _ => hδi p σ, ← integral_mul_const]
      refine integral_mono (i2 (hDL σ))
        ((integrable_finsetSum _ fun p _ => hδi p σ).mul_const C) fun x => ?_
      have h2 : ‖D σ x‖ ≤ ∑ p, ‖(δ p x) σ‖ * ‖c p‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => norm_smul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [← Finset.sum_mul, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_right ?_ hC0
    have h2 : ∀ p, ∑ σ, ∫ x, ‖(δ p x) σ‖ ^ 2 ≤ ε₁ ^ 2 := fun p => by
      rw [norm_sq_orbital]
      exact pow_le_pow_left₀ (norm_nonneg _) (hα p) 2
    refine (Finset.sum_le_sum fun p _ => h2 p).trans_eq ?_
    simp
  -- collect
  have htot : ∑ σ, ∫ x, ‖Fj σ x - ∑ i, (e i x) σ • d i‖ ^ 2
      ≤ 2 * Er + 8 * ((N : ℝ) * M) * ε₁ ^ 2 * (nJ + Er) := by
    refine (Finset.sum_le_sum fun σ _ => herr σ).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ σ, ∫ x, ‖A σ x‖ ^ 2 ≤ Er := Finset.sum_le_sum fun σ _ => hAle σ
    have h2 : ∑ σ, ∫ x, ‖D σ x‖ ^ 2
        ≤ ((N : ℝ) * 2) * ε₁ ^ 2 * (M * (2 * nJ + 2 * Er)) :=
      hDle.trans (mul_le_mul_of_nonneg_left hcsum (by positivity))
    have h3 : 2 * (((N : ℝ) * 2) * ε₁ ^ 2 * (M * (2 * nJ + 2 * Er)))
        = 8 * ((N : ℝ) * M) * ε₁ ^ 2 * (nJ + Er) := by ring
    linarith
  have hE1 : Er ≤ min ε 1 / 4 * Kin := hErK.trans (mul_le_mul_of_nonneg_right hCs hKin0)
  have hE2 : Er ≤ ε / 4 * Kin :=
    hE1.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) hKin0)
  have hE3 : Er ≤ Kin := by
    refine hE1.trans (mul_le_of_le_one_left hKin0 ?_)
    linarith [min_le_right ε 1]
  have h4 : 8 * ((N : ℝ) * M) * ε₁ ^ 2 * (nJ + Er) ≤ ε / 2 * (nJ + Kin) :=
    mul_le_mul hε₁2 (by linarith) (by linarith) (by linarith)
  have h5 : 0 ≤ ε * nJ := mul_nonneg hε.le hnJ0
  refine (hbes.trans htot).trans ?_
  linarith

end Results.Wall.TightAux
