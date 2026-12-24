module

public import NextOrder.OneTheorem.Checks.Consequences

/-!
# Atomic units: two spin states, and an even number of electrons

* `TSInf_le_add`: `T_S[ρ₁+ρ₂] ≤ ½ T_S(ρ₁) + ½ T_S(ρ₂)`: one determinant for each spin state.  On the
  left the kinetic operator is `-½Δ` and there are two spin states, on the right it is `-Δ` and
  there is one.  `TSInf_le`: `T_S[ρ] ≤ T_S(ρ/2)`: every orbital twice.
* `TS_sub_T_even_of_main`: `T_S[ρ_N] - T[ρ_N] = o(N^{1/3})` for `ρ ∈ 𝒟`, if the number of electrons
  is even: `T[ρ_N] = T(ρ_N/2) ≤ T_S[ρ_N] ≤ T_S(ρ_N/2)`, and the main proposition is used for `ρ/2`.

Odd numbers are in `AtomicOdd.lean`, the statements in `Atomic.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open Kinetic (Pos OneBody dirichlet component spinEmbed)
open NextOrder.Fourth.Atomic
open scoped ENNReal ContDiff

namespace NextOrder.OneTheorem.Atomic

variable {ρ : Pos 3 → ℝ}

/-! ## Two spin states -/

section Spin

variable {d q : ℕ}

theorem component_spinEmbed (σ τ : Fin q) (f : Lp ℂ 2 (volume : Measure (Pos d))) :
    component σ (spinEmbed τ f) = if σ = τ then f else 0 := by
  refine Lp.ext ?_
  filter_upwards [Kinetic.coeFn_component σ (spinEmbed τ f),
    Kinetic.coeFn_spinEmbed τ f] with x h1 h2
  rw [h1, h2]
  by_cases h : σ = τ
  · simp [h]
  · simp [h]

theorem inner_component_one (f g : OneBody d 1) :
    inner ℂ (component 0 f) (component 0 g) = inner ℂ f g := by
  rw [Kinetic.inner_component_left]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [Kinetic.coeFn_spinEmbed (0 : Fin 1) (component 0 g),
    Kinetic.coeFn_component (0 : Fin 1) g] with x h1 h2
  rw [h1, h2]
  ext i
  fin_cases i
  simp

/-- **One determinant for each spin state.**  `T_S[ρ₁+ρ₂] ≤ ½ T_S(ρ₁) + ½ T_S(ρ₂)`, where on the
left there are two spin states and the kinetic operator is `-½Δ`, and on the right one spin state
and `-Δ`. -/
theorem TSInf_le_add {ρ ρ₁ ρ₂ : Pos 3 → ℝ} (e : ∀ x, ρ₁ x + ρ₂ x = ρ x) :
    TSInf ρ ≤ 2⁻¹ * kineticDetE .whole ρ₁ + 2⁻¹ * kineticDetE .whole ρ₂ := by
  have two : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have key : ∀ (n m : ℕ) (u : Fin n → OneBody 3 1) (w : Fin m → OneBody 3 1),
      IsDeterminant u ρ₁ → IsDeterminant w ρ₂ →
      TSInf ρ ≤ 2⁻¹ * ∑ i, dirichlet (u i) + 2⁻¹ * ∑ i, dirichlet (w i) := by
    intro n m u w hu hw
    let v : Fin n ⊕ Fin m → OneBody 3 2 :=
      Sum.elim (fun i => spinEmbed 0 (component 0 (u i))) fun j => spinEmbed 1 (component 0 (w j))
    let ε : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
    have h1 : Orthonormal ℂ v := by
      classical
      rw [orthonormal_iff_ite]
      rintro (i | i) (j | j) <;>
        simp only [v, Sum.elim_inl, Sum.elim_inr, Kinetic.inner_spinEmbed_left,
          component_spinEmbed]
      · simp [inner_component_one, orthonormal_iff_ite.1 hu.1]
      · simp
      · simp
      · simp [inner_component_one, orthonormal_iff_ite.1 hw.1]
    have hn : ∀ (σ : Fin 2) (f : OneBody 3 1),
        ∀ᵐ x, ‖(spinEmbed σ (component 0 f) : OneBody 3 2) x‖ ^ 2 = ‖f x‖ ^ 2 := fun σ f => by
      filter_upwards [Kinetic.coeFn_spinEmbed σ (component 0 f),
        Kinetic.coeFn_component (0 : Fin 1) f] with x a2 a3
      rw [a2, a3, norm_smul, EuclideanSpace.norm_sq_eq (f x), Fin.sum_univ_one]
      simp
    have h2 : ∀ᵐ x, ∑ p, ‖v p x‖ ^ 2 = ρ x := by
      filter_upwards [hu.2, hw.2, ae_all_iff.2 fun i => hn 0 (u i),
        ae_all_iff.2 fun i => hn 1 (w i)] with x a1 a2 a3 a4
      rw [Fintype.sum_sum_type]
      simp only [v, Sum.elim_inl, Sum.elim_inr, a3, a4]
      rw [a1, a2, e]
    have hdir : ∀ (σ : Fin 2) (f : OneBody 3 1),
        dirichlet (spinEmbed σ (component 0 f) : OneBody 3 2) = dirichlet f := fun σ f => by
      rw [Kinetic.dirichlet_spinEmbed, ← Kinetic.sum_dirichlet_component f, Fin.sum_univ_one]
    have h4 : IsSpinDeterminant (v ∘ ε) ρ := by
      refine ⟨h1.comp _ ε.injective, ?_⟩
      filter_upwards [h2] with x hx
      rw [← hx]
      exact ε.sum_comp fun p => ‖v p x‖ ^ 2
    refine (iInf_le_of_le (n + m) (iInf₂_le (v ∘ ε) h4)).trans_eq ?_
    refine (ε.sum_comp fun p => 2⁻¹ * dirichlet (v p)).trans ?_
    rw [Fintype.sum_sum_type]
    simp only [v, Sum.elim_inl, Sum.elim_inr, hdir, ← Finset.mul_sum]
  by_cases ht : 2⁻¹ * kineticDetE .whole ρ₁ + 2⁻¹ * kineticDetE .whole ρ₂ = ⊤
  · rw [ht]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have f1 : kineticDetE .whole ρ₁ ≠ ⊤ := fun h => ht (by rw [h, ENNReal.mul_top two]; simp)
  have f2 : kineticDetE .whole ρ₂ ≠ ⊤ := fun h => ht (by rw [h, ENNReal.mul_top two]; simp)
  have hδ' : (δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hδ.ne'
  have g1 := ENNReal.lt_add_right f1 hδ'
  have g2 := ENNReal.lt_add_right f2 hδ'
  conv_lhs at g1 => rw [kineticDetE]
  conv_lhs at g2 => rw [kineticDetE]
  simp only [iInf_lt_iff] at g1 g2
  obtain ⟨n, u, hu, g1⟩ := g1
  obtain ⟨m, w, hw, g2⟩ := g2
  refine (key n m u w hu hw).trans ?_
  calc _ ≤ 2⁻¹ * (kineticDetE .whole ρ₁ + δ) + 2⁻¹ * (kineticDetE .whole ρ₂ + δ) := by
        gcongr
    _ = _ := by
        rw [mul_add, mul_add, add_add_add_comm, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **Every orbital twice.**  `T_S[ρ] ≤ T_S(ρ/2)`, where on the left there are two spin states and
the kinetic operator is `-½Δ`, and on the right one spin state and `-Δ`. -/
theorem TSInf_le (ρ : Pos 3 → ℝ) : TSInf ρ ≤ kineticDetE .whole (mult (1 / 2) ρ) := by
  refine (TSInf_le_add (ρ₁ := mult (1 / 2) ρ) (ρ₂ := mult (1 / 2) ρ) fun x => ?_).trans_eq ?_
  · simp only [mult]; ring
  · rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end Spin

/-! ## The two sides -/

theorem T_eq (ρ : Pos 3 → ℝ) : T ρ = AtomicUnits.T ρ := by
  rw [AtomicUnits.T, AtomicUnits.TInf_eq_iInf]; rfl

theorem regular (h : ClassD ρ) : AtomicUnits.Regular ρ := AtomicUnits.regular_iff.2 h.inClass

theorem half (h : ClassD ρ) : ClassD (mult (1 / 2) ρ) := h.mult (by norm_num)

/-- `N → ∞` through the real numbers for which the number `∫ρ_N` of electrons is even. -/
def evenAtTop (ρ : Pos 3 → ℝ) : Filter ℝ :=
  atTop ⊓ 𝓟 {N : ℝ | ∃ k : ℕ, ∫ x, scaled ρ N x = 2 * k}

/-- `∫ ρ_N/2` is an integer if the number of electrons is even. -/
theorem integerMass_half (h : ClassD ρ) {N : ℝ} (hN : 0 < N)
    (he : ∃ k : ℕ, ∫ x, scaled ρ N x = 2 * k) :
    Geom.whole.IntegerMass (slow (mult (1 / 2) ρ) N) := by
  obtain ⟨k, hk⟩ := he
  refine (integerMass_slow_iff (by norm_num) (half h).inClass hN).2 ⟨k, ?_⟩
  have h1 : ∫ x, scaled ρ N x = N * ∫ x, ρ x := AtomicUnits.integral_scaled ρ hN
  simp only [mult]
  rw [integral_const_mul]
  linarith

theorem evenAtTop_le (h : ClassD ρ) : evenAtTop ρ ≤ detAtTop .whole (mult (1 / 2) ρ) := by
  refine le_inf inf_le_left ?_
  rw [le_principal_iff, evenAtTop, mem_inf_principal]
  filter_upwards [eventually_gt_atTop 0] with N hN h1 using integerMass_half h hN h1

/-- `T[ρ_N] ≤ T_S[ρ_N] ≤ T_S(ρ_N/2) < ∞` for an even number of electrons. -/
theorem between (h : ClassD ρ) {N : ℝ} (hN : 0 < N) (he : ∃ k : ℕ, ∫ x, scaled ρ N x = 2 * k) :
    TInf (scaled ρ N) ≤ TSInf (scaled ρ N) ∧ TSInf (scaled ρ N) ≠ ⊤ ∧
      energyT .whole (slow (mult (1 / 2) ρ) N) = T (scaled ρ N) ∧
      T (scaled ρ N) ≤ TS (scaled ρ N) ∧
      TS (scaled ρ N) ≤ energyTDet .whole (slow (mult (1 / 2) ρ) N) := by
  have h1 := ((finiteDet 3 (by norm_num) _).2 (half h).inClass).1 N hN (integerMass_half h hN he)
  have h2 : TSInf (scaled ρ N) ≤ kineticDetE .whole (slow (mult (1 / 2) ρ) N) := by
    have := TSInf_le (scaled ρ N)
    rwa [show mult (1 / 2) (scaled ρ N) = slow (mult (1 / 2) ρ) N from
      (AtomicUnits.slow_half ρ hN).symm] at this
  have h3 := ne_top_of_le_ne_top h1 h2
  have h4 := Fourth.Det.TInf_le_TSInf (scaled ρ N)
  refine ⟨h4, h3, ?_, ENNReal.toReal_mono h3 h4, ENNReal.toReal_mono h1 h2⟩
  rw [T_eq]
  exact (AtomicUnits.T_scaled (regular h) hN).symm

/-- **The second term of `T_S` is that of `T`**, for an even number of electrons. -/
theorem TS_sub_T_even_of_main (H : MainUpperBound) (h : ClassD ρ) :
    (fun N : ℝ => TS (scaled ρ N) - T (scaled ρ N))
      =o[evenAtTop ρ] fun N : ℝ => N ^ (1 / 3 : ℝ) := by
  have h1 := (energyTDet_sub_isLittleO (by norm_num) (half h).inClass
    (H 3 (by norm_num) _ (half h))).mono (evenAtTop_le h)
  have e : (1 - 2 / (3 : ℕ) : ℝ) = 1 / 3 := by norm_num
  rw [e] at h1
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) h1
  rw [evenAtTop, eventually_inf_principal]
  filter_upwards [eventually_gt_atTop 0] with N hN he
  obtain ⟨-, -, h2, h3, h4⟩ := between h hN he
  rw [h2, one_mul, Real.norm_of_nonneg (sub_nonneg.2 h3),
    Real.norm_of_nonneg (sub_nonneg.2 (h3.trans h4))]
  exact sub_le_sub_right h4 _

end NextOrder.OneTheorem.Atomic
