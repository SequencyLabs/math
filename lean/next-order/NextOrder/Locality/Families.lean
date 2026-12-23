module

public import NextOrder.Locality.Bridge
public import NextOrder.Locality.Whole

/-!
# Families of orbitals: convexity, multiples, trial operators

Three facts about `latInf`, the lowest energy per cell for families of orbitals:

* `latInf_convex`: it is a convex function of the density;
* `latInf_le_trial`: the energy of a trial operator `S S*`, where `S` commutes with the lattice and
  is given by its kernel;
* `kineticInf_smul_le`: `T(Nρ)/N` increases with `N`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ} {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

theorem orbit_smul {ι : Type} (c : ℂ) (g : ι → L2 d) (p : A × ι) :
    orbit v (fun n => c • g n) p = c • orbit v g p := by
  rw [orbit, orbit, map_smul]

/-- **Convexity** of the lowest energy per cell. -/
theorem latInf_convex [Countable A] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {ρ ρ' : Pos d → ℝ}
    (hρ : ∀ᵐ x, 0 ≤ ρ x) (hρ' : ∀ᵐ x, 0 ≤ ρ' x) :
    latInf v (fun x => (1 - t) * ρ x + t * ρ' x) ≤
      ENNReal.ofReal (1 - t) * latInf v ρ + ENNReal.ofReal t * latInf v ρ' := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have t0 : 0 < 1 - t := by linarith
  have n1 : ENNReal.ofReal t ≠ 0 := by simpa using h0
  have n2 : ENNReal.ofReal (1 - t) ≠ 0 := by simpa using t0
  conv_rhs => rw [latInf, latInf]
  simp only [ENNReal.mul_iInf_of_ne n1 ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne n2 ENNReal.ofReal_ne_top, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun g' => le_iInf fun hg' => le_iInf fun hd' => le_iInf fun g =>
    le_iInf fun hg => le_iInf fun hd => ?_
  let G : ℕ ⊕ ℕ → L2 d := Sum.elim (fun n => ((√(1 - t) : ℝ) : ℂ) • g n)
    fun n => ((√t : ℝ) : ℂ) • g' n
  have e1 : ∀ a n, orbit v G (a, .inl n) = ((√(1 - t) : ℝ) : ℂ) • orbit v g (a, n) := fun a n =>
    orbit_smul _ g (a, n)
  have e2 : ∀ a n, orbit v G (a, .inr n) = ((√t : ℝ) : ℂ) • orbit v g' (a, n) := fun a n =>
    orbit_smul _ g' (a, n)
  have split : ∀ F : A × (ℕ ⊕ ℕ) → ℝ≥0∞, ∑' p, F p =
      ∑' p : A × ℕ, F (p.1, .inl p.2) + ∑' p : A × ℕ, F (p.1, .inr p.2) := fun F => by
    rw [tsum_prod', tsum_prod', tsum_prod', ← tsum_add]
    exact tsum_congr fun a => CompleteLattice.summable.tsum_sum CompleteLattice.summable
  refine (latInf_le (g := G) (fun k => ?_) ?_).trans_eq ?_
  · rw [split]
    simp_rw [e1, e2, inner_smul_left, eNorm_mul, mul_pow, RCLike.eNorm_conj, enorm_sqrt_sq h0.le,
      enorm_sqrt_sq t0.le, ENNReal.tsum_mul_left]
    calc _ ≤ ENNReal.ofReal (1 - t) * ‖k‖ₑ ^ 2 + ENNReal.ofReal t * ‖k‖ₑ ^ 2 :=
          add_le_add (mul_le_mul_right (hg k) _) (mul_le_mul_right (hg' k) _)
      _ = ‖k‖ₑ ^ 2 := by
          rw [← add_mul, ← ENNReal.ofReal_add t0.le h0.le, sub_add_cancel, ENNReal.ofReal_one,
            one_mul]
  · have s1 : ∀ᵐ x, ∀ p : A × ℕ, orbit v G (p.1, .inl p.2) x =
        ((√(1 - t) : ℝ) : ℂ) • orbit v g p x := ae_all_iff.2 fun p => by
      rw [e1]; exact Lp.coeFn_smul _ _
    have s2 : ∀ᵐ x, ∀ p : A × ℕ, orbit v G (p.1, .inr p.2) x =
        ((√t : ℝ) : ℂ) • orbit v g' p x := ae_all_iff.2 fun p => by
      rw [e2]; exact Lp.coeFn_smul _ _
    filter_upwards [s1, s2, hd, hd', hρ, hρ'] with x a1 a2 a3 a4 a5 a6
    rw [split]
    simp_rw [a1, a2, eNorm_smul, mul_pow, enorm_sqrt_sq h0.le, enorm_sqrt_sq t0.le,
      ENNReal.tsum_mul_left]
    rw [a3, a4, ← ENNReal.ofReal_mul t0.le, ← ENNReal.ofReal_mul h0.le,
      ← ENNReal.ofReal_add (mul_nonneg t0.le a5) (mul_nonneg h0.le a6)]
  · rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    simp only [G, Sum.elim_inl, Sum.elim_inr, dirichlet_smul_lp, enorm_sqrt_sq h0.le,
      enorm_sqrt_sq t0.le, ENNReal.tsum_mul_left]

/-- The vectors `T_a 1_Q b_k` satisfy Parseval's identity. -/
theorem tsum_inner_frame (hQ : IsTiling v Q) {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) (f : L2 d) :
    ∑' p : A × κ, ‖⟪f, Kinetic.shift (v p.1) (cut Q (b p.2))⟫_ℂ‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  rw [tsum_prod', ← tsum_cut_shift hQ f, ← (Equiv.neg A).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← b.tsum_eNorm_inner_sq]
  refine tsum_congr fun k => ?_
  rw [enorm_inner_flip, inner_shift_left, inner_cut_left, Equiv.neg_apply, map_neg, neg_neg]

/-- **Trial operators.**  `S` commutes with the lattice, `‖S‖ ≤ 1`, `(S f)(x) = ⟨φ_x, f⟩`, and
`‖φ_x‖² = ρ(x)`.  Then `S S*` is admissible, and its energy per cell is `∑_k ∫ |∇ S 1_Q b_k|²`. -/
theorem latInf_le_trial (hQ : IsTiling v Q) (S : L2 d →L[ℂ] L2 d) (hS1 : ‖S‖ ≤ 1)
    (hS : ∀ a f, S (Kinetic.shift (v a) f) = Kinetic.shift (v a) (S f)) {φ : Pos d → L2 d}
    (hφ : ∀ f, S f =ᵐ[volume] fun x => ⟪φ x, f⟫_ℂ) {ρ : Pos d → ℝ}
    (hρ : ∀ᵐ x, ‖φ x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) {κ : Type} [Countable κ]
    (b : HilbertBasis κ ℂ (L2 d)) :
    latInf v ρ ≤ ∑' k, dirichlet (S (cut Q (b k)) : Pos d → ℂ) := by
  have := hQ.countable
  have e : ∀ p : A × κ, orbit v (fun k => S (cut Q (b k))) p =
      S (Kinetic.shift (v p.1) (cut Q (b p.2))) := fun p => (hS _ _).symm
  refine latInf_le (fun h => ?_) ?_
  · have e2 : ∀ p : A × κ, ‖⟪orbit v (fun k => S (cut Q (b k))) p, h⟫_ℂ‖ₑ ^ 2 =
        ‖⟪ContinuousLinearMap.adjoint S h, Kinetic.shift (v p.1) (cut Q (b p.2))⟫_ℂ‖ₑ ^ 2 :=
      fun p => by rw [e, enorm_inner_flip, ContinuousLinearMap.adjoint_inner_left]
    rw [tsum_congr e2, tsum_inner_frame hQ b]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (((ContinuousLinearMap.adjoint S).le_opNorm h).trans ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hS1
  · have h1 : ∀ᵐ x, ∀ p : A × κ, orbit v (fun k => S (cut Q (b k))) p x =
        ⟪φ x, Kinetic.shift (v p.1) (cut Q (b p.2))⟫_ℂ := ae_all_iff.2 fun p => by
      rw [e]; exact hφ _
    filter_upwards [h1, hρ] with x h2 h3
    simp_rw [h2]
    rw [tsum_inner_frame hQ b, h3]

/-- `T(Nρ)/N` increases with `N`. -/
theorem kineticInf_smul_le {N N' : ℝ} (hN : 0 < N) (hNN : N ≤ N') {ρ : Pos d → ℝ}
    (hρ : IsH1Density ρ) : kineticInf 1 (fun x => N * ρ x) ≤
      ENNReal.ofReal (N / N') * kineticInf 1 (fun x => N' * ρ x) := by
  have hN' : 0 < N' := hN.trans_le hNN
  set t := N / N' with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := (div_le_one hN').2 hNN
  rw [← latInf_triv (hρ.const_mul hN.le), ← latInf_triv (hρ.const_mul hN'.le)]
  conv_rhs => rw [latInf]
  simp only [ENNReal.mul_iInf_of_ne (by simpa using t0 : ENNReal.ofReal t ≠ 0)
    ENNReal.ofReal_ne_top]
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hd => ?_
  refine (latInf_le (g := fun n => ((√t : ℝ) : ℂ) • g n) ?_ ?_).trans_eq ?_
  · have h1 := hg.smul (c := fun _ => ((√t : ℝ) : ℂ)) fun _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 t1
    have h2 : orbit (triv d) (fun n => ((√t : ℝ) : ℂ) • g n) =
        fun p => ((√t : ℝ) : ℂ) • orbit (triv d) g p := funext fun p => orbit_smul _ g p
    rw [h2]; exact h1
  · have h1 : ∀ᵐ x, ∀ p, orbit (triv d) (fun n => ((√t : ℝ) : ℂ) • g n) p x =
        ((√t : ℝ) : ℂ) • orbit (triv d) g p x := ae_all_iff.2 fun p => by
      rw [orbit_smul]; exact Lp.coeFn_smul _ _
    filter_upwards [h1, hd] with x h2 h3
    simp_rw [h2, eNorm_smul, mul_pow, enorm_sqrt_sq t0.le, ENNReal.tsum_mul_left]
    rw [h3, ← ENNReal.ofReal_mul t0.le, ← mul_assoc, ht, div_mul_cancel₀ _ hN'.ne']
  · simp only [dirichlet_smul_lp, enorm_sqrt_sq t0.le, ENNReal.tsum_mul_left]

end NextOrder.Loc
