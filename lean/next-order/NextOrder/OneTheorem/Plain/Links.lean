module

public import NextOrder.OneTheorem.Plain.Definitions
public import NextOrder.OneTheorem.Results.Main
public import NextOrder.Det.Plain.Theorems
public import NextOrder.Plain.Theorems

/-!
# The definitions of `NextOrder/OneTheorem/Plain/Definitions.lean` in the language of the project

* `mixed_iff`, `slater_iff`, `pureWave_iff`: the energies of mixed states, determinants and pure
  states are those of the statement files;
* `classD_iff`: the class is `NextOrder.OneTheorem.ClassD`, also for functions `ρ` in general;
* `TS_eq`, `TP_eq`, `TM_eq`: the lowest energies are `energyTDet`, `energyTPure` and `energyT`, and
  the sets of energies are not empty, if the energies are finite.

The proofs are those of the reviewer of `reviews/ONE-MEANING.md` (appendix, part B); `norm_le_sum`
and the comparison of the classes are from `reviews/ONE-STATEMENT-lean.md`, appendix A.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos OneBody dirichlet IsH1Density)
open scoped ContDiff Real ENNReal

namespace NextOrder.OneTheorem.Plain

variable {d : ℕ}

theorem weakGrad_iff {f : E d → ℂ} {D : Fin d → E d → ℂ} :
    (∀ k, WeakDeriv k f (D k)) ↔ Plain.IsWeakGradient f D := Iff.rfl

theorem conj_self (f : E d → ℂ) :
    ∫ x, (starRingEnd ℂ) (f x) * f x = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem on_iff {ι : Type} [DecidableEq ι] {u : ι → E d → ℂ} : ON u ↔ (∀ i, MemLp (u i) 2) ∧
    ∀ i j, ∫ x, (starRingEnd ℂ) (u i x) * u j x = if i = j then 1 else 0 := by
  refine and_congr_right fun _ =>
    ⟨fun ⟨h1, h2⟩ i j => ?_, fun h => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · split_ifs with hij
    · subst hij; rw [conj_self, h1]; simp
    · exact h2 i j hij
  · have := h i i
    rw [conj_self, ite_eq_left rfl] at this
    exact_mod_cast this
  · rw [h i j, ite_eq_right hij]

theorem mixed_iff {ρ : E d → ℝ} {t : ℝ} : Mixed ρ t ↔ Plain.IsEnergy ρ t := by
  constructor
  · rintro ⟨c, u, D, h1, h2, h3, h4, h5⟩
    exact ⟨c, u, D, h1, (on_iff.1 h2).1, (on_iff.1 h2).2, h3, h4, h5⟩
  · rintro ⟨c, u, D, h1, h2, h2', h3, h4, h5⟩
    exact ⟨c, u, D, h1, on_iff.2 ⟨h2, h2'⟩, h3, h4, h5⟩

theorem slater_iff {n : ℕ} {ρ : E d → ℝ} {s : ℝ} : Slater n ρ s ↔
    ∃ u : Fin n → OneBody d 1, IsDeterminant u ρ ∧ ∑ i, dirichlet (u i) ≠ ⊤ ∧
      s = (∑ i, dirichlet (u i)).toReal := by
  have key : Slater n ρ s ↔ Det.Plain.IsDetEnergy 1 1 n ρ s := by
    constructor
    · rintro ⟨u, D, h1, h2, h3, rfl⟩
      have h := on_iff.1 h1
      have e0 (z : ℂ) : (Plain.coord.symm z) 0 = z := Plain.coord.apply_symm_apply z
      have m (i : Fin n) : MemLp (fun x => Plain.coord.symm (u i x)) 2 :=
        Plain.memLp_coord.2 (by simpa only [e0] using h.1 i)
      have w (i : Fin n) : Kinetic.IsWeakGradient (fun x => Plain.coord.symm (u i x))
          fun k x => Plain.coord.symm (D i k x) := by
        rw [Plain.isWeakGradient_iff (m i)]; simpa only [e0] using weakGrad_iff.1 (h2 i)
      refine ⟨fun i x => Plain.coord.symm (u i x), fun i k x => Plain.coord.symm (D i k x),
        m, fun i j => ?_, fun i => (NextOrder.Fourth.Plain.weakGrad_iff (m i)).1 (w i), ?_, ?_⟩
      · simp only [Fin.sum_univ_one, e0]; exact h.2 i j
      · simp only [Fin.sum_univ_one, e0]; exact h3
      · simp only [Fin.sum_univ_one, one_mul, e0]
    · rintro ⟨u, D, h1, h2, h3, h4, rfl⟩
      simp only [Fin.sum_univ_one] at h2 h4
      refine ⟨fun i x => u i x 0, fun i k x => D i k x 0,
        on_iff.2 ⟨fun i => Plain.memLp_coord.1 (h1 i), h2⟩, fun i => ?_, h4, ?_⟩
      · exact weakGrad_iff.2 ((Plain.isWeakGradient_iff (h1 i)).1
          ((NextOrder.Fourth.Plain.weakGrad_iff (h1 i)).2 (h3 i)))
      · simp only [Fin.sum_univ_one, one_mul]
  rw [key, Det.Plain.link]
  simp only [one_mul]; rfl

/-! ### The class -/

theorem norm_le_sum {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Pos d) ℝ) :
    ‖M‖ ≤ ∑ r : Fin n → Fin d, |M fun i => EuclideanSpace.single (r i) 1| := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have h1 : ∀ i, v i = ∑ j, v i j • EuclideanSpace.single j (1 : ℝ) := fun i => by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : M v = ∑ r : Fin n → Fin d, (∏ i, v i (r i)) *
      M fun i => EuclideanSpace.single (r i) 1 := by
    conv_lhs => rw [show v = fun i => ∑ j, v i j • EuclideanSpace.single j (1 : ℝ) from funext h1]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [h2, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  gcongr with i _
  exact PiLp.norm_apply_le (v i) (r i)

theorem classD_iff (ρ : Pos d → ℝ) : ClassD ρ ↔ NextOrder.OneTheorem.ClassD ρ := by
  rw [classDForms d ρ]
  refine and_congr_right fun _ => and_congr_right fun h0 => and_congr ?_ ?_
  · constructor
    · intro H n δ hδ
      choose C hC using fun r : Fin n → Fin d => H n r δ hδ
      refine ⟨∑ r, C r, fun x => ?_⟩
      refine (mul_le_mul_of_nonneg_left (norm_le_sum _) (by positivity)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ => hC r x
    · intro H n r δ hδ
      obtain ⟨C, hC⟩ := H n δ hδ
      refine ⟨C, fun x => le_trans ?_ (hC x)⟩
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine ((iteratedFDeriv ℝ n ρ x).le_opNorm _).trans ?_
      simp
  · have e : ∀ x, ∑ i, x i * fderiv ℝ ρ x (EuclideanSpace.single i 1) =
        inner ℝ x (gradient ρ x) := fun x => by
      rw [inner_gradient]
      conv_rhs => rw [show x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 3
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [e]

/-! ### Pure states -/

theorem quasi_perm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    QuasiMeasurePreserving (fun (x : Fin n → E d) l => x (p l)) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => E d) p.symm
  have e : (fun (x : Fin n → E d) l => x (p l)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => E d) p.symm := by
    funext x l
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp
  rw [e]; exact h.quasiMeasurePreserving

theorem antisymm_iff {n : ℕ} {Ψ : (Fin n → E d) → ℂ} :
    (∀ i j, i ≠ j → ∀ᵐ x : Fin n → E d, Ψ (fun l => x (Equiv.swap i j l)) = -Ψ x) ↔
      ∀ p : Equiv.Perm (Fin n), ∀ᵐ x : Fin n → E d,
        Ψ (fun i => x (p i)) = ((Equiv.Perm.sign p : ℤ) : ℂ) * Ψ x := by
  constructor
  · intro H p
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact .of_forall fun x => by simp
    | swap_mul f i j hij ih =>
      have h1 := QuasiMeasurePreserving.ae (quasi_perm (d := d) (Equiv.swap i j)) ih
      filter_upwards [h1, H i j hij] with x h2 h3
      have e : (fun l => x ((Equiv.swap i j * f) l)) =
          fun l => (fun m => x (Equiv.swap i j m)) (f l) := rfl
      rw [e, h2, h3, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
      push_cast; ring
  · intro H i j hij
    filter_upwards [H (Equiv.swap i j)] with x hx
    rw [hx, Equiv.Perm.sign_swap hij]; simp

theorem sq_lint {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (h : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable_norm_pow (by simp))
    (.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem pureWave_iff {n : ℕ} {ρ : E d → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) {t : ℝ} :
    PureWave n ρ t ↔ ∃ (Ψ : (Fin n → E d) → ℂ) (G : Fin n → Fin d → (Fin n → E d) → ℂ),
      IsPureState Ψ ρ ∧ IsWaveGradient Ψ G ∧
        ENNReal.ofReal t = ∑ i, ∑ j, ∫⁻ x, ‖G i j x‖ₑ ^ 2 ∧ 0 ≤ t := by
  have hG0 (G : Fin n → Fin d → (Fin n → E d) → ℂ) : 0 ≤ ∑ i, ∑ k, ∫ x, ‖G i k x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have eG (G : Fin n → Fin d → (Fin n → E d) → ℂ) (h : ∀ i k, MemLp (G i k) 2) :
      ENNReal.ofReal (∑ i, ∑ k, ∫ x, ‖G i k x‖ ^ 2) = ∑ i, ∑ j, ∫⁻ x, ‖G i j x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun k _ => (sq_lint (h i k)).symm
  have dens {Ψ : (Fin n → E d) → ℂ} (hΨ : MemLp Ψ 2) (A : Set (E d)) :
      (∑ i, ∫ x in {x : Fin n → E d | x i ∈ A}, ‖Ψ x‖ ^ 2 = ∫ x in A, ρ x) ↔
      ∑ i, ∫⁻ x in {x : Fin n → E d | x i ∈ A}, ‖Ψ x‖ₑ ^ 2 = ∫⁻ x in A, ENNReal.ofReal (ρ x) := by
    simp_rw [fun i => sq_lint (hΨ.restrict {x : Fin n → E d | x i ∈ A})]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _,
      ← ofReal_integral_eq_lintegral_ofReal hi.restrict (.of_forall h0)]
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _) (integral_nonneg h0)).symm
  constructor
  · rintro ⟨Ψ, G, h1, h2, h3, h4, h5, rfl⟩
    refine ⟨Ψ, G, ⟨h1, antisymm_iff.1 h3, ?_, fun A hA => (dens h1 A).1 (h4 A hA)⟩,
      ⟨h1, fun i j => (h5 i j).1, fun i j φ a b => ?_⟩, eG G fun i j => (h5 i j).1, hG0 G⟩
    · rw [sq_lint h1, h2, ENNReal.ofReal_one]
    · simpa only [Complex.real_smul] using (h5 i j).2 φ a b
  · rintro ⟨Ψ, G, h1, h2, h3, h4⟩
    refine ⟨Ψ, G, h1.memLp, ?_, antisymm_iff.2 h1.antisymm,
      fun A hA => (dens h1.memLp A).2 (h1.density A hA), fun i j => ⟨h2.memLp_grad i j,
        fun φ a b => ?_⟩, ?_⟩
    · have := h1.normalized
      rw [sq_lint h1.memLp, ENNReal.ofReal_eq_one] at this
      exact this
    · simpa only [Complex.real_smul] using h2.integral_eq i j φ a b
    · rw [← eG G h2.memLp_grad] at h3
      exact (ENNReal.ofReal_eq_ofReal_iff h4 (hG0 G)).1 h3

/-! ### The lowest energies -/

/-- The number of particles is the integral of the density. -/
theorem TS_eq {n : ℕ} {ρ : E d → ℝ} (hn : ∫⁻ x, ENNReal.ofReal (ρ x) = n)
    (hf : kineticDetE .whole ρ ≠ ⊤) :
    energyTDet .whole ρ = TS n ρ ∧ {s | Slater n ρ s}.Nonempty := by
  refine Plain.toReal_eq_sInf (fun t ht => ?_) fun ε hε => ?_
  · obtain ⟨u, hu, hf', rfl⟩ := slater_iff.1 ht
    exact ENNReal.toReal_mono hf' (iInf_le_of_le n (iInf₂_le u hu))
  · have h1 : kineticDetE .whole ρ < kineticDetE .whole ρ + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hf (by simpa using hε)
    nth_rw 1 [kineticDetE] at h1
    simp only [iInf_lt_iff] at h1
    obtain ⟨m, u, hu, h2⟩ := h1
    obtain rfl : m = n := by exact_mod_cast hu.mass.2.2.symm.trans hn
    refine ⟨_, slater_iff.2 ⟨u, hu, h2.ne_top, rfl⟩, ?_⟩
    have h3 := (ENNReal.toReal_lt_toReal h2.ne_top (by finiteness)).2 h2
    rwa [ENNReal.toReal_add hf (by finiteness), ENNReal.toReal_ofReal hε.le] at h3

theorem TP_eq {n : ℕ} {ρ : E d → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hn : ∫⁻ x, ENNReal.ofReal (ρ x) = n) (hf : kineticPureE ρ ≠ ⊤) :
    energyTPure ρ = TP n ρ ∧ {s | PureWave n ρ s}.Nonempty := by
  refine Plain.toReal_eq_sInf (fun t ht => ?_) fun ε hε => ?_
  · obtain ⟨Ψ, G, h1, h2, h3, h4⟩ := (pureWave_iff h0 hi).1 ht
    refine ENNReal.toReal_le_of_le_ofReal h4 ?_
    rw [h3]
    exact iInf_le_of_le n (iInf₂_le_of_le Ψ h1 (iInf₂_le G h2))
  · have h1 : kineticPureE ρ < kineticPureE ρ + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hf (by simpa using hε)
    nth_rw 1 [kineticPureE] at h1
    simp only [waveEnergy, iInf_lt_iff] at h1
    obtain ⟨m, Ψ, hΨ, G, hG, h2⟩ := h1
    have hm : m = n := by
      have h3 := hΨ.density univ MeasurableSet.univ
      simp only [mem_univ, Set.ofPred_true, Measure.restrict_univ, hΨ.normalized, hn,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
      exact_mod_cast h3
    subst hm
    refine ⟨_, (pureWave_iff h0 hi).2 ⟨Ψ, G, hΨ, hG, ENNReal.ofReal_toReal h2.ne_top,
      ENNReal.toReal_nonneg⟩, ?_⟩
    have h3 := (ENNReal.toReal_lt_toReal h2.ne_top (by finiteness)).2 h2
    rwa [ENNReal.toReal_add hf (by finiteness), ENNReal.toReal_ofReal hε.le] at h3

theorem TM_eq (hd : 1 ≤ d) {ρ : E d → ℝ} (h : IsH1Density ρ) :
    energyT .whole ρ = TM ρ ∧ {t | Mixed ρ t}.Nonempty := by
  have e : {t | Mixed ρ t} = {t | Plain.IsEnergy ρ t} := Set.ext fun _ => mixed_iff
  rw [TM, e]; exact Plain.T_eq hd h

end NextOrder.OneTheorem.Plain
