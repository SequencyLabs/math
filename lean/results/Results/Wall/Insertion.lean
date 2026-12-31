import Results.Wall.Forms
import Results.Wall.Insertion.Bound
import Results.Wall.Insertion.Mean

/-! Package A26 "Insertion": Lemma 6.1 and Corollary 6.2.

* `Insertion/Trial.lean`: the trial state `a*(b) w` for `w` without electrons near `supp b`.
* `Insertion/Cre.lean`, `Insertion/Op.lean`: it is `a*(b) w`; the cost of the operator part.
* `Insertion/Energy.lean`, `Insertion/Bound.lean`: its kinetic and potential energy.
* `Insertion/Mean.lean`: the mean value bound and the fixed function `b`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace Insertion

/-- Adding the place `z` costs at most the constant `Σ_m Z_m g(0)`. -/
theorem en_ham_le_hamAt {P : Par} (A : Adm P) (z : E3) {n : ℕ} (Φ : H1State n) :
    (A.ham n).en Φ - (∑ m, (A.mol.charge m : ℝ) * P.σ.g 0) * Φ.normSq
      ≤ (A.hamAt z n).en Φ := by
  have hw : ∀ s, Integrable fun x => ‖Φ.ψ s x‖ ^ 2 := fun s =>
    (memLp_two_iff_integrable_sq_norm (Φ.ψ_memLp s).aestronglyMeasurable).1 (Φ.ψ_memLp s)
  set K : ℝ := ∑ m, (A.mol.charge m : ℝ) * P.σ.g 0 with hK
  have h : avg (A.ham n).V Φ.ψ - K * Φ.normSq ≤ avg (A.hamAt z n).V Φ.ψ := by
    unfold avg D69N.H1State.normSq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have i1 := integrable_V (Adm.ham_nice A n) Φ s
    have i2 := integrable_V (Adm.hamAt_nice A z n) Φ s
    rw [← integral_const_mul, ← integral_sub i1 ((hw s).const_mul K)]
    refine integral_mono (i1.sub ((hw s).const_mul K)) i2 fun x => ?_
    have h1 : (A.ham n).V x - K ≤ (A.hamAt z n).V x := by
      have a : 0 ≤ ∑ i, P.σ.g (z - x i) := Finset.sum_nonneg fun i _ => (P.σ.g_bounds _).1
      have b := npot_le P.σ A.mol z
      have c := Hole.exc_nonneg A z
      rw [Hole.hamAt_V]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖Φ.ψ s x‖)
    rwa [sub_mul] at h2
  rw [Hole.en_eq, Hole.en_eq]
  change Hole.kin A.α Φ + avg (A.ham n).V Φ.ψ
      + (inner ℂ Φ.toL2 (((A.γ : ℂ) • A.W.tot n) Φ.toL2) : ℂ).re - K * Φ.normSq
    ≤ Hole.kin A.α Φ + avg (A.hamAt z n).V Φ.ψ
      + (inner ℂ Φ.toL2 (((A.γ : ℂ) • A.W.tot n) Φ.toL2) : ℂ).re
  linarith

/-- An almost minimizer of `A_{z₀}` whose energy is within `1/2` of a lower bound `J` near it. -/
theorem exists_almost {n : ℕ} {h : Ham n} (hh : h.Nice) {J : ℝ} (hJ : J ≤ h.inf)
    (hJ' : h.inf ≤ J + 1 / 2) : ∃ w : H1State n, w.normSq = 1 ∧
      ∀ v : H1State n, ‖h.form v w - (J : ℂ) * inner ℂ v.toL2 w.toL2‖ ≤ ‖v.toL2‖ := by
  obtain ⟨ε, hε, hp⟩ := Ham.Nice.purify hh (ξ := 1 / 2) (by norm_num)
  obtain ⟨ψ₀, h1, h2⟩ := Ham.Nice.exists_near hh hε
  obtain ⟨ψ, ζ, u, e, z, -, -⟩ := hp 1 (fun _ => ψ₀) (by simp [h1]) (by simpa using h2)
  simp only [Fin.sum_univ_one] at u z
  have hψ : ‖(ψ 0).toL2‖ = 1 := by
    have h := (ψ 0).norm_toL2_sq
    rw [u] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  have hζ : ‖(ζ 0).toL2‖ ≤ 1 / 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [(ζ 0).norm_toL2_sq]
    exact z
  refine ⟨ψ 0, u, fun v => ?_⟩
  have e' : h.form v (ψ 0) - (J : ℂ) * inner ℂ v.toL2 (ψ 0).toL2
      = inner ℂ v.toL2 (ζ 0).toL2
        + ((h.inf - J : ℝ) : ℂ) * inner ℂ v.toL2 (ψ 0).toL2 := by
    rw [← e 0 v]
    push_cast
    ring
  rw [e']
  refine (norm_add_le _ _).trans ?_
  have a : ‖(inner ℂ v.toL2 (ζ 0).toL2 : ℂ)‖ ≤ ‖v.toL2‖ * (1 / 2) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hζ (norm_nonneg _))
  have b : ‖((h.inf - J : ℝ) : ℂ) * inner ℂ v.toL2 (ψ 0).toL2‖ ≤ (1 / 2) * ‖v.toL2‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine mul_le_mul (by linarith) ?_ (norm_nonneg _) (by norm_num)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hψ, mul_one]
  linarith

end Insertion

open Insertion

/-- Lemma 6.1. -/
theorem insert_one (P : Par) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Adm P) (n : ℕ) (z : E3) (Φ : H1State n),
    ((A.ham (n + 1)).inf - C) * Φ.normSq ≤ (A.hamAt z n).en Φ := by
  obtain ⟨Ch, r, hCh, hr, hr2, hole⟩ := exists_hole P
  obtain ⟨b0, hbs, hbc, hbsupp, hb1, M2, hM⟩ := exists_bump hr
  obtain ⟨N, hN⟩ := Wins.card_le P.ρ0
  obtain ⟨CL, hCL, hlap⟩ := Adm.laplacian_hamAt P
  set K : ℝ := ∑ a, ∫ y, ‖fderiv ℝ b0 y (EuclideanSpace.single a 1)‖ ^ 2 with hK
  set G0 : ℝ := ∫ y, ‖P.σ.g0 y‖ with hG0
  set V : ℝ := 4 / 3 * Real.pi * 2 ^ 3 with hV
  have hM0 : 0 ≤ M2 := (sq_nonneg _).trans (hM 0)
  have hG00 : 0 ≤ G0 := integral_nonneg fun _ => norm_nonneg _
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hV0 : 0 ≤ V := by
    have := Real.pi_pos
    positivity
  have hg0 := (P.σ.g_bounds 0).1
  set C : ℝ := M2 * (V * (Ch + CL)) + K / 2 + M2 * G0 * Ch + P.σ.g 0 + 2 * N with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun A n z Φ => ?_⟩
  have hΦ : 0 ≤ Φ.normSq := by
    rw [← Φ.norm_toL2_sq]
    exact sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hΦ)
    (Ham.Nice.inf_le (Adm.hamAt_nice A z n) Φ)
  -- the lowest energy over all places
  set S : Set ℝ := {e | ∃ (z : E3) (Φ : H1State n), Φ.normSq = 1 ∧ (A.hamAt z n).en Φ = e}
    with hS
  set J := sInf S with hJ
  obtain ⟨Φ1, hΦ1⟩ := D69N.S1_holds n
  have hbdd : BddBelow S := by
    refine ⟨(A.ham n).inf - ∑ m, (A.mol.charge m : ℝ) * P.σ.g 0, ?_⟩
    rintro e ⟨y, Ψ, h1, rfl⟩
    have a := Ham.Nice.inf_le (Adm.ham_nice A n) Ψ
    have b := en_ham_le_hamAt A y Ψ
    rw [h1, mul_one] at a b
    linarith
  have hne : S.Nonempty := ⟨_, z, Φ1, hΦ1, rfl⟩
  have hJinf : ∀ y, J ≤ (A.hamAt y n).inf := by
    intro y
    refine le_csInf ⟨_, Φ1, hΦ1, rfl⟩ ?_
    rintro e ⟨Ψ, h1, rfl⟩
    exact csInf_le hbdd ⟨y, Ψ, h1, rfl⟩
  have hJen : ∀ (y : E3) (Ψ : H1State n), J * Ψ.normSq ≤ (A.hamAt y n).en Ψ := by
    intro y Ψ
    have h0 : 0 ≤ Ψ.normSq := by
      rw [← Ψ.norm_toL2_sq]
      exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (hJinf y) h0).trans
      (Ham.Nice.inf_le (Adm.hamAt_nice A y n) Ψ)
  suffices h : (A.ham (n + 1)).inf ≤ J + C by
    have := hJinf z
    linarith
  obtain ⟨e, ⟨z₀, Φ0, h01, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < J + 1 / 2 by linarith)
  have hz₀ : (A.hamAt z₀ n).inf ≤ J + 1 / 2 := by
    have h := Ham.Nice.inf_le (Adm.hamAt_nice A z₀ n) Φ0
    rw [h01, mul_one] at h
    exact h.trans he.le
  -- the state with a hole, and the trial state
  obtain ⟨w, hw1, hwform⟩ := exists_almost (Adm.hamAt_nice A z₀ n) (hJinf z₀) hz₀
  obtain ⟨y₀, hball, w', hw', hvan, hen, hcnt⟩ := hole A n z₀ J hJen w hw1 hwform
  have hsupp : tsupport (fun y => b0 (y - y₀)) ⊆ ball y₀ r := by
    have h : tsupport (fun y => b0 (y - y₀)) = (fun y => y - y₀) ⁻¹' tsupport b0 :=
      tsupport_comp_eq_preimage b0 (Homeomorph.subRight y₀)
    rw [h]
    intro y hy
    have := hbsupp hy
    rwa [mem_ball_zero_iff, ← dist_eq_norm] at this
  let d : Data n :=
    { U := ball y₀ r
      isOpen := isOpen_ball
      b := fun y => b0 (y - y₀)
      smooth := hbs.comp (contDiff_id.sub contDiff_const)
      compact := hbc.comp_homeomorph (Homeomorph.subRight y₀)
      supp := hsupp
      w := w'
      vanish := hvan }
  have hdb : ∀ y, d.b y = b0 (y - y₀) := fun _ => rfl
  have hdb1 : ∫ y, ‖d.b y‖ ^ 2 = 1 := by
    simp only [hdb]
    rw [integral_sub_right_eq_self (fun y => ‖b0 y‖ ^ 2) y₀]
    exact hb1
  have hdM : ∀ y, ‖d.b y‖ ^ 2 ≤ M2 := fun y => hM _
  have hmem : ∀ y, d.b y ≠ 0 → y ∈ ball z₀ 1 := fun y hy =>
    hball (hsupp (subset_tsupport _ hy))
  have hdK : (∑ a, ∫ y, ‖d.dβ 0 a y‖ ^ 2) = K := by
    rw [hK]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : ∀ y, d.dβ 0 a y = fderiv ℝ b0 (y - y₀) (EuclideanSpace.single a 1) := by
      intro y
      change fderiv ℝ (fun y => b0 (y - y₀)) y _ = _
      rw [fderiv_comp_sub]
    simp only [h]
    exact integral_sub_right_eq_self
      (fun y => ‖fderiv ℝ b0 y (EuclideanSpace.single a 1)‖ ^ 2) y₀
  have hNA := hN A.W z₀
  obtain ⟨hint, htrial⟩ := en_state_le d A z₀ M2 hdM hmem hball hdb1 hw' N hNA
  have hlow : (A.ham (n + 1)).inf ≤ (A.ham (n + 1)).en d.state := by
    have h := Ham.Nice.inf_le (Adm.ham_nice A (n + 1)) d.state
    rwa [normSq_state d hdb1, show d.w.normSq = 1 from hw', mul_one] at h
  -- the mean over the places
  set Q : E3 → ℝ := fun y => (A.hamAt y n).en w' - J with hQ
  obtain ⟨hcd, hΔ⟩ := hlap A n w'
  have hQ0 : ∀ y, 0 ≤ Q y := by
    intro y
    have h := hJen y w'
    rw [hw', mul_one] at h
    simp only [hQ]
    linarith
  have hQs : Hole.HasLap Q (fun y => Laplacian.laplacian (fun y => (A.hamAt y n).en w') y + 0) :=
    Hole.HasLap.add (F := fun y => (A.hamAt y n).en w')
      (L := Laplacian.laplacian (fun y => (A.hamAt y n).en w'))
      ⟨hcd, fun _ => rfl⟩ (Hole.HasLap.const (-J))
  have hQL : ∀ y, Laplacian.laplacian Q y ≤ CL := by
    intro y
    rw [hQs.2]
    simp only [add_zero]
    have h := hΔ y
    have h0 : 0 ≤ avg (fun x : Pos n => ∑ i, P.σ.s (y - x i)) w'.ψ :=
      Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
        mul_nonneg (Finset.sum_nonneg fun i _ => P.σ.s_props.2.1 _) (sq_nonneg _)
    rw [hw', mul_one] at h
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le) h0
    linarith
  have hQint : ∫ y in ball z₀ 2, Q y ≤ V * (Ch + CL) := by
    refine (integral_ball_le hQs.1 z₀ hCL hQL).trans ?_
    rw [← hV]
    refine mul_le_mul_of_nonneg_left ?_ hV0
    simp only [hQ]
    linarith
  have hQon : IntegrableOn Q (ball z₀ 2) :=
    (hQs.1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z₀ 2)).mono_set
      ball_subset_closedBall
  have hmean : ∫ y, ‖d.b y‖ ^ 2 * (A.hamAt y n).en d.w ≤ J + M2 * (V * (Ch + CL)) := by
    have hb2 : Integrable fun y => ‖d.b y‖ ^ 2 := integrable_b d
    have e : (fun y => ‖d.b y‖ ^ 2 * (A.hamAt y n).en d.w)
        = fun y => ‖d.b y‖ ^ 2 * J + ‖d.b y‖ ^ 2 * Q y := by
      funext y
      change ‖d.b y‖ ^ 2 * (A.hamAt y n).en w' = _
      simp only [hQ]
      ring
    have hiQ : Integrable fun y => ‖d.b y‖ ^ 2 * Q y := by
      refine (hint.sub (hb2.mul_const J)).congr (Eventually.of_forall fun y => ?_)
      have := congrFun e y
      simp only [Pi.sub_apply] at this ⊢
      linarith
    rw [e, integral_add (hb2.mul_const J) hiQ, integral_mul_const, hdb1, one_mul]
    have hle : ∫ y, ‖d.b y‖ ^ 2 * Q y ≤ ∫ y, M2 * (ball z₀ 2).indicator Q y := by
      refine integral_mono hiQ ((hQon.integrable_indicator measurableSet_ball).const_mul _)
        fun y => ?_
      dsimp only
      by_cases hy : d.b y = 0
      · rw [hy, norm_zero, zero_pow two_ne_zero, zero_mul]
        exact mul_nonneg hM0 (Set.indicator_nonneg (fun y _ => hQ0 y) _)
      · rw [Set.indicator_of_mem (ball_subset_ball one_le_two (hmem y hy))]
        exact mul_le_mul_of_nonneg_right (hdM y) (hQ0 y)
    rw [integral_const_mul, integral_indicator measurableSet_ball] at hle
    have := mul_le_mul_of_nonneg_left hQint hM0
    linarith
  have hcnt' : M2 * G0 * avg (cnt (ball z₀ 2)) d.w.ψ ≤ M2 * G0 * Ch :=
    mul_le_mul_of_nonneg_left hcnt (mul_nonneg hM0 hG00)
  rw [hdK, ← hG0] at htrial
  rw [hC]
  linarith

/-- Corollary 6.2. -/
theorem insert_two (P : Par) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Adm P, A.extra = none →
    ∀ (n : ℕ) (x₁ x₂ : E3) (Φ : H1State n),
      ((A.ham (n + 2)).inf - C) * Φ.normSq
        ≤ (A.ham n).en Φ + avg (fun y => ∑ i, (P.σ.g (x₁ - y i) + P.σ.g (x₂ - y i))) Φ.ψ
          - (npot P.σ.g A.mol x₁ + npot P.σ.g A.mol x₂) * Φ.normSq := by
  obtain ⟨C, hC, h1⟩ := insert_one P
  have hg0 := (P.σ.g_bounds 0).1
  refine ⟨2 * C + P.σ.g 0, by linarith, fun A hA n x₁ x₂ Φ => ?_⟩
  set A' : Adm P := { A with extra := some x₂ } with hA'
  have hw : ∀ {m : ℕ} (Ψ : H1State m) (s : Spin m), Integrable fun x => ‖Ψ.ψ s x‖ ^ 2 :=
    fun Ψ s =>
      (memLp_two_iff_integrable_sq_norm (Ψ.ψ_memLp s).aestronglyMeasurable).1 (Ψ.ψ_memLp s)
  have h0 : 0 ≤ Φ.normSq := by
    rw [← Φ.norm_toL2_sq]
    exact sq_nonneg _
  -- the potentials
  have hV1 : ∀ (m : ℕ) (x : Pos m),
      (A.hamAt x₂ m).V x = (A'.ham m).V x - npot P.σ.g A.mol x₂ := by
    intro m x
    rw [Hole.hamAt_V, ham_V, ham_V]
    have e : ∑ i, P.σ.g (x₂ - x i) = ∑ i, P.σ.g (x i - x₂) :=
      Finset.sum_congr rfl fun i _ => by rw [← P.σ.g_neg, neg_sub]
    simp only [hA', Hole.exc, hA, Option.elim_none, Option.elim_some, e]
    ring
  have hV2 : ∀ x : Pos n, (A'.hamAt x₁ n).V x
      = (A.ham n).V x + (∑ i, (P.σ.g (x₁ - x i) + P.σ.g (x₂ - x i)))
        + (P.σ.gg (x₁ - x₂) - npot P.σ.g A.mol x₁) := by
    intro x
    rw [Hole.hamAt_V, ham_V, ham_V]
    have e : ∑ i, P.σ.g (x i - x₂) = ∑ i, P.σ.g (x₂ - x i) :=
      Finset.sum_congr rfl fun i _ => by rw [← P.σ.g_neg, neg_sub]
    simp only [hA', Hole.exc, hA, Option.elim_none, Option.elim_some, e, Finset.sum_add_distrib]
    ring
  -- the energies
  have hen : ∀ {m : ℕ} (h h' : Ham m), h.Nice → h'.Nice → h'.α = h.α → h'.B = h.B →
      ∀ (Ψ : H1State m) (F : Pos m → ℝ), (∀ s, Integrable fun x => F x * ‖Ψ.ψ s x‖ ^ 2) →
        (∀ x, h'.V x = h.V x + F x) → h'.en Ψ = h.en Ψ + avg F Ψ.ψ := by
    intro m h h' hh _ hα hB Ψ F hF hV
    have e : avg h'.V Ψ.ψ = avg h.V Ψ.ψ + avg F Ψ.ψ := by
      unfold avg
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_add (integrable_V hh Ψ s) (hF s)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hV, add_mul]
    rw [Hole.en_eq, Hole.en_eq, hα, hB, e]
    ring
  have hconst : ∀ {m : ℕ} (c : ℝ) (Ψ : H1State m), avg (fun _ => c) Ψ.ψ = c * Ψ.normSq := by
    intro m c Ψ
    unfold avg D69N.H1State.normSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  have hstep : (A.ham (n + 2)).inf - C + npot P.σ.g A.mol x₂ ≤ (A'.ham (n + 1)).inf := by
    obtain ⟨Φ1, hΦ1⟩ := D69N.S1_holds (n + 1)
    refine le_csInf ⟨_, Φ1, hΦ1, rfl⟩ ?_
    rintro e ⟨Ψ, hΨ, rfl⟩
    have a : ((A.ham (n + 2)).inf - C) * Ψ.normSq ≤ (A.hamAt x₂ (n + 1)).en Ψ :=
      h1 A (n + 1) x₂ Ψ
    have b : (A.hamAt x₂ (n + 1)).en Ψ
        = (A'.ham (n + 1)).en Ψ + avg (fun _ => -npot P.σ.g A.mol x₂) Ψ.ψ :=
      hen (A'.ham (n + 1)) (A.hamAt x₂ (n + 1)) (Adm.ham_nice A' _) (Adm.hamAt_nice A _ _)
        rfl rfl Ψ _ (fun s => (hw Ψ s).const_mul _) fun x => by
          rw [hV1]
          ring
    rw [hconst, hΨ, mul_one] at b
    rw [hΨ, mul_one] at a
    linarith
  have a := h1 A' n x₁ Φ
  have hi : ∀ s, Integrable fun x : Pos n =>
      (∑ i, (P.σ.g (x₁ - x i) + P.σ.g (x₂ - x i))) * ‖Φ.ψ s x‖ ^ 2 := by
    intro s
    refine (hw Φ s).bdd_mul (c := ∑ _i : Fin n, (P.σ.g 0 + P.σ.g 0)) ?_
      (Eventually.of_forall fun x => ?_)
    · exact (continuous_finsetSum _ fun i _ =>
        (P.σ.g_smooth.continuous.comp (continuous_const.sub (continuous_apply i))).add
          (P.σ.g_smooth.continuous.comp
            (continuous_const.sub (continuous_apply i)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ =>
        add_nonneg (P.σ.g_bounds _).1 (P.σ.g_bounds _).1)]
      exact Finset.sum_le_sum fun i _ => add_le_add (P.σ.g_bounds _).2 (P.σ.g_bounds _).2
  have b : (A'.hamAt x₁ n).en Φ = (A.ham n).en Φ
      + avg (fun x => (∑ i, (P.σ.g (x₁ - x i) + P.σ.g (x₂ - x i)))
        + (P.σ.gg (x₁ - x₂) - npot P.σ.g A.mol x₁)) Φ.ψ :=
    hen (A.ham n) (A'.hamAt x₁ n) (Adm.ham_nice A _) (Adm.hamAt_nice A' _ _) rfl rfl Φ _
      (fun s => ((hi s).add
        ((hw Φ s).const_mul (P.σ.gg (x₁ - x₂) - npot P.σ.g A.mol x₁))).congr
        (Eventually.of_forall fun x => by
        simp only [Pi.add_apply, add_mul])) fun x => by
        rw [hV2]
        ring
  have c : avg (fun x => (∑ i, (P.σ.g (x₁ - x i) + P.σ.g (x₂ - x i)))
        + (P.σ.gg (x₁ - x₂) - npot P.σ.g A.mol x₁)) Φ.ψ
      = avg (fun y => ∑ i, (P.σ.g (x₁ - y i) + P.σ.g (x₂ - y i))) Φ.ψ
        + (P.σ.gg (x₁ - x₂) - npot P.σ.g A.mol x₁) * Φ.normSq := by
    rw [← hconst]
    unfold avg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_add (hi s) ((hw Φ s).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_mul]
  rw [b, c] at a
  have hstep' := mul_le_mul_of_nonneg_right hstep h0
  have hgg := mul_le_mul_of_nonneg_right (P.σ.gg_bounds (x₁ - x₂)).2 h0
  nlinarith [a, hstep', hgg]

end Results.Wall
