import Results.Wall.Base.Mean
import Results.Wall.Coercive

/-! Package A47: a configuration that is seen in the limit (first part of Lemma 10.1). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- Exactly `m` electrons are in `K`, one of them in each ball `B(x_i, r)`. -/
def evt (K : Set E3) {m : ℕ} (x : Fin m → E3) (r : ℝ) (n : ℕ) : Set (Pos n) :=
  {y | cnt K y = m ∧ ∃ e : Fin m → Fin n, Function.Injective e ∧ ∀ i, y (e i) ∈ Metric.ball (x i) r}

/-- The configuration `x` is seen in the limit along `𝒰`. -/
def Seen {P : Par} (𝒰 : Ultrafilter ℕ) (S : ℕ → Sit P) {m : ℕ} (x : Fin m → E3) : Prop :=
  ∀ r > 0, ∃ p > 0, ∀ᶠ k in 𝒰,
    p ≤ (S k).mean ((evt P.K x r ((S k).n + 2)).indicator fun _ => (1 : ℝ))

/-- Distinct points of `K`, none of them a limiting nucleus. -/
def Admissible {P : Par} (𝒰 : Ultrafilter ℕ) (S : ℕ → Sit P) {m : ℕ} (x : Fin m → E3) : Prop :=
  Function.Injective x ∧ ∀ i, x i ∈ P.K ∧ x i ∉ limNuc 𝒰 fun k => (S k).mol

/-- Two different limiting nuclei are `δ` apart, so there are finitely many in a bounded set. -/
theorem limNuc_finite {P : Par} (𝒰 : Ultrafilter ℕ) (S : ℕ → Sit P) {B : Set E3}
    (hB : Bornology.IsBounded B) : (B ∩ limNuc 𝒰 fun k => (S k).mol).Finite := by
  have δ0 := P.c.δ0
  have sep : ∀ p ∈ limNuc 𝒰 fun k => (S k).mol, ∀ p' ∈ limNuc 𝒰 fun k => (S k).mol,
      dist p p' < P.c.δ → p = p' := by
    intro p hp p' hp' hd
    by_contra hne
    have h1 : 0 < dist p p' := dist_pos.2 hne
    set ε := min ((P.c.δ - dist p p') / 2) (dist p p' / 2) with hε
    have ε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have ε1 : ε ≤ (P.c.δ - dist p p') / 2 := min_le_left _ _
    have ε2 : ε ≤ dist p p' / 2 := min_le_right _ _
    obtain ⟨k, ⟨m, hm⟩, ⟨m', hm'⟩⟩ := ((hp ε ε0).and (hp' ε ε0)).exists
    rw [← dist_eq_norm] at hm hm'
    have hmm : m ≠ m' := by
      intro h
      subst h
      linarith [dist_triangle_left p p' ((S k).mol.pos m)]
    have t1 := dist_triangle4 ((S k).mol.pos m) p p' ((S k).mol.pos m')
    rw [dist_comm p' ((S k).mol.pos m')] at t1
    have := InClass.separated (S k).mem m m' hmm
    rw [← dist_eq_norm] at this
    linarith
  obtain ⟨t, _, ht, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hB.isCompact_closure.totallyBounded.subset subset_closure) (P.c.δ / 2) (by linarith)
  have hfin : ∀ y ∈ t, (Metric.ball y (P.c.δ / 2) ∩ limNuc 𝒰 fun k => (S k).mol).Finite := by
    intro y _
    refine Set.Subsingleton.finite fun p hp p' hp' => sep p hp.2 p' hp'.2 ?_
    have t1 := Metric.mem_ball.1 hp.1
    have t2 := Metric.mem_ball'.1 hp'.1
    linarith [dist_triangle p y p']
  refine (ht.biUnion hfin).subset fun p hp => ?_
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (hcov hp.1)
  exact Set.mem_iUnion₂.2 ⟨y, hy, h, hp.2⟩

namespace BaseAux

/-- The cell is open. -/
theorem isOpen_cell (s : ℝ) (q : E3) : IsOpen (cell s q) := by
  have h : cell s q = ⋂ a : Fin 3, {y : E3 | q a < y a} ∩ {y : E3 | y a < q a + s} := by
    ext y
    simp [cell]
  rw [h]
  refine isOpen_iInter_of_finite fun a => ?_
  have c : Continuous fun y : E3 => y a := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  exact (isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)

/-- The cell of the window lies in a ball of radius `2 s₀`. -/
theorem K_subset (P : Par) : P.K ⊆ Metric.closedBall 0 (2 * P.s₀) := by
  have h0 : (0 : E3) ∈ cell P.s₀ P.q :=
    P.ball (Metric.mem_ball_self (by linarith [P.ρ0]))
  intro y hy
  have hs : 0 ≤ P.s₀ := le_trans zero_le_one P.s1
  have hy' : ∀ a, ‖y a‖ ^ 2 ≤ P.s₀ ^ 2 := by
    intro a
    have a1 := h0 a
    have a2 := hy a
    simp only [PiLp.zero_apply] at a1
    rw [Real.norm_eq_abs, sq_abs]
    exact sq_le_sq' (by linarith [a1.1, a1.2, a2.1, a2.2]) (by linarith [a1.1, a1.2, a2.1, a2.2])
  rw [mem_closedBall_zero_iff]
  refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun a _ => hy' a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg P.s₀]

/-- The events `evt` are measurable. -/
theorem measurableSet_evt {K : Set E3} (hK : MeasurableSet K) {m : ℕ} (x : Fin m → E3) (r : ℝ)
    (n : ℕ) : MeasurableSet (evt K x r n) := by
  have h : evt K x r n = {y : Pos n | cnt K y = m} ∩
      ⋃ e : Fin m → Fin n, ⋃ _ : Function.Injective e, ⋂ i, {y : Pos n | y (e i) ∈
        Metric.ball (x i) r} := by
    ext y
    simp [evt]
  rw [h]
  refine (measurableSet_eq_fun (measurable_cnt hK) measurable_const).inter ?_
  refine MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => ?_
  exact measurable_pi_apply (e i) measurableSet_ball

/-- The set of configurations of the good positions is compact. -/
theorem isCompact_good {m : ℕ} {s η R : ℝ} (lo : Fin 3 → ℝ) (F : Set E3)
    (hbd : ∀ y : E3, (∀ a, lo a + η ≤ y a ∧ y a ≤ lo a + s - η) → ‖y‖ ≤ R) :
    IsCompact {z : Fin m → E3 | (∀ i a, lo a + η ≤ z i a ∧ z i a ≤ lo a + s - η) ∧
      (∀ i, ∀ p ∈ F, η ≤ |z i 0 - p 0|) ∧ (∀ i j, i ≠ j → η ≤ |z i 0 - z j 0|)} := by
  have c : ∀ (i : Fin m) (a : Fin 3), Continuous fun z : Fin m → E3 => z i a := fun i a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (continuous_apply i)
  refine (isCompact_univ_pi fun _ : Fin m => isCompact_closedBall (0 : E3) R).of_isClosed_subset
    ?_ fun z hz i _ => mem_closedBall_zero_iff.2 (hbd _ (hz.1 i))
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun a =>
      (isClosed_le continuous_const (c i a)).inter (isClosed_le (c i a) continuous_const)
  · exact isClosed_iInter fun i => isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((c i 0).sub continuous_const).abs
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((c i 0).sub (c j 0)).abs

/-- With probability bounded below, a fixed number `m` of electrons is in `K`. -/
theorem exists_number {P : Par} (𝒰 : Ultrafilter ℕ) (S : ℕ → Sit P)
    (h : ∀ k, 2 ≤ (S k).mean (cnt P.K)) (hKm : MeasurableSet P.K) {C : ℝ}
    (hC : ∀ k, (S k).mean (fun x => cnt P.K x ^ 2) ≤ C) :
    ∃ m M : ℕ, 2 ≤ m ∧ m ≤ M ∧ ∃ p0 : ℝ, 0 < p0 ∧ ∀ᶠ k in 𝒰,
      p0 ≤ (S k).mean ({x | cnt P.K x = (m : ℝ)}.indicator fun _ => (1 : ℝ)) := by
  classical
  set M : ℕ := ⌈2 * C⌉₊ + 2 with hM
  have M2 : 2 ≤ M := by omega
  have MC : 2 * C ≤ M := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_add_right _ _
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set p0 : ℝ := 1 / (2 * (M : ℝ) ^ 2) with hp0
  have p00 : 0 < p0 := by positivity
  have key : ∀ k, ∃ m ∈ Finset.Icc 2 M,
      p0 ≤ (S k).mean ({x | cnt P.K x = (m : ℝ)}.indicator fun _ => (1 : ℝ)) := by
    intro k
    set ev : ℕ → Set (Pos ((S k).n + 2)) := fun m => {x | cnt P.K x = (m : ℝ)} with hev
    have evm : ∀ m, Bdd ((ev m).indicator fun _ => (1 : ℝ)) := fun m =>
      Bdd.ind (measurableSet_eq_fun (measurable_cnt hKm) measurable_const)
    have bs : Bdd fun x : Pos ((S k).n + 2) =>
        ∑ m ∈ Finset.Icc 2 M, (ev m).indicator (fun _ => (1 : ℝ)) x :=
      Bdd.sum _ fun m _ => evm m
    have b2 : Bdd fun x : Pos ((S k).n + 2) => cnt P.K x ^ 2 := by
      simp only [pow_two]
      exact (bdd_cnt hKm).mul (bdd_cnt hKm)
    have pw : ∀ x : Pos ((S k).n + 2), cnt P.K x
        ≤ (1 + (M : ℝ) * ∑ m ∈ Finset.Icc 2 M, (ev m).indicator (fun _ => (1 : ℝ)) x)
          + (1 / (M : ℝ)) * cnt P.K x ^ 2 := by
      intro x
      set c : ℕ := (Finset.univ.filter fun i => x i ∈ P.K).card with hc
      have ec : cnt P.K x = (c : ℝ) := cnt_eq_card _ _
      have s0 : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc 2 M, (ev m).indicator (fun _ => (1 : ℝ)) x :=
        Finset.sum_nonneg fun m _ => (ind_mem _ _).1
      have t2 : 0 ≤ (1 / (M : ℝ)) * cnt P.K x ^ 2 := by positivity
      have t1 := mul_nonneg M0.le s0
      rcases Nat.lt_or_ge c 2 with h1 | h1
      · have : (c : ℝ) ≤ 1 := by exact_mod_cast (by omega : c ≤ 1)
        linarith
      rcases Nat.lt_or_ge M c with h2 | h2
      · have h3 : (c : ℝ) ≤ (1 / (M : ℝ)) * (c : ℝ) ^ 2 := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ M0, pow_two]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2.le) (Nat.cast_nonneg _)
        rw [← ec] at h3
        linarith
      · have h3 : (1 : ℝ) ≤ ∑ m ∈ Finset.Icc 2 M, (ev m).indicator (fun _ => (1 : ℝ)) x := by
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum
            (f := fun m => (ev m).indicator (fun _ => (1 : ℝ)) x) (fun m _ => (ind_mem _ _).1)
            (Finset.mem_Icc.2 ⟨h1, h2⟩))
          exact (Set.indicator_of_mem (show x ∈ ev c from ec) (fun _ => (1 : ℝ))).symm
        have h4 : (c : ℝ) ≤ M := by exact_mod_cast h2
        have h5 := mul_le_mul_of_nonneg_left h3 M0.le
        linarith
    have m1 := mean_mono (S k) (bdd_cnt hKm)
      (((Bdd.const 1).add ((Bdd.const (M : ℝ)).mul bs)).add ((Bdd.const (1 / (M : ℝ))).mul b2)) pw
    rw [mean_add (S k) ((Bdd.const 1).add ((Bdd.const (M : ℝ)).mul bs))
        ((Bdd.const (1 / (M : ℝ))).mul b2),
      mean_add (S k) (Bdd.const 1) ((Bdd.const (M : ℝ)).mul bs), mean_one, mean_const_mul,
      mean_const_mul, mean_sum (S k) _ fun m _ => evm m] at m1
    have h6 : (1 / (M : ℝ)) * (S k).mean (fun x => cnt P.K x ^ 2) ≤ 1 / 2 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ M0]
      linarith [hC k]
    have h7 : 1 / 2 ≤ (M : ℝ) * ∑ m ∈ Finset.Icc 2 M,
        (S k).mean ((ev m).indicator fun _ => (1 : ℝ)) := by
      linarith [h k]
    have ne : (Finset.Icc 2 M).Nonempty := ⟨2, Finset.mem_Icc.2 ⟨le_rfl, M2⟩⟩
    refine Finset.exists_le_of_sum_le ne (f := fun _ => p0) ?_
    have card : ((Finset.Icc 2 M).card : ℝ) ≤ M := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : M + 1 - 2 ≤ M)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card p00.le).trans ?_
    have e : (M : ℝ) * p0 = 1 / 2 / M := by
      rw [hp0]
      field_simp
    rw [e, div_le_iff₀ M0, mul_comm]
    exact h7
  have ev : ∀ᶠ k in 𝒰, ∃ m ∈ (Finset.Icc 2 M : Set ℕ),
      p0 ≤ (S k).mean ({x | cnt P.K x = (m : ℝ)}.indicator fun _ => (1 : ℝ)) :=
    Eventually.of_forall fun k => by simpa only [Finset.mem_coe] using key k
  obtain ⟨m, hm, hev⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 ev
  rw [Finset.mem_coe, Finset.mem_Icc] at hm
  exact ⟨m, M, hm.1, hm.2, p0, p00, hev⟩

end BaseAux

open BaseAux in
/-- If two electrons are in `K` on average, some configuration of at least two points of `K` is
seen in the limit. -/
theorem exists_seen {P : Par} (𝒰 : Ultrafilter ℕ) (S : ℕ → Sit P)
    (h : ∀ k, 2 ≤ (S k).mean (cnt P.K)) :
    ∃ (m : ℕ) (x : Fin m → E3), 2 ≤ m ∧ Admissible 𝒰 S x ∧ Seen 𝒰 S x := by
  classical
  have hKo : IsOpen P.K := isOpen_cell _ _
  have hKm : MeasurableSet P.K := hKo.measurableSet
  have hDm : MeasurableSet P.D := measurableSet_ball
  have s1 := P.s1
  have KD : P.K ⊆ P.D := (K_subset P).trans
    (Metric.closedBall_subset_ball (by unfold Par.R; linarith))
  obtain ⟨C, hC0, hC⟩ := sit_bounds P
  -- local bounds of each situation
  have loc : ∀ k, ∑ a, kinOn P.D ((S k).ψ a) ≤ C ∧
      ∑ a, avg (fun x => cnt P.D x ^ 2) ((S k).ψ a).ψ ≤ C := by
    intro k
    have h1 := (hC (S k)).1
    rw [Finset.sum_add_distrib] at h1
    have p1 : 0 ≤ ∑ a, kinOn P.D ((S k).ψ a) :=
      Finset.sum_nonneg fun a _ => (local_sums P.D hDm ((S k).ψ a) 0).1
    have p2 : 0 ≤ ∑ a, avg (fun x => cnt P.D x ^ 2) ((S k).ψ a).ψ :=
      Finset.sum_nonneg fun a _ => (local_sums P.D hDm ((S k).ψ a) 0).2.1
    exact ⟨by linarith, by linarith⟩
  have sq : ∀ (n : ℕ) (U : Set E3), MeasurableSet U → Bdd fun x : Pos n => cnt U x ^ 2 := by
    intro n U hU
    simp only [pow_two]
    exact (bdd_cnt hU).mul (bdd_cnt hU)
  have hCK : ∀ k, (S k).mean (fun x => cnt P.K x ^ 2) ≤ C := by
    intro k
    refine (mean_mono (S k) (sq _ _ hKm) (sq _ _ hDm) fun x => ?_).trans (loc k).2
    have c0 : 0 ≤ cnt P.K x := Finset.sum_nonneg fun _ _ => (ind_mem _ _).1
    exact pow_le_pow_left₀ c0 (cnt_mono KD x) 2
  obtain ⟨m, M, hm2, hmM, p0, p00, hp0⟩ := exists_number 𝒰 S h hKm hCK
  -- the finitely many limiting nuclei near `K`
  have hKb : Bornology.IsBounded (closure P.K) :=
    (Metric.isBounded_closedBall.subset (K_subset P)).closure
  set F : Set E3 := closure P.K ∩ limNuc 𝒰 fun k => (S k).mol with hF
  have Ffin : F.Finite := limNuc_finite 𝒰 S hKb
  set T : Finset (Fin 3 × ℝ) := Finset.univ.image (fun a => (a, P.q a))
    ∪ Finset.univ.image (fun a => (a, P.q a + P.s₀))
    ∪ Ffin.toFinset.image (fun p => ((0 : Fin 3), p 0)) with hT
  -- the cut-off
  obtain ⟨χ, Mχ, χs, χ01, χK, χD, Mχ0, χM⟩ := exists_cutoff P.K (r := 2 * P.s₀) (R := P.R)
    (by linarith) (by unfold Par.R; linarith) (K_subset P)
  set C₂ : ℝ := 2 * ((1 + 2 * Mχ ^ 2) * C + 2 * C) with hC₂
  have C₂0 : 0 ≤ C₂ := by
    have : 0 ≤ (1 + 2 * Mχ ^ 2) * C := mul_nonneg (by positivity) hC0
    rw [hC₂]
    linarith
  set A : ℝ := ((T.card : ℝ) + M) * C₂ with hA
  have A0 : 0 ≤ A := mul_nonneg (by positivity) C₂0
  set η : ℝ := p0 / (2 * (A + 1)) with hη
  have η0 : 0 < η := div_pos p00 (by linarith)
  have ηA : A * η ≤ p0 / 2 := by
    have e : p0 / 2 = (A + 1) * η := by
      rw [hη]
      have : A + 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) η0.le
  -- the good positions form a compact set
  set Z : Set (Fin m → E3) := {z | (∀ i a, P.q a + η ≤ z i a ∧ z i a ≤ P.q a + P.s₀ - η) ∧
    (∀ i, ∀ p ∈ F, η ≤ |z i 0 - p 0|) ∧ (∀ i j, i ≠ j → η ≤ |z i 0 - z j 0|)} with hZ
  have ZK : ∀ z ∈ Z, ∀ i, z i ∈ P.K := fun z hz i a =>
    ⟨by linarith [(hz.1 i a).1], by linarith [(hz.1 i a).2]⟩
  have Zc : IsCompact Z := by
    refine isCompact_good (R := 2 * P.s₀) (fun a => P.q a) F fun y hy => ?_
    have yK : y ∈ P.K := fun a => ⟨by linarith [(hy a).1], by linarith [(hy a).2]⟩
    exact mem_closedBall_zero_iff.1 (K_subset P yK)
  have adm : ∀ z ∈ Z, Admissible 𝒰 S z := by
    intro z hz
    refine ⟨fun i j hij => ?_, fun i => ⟨ZK z hz i, fun hl => ?_⟩⟩
    · by_contra hne
      have := hz.2.2 i j hne
      rw [hij, sub_self, abs_zero] at this
      linarith
    · have := hz.2.1 i (z i) ⟨subset_closure (ZK z hz i), hl⟩
      rw [sub_self, abs_zero] at this
      linarith
  by_contra hcon
  have neg : ∀ x ∈ Z, ∃ r > 0, ∀ p > 0, ∀ᶠ k in 𝒰,
      (S k).mean ((evt P.K x r ((S k).n + 2)).indicator fun _ => (1 : ℝ)) < p := by
    intro x hx
    have ns : ¬ Seen 𝒰 S x := fun hs => hcon ⟨m, x, hm2, adm x hx, hs⟩
    unfold Seen at ns
    push Not at ns
    obtain ⟨r, r0, hr⟩ := ns
    exact ⟨r, r0, hr⟩
  choose! r r0 hr using neg
  obtain ⟨t, tZ, tcov⟩ := Zc.elim_nhds_subcover (fun x => Metric.ball x (r x))
    fun x hx => Metric.ball_mem_nhds x (r0 x hx)
  set p : ℝ := p0 / (2 * ((t.card : ℝ) + 1)) with hp
  have pp : 0 < p := div_pos p00 (by positivity)
  have small : ∀ᶠ k in 𝒰, ∀ x ∈ t,
      (S k).mean ((evt P.K x (r x) ((S k).n + 2)).indicator fun _ => (1 : ℝ)) < p :=
    (eventually_all_finset t).2 fun x hx => hr x (tZ x hx) p pp
  obtain ⟨k, hk1, hk2⟩ := (hp0.and small).exists
  set N := (S k).n + 2 with hN
  -- the bad events
  set S1 : Fin 3 × ℝ → Fin N → Set (Pos N) := fun τ i => {x | |x i τ.1 - τ.2| < η} with hS1
  set S2 : Fin N → Fin N → Set (Pos N) := fun i j => {x | |x i 0 - x j 0| < η} with hS2
  set oth : Fin N → Pos N → ℝ := fun i x =>
    ∑ l ∈ Finset.univ.erase i, P.K.indicator (fun _ => (1 : ℝ)) (x l) with hoth
  set G : Fin N → Fin N → Pos N → ℝ := fun i j x =>
    P.K.indicator (fun _ => (1 : ℝ)) (x j) * {x | oth i x ≤ M}.indicator (fun _ => (1 : ℝ)) x
    with hG
  set b1 : Fin 3 × ℝ → Fin N → Pos N → ℝ := fun τ i x =>
    (S1 τ i).indicator (fun _ => (1 : ℝ)) x * P.K.indicator (fun _ => (1 : ℝ)) (x i) with hb1
  set b2 : Fin N → Fin N → Pos N → ℝ := fun i j x =>
    G i j x * (S2 i j).indicator (fun _ => (1 : ℝ)) x * P.K.indicator (fun _ => (1 : ℝ)) (x i)
    with hb2
  have S1m : ∀ τ i, MeasurableSet (S1 τ i) := fun τ i =>
    measurableSet_lt ((measurable_coord i τ.1).sub_const _).norm measurable_const
  have S2m : ∀ i j, MeasurableSet (S2 i j) := fun i j =>
    measurableSet_lt ((measurable_coord i 0).sub (measurable_coord j 0)).norm measurable_const
  have Ki : ∀ i : Fin N, Bdd fun x : Pos N => P.K.indicator (fun _ => (1 : ℝ)) (x i) := by
    intro i
    refine ⟨(measurable_const.indicator hKm).comp (measurable_pi_apply i), 1, fun x => ?_⟩
    rw [abs_of_nonneg (ind_mem P.K _).1]
    exact (ind_mem P.K _).2
  have othm : ∀ i, Measurable (oth i) := fun i =>
    Finset.measurable_sum _ fun l _ =>
      (measurable_const.indicator hKm).comp (measurable_pi_apply l)
  have Gb : ∀ i j, Bdd (G i j) := fun i j =>
    (Ki j).mul (Bdd.ind (measurableSet_le (othm i) measurable_const))
  have b1b : ∀ τ i, Bdd (b1 τ i) := fun τ i => (Bdd.ind (S1m τ i)).mul (Ki i)
  have b2b : ∀ i j, Bdd (b2 i j) := fun i j => ((Gb i j).mul (Bdd.ind (S2m i j))).mul (Ki i)
  have b10 : ∀ τ i x, 0 ≤ b1 τ i x := fun τ i x => mul_nonneg (ind_mem _ _).1 (ind_mem _ _).1
  have G0 : ∀ i j x, 0 ≤ G i j x := fun i j x => mul_nonneg (ind_mem _ _).1 (ind_mem _ _).1
  have G1 : ∀ i j x, G i j x ≤ 1 := fun i j x => by
    refine (mul_le_mul_of_nonneg_right (ind_mem _ _).2 (ind_mem _ _).1).trans ?_
    rw [one_mul]
    exact (ind_mem _ _).2
  have b20 : ∀ i j x, 0 ≤ b2 i j x := fun i j x =>
    mul_nonneg (mul_nonneg (G0 i j x) (ind_mem _ _).1) (ind_mem _ _).1
  -- local quantities of the state
  have Di : ∀ (i : Fin N) (w : Pos N → ℝ), Bdd w →
      Bdd fun x => w x * P.D.indicator (fun _ => (1 : ℝ)) (x i) := by
    intro i w hw
    refine hw.mul ⟨(measurable_const.indicator hDm).comp (measurable_pi_apply i), 1, fun x => ?_⟩
    rw [abs_of_nonneg (ind_mem P.D _).1]
    exact (ind_mem P.D _).2
  have tot : ∀ b : Fin 3,
      (∑ a, ∑ s, ∑ i : Fin N,
          ∫ x, P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖((S k).ψ a).ψ s x‖ ^ 2) ≤ C ∧
      (∑ a, ∑ s, ∑ i : Fin N,
          ∫ x, P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖((S k).ψ a).grad i b s x‖ ^ 2) ≤ C := by
    intro b
    constructor
    · exact (Finset.sum_le_sum fun a _ => (local_sums P.D hDm ((S k).ψ a) b).2.2.1).trans (loc k).2
    · exact (Finset.sum_le_sum fun a _ => (local_sums P.D hDm ((S k).ψ a) b).2.2.2).trans (loc k).1
  -- one electron in a slab
  have one_slab : ∀ τ : Fin 3 × ℝ, ∑ i, (S k).mean (b1 τ i) ≤ C₂ * η := by
    intro τ
    have est : ∀ (a : Fin (S k).r) (s : Spin N) (i : Fin N),
        ∫ x, b1 τ i x * ‖((S k).ψ a).ψ s x‖ ^ 2
          ≤ 2 * η * ((1 + 2 * Mχ ^ 2)
              * (∫ x, P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖((S k).ψ a).ψ s x‖ ^ 2)
            + 2 * ∫ x, P.D.indicator (fun _ => (1 : ℝ)) (x i)
              * ‖((S k).ψ a).grad i τ.1 s x‖ ^ 2) := by
      intro a s i
      have e := slab_state ((S k).ψ a) s i τ.1 P.K P.D hKm hDm χ Mχ χs χ01 χK χD χM
        (fun _ => τ.2) (fun _ => 1) measurable_const measurable_const (fun _ => zero_le_one)
        (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) η0.le
      simp only [one_mul] at e
      exact e
    have sw : ∑ i, (S k).mean (b1 τ i)
        = ∑ a, ∑ s, ∑ i, ∫ x, b1 τ i x * ‖((S k).ψ a).ψ s x‖ ^ 2 := by
      unfold Sit.mean avg
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [sw]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum fun i _ => est a s i).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have e : C₂ * η = 2 * η * ((1 + 2 * Mχ ^ 2) * C + 2 * C) := by
      rw [hC₂]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith)
    · exact mul_le_mul_of_nonneg_left (tot 0).1 (by positivity)
    · exact mul_le_mul_of_nonneg_left (tot τ.1).2 zero_le_two
  -- two electrons close to each other
  have pair : ∑ i, ∑ j ∈ Finset.univ.erase i, (S k).mean (b2 i j) ≤ M * (C₂ * η) := by
    have Gsum : ∀ (i : Fin N) (x : Pos N), ∑ j ∈ Finset.univ.erase i, G i j x ≤ M := by
      intro i x
      simp only [hG]
      rw [← Finset.sum_mul]
      change oth i x * _ ≤ _
      by_cases hx : oth i x ≤ M
      · rw [Set.indicator_of_mem (show x ∈ {x | oth i x ≤ (M : ℝ)} from hx), mul_one]
        exact hx
      · rw [Set.indicator_of_notMem (show x ∉ {x | oth i x ≤ (M : ℝ)} from hx), mul_zero]
        exact Nat.cast_nonneg _
    have inv : ∀ (i j : Fin N), j ≠ i → ∀ (x : Pos N) (t : ℝ),
        G i j (x + t • dirv i 0) = G i j x := by
      intro i j hji x t
      have e : oth i (x + t • dirv i 0) = oth i x := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [add_dirv_ne (Finset.ne_of_mem_erase hl)]
      simp only [hG]
      rw [add_dirv_ne hji]
      congr 1
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, e]
    have gs : ∀ (i : Fin N) (u : Pos N → ℂ), MemLp u 2 volume →
        ∑ j ∈ Finset.univ.erase i,
            ∫ x, G i j x * P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖u x‖ ^ 2
          ≤ M * ∫ x, P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖u x‖ ^ 2 := by
      intro i u hu
      have i1 : ∀ j, Integrable
          (fun x => G i j x * P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖u x‖ ^ 2) :=
        fun j => (Di i _ (Gb i j)).integrable hu
      have i2 : Integrable (fun x => P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖u x‖ ^ 2) := by
        have := (Di i _ (Bdd.const 1)).integrable hu
        simpa only [one_mul] using this
      rw [← integral_finsetSum _ fun j _ => i1 j, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun j _ => i1 j) (i2.const_mul _) fun x => ?_
      simp only
      rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Gsum i x)
        (mul_nonneg (ind_mem _ _).1 (sq_nonneg _))
    have est : ∀ (a : Fin (S k).r) (s : Spin N) (i : Fin N),
        ∑ j ∈ Finset.univ.erase i, ∫ x, b2 i j x * ‖((S k).ψ a).ψ s x‖ ^ 2
          ≤ M * (2 * η * ((1 + 2 * Mχ ^ 2)
              * (∫ x, P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖((S k).ψ a).ψ s x‖ ^ 2)
            + 2 * ∫ x, P.D.indicator (fun _ => (1 : ℝ)) (x i)
              * ‖((S k).ψ a).grad i 0 s x‖ ^ 2)) := by
      intro a s i
      have e : ∀ j ∈ Finset.univ.erase i, ∫ x, b2 i j x * ‖((S k).ψ a).ψ s x‖ ^ 2
          ≤ 2 * η * ((1 + 2 * Mχ ^ 2)
              * (∫ x, G i j x * P.D.indicator (fun _ => (1 : ℝ)) (x i) * ‖((S k).ψ a).ψ s x‖ ^ 2)
            + 2 * ∫ x, G i j x * P.D.indicator (fun _ => (1 : ℝ)) (x i)
              * ‖((S k).ψ a).grad i 0 s x‖ ^ 2) := by
        intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        exact slab_state ((S k).ψ a) s i 0 P.K P.D hKm hDm χ Mχ χs χ01 χK χD χM
          (fun x => x j 0) (G i j) (measurable_coord j 0) (Gb i j).1 (G0 i j) (G1 i j)
          (fun x t => by simp only [add_dirv_ne hji]) (inv i j hji) η0.le
      refine (Finset.sum_le_sum e).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have g1 := gs i _ (((S k).ψ a).ψ_memLp s)
      have g2 := gs i _ (((S k).ψ a).grad_memLp i 0 s)
      have c1 : 0 ≤ 1 + 2 * Mχ ^ 2 := by positivity
      refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left g1 c1)
        (mul_le_mul_of_nonneg_left g2 zero_le_two)) (by linarith)).trans (le_of_eq ?_)
      ring
    have sw : ∑ i, ∑ j ∈ Finset.univ.erase i, (S k).mean (b2 i j)
        = ∑ a, ∑ s, ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ x, b2 i j x * ‖((S k).ψ a).ψ s x‖ ^ 2 := by
      unfold Sit.mean avg
      symm
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    rw [sw]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum fun i _ => est a s i).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have e : C₂ * η = 2 * η * ((1 + 2 * Mχ ^ 2) * C + 2 * C) := by
      rw [hC₂]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith))
      (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (tot 0).1 (by positivity)
    · exact mul_le_mul_of_nonneg_left (tot 0).2 zero_le_two
  -- covering
  set bad : Pos N → ℝ := fun x =>
    (∑ τ ∈ T, ∑ i, b1 τ i x) + ∑ i, ∑ j ∈ Finset.univ.erase i, b2 i j x with hbad
  set E : (Fin m → E3) → Set (Pos N) := fun z => evt P.K z (r z) N with hE
  have cover : ∀ y : Pos N, {x : Pos N | cnt P.K x = (m : ℝ)}.indicator (fun _ => (1 : ℝ)) y
      ≤ (∑ z ∈ t, (E z).indicator (fun _ => (1 : ℝ)) y) + bad y := by
    intro y
    have n1 : 0 ≤ ∑ z ∈ t, (E z).indicator (fun _ => (1 : ℝ)) y :=
      Finset.sum_nonneg fun z _ => (ind_mem _ _).1
    have n2 : 0 ≤ ∑ τ ∈ T, ∑ i, b1 τ i y :=
      Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => b10 τ i y
    have n3 : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, b2 i j y :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => b20 i j y
    by_cases hc : cnt P.K y = (m : ℝ)
    swap
    · rw [Set.indicator_of_notMem (show y ∉ {x : Pos N | cnt P.K x = (m : ℝ)} from hc)]
      simp only [hbad]
      linarith
    rw [Set.indicator_of_mem (show y ∈ {x : Pos N | cnt P.K x = (m : ℝ)} from hc)]
    by_cases g1 : ∀ τ ∈ T, ∀ i, y i ∈ P.K → η ≤ |y i τ.1 - τ.2|
    swap
    · push Not at g1
      obtain ⟨τ, hτ, i, hi, hlt⟩ := g1
      have e : b1 τ i y = 1 := by
        simp only [hb1]
        rw [Set.indicator_of_mem (show y ∈ S1 τ i from hlt), Set.indicator_of_mem hi, mul_one]
      have : 1 ≤ ∑ τ ∈ T, ∑ i, b1 τ i y := by
        rw [← e]
        refine (Finset.single_le_sum (f := fun i => b1 τ i y) (fun i _ => b10 τ i y)
          (Finset.mem_univ i)).trans ?_
        exact Finset.single_le_sum (f := fun τ => ∑ i, b1 τ i y)
          (fun τ _ => Finset.sum_nonneg fun i _ => b10 τ i y) hτ
      simp only [hbad]
      linarith
    by_cases g2 : ∀ i j : Fin N, i ≠ j → y i ∈ P.K → y j ∈ P.K → η ≤ |y i 0 - y j 0|
    swap
    · push Not at g2
      obtain ⟨i, j, hij, hi, hj, hlt⟩ := g2
      have o : oth i y ≤ M := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun l _ _ => (ind_mem _ _).1).trans ?_
        change cnt P.K y ≤ _
        rw [hc]
        exact_mod_cast hmM
      have e : b2 i j y = 1 := by
        simp only [hb2, hG]
        rw [Set.indicator_of_mem (show y ∈ S2 i j from hlt), Set.indicator_of_mem hi,
          Set.indicator_of_mem hj, Set.indicator_of_mem (show y ∈ {x | oth i x ≤ (M : ℝ)} from o)]
        norm_num
      have : 1 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, b2 i j y := by
        rw [← e]
        refine (Finset.single_le_sum (f := fun j => b2 i j y) (fun j _ => b20 i j y)
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)).trans ?_
        exact Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.erase i, b2 i j y)
          (fun i _ => Finset.sum_nonneg fun j _ => b20 i j y) (Finset.mem_univ i)
      simp only [hbad]
      linarith
    -- a good configuration lies in one of the finitely many events
    set I : Finset (Fin N) := Finset.univ.filter fun i => y i ∈ P.K with hI
    have Ic : I.card = m := by
      have := (cnt_eq_card P.K y).symm.trans hc
      exact_mod_cast this
    set e : Fin m → Fin N := fun i => I.orderEmbOfFin Ic i with he
    have einj : Function.Injective e := (I.orderEmbOfFin Ic).injective
    have eK : ∀ i, y (e i) ∈ P.K := fun i =>
      (Finset.mem_filter.1 (I.orderEmbOfFin_mem Ic i)).2
    have zZ : (fun i => y (e i)) ∈ Z := by
      refine ⟨fun i a => ?_, fun i p hp => ?_, fun i j hij => g2 _ _ (einj.ne hij) (eK i) (eK j)⟩
      · have l := g1 (a, P.q a) (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ a)))) (e i) (eK i)
        have u := g1 (a, P.q a + P.s₀) (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ a)))) (e i) (eK i)
        have b := eK i a
        rw [abs_of_nonneg (by linarith [b.1])] at l
        rw [abs_of_nonpos (by linarith [b.2])] at u
        exact ⟨by linarith, by linarith⟩
      · exact g1 (0, p 0) (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Ffin.mem_toFinset.2 hp))) (e i) (eK i)
    obtain ⟨z, hz, hball⟩ := Set.mem_iUnion₂.1 (tcov zZ)
    have yE : y ∈ E z := by
      refine ⟨hc, e, einj, fun i => ?_⟩
      have := (dist_le_pi_dist (fun i => y (e i)) z i).trans_lt (Metric.mem_ball.1 hball)
      exact Metric.mem_ball.2 this
    have : 1 ≤ ∑ z ∈ t, (E z).indicator (fun _ => (1 : ℝ)) y := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun z => (E z).indicator (fun _ => (1 : ℝ)) y) (fun z _ => (ind_mem _ _).1) hz)
      exact (Set.indicator_of_mem yE (fun _ => (1 : ℝ))).symm
    simp only [hbad]
    linarith
  -- conclusion
  have Eb : ∀ z, Bdd ((E z).indicator fun _ => (1 : ℝ)) := fun z =>
    Bdd.ind (measurableSet_evt hKm _ _ _)
  have B1 : Bdd fun x => ∑ τ ∈ T, ∑ i, b1 τ i x :=
    Bdd.sum _ fun τ _ => Bdd.sum _ fun i _ => b1b τ i
  have B2 : Bdd fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, b2 i j x :=
    Bdd.sum _ fun i _ => Bdd.sum _ fun j _ => b2b i j
  have BE : Bdd fun x => ∑ z ∈ t, (E z).indicator (fun _ => (1 : ℝ)) x :=
    Bdd.sum _ fun z _ => Eb z
  have mb : (S k).mean bad ≤ A * η := by
    simp only [hbad]
    rw [mean_add (S k) B1 B2, mean_sum (S k) T fun τ _ => Bdd.sum _ fun i _ => b1b τ i,
      mean_sum (S k) Finset.univ fun i _ => Bdd.sum _ fun j _ => b2b i j]
    have e1 : ∑ τ ∈ T, (S k).mean (fun x => ∑ i, b1 τ i x) ≤ T.card * (C₂ * η) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul T _ _ fun τ _ => ?_
      rw [mean_sum (S k) Finset.univ fun i _ => b1b τ i]
      exact one_slab τ
    have e2 : ∑ i, (S k).mean (fun x => ∑ j ∈ Finset.univ.erase i, b2 i j x) ≤ M * (C₂ * η) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) pair
      exact mean_sum (S k) _ fun j _ => b2b i j
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    rw [hA]
    ring
  have mc := mean_mono (S k) (Bdd.ind (measurableSet_eq_fun (measurable_cnt hKm)
    measurable_const)) (BE.add (B1.add B2)) cover
  rw [mean_add (S k) BE (show Bdd bad from B1.add B2), mean_sum (S k) t fun z _ => Eb z] at mc
  have se : ∑ z ∈ t, (S k).mean ((E z).indicator fun _ => (1 : ℝ)) ≤ t.card * p := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul t _ _ fun z hz => (hk2 z hz).le
  have tp : (t.card : ℝ) * p < p0 / 2 := by
    have e : p0 / 2 = ((t.card : ℝ) + 1) * p := by
      rw [hp]
      field_simp
    rw [e]
    exact mul_lt_mul_of_pos_right (by linarith) pp
  linarith

end Results.Wall
