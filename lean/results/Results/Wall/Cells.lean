import Results.Wall.Cells.Count
import Results.Wall.Near

/-! Package A12: cells, windows, sites. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace CellsAux

/-! ### Averages over a list of states -/

/-- The average of `F` over a list of states. -/
def lav {N r : ℕ} (ψ : Fin r → H1State N) (F : Pos N → ℝ) : ℝ := ∑ a, avg F (ψ a).ψ

/-- `F |ψ|²` is integrable for every state of the list. -/
def Good {N r : ℕ} (ψ : Fin r → H1State N) (F : Pos N → ℝ) : Prop :=
  ∀ a s, Integrable fun x => F x * ‖(ψ a).ψ s x‖ ^ 2

variable {N r : ℕ} {ψ : Fin r → H1State N} {F G : Pos N → ℝ}

/-- Bounded measurable functions are good. -/
theorem Good.of_bdd (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) : Good ψ F :=
  fun a s => NearAux.integrable_weight (ψ a) s hF hB

/-- Sums of good functions are good. -/
theorem Good.add (hF : Good ψ F) (hG : Good ψ G) : Good ψ fun x => F x + G x := by
  intro a s
  refine ((hF a s).add (hG a s)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, add_mul]

/-- Multiples of good functions are good. -/
theorem Good.const_mul (hF : Good ψ F) (c : ℝ) : Good ψ fun x => c * F x := by
  intro a s
  refine ((hF a s).const_mul c).congr (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc]

/-- Finite sums of good functions are good. -/
theorem Good.sum {ι : Type*} (S : Finset ι) {f : ι → Pos N → ℝ} (h : ∀ i ∈ S, Good ψ (f i)) :
    Good ψ fun x => ∑ i ∈ S, f i x := by
  intro a s
  refine (integrable_finsetSum S fun i hi => h i hi a s).congr (Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_mul]

/-- The average is monotone. -/
theorem lav_mono (hF : Good ψ F) (hG : Good ψ G) (h : ∀ᵐ x : Pos N, F x ≤ G x) :
    lav ψ F ≤ lav ψ G := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ => ?_
  refine integral_mono_ae (hF a s) (hG a s) ?_
  filter_upwards [h] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- The average is additive. -/
theorem lav_add (hF : Good ψ F) (hG : Good ψ G) :
    lav ψ (fun x => F x + G x) = lav ψ F + lav ψ G := by
  unfold lav avg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (hF a s) (hG a s)]
  simp only [add_mul]

/-- The average commutes with multiplication by a number. -/
theorem lav_const_mul (c : ℝ) : lav ψ (fun x => c * F x) = c * lav ψ F := by
  unfold lav avg
  simp only [Finset.mul_sum, mul_assoc, integral_const_mul]

/-- The average commutes with finite sums. -/
theorem lav_sum {ι : Type*} (S : Finset ι) {f : ι → Pos N → ℝ} (h : ∀ i ∈ S, Good ψ (f i)) :
    lav ψ (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, lav ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lav, avg]
  | insert i S hi ih =>
    have hS : ∀ j ∈ S, Good ψ (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [lav_add (h i (Finset.mem_insert_self _ _)) (Good.sum S hS), ih hS]

/-- The average of a constant, for a normalised list. -/
theorem lav_const (h : ∑ a, (ψ a).normSq = 1) (c : ℝ) : lav ψ (fun _ => c) = c := by
  have e : ∀ a, avg (fun _ => c) (ψ a).ψ = c * (ψ a).normSq := fun a => by
    unfold avg H1State.normSq
    simp only [integral_const_mul, Finset.mul_sum]
  unfold lav
  simp_rw [e]
  rw [← Finset.mul_sum, h, mul_one]

/-- The square of the mean is at most the mean of the square. -/
theorem sq_lav_le (h : ∑ a, (ψ a).normSq = 1) (hF : Good ψ F) (hF2 : Good ψ fun x => F x ^ 2) :
    lav ψ F ^ 2 ≤ lav ψ fun x => F x ^ 2 := by
  set m := lav ψ F with hm
  have hc : ∀ c : ℝ, Good ψ fun _ => c := fun c =>
    Good.of_bdd measurable_const (B := |c|) fun _ => le_rfl
  have h0 : lav ψ (fun _ => (0 : ℝ)) ≤ lav ψ fun x => F x ^ 2 + ((-(2 * m)) * F x + m ^ 2) := by
    refine lav_mono (hc 0) (hF2.add ((hF.const_mul _).add (hc _)))
      (Eventually.of_forall fun x => ?_)
    nlinarith [sq_nonneg (F x - m)]
  rw [lav_const h, lav_add hF2 ((hF.const_mul _).add (hc _)), lav_add (hF.const_mul _) (hc _),
    lav_const_mul, lav_const h, ← hm] at h0
  nlinarith [h0]

/-! ### Numbers of electrons -/

/-- Numbers of electrons in measurable sets are good. -/
theorem good_cnt {U : Set E3} (hU : MeasurableSet U) : Good ψ (cnt U) :=
  Good.of_bdd (NearAux.measurable_cnt' hU N) (NearAux.abs_cnt_le U)

/-- Their squares are good. -/
theorem good_cnt_sq {U : Set E3} (hU : MeasurableSet U) : Good ψ fun x => cnt U x ^ 2 := by
  refine Good.of_bdd ((NearAux.measurable_cnt' hU N).pow_const 2) (B := (N : ℝ) ^ 2) fun x => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (NearAux.abs_cnt_le U x) 2

/-- `𝕍°` is good. -/
theorem good_vshort (σ : Smear) : Good ψ (vshort σ) :=
  fun a s => integrable_vshort σ (ψ a) s

/-- The bound on the mean of `𝕍°` from stability. -/
theorem lav_vshort_le (σ : Smear) (mol : Molecule) {C : ℝ} (hC : 0 ≤ C)
    (hst : ∀ Φ : H1State N, Φ.kinetic + avg (vshort σ) Φ.ψ + avg (dd σ mol) Φ.ψ
      ≤ C * (energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq + N * Φ.normSq))
    (h1 : ∑ a, (ψ a).normSq = 1)
    (h2 : ∑ a, (energy (1 / 2) 1 mol (ψ a) - E_hartree N mol * (ψ a).normSq) ≤ N) :
    lav ψ (vshort σ) ≤ C * (2 * N) := by
  have h : ∀ a, avg (vshort σ) (ψ a).ψ ≤ C * ((energy (1 / 2) 1 mol (ψ a)
      - E_hartree N mol * (ψ a).normSq) + N * (ψ a).normSq) := by
    intro a
    have hk := NearAux.kinetic_nonneg' (ψ a)
    have hd : 0 ≤ avg (dd σ mol) (ψ a).ψ :=
      Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
        mul_nonneg (dd_nonneg σ mol x) (sq_nonneg _)
    have := hst (ψ a)
    linarith
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  exact mul_le_mul_of_nonneg_left (by linarith) hC

end CellsAux

/-- The outcome of Sections 2 and 4.1 for a class. `qs` is the finite set of possible corners of a
cell, seen from its window. -/
structure CellData (c : Cls) where
  ρ : ℝ
  s₀ : ℝ
  qs : Finset E3
  c₁ : ℝ
  C₀ : ℝ
  N₁ : ℕ
  ρ0 : 0 < ρ
  ρ1 : ρ < 1 / 20
  s1 : 1 ≤ s₀
  c₁0 : 0 < c₁
  C₀1 : 1 ≤ C₀
  ball : ∀ q ∈ qs, Metric.ball 0 (10 * ρ) ⊆ cell s₀ q
  sites : ∀ (N : ℕ) (mol : Molecule), N₁ ≤ N → c.Mem N mol →
    ∃ (m : ℕ) (p q : Fin m → E3), (m : ℝ) ≤ C₀ * N ∧ (∀ j, q j ∈ qs) ∧
      (∀ i j, i ≠ j → Disjoint {y | y - p i ∈ cell s₀ (q i)} {y | y - p j ∈ cell s₀ (q j)}) ∧
      (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) ∧
      (∀ j l, 10 * ρ ≤ ‖mol.pos l - p j‖) ∧
      ∀ (r : ℕ) (ψ : Fin r → H1State N), ∑ a, (ψ a).normSq = 1 →
        ∑ a, (energy (1 / 2) 1 mol (ψ a) - E_hartree N mol * (ψ a).normSq) ≤ N →
          c₁ * N ≤ {j | 2 ≤ ∑ a, avg (cnt {y | y - p j ∈ cell s₀ (q j)}) (ψ a).ψ}.ncard

/-- The cells, windows and sites of Sections 2 and 4.1 exist for every class. -/
theorem exists_cellData (c : Cls) : Nonempty (CellData c) := by
  classical
  obtain ⟨R, hR1, N₀, hnear⟩ := near c (1 / 4) (by norm_num)
  obtain ⟨σ, hση⟩ := exists_smear (η := c.δ / 16)
    (by have := c.δ0; positivity) (by have := c.δ1; linarith)
  obtain ⟨Cs, hCs, hst⟩ := stability c σ hση.le
  set s : ℝ := max R (8192 * c.L) with hsdef
  have hsR : R ≤ s := le_max_left _ _
  have hsL : 8192 * c.L ≤ s := le_max_right _ _
  have hs1 : 1 ≤ s := hR1.trans hsR
  have hs0 : 0 < s := by linarith
  obtain ⟨Cc, hCc, hcount⟩ := CellsAux.count_sq_cells σ hs0
  set M : ℕ := (CellsAux.labs s (c.δ / 4)).card + 1 with hM
  set C₃ : ℝ := Cc * (2 * Cs + 1) + 1 with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨{
    ρ := CellsAux.rho M
    s₀ := s
    qs := (Finset.range M).image (CellsAux.qpt s M)
    c₁ := 1 / (9 * C₃)
    C₀ := 513
    N₁ := max N₀ 6144
    ρ0 := CellsAux.rho_pos M
    ρ1 := CellsAux.rho_lt M
    s1 := hs1
    c₁0 := by positivity
    C₀1 := by norm_num
    ball := ?_
    sites := ?_ }⟩
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact CellsAux.ball_subset_cell hs1 (Finset.mem_range.1 ht)
  intro N mol hN hmem
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN6 : 6144 ≤ N := le_trans (le_max_right _ _) hN
  have hN6' : (6144 : ℝ) ≤ N := by exact_mod_cast hN6
  obtain ⟨D, hDc, hDne, hcov, hfar⟩ := hnear N mol hN0 hmem
  obtain ⟨F, hFcard, hDF⟩ := hcov s hs1
  set S : Finset (Fin 3 → ℤ) := (F.biUnion (CellsAux.box s)).filter
    (fun k => ∃ y ∈ CellsAux.K s k, Metric.infDist y D ≤ R) with hS
  have hScard : (S.card : ℝ) ≤ N / 8 + 512 := by
    have h1 : S.card ≤ F.card * 512 := by
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
      exact fun z _ => (CellsAux.card_box s z).le
    have h2 : (S.card : ℝ) ≤ F.card * 512 := by exact_mod_cast h1
    have h3 : 2 * c.L * N / s ≤ N / 4096 := by
      rw [div_le_iff₀ hs0]
      have := mul_le_mul_of_nonneg_left hsL (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      linarith
    linarith
  have hfree : ∀ k, ∃ t < M, ∀ l, 10 * CellsAux.rho M
      ≤ ‖mol.pos l - (CellsAux.gridPt s k - CellsAux.qpt s M t)‖ := fun k =>
    CellsAux.exists_free hs1 c.δ0 mol hmem.separated k (Nat.lt_succ_self _)
  choose τ hτM hτ using hfree
  set e := S.equivFin with he
  set k : Fin S.card → (Fin 3 → ℤ) := fun j => (e.symm j).1 with hk
  have hkinj : Function.Injective k := fun i j h => e.symm.injective (Subtype.ext h)
  set q : Fin S.card → E3 := fun j => CellsAux.qpt s M (τ (k j)) with hq
  set p : Fin S.card → E3 := fun j => CellsAux.gridPt s (k j) - q j with hp
  have hcell : ∀ j, {y : E3 | y - p j ∈ cell s (q j)} = CellsAux.K s (k j) := fun j =>
    CellsAux.shift_cell s (k j) (q j)
  refine ⟨S.card, p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · exact fun j => Finset.mem_image.2 ⟨τ (k j), Finset.mem_range.2 (hτM _), rfl⟩
  · intro i j hij
    rw [hcell, hcell]
    exact CellsAux.disjoint_K hs0 (hkinj.ne hij)
  · intro i j hij
    have hsub : ∀ j, Metric.ball (p j) (10 * CellsAux.rho M) ⊆ CellsAux.K s (k j) := fun j =>
      CellsAux.ball_subset_K (CellsAux.ball_subset_cell hs1 (hτM _))
    have h10 : 0 < 10 * CellsAux.rho M := by have := CellsAux.rho_pos M; positivity
    have hd := (disjoint_ball_ball_iff h10 h10).1
      ((CellsAux.disjoint_K hs0 (hkinj.ne hij)).mono (hsub i) (hsub j))
    rw [dist_eq_norm] at hd
    linarith
  · exact fun j l => hτ (k j) l
  intro r ψ h1 h2
  simp only [hcell]
  set n : (Fin 3 → ℤ) → ℝ := fun κ => CellsAux.lav ψ (cnt (CellsAux.K s κ)) with hn
  have hfar' : CellsAux.lav ψ (cnt {x | R < Metric.infDist x D}) ≤ 1 / 4 * N := hfar r ψ h1 h2
  have hfm : MeasurableSet {x : E3 | R < Metric.infDist x D} :=
    measurableSet_lt measurable_const (Metric.continuous_infDist_pt D).measurable
  have hgK : ∀ κ, CellsAux.Good ψ (cnt (CellsAux.K s κ)) := fun κ =>
    CellsAux.good_cnt (CellsAux.measurableSet_K s κ)
  have hgK2 : ∀ κ, CellsAux.Good ψ fun x => cnt (CellsAux.K s κ) x ^ 2 := fun κ =>
    CellsAux.good_cnt_sq (CellsAux.measurableSet_K s κ)
  -- every electron is far from the graph or in a cell of `S`
  have hpt : ∀ᵐ x : Pos N, (N : ℝ) ≤ cnt {x | R < Metric.infDist x D} x
      + ∑ κ ∈ S, cnt (CellsAux.K s κ) x := by
    filter_upwards [CellsAux.ae_forall_exists_K hs0 N] with x hx
    have hsum : ∑ κ ∈ S, cnt (CellsAux.K s κ) x
        = ∑ i, ∑ κ ∈ S, (CellsAux.K s κ).indicator (fun _ => (1 : ℝ)) (x i) := by
      unfold cnt
      exact Finset.sum_comm
    rw [hsum]
    unfold cnt
    rw [← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (by simp : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ)))
      (Finset.sum_le_sum fun i _ => ?_)
    have h0 : ∀ κ ∈ S, 0 ≤ (CellsAux.K s κ).indicator (fun _ => (1 : ℝ)) (x i) := fun κ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hf : R < Metric.infDist (x i) D
    · have : x i ∈ {x : E3 | R < Metric.infDist x D} := hf
      rw [Set.indicator_of_mem this]
      have := Finset.sum_nonneg h0
      linarith
    · have hnot : x i ∉ {x : E3 | R < Metric.infDist x D} := hf
      rw [Set.indicator_of_notMem hnot, zero_add]
      obtain ⟨κ, hκ⟩ := hx i
      have hd : Metric.infDist (x i) D ≤ R := not_lt.1 hf
      have hκS : κ ∈ S := by
        refine Finset.mem_filter.2 ⟨?_, x i, hκ, hd⟩
        obtain ⟨d, hdD, hdd⟩ := hDc.exists_infDist_eq_dist hDne (x i)
        obtain ⟨z, hz, hdz⟩ := Set.mem_iUnion₂.1 (hDF hdD)
        refine Finset.mem_biUnion.2 ⟨z, hz, CellsAux.mem_box hs0 hκ ?_⟩
        have h3 := dist_triangle (x i) d z
        rw [Metric.mem_closedBall] at hdz
        linarith
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 hκS)
      rw [Set.indicator_of_mem hκ]
  have htotal : (N : ℝ) ≤ 1 / 4 * N + ∑ κ ∈ S, n κ := by
    have hgc : CellsAux.Good ψ fun _ => (N : ℝ) :=
      CellsAux.Good.of_bdd measurable_const (B := |(N : ℝ)|) fun _ => le_rfl
    have hgs : CellsAux.Good ψ fun x => ∑ κ ∈ S, cnt (CellsAux.K s κ) x :=
      CellsAux.Good.sum S fun κ _ => hgK κ
    have h := CellsAux.lav_mono hgc ((CellsAux.good_cnt hfm).add hgs) hpt
    rw [CellsAux.lav_const h1, CellsAux.lav_add (CellsAux.good_cnt hfm) hgs,
      CellsAux.lav_sum S fun κ _ => hgK κ] at h
    exact h.trans (add_le_add hfar' le_rfl)
  -- the sum of the squares of the means
  have hsq : ∑ κ ∈ S, n κ ^ 2 ≤ C₃ * N := by
    have hgv : CellsAux.Good ψ fun x => Cc * (vshort σ x + N) :=
      ((CellsAux.good_vshort σ).add
        (CellsAux.Good.of_bdd measurable_const (B := |(N : ℝ)|) fun _ => le_rfl)).const_mul Cc
    have hgs : CellsAux.Good ψ fun x => ∑ κ ∈ S, cnt (CellsAux.K s κ) x ^ 2 :=
      CellsAux.Good.sum S fun κ _ => hgK2 κ
    have h := CellsAux.lav_mono (ψ := ψ) hgs hgv (by
      filter_upwards [D69N.M5.ae_injective N] with x hx
      exact hcount N x hx S)
    have hgN : CellsAux.Good ψ fun _ => (N : ℝ) :=
      CellsAux.Good.of_bdd measurable_const (B := |(N : ℝ)|) fun _ => le_rfl
    rw [CellsAux.lav_sum S fun κ _ => hgK2 κ, CellsAux.lav_const_mul,
      CellsAux.lav_add (CellsAux.good_vshort σ) hgN, CellsAux.lav_const h1] at h
    have hv := CellsAux.lav_vshort_le σ mol hCs
      (fun Φ => ((hst N mol (by omega) hmem).2 Φ).1) h1 h2
    have h3 : ∑ κ ∈ S, n κ ^ 2
        ≤ ∑ κ ∈ S, CellsAux.lav ψ (fun x => cnt (CellsAux.K s κ) x ^ 2) :=
      Finset.sum_le_sum fun κ _ => CellsAux.sq_lav_le h1 (hgK κ) (hgK2 κ)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hv (le_refl (N : ℝ))) hCc
    have h5 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [hC₃]
    linarith
  -- the cells with mean number at least two
  set T := S.filter (fun κ => 2 ≤ n κ) with hT
  have hgood : (N : ℝ) / 3 ≤ ∑ κ ∈ T, n κ := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun κ => 2 ≤ n κ) n
    have hbad : ∑ κ ∈ S with ¬2 ≤ n κ, n κ ≤ 2 * S.card := by
      have h6 := Finset.sum_le_card_nsmul (S.filter fun κ => ¬2 ≤ n κ) n 2
        fun κ hκ => (not_le.1 (Finset.mem_filter.1 hκ).2).le
      rw [nsmul_eq_mul] at h6
      have h7 : ((S.filter fun κ => ¬2 ≤ n κ).card : ℝ) ≤ S.card := by
        exact_mod_cast Finset.card_filter_le _ _
      linarith
    rw [← hT] at hsplit
    linarith
  have hcs : (∑ κ ∈ T, n κ) ^ 2 ≤ T.card * (C₃ * N) :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun κ _ _ => sq_nonneg (n κ)).trans hsq) (Nat.cast_nonneg _))
  have hTle : (N : ℝ) / (9 * C₃) ≤ T.card := by
    have hN' : (0 : ℝ) < N := by linarith
    have h8 := (pow_le_pow_left₀ (by positivity) hgood 2).trans hcs
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hN'
    linarith
  have hncard : {j : Fin S.card | 2 ≤ ∑ a, avg (cnt (CellsAux.K s (k j))) (ψ a).ψ}.ncard
      = T.card := by
    have himg : k '' {j | 2 ≤ n (k j)} = (T : Set (Fin 3 → ℤ)) := by
      ext κ
      simp only [Set.mem_image, Set.mem_ofPred_eq, hT, Finset.coe_filter]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨(e.symm j).2, hj⟩
      · rintro ⟨hκ, h2κ⟩
        have hkj : k (e ⟨κ, hκ⟩) = κ := by simp [hk]
        exact ⟨e ⟨κ, hκ⟩, by rw [hkj]; exact h2κ, hkj⟩
    change {j | 2 ≤ n (k j)}.ncard = T.card
    rw [← Set.ncard_image_of_injective _ hkinj, himg, Set.ncard_coe_finset]
  rw [hncard, one_div_mul_eq_div]
  exact hTle

end Results.Wall
