import Results.Wall.Defs
import Results.Wall.Smear
import D69N.Route.BranchInequalityAuxMean

/-! Package A8: squares of occupation numbers. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace CountsAux

/-- The short kernel is nonnegative away from the origin. -/
theorem g0_nonneg (σ : Smear) {y : E3} (hy : y ≠ 0) : 0 ≤ σ.g0 y := by
  have h := σ.g_le hy
  unfold cou at h
  unfold Smear.g0
  linarith

/-- The index of the cube of side `h` that contains `u`. -/
def cube (h : ℝ) (u : E3) : Fin 3 → ℤ := fun c => ⌊u c / h⌋

/-- A coordinate is bounded by the norm. -/
theorem abs_coord_le (u : E3) (c : Fin 3) : |u c| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le u c

/-- Two points of one cube of side `h` are at distance at most `2 h`. -/
theorem norm_le_of_cube_eq {h : ℝ} (h0 : 0 < h) {u v : E3} (huv : cube h u = cube h v) :
    ‖u - v‖ ≤ 2 * h := by
  have hc : ∀ c : Fin 3, ‖(u - v) c‖ ^ 2 ≤ h ^ 2 := by
    intro c
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun huv c)
    rw [← sub_div, abs_div, abs_of_pos h0, div_lt_one h0] at h1
    rw [Real.norm_eq_abs, PiLp.sub_apply]
    exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
  have h2 : ‖u - v‖ ^ 2 ≤ (2 * h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [hc 0, hc 1, hc 2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- Cube indices of two points at distance at most `a` differ by at most `⌈a / h⌉ + 1`. -/
theorem cube_sub_le {h a : ℝ} (h0 : 0 < h) {u v : E3} (huv : ‖u - v‖ ≤ a) (c : Fin 3) :
    |cube h u c - cube h v c| ≤ ⌈a / h⌉ + 1 := by
  have h1 : |u c / h - v c / h| ≤ a / h := by
    rw [← sub_div, abs_div, abs_of_pos h0]
    gcongr
    exact (abs_coord_le (u - v) c).trans huv
  rw [abs_le] at h1 ⊢
  have ha := Int.le_ceil (a / h)
  have f1 := Int.floor_le (u c / h)
  have f2 := Int.lt_floor_add_one (u c / h)
  have f3 := Int.floor_le (v c / h)
  have f4 := Int.lt_floor_add_one (v c / h)
  unfold cube
  constructor
  · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [h1.1]
  · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [h1.2]

/-- `(#I)²` is at most the number of cubes met times the number of pairs in a common cube. -/
theorem card_sq_le {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (z : ι → κ) (B : Finset κ)
    (hB : ∀ i ∈ I, z i ∈ B) :
    (I.card : ℝ) ^ 2 ≤ B.card * ∑ i ∈ I, ∑ k ∈ I, if z i = z k then (1 : ℝ) else 0 := by
  have h1 : (I.card : ℝ) = ∑ q ∈ B, ((I.filter fun i => z i = q).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hB
  have h2 : ∑ q ∈ B, ((I.filter fun i => z i = q).card : ℝ) ^ 2
      = ∑ i ∈ I, ∑ k ∈ I, if z i = z k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to hB]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [sq, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_boole, (Finset.mem_filter.1 hi).2]
    simp only [eq_comm]
  rw [h1, ← h2]
  exact sq_sum_le_card_mul_sum_sq

/-- Sums over disjoint sets of a nonnegative function of pairs are at most the full sum. -/
theorem sum_disjoint_le {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ι] (I : ν → Finset ι)
    (hI : Pairwise (Function.onFun Disjoint I)) (e : ι → ι → ℝ) (he : ∀ i k, 0 ≤ e i k) :
    ∑ j, ∑ i ∈ I j, ∑ k ∈ I j, e i k ≤ ∑ i, ∑ k, e i k := by
  calc ∑ j, ∑ i ∈ I j, ∑ k ∈ I j, e i k
      ≤ ∑ j, ∑ i ∈ I j, ∑ k, e i k :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => he i k
    _ = ∑ i ∈ Finset.univ.biUnion I, ∑ k, e i k :=
        (Finset.sum_biUnion fun a _ b _ hab => hI hab).symm
    _ ≤ ∑ i, ∑ k, e i k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          Finset.sum_nonneg fun k _ => he i k

/-- The number of ordered pairs in a common cube is at most `n + 𝕍° / κ`. -/
theorem sum_same_le (σ : Smear) {κ : ℝ} (hκ : 0 < κ)
    (hg : ∀ y, y ≠ 0 → ‖y‖ ≤ σ.η / 2 → σ.g y + 2 * κ ≤ cou y) {n : ℕ} {x : Pos n}
    (hx : Function.Injective x) :
    (∑ i, ∑ k, if cube (σ.η / 4) (x i) = cube (σ.η / 4) (x k) then (1 : ℝ) else 0)
      ≤ n + vshort σ x / κ := by
  set f : Fin n → Fin n → ℝ := fun i k => if i < k then σ.g0 (x i - x k) / (2 * κ) else 0 with hf
  have hη : 0 < σ.η / 4 := by have := σ.η0; positivity
  have hf0 : ∀ i k, 0 ≤ f i k := by
    intro i k
    simp only [hf]
    split_ifs with h
    · exact div_nonneg (g0_nonneg σ (sub_ne_zero.2 (hx.ne h.ne))) (by positivity)
    · exact le_rfl
  have hf1 : ∀ i k, i < k → cube (σ.η / 4) (x i) = cube (σ.η / 4) (x k) → 1 ≤ f i k := by
    intro i k h hc
    have hne : x i - x k ≠ 0 := sub_ne_zero.2 (hx.ne h.ne)
    have hd : ‖x i - x k‖ ≤ σ.η / 2 :=
      (norm_le_of_cube_eq hη hc).trans (le_of_eq (by ring))
    have h2 := hg _ hne hd
    have h3 : 2 * κ ≤ σ.g0 (x i - x k) := by
      unfold cou at h2
      unfold Smear.g0
      linarith
    simp only [hf, ite_eq_left h]
    rw [le_div_iff₀ (by positivity), one_mul]
    exact h3
  have hpt : ∀ i k : Fin n, (if cube (σ.η / 4) (x i) = cube (σ.η / 4) (x k) then (1 : ℝ) else 0)
      ≤ (if i = k then (1 : ℝ) else 0) + f i k + f k i := by
    intro i k
    have a := hf0 i k
    have b := hf0 k i
    have d : (0 : ℝ) ≤ if i = k then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    split_ifs with hc hik hik
    · linarith
    · rcases lt_or_gt_of_ne hik with h | h
      · linarith [hf1 i k h hc]
      · linarith [hf1 k i h hc.symm]
    · linarith
    · linarith
  have hs : ∑ i, ∑ k, f i k = vshort σ x / (2 * κ) := by
    unfold vshort
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_filter]
  have h1 : ∑ i : Fin n, ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) = n := by simp
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [h1, Finset.sum_comm (f := fun i k => f k i), hs]
  field_simp
  ring

end CountsAux

/-- The short repulsion is nonnegative where no two electrons coincide. -/
theorem vshort_nonneg (σ : Smear) {n : ℕ} {x : Pos n} (hx : Function.Injective x) :
    0 ≤ vshort σ x := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.1 hj).2
  exact CountsAux.g0_nonneg σ (sub_ne_zero.2 (hx.ne hij.ne))

/-- `Σ_j n_{K_j}² ≤ C (𝕍° + n)` for disjoint sets of diameter at most `a`. -/
theorem count_sq_le (σ : Smear) (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (x : Pos n)
    (K : Fin m → Set E3), Function.Injective x → Pairwise (Function.onFun Disjoint K) →
      (∀ j, ∀ u ∈ K j, ∀ v ∈ K j, ‖u - v‖ ≤ a) →
        ∑ j, cnt (K j) x ^ 2 ≤ C * (vshort σ x + n) := by
  classical
  obtain ⟨κ, hκ, hg⟩ := σ.exists_kappa
  set h : ℝ := σ.η / 4 with hh
  have h0 : 0 < h := by have := σ.η0; positivity
  set M : ℤ := ⌈a / h⌉ + 1 with hM
  set N₀ : ℕ := (2 * M + 1).toNat ^ 3 with hN
  refine ⟨N₀ * (1 + 1 / κ), by positivity, fun n m x K hx hK hdiam => ?_⟩
  set I : Fin m → Finset (Fin n) := fun j => Finset.univ.filter fun i => x i ∈ K j with hI
  set e : Fin n → Fin n → ℝ :=
    fun i k => if CountsAux.cube h (x i) = CountsAux.cube h (x k) then 1 else 0 with he
  have he0 : ∀ i k, 0 ≤ e i k := fun i k => by
    simp only [he]; split_ifs <;> norm_num
  have hcnt : ∀ j, cnt (K j) x = (I j).card := by
    intro j
    simp only [cnt, Set.indicator_apply, hI, Finset.sum_boole]
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro j l hjl
    refine Finset.disjoint_left.2 fun i hi hl => ?_
    exact Set.disjoint_left.1 (hK hjl) (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hl).2
  have hj : ∀ j, cnt (K j) x ^ 2 ≤ N₀ * ∑ i ∈ I j, ∑ k ∈ I j, e i k := by
    intro j
    rw [hcnt j]
    rcases (I j).eq_empty_or_nonempty with hE | ⟨i₀, hi₀⟩
    · simp [hE]
    set B : Finset (Fin 3 → ℤ) := Fintype.piFinset fun c =>
      Finset.Icc (CountsAux.cube h (x i₀) c - M) (CountsAux.cube h (x i₀) c + M) with hB
    have hBc : B.card = N₀ := by
      have h1 : ∀ c : Fin 3, (Finset.Icc (CountsAux.cube h (x i₀) c - M)
          (CountsAux.cube h (x i₀) c + M)).card = (2 * M + 1).toNat := by
        intro c
        rw [Int.card_Icc]
        congr 1
        ring
      simp only [hB, Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hN]
    have hmem : ∀ i ∈ I j, CountsAux.cube h (x i) ∈ B := by
      intro i hi
      refine Fintype.mem_piFinset.2 fun c => Finset.mem_Icc.2 ?_
      have h1 := CountsAux.cube_sub_le h0
        (hdiam j _ (Finset.mem_filter.1 hi).2 _ (Finset.mem_filter.1 hi₀).2) c
      rw [← hM, abs_le] at h1
      constructor <;> omega
    have h1 := CountsAux.card_sq_le (I j) (fun i => CountsAux.cube h (x i)) B hmem
    rwa [hBc] at h1
  have hv := vshort_nonneg σ hx
  calc ∑ j, cnt (K j) x ^ 2
      ≤ ∑ j, (N₀ : ℝ) * ∑ i ∈ I j, ∑ k ∈ I j, e i k := Finset.sum_le_sum fun j _ => hj j
    _ = (N₀ : ℝ) * ∑ j, ∑ i ∈ I j, ∑ k ∈ I j, e i k := (Finset.mul_sum _ _ _).symm
    _ ≤ (N₀ : ℝ) * (n + vshort σ x / κ) :=
        mul_le_mul_of_nonneg_left
          ((CountsAux.sum_disjoint_le I hdisj e he0).trans (CountsAux.sum_same_le σ hκ hg hx))
          (Nat.cast_nonneg _)
    _ ≤ N₀ * (1 + 1 / κ) * (vshort σ x + n) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 : 0 ≤ (n : ℝ) / κ := by positivity
        have h2 : (1 + 1 / κ) * (vshort σ x + n)
            = n + vshort σ x / κ + (vshort σ x + n / κ) := by ring
        rw [h2]
        linarith

/-- Configurations with two electrons at one point are a null set. -/
theorem ae_injective (n : ℕ) : ∀ᵐ x : Pos n, Function.Injective x :=
  D69N.M5.ae_injective n

end Results.Wall
