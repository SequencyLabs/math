import Results.DiluteGas.Regions
import Results.DiluteGas.Replace
import Results.DiluteGas.Cubes
import Results.DiluteGas.Spins
import Results.DiluteGas.Sums
import Results.DiluteGas.Lower.Cells

/-! Package C13, second step: from a state in all of space to a state in the ball (PROOF-2, 5.2). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas
namespace Upper

/-- The one-body wall potential `(2π/3) (|y| - R)₊²`. -/
def wall (N : ℕ) (y : E3) : ℝ := 2 * Real.pi / 3 * max (‖y‖ - radius N 1) 0 ^ 2

theorem continuous_wall (N : ℕ) : Continuous (wall N) :=
  continuous_const.mul (((continuous_norm.sub continuous_const).max continuous_const).pow 2)

theorem wall_nonneg (N : ℕ) (y : E3) : 0 ≤ wall N y := by
  unfold wall
  have := Real.pi_pos
  positivity

/-- Half a unit outside the ball the wall potential is at least `1/4`. -/
theorem quarter_le_wall {N : ℕ} {y : E3} (hy : radius N 1 + 1 / 2 ≤ ‖y‖) : 1 / 4 ≤ wall N y := by
  have h1 : (1 / 2 : ℝ) ≤ max (‖y‖ - radius N 1) 0 := le_max_of_le_left (by linarith)
  have h2 : (1 / 4 : ℝ) ≤ max (‖y‖ - radius N 1) 0 ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2
    linarith
  have h3 := Real.two_le_pi
  unfold wall
  have h4 : (1 : ℝ) ≤ 2 * Real.pi / 3 := by linarith
  have := mul_le_mul h4 h2 (by norm_num) (by positivity)
  linarith

/-- The start: freeing the particles outside `K` from their kinetic energy and replacing the
confined potential by the potential with walls does not increase the energy. -/
theorem en_start_le {N : ℕ} (h : ℝ) (K : Finset (Fin N)) {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ)
    (hi : Integrable fun x => ext N x * ‖ψ x‖ ^ 2) :
    en h (extW (droplet N 1) (fun _ => wall N) K) K ψ ≤ en h (ext N) Finset.univ ψ := by
  have hR : Region (droplet N 1) N := region_droplet N
  have hkin : kinS K ψ ≤ kinS Finset.univ ψ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  have hpt : ∀ x : Pos N, extW (droplet N 1) (fun _ => wall N) K x ≤ ext N x := by
    intro x
    have h1 : ∑ i ∈ Kᶜ, wall N (x i) ≤ ∑ i, wall N (x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => wall_nonneg _ _
    have h2 := le_ext (N := N) x
    rw [potential_eq_jell, Finset.mul_sum] at h2
    unfold extW
    unfold wall at h1 ⊢
    linarith
  have h1 : Integrable fun x : Pos N => (∑ i ∈ Kᶜ, wall N (x i)) * ‖ψ x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_finsetSum _ fun i _ => (continuous_wall N).comp (continuous_apply i)).mul
        (hψ.1.continuous.norm.pow 2)
    · exact (hψ.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  have h2 : Integrable fun x : Pos N =>
      extW (droplet N 1) (fun _ => wall N) K x * ‖ψ x‖ ^ 2 := by
    have := (integrable_jell hR.meas hR.bdd hψ).add h1
    refine this.congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, extW, add_mul]
  have hint : ∫ x, extW (droplet N 1) (fun _ => wall N) K x * ‖ψ x‖ ^ 2
      ≤ ∫ x, ext N x * ‖ψ x‖ ^ 2 :=
    integral_mono h2 hi fun x => mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _)
  unfold en
  exact add_le_add (mul_le_mul_of_nonneg_left hkin (sq_nonneg h)) hint

/-- At most `4100000 N^(2/3)` separated centres lie within distance `1` of the sphere. -/
theorem card_near_le {N : ℕ} (hN : 1 ≤ N) (c : Fin N → E3) (I : Finset (Fin N))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 / 20 ≤ ‖c i - c j‖)
    (hR : ∀ i ∈ I, radius N 1 - 1 ≤ ‖c i‖ ∧ ‖c i‖ ≤ radius N 1 + 1) :
    (I.card : ℝ) ≤ 4100000 * (N : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  have hinj : Set.InjOn c I := by
    intro i hi j hj hij
    by_contra hne
    have := hsep i hi j hj hne
    rw [hij, sub_self, norm_zero] at this
    norm_num at this
  rw [← Finset.card_image_of_injOn hinj]
  refine card_shell_le hN (I.image c) (fun u hu v hv huv => ?_) (fun u hu => ?_)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    exact hsep i hi j hj fun e => huv (by rw [e])
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact hR i hi

/-- A state in all of space gives a state in the ball, at the cost of the localisation and of
`N^(2/3) h` for the particles next to the sphere. -/
theorem place_step : ∃ Cc ≥ (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {q N : ℕ} {h : ℝ} {ψ : Pos N → ℂ},
    1 ≤ q → 1 ≤ N → 0 < h → h ≤ 1 / 2000 ^ 2 → C₂ * h ≤ 1 / 8 → Unit1 ψ →
    Integrable (fun x => ext N x * ‖ψ x‖ ^ 2) →
    ∃ Ψ : (Fin N → Fin q) → Pos N → ℂ, QState Ψ ∧
      (∃ T, IsCompact T ∧ T ⊆ droplet N 1 ∧ InSet T Ψ) ∧
      enS h (jell (droplet N 1)) Ψ ≤ en h (ext N) Finset.univ ψ
        + Cc * 1000 ^ 2 * (N * h ^ 2) + 8200000 * C₂ * ((N : ℝ) ^ (2 / 3 : ℝ) * h) := by
  obtain ⟨Cc, hCc, Hcube⟩ := exists_cubes
  obtain ⟨C₂, hC₂, Hrep⟩ := exists_replace
  refine ⟨Cc, hCc, C₂, hC₂, ?_⟩
  intro q N h ψ hq hN hh hh1 hh2 hψ hint
  set S : Set E3 := droplet N 1 with hSdef
  set R : ℝ := radius N 1 with hRdef
  have hR : Region S N := region_droplet N
  have hS : Roomy S := roomy_droplet hN
  have hSint : interior S = Metric.ball 0 R := Metric.isOpen_ball.interior_eq
  -- localisation in cubes of side `1/2000`
  obtain ⟨c, φ, hφ, hφi, hφs, hφe⟩ :=
    Hcube (W := ext N) (b := 1 / 1000) (h := h) hψ hint (by norm_num)
  set Q : Fin N → Set E3 := fun j => cube (c j) (1 / 1000) with hQ
  have hQsupp : ∀ x, φ x ≠ 0 → ∀ j, x j ∈ Q j := fun x hx j => (hφs x hx).2 j
  have hQcl : ∀ j, IsClosed (Q j) := fun j => isClosed_cube _ _
  have hQn : ∀ j, ∀ u ∈ Q j, ‖u - c j‖ ≤ 1 / 2000 := fun j u hu =>
    (norm_sub_le_of_mem_cube (by norm_num) hu).trans (by norm_num)
  have hQc : ∀ j, IsCompact (Q j) := fun j =>
    (isCompact_closedBall (c j) (1 / 2000)).of_isClosed_subset (hQcl j) fun u hu =>
      mem_closedBall_iff_norm.2 (hQn j u hu)
  have hQd : ∀ j, ∀ u ∈ Q j, ∀ v ∈ Q j, ‖u - v‖ ≤ 1 / 1000 := by
    intro j u hu v hv
    have h1 := norm_sub_le_norm_sub_add_norm_sub u (c j) v
    rw [norm_sub_rev (c j) v] at h1
    linarith [hQn j u hu, hQn j v hv]
  -- selection
  obtain ⟨J, hJsep, hJmax⟩ := exists_maximal_sep c (r := 1 / 20)
  set K : Finset (Fin N) := J.filter fun j => ‖c j‖ < R - 2 * (1 / 1000) with hKdef
  have hKJ : K ⊆ J := Finset.filter_subset _ _
  have hQK : ∀ j ∈ K, Q j ⊆ Metric.ball 0 R := by
    intro j hj u hu
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := norm_le_norm_add_norm_sub' u (c j)
    rw [mem_ball_zero_iff]
    linarith [hQn j u hu]
  have hplaced : Placed S (1 / 1000) K Q φ := by
    refine ⟨hφ, hQc, hQd, hQsupp, ?_, ?_⟩
    · have hcl : IsClosed {x : Pos N | ∀ j, x j ∈ Q j} := by
        have e : {x : Pos N | ∀ j, x j ∈ Q j} = ⋂ j, (fun x : Pos N => x j) ⁻¹' Q j := by
          ext x; simp
        rw [e]
        exact isClosed_iInter fun j => (hQcl j).preimage (continuous_apply j)
      have hsub : tsupport φ ⊆ {x : Pos N | ∀ j, x j ∈ Q j} :=
        closure_minimal (fun x hx => hQsupp x hx) hcl
      intro x hx j hj
      rw [hSint]
      exact hQK j hj (hsub hx j)
    · intro i hi j hj hij u hu v hv
      have h1 := hJsep i (hKJ hi) j (hKJ hj) hij
      have h2 := norm_sub_le_norm_sub_add_norm_sub (c i) u (c j)
      have h3 := norm_sub_le_norm_sub_add_norm_sub u v (c j)
      rw [norm_sub_rev (c i) u] at h2
      linarith [hQn i u hu, hQn j v hv]
  -- the packets
  have hsq : √h ≤ 1 / 1000 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, hh1.trans (by norm_num)⟩
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  have hcost : C₂ * ((√h) ^ 2 + h ^ 2 / (√h) ^ 2) = 2 * C₂ * h := by
    rw [Real.sq_sqrt hh.le, show h ^ 2 / h = h by field_simp]
    ring
  -- first the particles that were not selected
  have hgain : ∀ i ∈ Jᶜ, ∀ t ∈ Q i, (13 : ℝ) ≤ wall N t ∨
      (13 : ℝ) ≤ 13 ∧ ∃ j ∉ Jᶜ, Q j ⊆ Metric.closedBall t (6 / 100) := by
    intro i hi t ht
    obtain ⟨j, hj, hji⟩ := hJmax i (Finset.mem_compl.1 hi)
    refine .inr ⟨le_rfl, j, fun h => Finset.mem_compl.1 h hj, fun v hv => ?_⟩
    rw [mem_closedBall_iff_norm]
    have h2 := norm_sub_le_norm_sub_add_norm_sub v (c j) t
    have h3 := norm_sub_le_norm_sub_add_norm_sub (c j) (c i) t
    rw [norm_sub_rev (c i) t] at h3
    linarith [hQn j v hv, hQn i t ht]
  obtain ⟨Q₁, φ₁, hP₁, hQ₁, hF₁, he₁⟩ := Hrep (w := fun _ => wall N) (γ := fun _ => 13)
    (F := Jᶜ) hR hS (fun _ => continuous_wall N) (fun _ => wall_nonneg N) le_rfl hs0 hsq hh.le
    hplaced (disjoint_compl_right.mono_left hKJ) hgain
  -- then the selected particles near or outside the sphere
  set near : Fin N → Prop := fun i => R - 1 ≤ ‖c i‖ ∧ ‖c i‖ ≤ R + 1 with hnear
  classical
  set γ : Fin N → ℝ := fun i => if near i then 0 else 2 * C₂ * h with hγ
  have hdisj : Disjoint (K ∪ Jᶜ) (J \ K) := by
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi'
    rcases Finset.mem_union.1 hi with h3 | h3
    · exact h2 h3
    · exact Finset.mem_compl.1 h3 h1
  have hgain' : ∀ i ∈ J \ K, ∀ t ∈ Q₁ i, γ i ≤ wall N t ∨
      γ i ≤ 13 ∧ ∃ j ∉ J \ K, Q₁ j ⊆ Metric.closedBall t (6 / 100) := by
    intro i hi t ht
    obtain ⟨hiJ, hiK⟩ := Finset.mem_sdiff.1 hi
    rw [hQ₁ i fun h => Finset.mem_compl.1 h hiJ] at ht
    refine .inl ?_
    by_cases hn : near i
    · simp only [hγ, ite_eq_left hn]
      exact wall_nonneg _ _
    · simp only [hγ, ite_eq_right hn]
      have h1 : R - 2 * (1 / 1000) ≤ ‖c i‖ :=
        le_of_not_gt fun h => hiK (Finset.mem_filter.2 ⟨hiJ, h⟩)
      have h2 : R + 1 < ‖c i‖ := lt_of_not_ge fun h => hn ⟨by linarith, h⟩
      have h3 := norm_le_norm_add_norm_sub' (c i) t
      rw [norm_sub_rev (c i) t] at h3
      have h4 : 1 / 4 ≤ wall N t := quarter_le_wall (by rw [← hRdef]; linarith [hQn i t ht])
      linarith
  obtain ⟨Q₂, φ₂, hP₂, hQ₂, hF₂, he₂⟩ := Hrep (w := fun _ => wall N) (γ := γ)
    (F := J \ K) hR hS (fun _ => continuous_wall N) (fun _ => wall_nonneg N) le_rfl hs0 hsq hh.le
    hP₁ hdisj hgain'
  have huniv : K ∪ Jᶜ ∪ (J \ K) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    by_cases hi : i ∈ J
    · by_cases hi' : i ∈ K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi')
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hi, hi'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_compl.2 hi))
  rw [huniv] at hP₂ he₂
  -- all final sets are compact, separated and inside the ball
  have hin : ∀ j, Q₂ j ⊆ S := by
    intro j
    by_cases h2 : j ∈ J \ K
    · obtain ⟨d, hd, hd'⟩ := hF₂ j h2
      rw [hd]
      exact hd'.trans interior_subset
    rw [hQ₂ j h2]
    by_cases h1 : j ∈ Jᶜ
    · obtain ⟨d, hd, hd'⟩ := hF₁ j h1
      rw [hd]
      exact hd'.trans interior_subset
    rw [hQ₁ j h1]
    refine hQK j ?_
    by_contra hjK
    exact h2 (Finset.mem_sdiff.2 ⟨not_not.1 fun h => h1 (Finset.mem_compl.2 h), hjK⟩)
  -- antisymmetrisation
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_qstate hq hP₂.unit1 (fun i => (hP₂.compact i).isClosed)
    (fun i j hij => Set.disjoint_left.2 fun u hu hv => by
      have := hP₂.sep i (Finset.mem_univ _) j (Finset.mem_univ _) hij u hu u hv
      rw [sub_self, norm_zero] at this
      norm_num at this) hP₂.supp
  refine ⟨Ψ, h1, ⟨⋃ i, Q₂ i, isCompact_iUnion hP₂.compact, Set.iUnion_subset hin, h2⟩, ?_⟩
  have e : extW S (fun _ : Fin N => wall N) Finset.univ = (jell S : Pos N → ℝ) := by
    funext y; simp [extW]
  rw [e] at he₂
  rw [h3 h (jell S) (jell_comp_perm S) (integrable_jell hR.meas hR.bdd hP₂.unit1.test)]
  -- the count
  have hsum₁ : ∑ i ∈ Jᶜ, (C₂ * ((√h) ^ 2 + h ^ 2 / (√h) ^ 2) - 13) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by
      rw [hcost]
      linarith
  have hsum₂ : ∑ i ∈ J \ K, (C₂ * ((√h) ^ 2 + h ^ 2 / (√h) ^ 2) - γ i)
      ≤ 8200000 * C₂ * ((N : ℝ) ^ (2 / 3 : ℝ) * h) := by
    have hle : ∀ i ∈ J \ K, C₂ * ((√h) ^ 2 + h ^ 2 / (√h) ^ 2) - γ i
        ≤ if near i then 2 * C₂ * h else 0 := by
      intro i _
      rw [hcost]
      by_cases hn : near i
      · simp only [hγ, ite_eq_left hn]
        linarith
      · simp only [hγ, ite_eq_right hn]
        linarith
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_near_le hN c ((J \ K).filter near)
      (fun i hi j hj => hJsep i (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).1 j
        (Finset.mem_sdiff.1 (Finset.mem_filter.1 hj).1).1)
      (fun i hi => (Finset.mem_filter.1 hi).2)
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    ring
  have hstart := en_start_le h K hφ.test hφi
  have hcube : Cc * N * h ^ 2 / (1 / 1000) ^ 2 = Cc * 1000 ^ 2 * (N * h ^ 2) := by ring
  rw [hcube] at hφe
  linarith

end Upper
end Results.DiluteGas
