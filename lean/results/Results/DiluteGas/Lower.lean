import Results.DiluteGas.Regions
import Results.DiluteGas.Replace
import Results.DiluteGas.Cubes
import Results.DiluteGas.Lower.Convex
import Results.DiluteGas.Lower.Cells

/-! Package C11: the lower bound `E_{N,q}(h) ≥ F_N^{(a)}(h) - C N h^(6/5)`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- The values in the envelope are bounded below. -/
theorem bddBelow_envelope (a : ℝ) (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    BddBelow ((fun x => potential N 1 x + h * zeroPoint N x) ''
      {x ∈ configurations N | ∀ i j, i ≠ j → a ≤ ‖x i - x j‖}) := by
  refine ⟨-(1 * (N * (2 * Real.pi * radius N 1 ^ 2))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := le_potential (N := N) one_pos hx.1.2
  have h2 : 0 ≤ zeroPoint N x := by
    rw [zeroPoint_eq_sum hx.1.1]
    exact Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  have h3 := mul_nonneg hh h2
  dsimp only
  linarith

/-- The lower bound `envelope - C N h^(6/5) ≤ gse`. -/
theorem lower_bound : ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ a, 0 < a → a ≤ 1 / 25 → ∀ q N : ℕ, 1 ≤ q → 1 ≤ N →
    ∀ h, 0 < h → h ≤ h₀ → envelope a N h - C * N * h ^ (6 / 5 : ℝ) ≤ gse q N h := by
  obtain ⟨C₁, -, Hcube⟩ := exists_cubes
  obtain ⟨C₂, hC₂, Hrep⟩ := exists_replace
  obtain ⟨C₃, Hconv⟩ := convex_lower
  refine ⟨C₁ + C₃, min (1 / 10 ^ 8) (6 / C₂), lt_min (by norm_num) (by positivity), ?_⟩
  intro a ha ha25 q N hq hN h hh hh₀
  obtain ⟨hb, hsb, hratio, hcube3⟩ := small_h hh (hh₀.trans (min_le_left _ _))
  set b : ℝ := h ^ (2 / 5 : ℝ) with hbdef
  have hb0 : 0 < b := Real.rpow_pos_of_pos hh _
  have hne : Nonempty (Trial q N 1) := nonempty_trial hq one_pos
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨Ψ, rfl⟩
  -- one spin component
  obtain ⟨σ, φ, hφ, hφs, hφe⟩ :=
    exists_component (h := h) (W := potential N 1) Ψ.smooth Ψ.normalized
  have hR : Region (droplet N 1) N := region_droplet N
  have hpot : potential N 1 = jell (droplet N 1) := funext (potential_eq_jell N)
  have hint : ∀ ψ : Pos N → ℂ, IsTestFunction ψ →
      Integrable fun x => potential N 1 x * ‖ψ x‖ ^ 2 := fun ψ hψ => by
    rw [hpot]
    exact integrable_jell hR.meas hR.bdd hψ
  -- localisation in small cubes
  obtain ⟨c, ψ, hψ, -, hψs, hψe⟩ := Hcube (W := potential N 1) (b := b) (h := h) hφ
    (hint φ hφ.test) hb0
  have hin : tsupport ψ ⊆ {x | ∀ j, x j ∈ droplet N 1} :=
    (closure_mono fun x hx => (hψs x hx).1).trans (hφs.trans (Ψ.support σ))
  set Q : Fin N → Set E3 := fun j => cube (c j) b ∩ Metric.closedBall 0 (radius N 1) with hQ
  have hQsupp : ∀ x, ψ x ≠ 0 → ∀ j, x j ∈ Q j := fun x hx j =>
    ⟨(hψs x hx).2 j,
      Metric.ball_subset_closedBall (hin (subset_tsupport _ hx) j)⟩
  have hQc : ∀ j, IsCompact (Q j) := fun j =>
    (isCompact_closedBall _ _).inter_left (isClosed_cube _ _)
  have hQv : ∀ j, Convex ℝ (Q j) := fun j => (convex_cube _ _).inter (convex_closedBall _ _)
  have hQn : ∀ j, ∀ u ∈ Q j, ‖u - c j‖ ≤ b / 2 := fun j u hu =>
    norm_sub_le_of_mem_cube hb0.le hu.1
  have hQd : ∀ j, ∀ u ∈ Q j, ∀ v ∈ Q j, ‖u - v‖ ≤ b := by
    intro j u hu v hv
    have h1 := norm_sub_le_norm_sub_add_norm_sub u (c j) v
    rw [norm_sub_rev (c j) v] at h1
    linarith [hQn j u hu, hQn j v hv]
  obtain ⟨J, hJsep, hJmax⟩ := exists_maximal_sep c (r := 1 / 20)
  have hplaced : Placed (droplet N 1) b J Q ψ := by
    refine ⟨hψ, hQc, hQd, hQsupp, ?_, ?_⟩
    · intro x hx j _
      rw [droplet, Metric.isOpen_ball.interior_eq]
      exact hin hx j
    · intro i hi j hj hij u hu v hv
      have h1 := hJsep i hi j hj hij
      have h2 := norm_sub_le_norm_sub_add_norm_sub (c i) u (c j)
      have h3 := norm_sub_le_norm_sub_add_norm_sub u v (c j)
      rw [norm_sub_rev (c i) u] at h2
      linarith [hQn i u hu, hQn j v hv]
  -- replacing the particles outside `J`
  have hs0 : 0 < √h := Real.sqrt_pos.2 hh
  obtain ⟨Q', ψ', hP', hQ', hF', he'⟩ := Hrep (w := (0 : Fin N → E3 → ℝ)) (s := √h) (h := h)
    (F := Jᶜ) (γ := fun _ => 13) hR (roomy_droplet hN) (fun _ => continuous_const)
    (fun _ _ => le_rfl) hb hs0 hsb hh.le hplaced disjoint_compl_right (by
      intro i hi t ht
      right
      refine ⟨le_rfl, ?_⟩
      obtain ⟨j, hj, hcj⟩ := hJmax i (Finset.mem_compl.1 hi)
      refine ⟨j, fun hjF => Finset.mem_compl.1 hjF hj, fun u hu => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := norm_sub_le_norm_sub_add_norm_sub u (c j) t
      have h2 := norm_sub_le_norm_sub_add_norm_sub (c j) (c i) t
      rw [norm_sub_rev (c i) t] at h2
      linarith [hQn j u hu, hQn i t ht])
  have hw : ∀ B : Finset (Fin N), extW (droplet N 1) 0 B = jell (droplet N 1) := by
    intro B
    funext x
    simp [extW]
  have hcost : ∑ _i ∈ Jᶜ, (C₂ * (√h ^ 2 + h ^ 2 / √h ^ 2) - 13) ≤ 0 := by
    refine Finset.sum_nonpos fun _ _ => ?_
    have h1 : h ^ 2 / h = h := by rw [sq, mul_div_assoc, div_self hh.ne', mul_one]
    rw [Real.sq_sqrt hh.le, h1]
    have h2 : h * C₂ ≤ 6 := (le_div_iff₀ hC₂).1 (hh₀.trans (min_le_right _ _))
    linarith
  rw [Finset.union_compl] at hP' he'
  rw [hw, hw, ← hpot] at he'
  -- the final sets
  have hQ'F : ∀ j, j ∈ J → Q' j = Q j := fun j hj => hQ' j (by simpa using hj)
  have hQ'B : ∀ j, j ∉ J → ∃ c, Q' j = Metric.closedBall c √h ∧
      Metric.closedBall c √h ⊆ interior (droplet N 1) :=
    fun j hj => hF' j (Finset.mem_compl.2 hj)
  have hQ'v : ∀ j, Convex ℝ (Q' j) := by
    intro j
    by_cases hj : j ∈ J
    · rw [hQ'F j hj]; exact hQv j
    · obtain ⟨c', e, -⟩ := hQ'B j hj
      rw [e]; exact convex_closedBall _ _
  have hQ'R : ∀ j, Q' j ⊆ Metric.closedBall 0 (radius N 1) := by
    intro j
    by_cases hj : j ∈ J
    · rw [hQ'F j hj]; exact Set.inter_subset_right
    · obtain ⟨c', e, hsub⟩ := hQ'B j hj
      rw [e]
      exact hsub.trans (interior_subset.trans Metric.ball_subset_closedBall)
  have hsep' : ∀ i j, i ≠ j → ∀ u ∈ Q' i, ∀ v ∈ Q' j, 1 / 25 ≤ ‖u - v‖ := fun i j hij =>
    hP'.sep i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  -- the product of small sets
  obtain ⟨X, hXQ, hXe⟩ := Hconv (b := b) (h := h) hP'.compact hQ'v hb hP'.diam hsep' hh.le
    hP'.unit1 hP'.supp
  have hXR : ∀ i, ‖X i‖ ≤ radius N 1 := fun i =>
    mem_closedBall_zero_iff.1 (hQ'R i (hXQ i))
  have hXsep : ∀ i j, i ≠ j → 1 / 25 ≤ ‖X i - X j‖ := fun i j hij =>
    hsep' i j hij _ (hXQ i) _ (hXQ j)
  have hXinj : Function.Injective X := by
    intro i j hij
    by_contra hne'
    have := hXsep i j hne'
    rw [hij, sub_self, norm_zero] at this
    norm_num at this
  have hext : en h (ext N) Finset.univ ψ' = en h (potential N 1) Finset.univ ψ' := by
    unfold en
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    rcases eq_or_ne (ψ' x) 0 with h0 | h0
    · simp [h0]
    · have hx : ∀ i, ‖x i‖ ≤ radius N 1 := fun i =>
        mem_closedBall_zero_iff.1 (hQ'R i (hP'.supp x h0 i))
      dsimp only
      rw [ext_eq hx]
  have henv : envelope a N h ≤ ext N X + h * zeroPoint N X := by
    rw [ext_eq hXR]
    exact csInf_le (bddBelow_envelope a N hh.le)
      ⟨X, ⟨⟨hXinj, hXR⟩, fun i j hij => ha25.trans (hXsep i j hij)⟩, rfl⟩
  have hkin : en h (potential N 1) J ψ ≤ en h (potential N 1) Finset.univ ψ := by
    unfold en kinS
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)) le_rfl
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hloc : C₁ * N * h ^ 2 / b ^ 2 = C₁ * N * h ^ (6 / 5 : ℝ) := by
    rw [mul_div_assoc, hratio]
  rw [hext, hcube3] at hXe
  rw [hloc] at hψe
  change _ ≤ enS h (potential N 1) Ψ.ψ
  linarith

end Results.DiluteGas
