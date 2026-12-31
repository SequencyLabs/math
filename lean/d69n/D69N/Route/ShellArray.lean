/-
D69N formalization, the route to `WitnessHartree`: node S1 (`S1_ShellArray`), the cells and the
arrays of the cubical shells of polar clusters, from the node M2 (visible hypothesis).
-/
module

public import D69N.Route.CellTransport
public import D69N.Route.HydrogenUnit
public import D69N.Route.LatticeSums
public import D69N.Route.Monotone
public import D69N.Route.ShellArrayAux

/-!
# Node S1: the shell is an admissible array of cells

With `d = b⁸` and `K = ⌊(3/10) d² / (4π|p|)⌋` (so `K` is of order `b¹⁶`) the array
`shellArr σ p b P H j` has the cell `P` at every site `d (n + (½,½,½))` of the shell
`K < |n + ½|_∞ < 2K`, turned so that its dipole points to `σ ν_n`, and the hydrogen cell `H` at the
first `j` sites of the cavity.

* `S1b_ShellArray_holds` (inputs A11, K6, proved): `2 ≤ K ≤ C b¹⁶`, `b⁴⁸ ≤ C |cavity K|`, at
  most `C b⁴⁸` sites, and `Arr.Ok` with `row = C (1 + log K)/d³`.  The cells are moved copies of
  cells (A11); different sites have distance `≥ d`; and `∑_{l ≠ i} |y_i - y_l|⁻³` is `d⁻³` times a
  part of the lattice sum `∑ |ξ - c_n|⁻³` of K6 at `ξ = c_{n_i}`.
* Part (a), the two cells, is `S1a_of` in `D69N/Route/StatementsStage3.lean` (inputs H9, M0, which
  are proved, and M2).
* `S1_ShellArray_of`: both parts, from M2.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

namespace S1

/-- The shell and the cavity are disjoint parts of the box. -/
theorem shell_cavity_card_le (K : ℕ) : (shell K).card + (cavity K).card ≤ (box K).card := by
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro n h1 h2
    have h3 := (Finset.mem_filter.1 h1).2
    have h4 := (Finset.mem_filter.1 h2).2
    omega

/-- The row sum of an array with sites `d c_{n_i}`, `n_i` different points of the box, is `d⁻³`
times a part of the lattice sum of K6. -/
theorem row_aux {m K : ℕ} {d : ℝ} (hd : 0 < d) {nn : Fin m → Fin 3 → ℤ}
    (hinj : Function.Injective nn) (hbox : ∀ i, nn i ∈ box K) (i : Fin m) :
    ∑ l with l ≠ i, 1 / (d * ‖ctr (nn i) - ctr (nn l)‖) ^ 3
      ≤ (d ^ 3)⁻¹
        * ∑ n ∈ box K with 1 / 2 ≤ ‖ctr (nn i) - ctr n‖, 1 / ‖ctr (nn i) - ctr n‖ ^ 3 := by
  calc _ = ∑ l with l ≠ i, (d ^ 3)⁻¹ * (1 / ‖ctr (nn i) - ctr (nn l)‖ ^ 3) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_pow, one_div, mul_inv, one_div]
    _ = (d ^ 3)⁻¹ * ∑ n ∈ (Finset.univ.filter fun l => l ≠ i).image nn,
          1 / ‖ctr (nn i) - ctr n‖ ^ 3 := by
        rw [← Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => hinj h]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro n hn
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
        refine Finset.mem_filter.2 ⟨hbox l, ?_⟩
        have := ctr_dist fun h => (Finset.mem_filter.1 hl).2 (hinj h).symm
        linarith

end S1

/-- **Node S1, part (b), the arrays.**  There is `C`, depending on `q`, `p`, `C₀`, such
that for natural `b ≥ C`, `d = b⁸`, `K = shK p b`: `2 ≤ K ≤ C b¹⁶`, `b⁴⁸ ≤ C |cavity K|`, and for
all cells `P`, `H` of radius `b`, both directions `σ` and all `j ≤ |cavity K|` the array
`shellArr σ p b P H j` has at most `C b⁴⁸` sites and is admissible with distance `d` and
`row = C (1 + log K)/d³`. -/
theorem S1b_ShellArray_holds : S1b_ShellArray := by
  intro q p C₀ hs
  obtain ⟨C₆, hC₆, H⟩ := K6_LatticeSums_holds
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hs.dip_ne
  have hpi := Real.pi_pos
  obtain ⟨α, hα⟩ : ∃ α, α = 3 / 10 / (4 * Real.pi * ‖p‖) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  refine ⟨max (max (max C₆ α) (max (64 * α ^ 3) ((2 / α) ^ 3))) (max (4 / α) 1), by positivity,
    fun b hb => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = max (max (max C₆ α) (max (64 * α ^ 3) ((2 / α) ^ 3)))
    (max (4 / α) 1) := ⟨_, rfl⟩
  rw [← hC] at hb ⊢
  -- `K = ⌊α b¹⁶⌋`, and `α b¹⁶ ≥ 4`
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5, c6⟩ : ((C₆ ≤ C ∧ α ≤ C) ∧ 64 * α ^ 3 ≤ C ∧ (2 / α) ^ 3 ≤ C) ∧
      4 / α ≤ C ∧ 1 ≤ C := by simp only [← max_le_iff]; exact hC.ge
  have hb1 : (1 : ℝ) ≤ b := c6.trans hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hd : shD b = (b : ℝ) ^ 8 := rfl
  have hd0 : 0 < shD b := pow_pos hb0 8
  have hKe : shK p b = ⌊α * (b : ℝ) ^ 16⌋₊ := by
    rw [shK, hα, hd]
    congr 1
    ring
  have hbig : 4 ≤ α * (b : ℝ) ^ 16 := by
    have h1 : (b : ℝ) ^ 1 ≤ (b : ℝ) ^ 16 := pow_le_pow_right₀ hb1 (by norm_num)
    have h2 := (div_le_iff₀ hα0).1 (c5.trans hb)
    rw [pow_one] at h1
    nlinarith
  have hKle : (shK p b : ℝ) ≤ α * (b : ℝ) ^ 16 := by
    rw [hKe]; exact Nat.floor_le (by positivity)
  have hKge : α * (b : ℝ) ^ 16 < shK p b + 1 := by rw [hKe]; exact Nat.lt_floor_add_one _
  have hK2 : 2 ≤ shK p b := by
    have : (2 : ℝ) < shK p b + 1 := by linarith
    have : 2 < shK p b + 1 := by exact_mod_cast this
    omega
  obtain ⟨k1, -, -, -, k5, k6⟩ := H (shK p b) (by omega)
  refine ⟨hK2, hKle.trans (by gcongr), ?_, fun P H' hc σ j hj => ⟨?_, ?_⟩⟩
  · -- `K - 1 ≥ α b¹⁶ / 2`
    have h1 : ((shK p b : ℝ) - 1) ^ 3 ≤ (cavity (shK p b)).card := by
      have : ((shK p b - 1 : ℕ) : ℝ) = shK p b - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← this]
      exact_mod_cast k6
    have h2 : (α * (b : ℝ) ^ 16 / 2) ^ 3 ≤ ((shK p b : ℝ) - 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc (b : ℝ) ^ 48 = (2 / α) ^ 3 * (α * (b : ℝ) ^ 16 / 2) ^ 3 := by field_simp
      _ ≤ C * (cavity (shK p b)).card := by gcongr; exact h2.trans h1
  · -- the sites are different points of the box
    have h1 : (shell (shK p b)).card + j ≤ (4 * shK p b) ^ 3 := by
      rw [← k5]
      exact (Nat.add_le_add_left hj _).trans (S1.shell_cavity_card_le _)
    have h2 : ((shellArr σ p b P H' j).m : ℝ) ≤ (4 * (shK p b : ℝ)) ^ 3 := by
      change (((shell (shK p b)).card + j : ℕ) : ℝ) ≤ _
      exact_mod_cast h1
    calc _ ≤ (4 * (shK p b : ℝ)) ^ 3 := h2
      _ ≤ (4 * (α * (b : ℝ) ^ 16)) ^ 3 := by gcongr
      _ = 64 * α ^ 3 * (b : ℝ) ^ 48 := by ring
      _ ≤ _ := by gcongr
  · -- the array is admissible
    have hK1 : (1 : ℝ) ≤ shK p b := by exact_mod_cast (by omega : 1 ≤ shK p b)
    have hlog := Real.log_nonneg hK1
    obtain ⟨nn, hnn⟩ : ∃ nn : Fin ((shell (shK p b)).card + j) → Fin 3 → ℤ,
      nn = Fin.append (shellPt (shK p b)) fun l : Fin j => cavPt (shK p b) l := ⟨_, rfl⟩
    have hy : ∀ i, (shellArr σ p b P H' j).y i = shD b • ctr (nn i) := fun i => by rw [hnn]; rfl
    have hinj : Function.Injective nn := by
      obtain ⟨n', h1, h2⟩ := onLattice_shellArr σ p b P H' hj
      have h3 : ∀ i, nn i = n' i := fun i => by
        have h4 := (hy i).symm.trans (h2 i)
        have h5 := smul_right_injective E3 hd0.ne' h4
        funext a
        have h6 := congrArg (fun v : E3 => v a) h5
        simpa [ctr] using h6
      intro i l h
      exact h1 (by rw [← h3 i, ← h3 l, h])
    have hbox : ∀ i, nn i ∈ box (shK p b) := fun i => by
      rw [hnn]
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        have h1 : shellPt (shK p b) i ∈ shell (shK p b) := Subtype.coe_prop _
        exact (Finset.mem_filter.1 h1).1
      | right l =>
        rw [Fin.append_right]
        exact (Finset.mem_filter.1 (cavPt_mem (l.2.trans_le hj))).1
    have hdist : ∀ i l, ‖(shellArr σ p b P H' j).y i - (shellArr σ p b P H' j).y l‖
        = shD b * ‖ctr (nn i) - ctr (nn l)‖ := fun i l => by
      rw [hy, hy, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd0]
    refine ⟨fun i => ?_, fun i l hil => ?_, by positivity, fun i => ?_⟩
    · have key : ∀ (nn : Fin 3 → ℤ) (O : Isom3) (c : CellData), c = P ∨ c = H' →
          IsCell q b (C₀ * Real.exp (-(b : ℝ) / C₀)) (shD b • ctr nn)
            (c.Y.image fun a => shD b • ctr nn + O a) c.Z
            (fun l => tp O (shD b • ctr nn) (c.u l)) c.e := by
        rintro nn O c (rfl | rfl)
        · exact A11_CellTransport_holds _ _ _ _ _ _ _ _ hc.polar _ _
        · exact A11_CellTransport_holds _ _ _ _ _ _ _ _ hc.atom _ _
      refine key _ _ _ ?_
      change Fin ((shell (shK p b)).card + j) at i
      induction i using Fin.addCases with
      | left i => exact Or.inl (Fin.append_left _ _ i)
      | right l => exact Or.inr (Fin.append_right _ _ l)
    · rw [hdist]
      have := mul_le_mul_of_nonneg_left (S1.ctr_dist fun h => hil (hinj h)) hd0.le
      linarith
    · have h2 := k1 (ctr (nn i))
      have h3 := S1.row_aux hd0 hinj hbox i
      simp only [hdist]
      refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
      rw [← div_eq_inv_mul]
      gcongr

/-- **Node S1, the shell arrays**, from M2: the cells of part (a) (with H9 and M0, proved) and the
arrays of part (b) (proved). -/
theorem S1_ShellArray_of (h2 : M2_CellOfUnit) : S1_ShellArray :=
  ⟨S1a_of H9_HydrogenUnit_holds M0_Monotone_holds h2, S1b_ShellArray_holds⟩

end D69N
