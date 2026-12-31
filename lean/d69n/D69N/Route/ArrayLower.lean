/-
D69N formalization, the route to `WitnessHartree`: node M6 of `BLUEPRINT.md`, the lower bound for an
array, from the node M5 (visible hypothesis).
-/
module

public import D69N.Route.Localisation

/-!
# Node M6: the lower bound for an array

`M6_of`: under `ArrayHyp`, for every `n` and every antisymmetric `Ψ ∈ C_c^∞`,
`form_{tot}(Ψ) + μ (n - Z) ‖Ψ‖² ≥ (W - C m (b⁴ row² + η)) ‖Ψ‖² + c₁ (exc(Ψ) + mis(Ψ))`.

## Proof

* Localisation A4: `Ψ` is cut into pieces `Ψ_lab = ∏_j χ_{lab j}(x_j) Ψ`, one for each labelling
  `lab` of the electrons, and `form(Ψ) = ∑_lab (form(Ψ_lab) - ⟨∑_j debit(x_j)⟩_lab)`,
  `‖Ψ‖² = ∑_lab ‖Ψ_lab‖²`.
* `isBranch_branch`: every piece is a branch function.  It is antisymmetric in each group, an
  electron with the label `i` is within `b` of `y_i` (`χ_i = 0` elsewhere), and an exterior electron
  is farther than `b/2` from every site (`χ_i = 1` nearer, so that the other cut-offs vanish).
* The sum of M5 over all labellings is the claim.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

variable {n : ℕ}

/-- **The pieces of a localised state are branch functions.**  Let `χ` be a partition of unity of
radius `b` for the sites of the array `A`, and `Ψ ∈ C_c^∞` antisymmetric.  Then for every labelling
`lab` of the electrons `Ψ_lab = ∏_j χ_{lab j}(x_j) Ψ` satisfies `IsBranch A b lab`. -/
theorem isBranch_branch {A₀ b : ℝ} {A : Arr}
    {χ : Option (Fin A.m) → E3 → ℝ} (hχ : IsPartition A₀ b A.y χ) {Ψ : Wavefn n}
    (hΨ : Smooth Ψ) (ha : Antisymm Ψ) (lab : Fin n → Option (Fin A.m)) :
    IsBranch A b lab (branch χ lab Ψ) := by
  have h4 := (A4_Localisation_holds.2 A.m A₀ b A.y χ hχ n Ψ hΨ).2.2 lab
  have hne : ∀ s x, branch χ lab Ψ s x ≠ 0 → ∀ j, χ (lab j) (x j) ≠ 0 := by
    intro s x h j hj
    refine h ?_
    simp only [branch]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    simp
  refine ⟨h4.1, fun i => h4.2 _ ha, fun i s x h j hj => ?_, fun s x h j hj i => ?_⟩
  · have h1 := hne s x h j
    rw [show lab j = some i by simpa [grp] using hj] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hc
    exact h1 (hχ.supp i _ (not_le.1 hc).le)
  · have h1 := hne s x h j
    rw [show lab j = none by simpa [grp] using hj] at h1
    by_contra hc
    have h2 := hχ.one i (x j) (not_le.1 hc).le
    have h3 := hχ.sum_sq (x j)
    rw [Fintype.sum_option] at h3
    have h5 : χ (some i) (x j) ^ 2 ≤ ∑ l, χ (some l) (x j) ^ 2 :=
      Finset.single_le_sum (f := fun l => χ (some l) (x j) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [h2] at h5
    exact h1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith) (sq_nonneg (χ none (x j)))))

/-- **Node M6, lower bound for an array**, from M5.  For an admissible `Quality` there are
`C ≥ 1` and `c₁ > 0` such that under `ArrayHyp`, for every `n` and every antisymmetric
`Ψ ∈ C_c^∞`,
`form_{tot}(Ψ) + μ (n - Z) ‖Ψ‖² ≥ (W - C m (b⁴ row² + η)) ‖Ψ‖² + c₁ (exc(Ψ) + mis(Ψ))`. -/
theorem M6_of (h5 : M5_BranchInequality) : M6_ArrayLower := by
  intro q hq
  obtain ⟨C, c₁, hC, hc, h5⟩ := h5 q hq
  refine ⟨C, c₁, hC, hc, fun A b η d row μ w χ h n Ψ hΨ ha => ?_⟩
  obtain ⟨e1, e2, -⟩ := A4_Localisation_holds.2 A.m q.A₀ b A.y χ h.part n Ψ hΨ
  have hs := Finset.sum_le_sum fun lab (_ : lab ∈ Finset.univ) =>
    h5 A b η d row μ w χ h n lab _ (isBranch_branch h.part hΨ ha lab)
  have h6 : A.exc χ Ψ = ∑ lab, A.excBr lab (branch χ lab Ψ) := rfl
  have h7 : A.mis χ Ψ = ∑ lab, A.misplaced lab * nSq (branch χ lab Ψ) := rfl
  rw [e1, e2 A.tot, h6, h7]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs ⊢
  linarith

end D69N
