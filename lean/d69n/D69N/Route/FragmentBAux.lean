/-
D69N formalization, second auxiliary file for the node S7 (`S7_FragmentB`): an almost empty ball in
the cavity.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.BallRemoval
public import D69N.Route.FragmentAAux

/-!
# S7: a state without electrons near some cavity site

* `S7.ctr_shell_cavity`, `S7.dist_shell_cavity`: the sites of the shell have distance `≥ 3d/2` from
  the cavity sites.
* `S7.count_le`: in a branch `Ψ_lab` every electron closer than `d/4` to a cavity site is an
  exterior electron, and the balls `B(z, d/4)` about different cavity sites are disjoint.
* `S7.exists_empty_ball`: so, on average over the `K'` cavity sites, the mean number of electrons in
  such a ball is at most `𝓜(Ψ)/K'`, and for one site it is not larger.
* `S7.exists_emptied`: by A12 a near-minimiser with mean number of electrons at most `1/2` in a ball
  can be changed into a near-minimiser that vanishes if an electron is in the half ball.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N.S7

variable {n : ℕ}

/-! ## The sites of the shell without cavity atoms -/

/-- Cavity sites are far from shell sites. -/
theorem ctr_shell_cavity {K : ℕ} {i j : Fin 3 → ℤ} (hi : i ∈ cavity K) (hj : j ∈ shell K) :
    ((K : ℝ) + 1) / 2 ≤ ‖ctr i - ctr j‖ := by
  have h2 := (Finset.mem_filter.1 hj).2
  obtain ⟨a, ha⟩ : ∃ a, |2 * j a + 1| = amax j := by
    rcases max_choice |2 * j 0 + 1| (max |2 * j 1 + 1| |2 * j 2 + 1|) with h | h
    · exact ⟨0, h.symm⟩
    · rcases max_choice |2 * j 1 + 1| |2 * j 2 + 1| with h' | h'
      · exact ⟨1, (h.trans h').symm⟩
      · exact ⟨2, (h.trans h').symm⟩
  refine le_trans ?_ (PiLp.norm_apply_le (ctr i - ctr j) a)
  have h3 := S5.ctr_abs_le hi a
  rw [← ha] at h2
  have h4 : 2 * (K : ℝ) + 1 ≤ |2 * (j a : ℝ) + 1| := by exact_mod_cast Int.add_one_le_of_lt h2
  have h6 : ctr j a = (2 * (j a : ℝ) + 1) / 2 := by simp [ctr]; ring
  have h7 : (K : ℝ) + 1 / 2 ≤ |ctr j a| := by rw [h6, abs_div, abs_two]; linarith
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
  linarith [abs_sub_abs_le_abs_sub (ctr j a) (ctr i a)]

/-- Without cavity atoms all sites have distance at least `3d/2` from the cavity sites. -/
theorem dist_shell_cavity (σ : ℤˣ) (p : E3) (b : ℕ) (P H : CellData) (hd : 0 ≤ shD b)
    (hK : 2 ≤ shK p b) (i : Fin (shellArr σ p b P H 0).m) {c : Fin 3 → ℤ}
    (hc : c ∈ cavity (shK p b)) :
    3 * shD b / 2 ≤ ‖shD b • ctr c - (shellArr σ p b P H 0).y i‖ := by
  have key : ∀ i : Fin ((shell (shK p b)).card + 0), Fin.append (shellPt (shK p b))
      (fun l : Fin 0 => cavPt (shK p b) l) i ∈ shell (shK p b) := fun i => by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact Subtype.coe_prop _
    | right l => exact l.elim0
  have h2 := ctr_shell_cavity hc (key i)
  have h3 : (2 : ℝ) ≤ shK p b := by exact_mod_cast hK
  change _ ≤ ‖shD b • ctr c - shD b • ctr _‖
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hd]
  nlinarith

/-- The arrays have at least one proton. -/
theorem shellArr_tot_nonempty {q : Quality} {σ : ℤˣ} {p : E3} {b j : ℕ} {P H : CellData}
    {η d row : ℝ} (h : (shellArr σ p b P H j).Ok q b η d row) (hK : 1 ≤ shK p b) :
    (shellArr σ p b P H j).tot.Nonempty := by
  have h1 : (fun a : Fin 3 => if a = 0 then (shK p b : ℤ) else 0) ∈ shell (shK p b) := by
    rw [shell, Finset.mem_filter, box, Fintype.mem_piFinset]
    refine ⟨fun a => ?_, ?_⟩
    · rw [Finset.mem_Ico]
      split_ifs <;> omega
    · simp only [amax, ite_true]
      exact lt_of_lt_of_le (lt_of_lt_of_le (by omega) (le_abs_self _)) (le_max_left _ _)
  have hS : 0 < (shell (shK p b)).card := Finset.card_pos.2 ⟨_, h1⟩
  have h2 := h.cell ⟨0, Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _)⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (h2.card_eq ▸ h2.pos)
  exact ⟨a, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ha⟩⟩

/-! ## Electrons near the cavity sites -/

/-- In every branch the electrons near cavity sites are exterior electrons. -/
theorem count_le {A : Arr} {A₀ b d : ℝ} {K : ℕ} {χ : Option (Fin A.m) → E3 → ℝ}
    (hχ : IsPartition A₀ b A.y χ) (hd : 0 < d) (hbd : b ≤ 5 * d / 4)
    (hfar : ∀ i, ∀ c ∈ cavity K, 3 * d / 2 ≤ ‖d • ctr c - A.y i‖)
    (lab : Fin n → Option (Fin A.m)) (Ψ : Wavefn n) {s : Spin n} {x : Pos n}
    (hx : branch χ lab Ψ s x ≠ 0) :
    ∑ c ∈ cavity K, ((Finset.univ.filter fun j => ‖x j - d • ctr c‖ < 2 * (d / 8)).card : ℝ)
      ≤ (grp lab none).card := by
  have h1 : ∀ c ∈ cavity K, ∀ j, ‖x j - d • ctr c‖ < 2 * (d / 8) → lab j = none := by
    intro c hc j hj
    rcases hl : lab j with _ | i
    · rfl
    · exfalso
      refine hx ?_
      have h2 : ∏ j, χ (lab j) (x j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [hl]
        refine hχ.supp i _ ?_
        have h4 := norm_sub_le_norm_sub_add_norm_sub (d • ctr c) (x j) (A.y i)
        rw [norm_sub_rev (d • ctr c) (x j)] at h4
        linarith [hfar i c hc]
      simp [branch, h2]
  have h2 : ∀ c ∈ cavity K, ∀ c' ∈ cavity K, c ≠ c' → Disjoint
      (Finset.univ.filter fun j => ‖x j - d • ctr c‖ < 2 * (d / 8))
      (Finset.univ.filter fun j => ‖x j - d • ctr c'‖ < 2 * (d / 8)) := by
    intro c _ c' _ hcc
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    have h3 := norm_sub_le_norm_sub_add_norm_sub (d • ctr c) (x j) (d • ctr c')
    rw [norm_sub_rev (d • ctr c) (x j), ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le] at h3
    linarith [mul_le_mul_of_nonneg_left (S1.ctr_dist hcc) hd.le]
  rw [← Nat.cast_sum, ← Finset.card_biUnion h2]
  exact_mod_cast Finset.card_le_card fun j hj => by
    obtain ⟨c, hc, hj⟩ := Finset.mem_biUnion.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 c hc j (Finset.mem_filter.1 hj).2⟩

/-- **Some cavity ball contains few electrons on average.** -/
theorem exists_empty_ball {A : Arr} {A₀ b d : ℝ} {K : ℕ} {χ : Option (Fin A.m) → E3 → ℝ}
    (hχ : IsPartition A₀ b A.y χ) (hd : 0 < d) (hbd : b ≤ 5 * d / 4)
    (hfar : ∀ i, ∀ c ∈ cavity K, 3 * d / 2 ≤ ‖d • ctr c - A.y i‖) (hK : (cavity K).Nonempty)
    {Ψ : Wavefn n} (hs : ∀ lab, Smooth (branch χ lab Ψ)) :
    ∃ c ∈ cavity K, (mean Ψ fun x => ((Finset.univ.filter fun j =>
      ‖x j - d • ctr c‖ < 2 * (d / 8)).card : ℝ)) ≤ A.mis χ Ψ / (cavity K).card := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin 3 → ℤ) → Pos n → ℝ, F = fun c x =>
    ((Finset.univ.filter fun j => ‖x j - d • ctr c‖ < 2 * (d / 8)).card : ℝ) := ⟨_, rfl⟩
  have hF1 : ∀ c, Measurable (F c) := fun c => by
    have : F c = fun x => ∑ j, if ‖x j - d • ctr c‖ < 2 * (d / 8) then (1 : ℝ) else 0 := by
      funext x
      simp [hF]
    rw [this]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (by fun_prop) measurable_const
  have hF2 : ∀ c x, |F c x| ≤ n := fun c x => by
    rw [hF, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_fin n).le)
  have hi : ∀ lab, ∀ c ∈ cavity K, M5.MInt (branch χ lab Ψ) (F c) := fun lab c _ =>
    M5.BM.mInt (hs lab) ⟨hF1 c, _, hF2 c⟩
  have hle : ∑ c ∈ cavity K, mean Ψ (F c) ≤ A.mis χ Ψ := by
    simp only [fun c => mean_branch hχ hs (hF1 c) (hF2 c)]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun lab _ => ?_
    rw [← M5.mean_sum _ (hi lab)]
    refine (M5.mean_mono (M5.MInt.sum _ (hi lab)) (M5.mInt_const (hs lab) (grp lab none).card)
      (Filter.Eventually.of_forall fun x s hx => ?_)).trans ?_
    · rw [hF]
      exact count_le hχ hd hbd hfar lab Ψ hx
    · rw [M5.mean_const]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (M5.nSq_nonneg _)
  by_contra! hc
  have h1 := Finset.sum_lt_sum_of_nonempty hK hc
  have hK0 : (0 : ℝ) < (cavity K).card := by exact_mod_cast Finset.card_pos.2 hK
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hK0.ne'] at h1
  rw [hF] at hle
  exact absurd hle (not_le.2 h1)

/-! ## Emptying the ball -/

/-- The energy form and the norm of a multiple of a state. -/
theorem forms_smul {Ψ : Wavefn n} (hΨ : Smooth Ψ) (c : ℝ) :
    nSq (A12.cut (fun _ => c) Ψ) = c ^ 2 * nSq Ψ ∧
    ∀ Y, formOn Y Finset.univ (A12.cut (fun _ => c) Ψ) = c ^ 2 * formOn Y Finset.univ Ψ := by
  refine ⟨by simp only [nSq, A12.norm_sq_cut, integral_const_mul, Finset.mul_sum], fun Y => ?_⟩
  have hk : kinOn Finset.univ (A12.cut (fun _ => c) Ψ) = c ^ 2 * kinOn Finset.univ Ψ := by
    have h : ∀ s j a x, ‖partialDeriv (A12.cut (fun _ => c) Ψ s) j a x‖ ^ 2
        = c ^ 2 * ‖partialDeriv (Ψ s) j a x‖ ^ 2 := fun s j a x => by
      have h1 : partialDeriv (A12.cut (fun _ => c) Ψ s) j a x = c * partialDeriv (Ψ s) j a x := by
        rw [partialDeriv, partialDeriv]
        unfold A12.cut
        rw [fderiv_const_mul ((hΨ s).1.differentiable (by simp)).differentiableAt]
        rfl
      rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [kinOn, h, integral_const_mul, Finset.mul_sum]
  have hm : mean (A12.cut (fun _ => c) Ψ) (coulOn Y Finset.univ)
      = c ^ 2 * mean Ψ (coulOn Y Finset.univ) := by
    simp only [mean, A12.norm_sq_cut, Finset.mul_sum, ← integral_const_mul, mul_left_comm]
  rw [formOn, hk, hm, formOn]
  ring

/-- **Emptying a ball** (A12), with the result normalised: a near-minimiser with mean number of
electrons at most `1/2` in `B(z₀, 2ϱ)` can be changed into a near-minimiser that vanishes on
configurations with an electron in `B(z₀, ϱ)`. -/
theorem exists_emptied : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Y : Finset E3) (Ψ : Wavefn n) (z₀ : E3)
    (ϱ δ : ℝ), 0 < ϱ → 0 ≤ δ → Smooth Ψ → Antisymm Ψ → nSq Ψ = 1 →
    formOn Y Finset.univ Ψ ≤ gsE n Y + δ →
    (mean Ψ fun x => ((Finset.univ.filter fun j => ‖x j - z₀‖ < 2 * ϱ).card : ℝ)) ≤ 1 / 2 →
    ∃ Φ : Wavefn n, Smooth Φ ∧ Antisymm Φ ∧ nSq Φ = 1 ∧
      (∀ s x, Φ s x ≠ 0 → ∀ j, ϱ ≤ ‖x j - z₀‖) ∧
      formOn Y Finset.univ Φ ≤ gsE n Y + 2 * δ + C / ϱ ^ 2 := by
  obtain ⟨C, hC, H⟩ := A12_BallRemoval_holds
  refine ⟨C, hC, fun n Y Ψ z₀ ϱ δ hϱ hδ hS ha hn hE ht => ?_⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = mean Ψ fun x =>
    ((Finset.univ.filter fun j => ‖x j - z₀‖ < 2 * ϱ).card : ℝ) := ⟨_, rfl⟩
  rw [← ht'] at ht
  obtain ⟨G, -, -, -, hG0, hGS, hGa, hGn, hGE⟩ := H n Y Ψ z₀ ϱ δ t hϱ hS ha hn hE ht'
  change Smooth (A12.cut G Ψ) at hGS
  change Antisymm (A12.cut G Ψ) at hGa
  change 1 - t ≤ nSq (A12.cut G Ψ) at hGn
  change formOn Y Finset.univ (A12.cut G Ψ) ≤ gsE n Y * nSq (A12.cut G Ψ) + δ + C * t / ϱ ^ 2 at hGE
  obtain ⟨ν, hν⟩ : ∃ ν, ν = nSq (A12.cut G Ψ) := ⟨_, rfl⟩
  rw [← hν] at hGn hGE
  have hν1 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  obtain ⟨g1, g2⟩ := forms_smul hGS (Real.sqrt ν)⁻¹
  rw [inv_pow, Real.sq_sqrt hν0.le] at g1 g2
  refine ⟨A12.cut (fun _ => (Real.sqrt ν)⁻¹) (A12.cut G Ψ), A12.smooth_cut contDiff_const hGS,
    A12.antisymm_cut (fun _ _ => rfl) hGa, by rw [g1, ← hν, inv_mul_cancel₀ hν0.ne'],
    fun s x hx j => ?_, ?_⟩
  · by_contra h
    exact hx (by simp [A12.cut, hG0 x j (not_le.1 h).le])
  · rw [g2, inv_mul_le_iff₀ hν0]
    have h1 : C * t / ϱ ^ 2 ≤ 1 / 2 * (C / ϱ ^ 2) := by
      have : 1 / 2 * (C / ϱ ^ 2) = C * (1 / 2) / ϱ ^ 2 := by ring
      rw [this]
      gcongr
    have h2 : 0 ≤ C / ϱ ^ 2 := by positivity
    nlinarith

end D69N.S7
