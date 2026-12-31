/-
D69N formalization, the route to `WitnessHartree`: auxiliary file for the nodes S5 and S7 (the two
fragments).  Everything in this file is proved, except that `S5.exists_setup` has the nodes C11 and
S1 (a) as visible hypotheses.
-/
module

public import D69N.Route.CoreEnergy
public import D69N.Route.Kernel
public import D69N.Route.Reading

/-!
# Lemmas for the fragments A and B

For both fragments:

* `S5.exists_setup`: what is chosen before the cut-off radius `b`.
* `S5.sixteen_mul_le`, `S5.le_voltage`, `S5.card_pos`: the size of the parameters.
* `S5.read_err`: for `d = b⁸` and `𝒩 + 𝓜 = O(b⁵)` the reading error of S4a is `O(1/b)`.
* `S5.ctr_abs_le`: the cavity in lattice units.

For fragment A:

* `S5.formOn_insert`, `S5.gsE_insert_le`: one more proton at `z`, without changing the wavefunction,
  costs `⟨Θ(z)⟩`.
* `S5.shellArr_W_succ`, `S5.W_succ_ge`: one more hydrogen atom changes the energy `W` by `-1/2` and
  the interactions `v` with the other sites, which are `O(b² row)` by K10.
* `S5.averaging`: some step of a telescoping sum is at least the average.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N.S5

variable {n : ℕ}

/-! ## The choices before `b`, the size of the parameters -/

/-- What the nodes C11 and S1 (a), with K1 and A4, provide before `b` is chosen. -/
theorem exists_setup (hP : C11_PolarUnit) (hS1 : S1a_ShellCells) :
    ∃ (q : Quality) (p : E3) (C₀ : ℝ), ShellSetup q p C₀ ∧
      (∀ s : ℝ, 0 < s → ∃ w, IsKernel q.c₀ s w) ∧
      (∀ (m : ℕ) (y : Fin m → E3) (b : ℝ), 0 < b → (∀ i l, i ≠ l → 4 * b ≤ ‖y i - y l‖) →
        ∃ χ, IsPartition q.A₀ b y χ) ∧
      ∀ b : ℕ, C₀ ≤ b → ∃ P H : CellData, ShellCells q p C₀ b P H := by
  obtain ⟨Y, Z, r, u, g, c, hU, a, ha⟩ := hP
  obtain ⟨c₀, hc₀, hK⟩ := K1_KernelExists_holds
  obtain ⟨A₀, ζ, hA₀, hp⟩ := A4_Localisation_holds.1
  have hne : dipVec Y (u 0).ψ ≠ 0 := fun h => ha (congrArg (fun v : E3 => v a) h)
  obtain ⟨q, C₀, hs, e1, e2, hc⟩ := hS1 Y Z r u g c c₀ A₀ hU hne hc₀ hA₀
  refine ⟨q, _, C₀, hs, by rw [e1]; exact hK, fun m y b hb hy => ?_, fun b hb => ?_⟩
  · obtain ⟨χ, hχ, -⟩ := hp m y b hb hy
    exact ⟨χ, by rw [e2]; exact hχ⟩
  · obtain ⟨P, H, -, h⟩ := hc b hb
    exact ⟨P, H, h⟩

/-- `16 b ≤ d` for `b ≥ 2`. -/
theorem sixteen_mul_le {b : ℕ} (hb : (2 : ℝ) ≤ b) : 16 * (b : ℝ) ≤ shD b := by
  have h : (2 : ℝ) ^ 7 ≤ (b : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hb 7
  rw [shD, pow_succ]
  nlinarith

theorem le_shD_sq {b : ℕ} (hb : (1 : ℝ) ≤ b) : (b : ℝ) ≤ shD b ^ 2 := by
  have h : (b : ℝ) ^ 1 ≤ (b : ℝ) ^ (8 * 2) := pow_le_pow_right₀ hb (by norm_num)
  rwa [pow_one, pow_mul] at h

/-- The voltage tends to `3/10`. -/
theorem le_voltage {p : E3} (hp : p ≠ 0) {b : ℕ} (hb : (1 : ℝ) ≤ b) :
    3 / 10 - 4 * Real.pi * ‖p‖ / b ≤ shV p b := by
  have hpi := Real.pi_pos
  have h1 : 4 * Real.pi * ‖p‖ / shD b ^ 2 ≤ 4 * Real.pi * ‖p‖ / b :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (le_shD_sq hb)
  linarith [le_shV hp (b := b) (by exact_mod_cast hb)]

/-- The cavity is not empty. -/
theorem card_pos {p : E3} {b : ℕ} {C : ℝ} (hb : (0 : ℝ) < b)
    (h : (b : ℝ) ^ 48 ≤ C * (cavity (shK p b)).card) : 0 < (cavity (shK p b)).card := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0, Nat.cast_zero, mul_zero] at h
  exact absurd h (not_le.2 (by positivity))

/-- The coordinates of a point of the cavity in lattice units. -/
theorem ctr_abs_le {K : ℕ} {n : Fin 3 → ℤ} (hn : n ∈ cavity K) (a : Fin 3) :
    |ctr n a| ≤ K / 2 := by
  have h2 := (Finset.mem_filter.1 hn).2
  have h3 : |2 * n a + 1| ≤ amax n := by
    fin_cases a <;> simp [amax]
  have h5 : |2 * (n a : ℝ) + 1| ≤ K := by exact_mod_cast h3.trans h2.le
  have h6 : ctr n a = (2 * (n a : ℝ) + 1) / 2 := by simp [ctr]; ring
  rw [h6, abs_div, abs_two]
  linarith

/-- The reading error of a near-minimiser is `O(1/b)`. -/
theorem read_err {C C₃ b ex mi : ℝ} (hC : 0 < C) (h3 : 0 < C₃) (hb : 1 ≤ b) (h1 : 0 ≤ ex)
    (h2 : 0 ≤ mi) (h : ex + mi ≤ C₃ * b ^ 5) :
    C * (b / (b ^ 8) ^ 2 * (1 + ex) + mi / b ^ 8) ≤ C * (1 + 2 * C₃) / b := by
  have hb0 : 0 < b := by linarith
  have e1 : b / (b ^ 8) ^ 2 * (1 + ex) ≤ (1 + C₃) / b := by
    have h5 : (1 : ℝ) ≤ b ^ 5 := one_le_pow₀ hb
    calc b / (b ^ 8) ^ 2 * (1 + ex) ≤ b / (b ^ 8) ^ 2 * ((1 + C₃) * b ^ 5) := by
          gcongr; nlinarith
      _ = (1 + C₃) * b ^ 6 / b ^ 16 := by ring
      _ ≤ _ := S1.div_pow_le (by linarith) hb (by norm_num)
  have e2 : mi / b ^ 8 ≤ C₃ / b :=
    (by gcongr; linarith : mi / b ^ 8 ≤ C₃ * b ^ 5 / b ^ 8).trans
      (S1.div_pow_le h3.le hb (by norm_num))
  calc _ ≤ C * ((1 + C₃) / b + C₃ / b) := by gcongr
    _ = _ := by ring

/-! ## One more proton -/

/-- The energy of the same wavefunction in the field of one more proton. -/
theorem formOn_insert (Y : Finset E3) {z : E3} (hz : z ∉ Y) {Ψ : Wavefn n} (hΨ : Smooth Ψ) :
    formOn (insert z Y) Finset.univ Ψ = formOn Y Finset.univ Ψ + mean Ψ (theta Y z) := by
  have h : mean Ψ (coulOn (insert z Y) Finset.univ)
      = mean Ψ fun x => coulOn Y Finset.univ x + theta Y z x :=
    congrArg (mean Ψ) (funext (coulOn_insert Y hz))
  rw [formOn, h, M5.mean_add (M5.mInt_coulOn hΨ _ _) (S4a.mInt_theta hΨ Y z), formOn]
  ring

/-- If `⟨Θ(z)⟩ ≤ t` for all near-minimisers, one more proton at `z` changes the energy by at most
`t`. -/
theorem gsE_insert_le {Y : Finset E3} {z : E3} (hz : z ∉ Y) {t : ℝ}
    (h : ∀ Ψ : Wavefn n, Smooth Ψ → Antisymm Ψ → nSq Ψ = 1 →
      formOn Y Finset.univ Ψ ≤ gsE n Y + 1 → mean Ψ (theta Y z) ≤ t) :
    gsE n (insert z Y) ≤ gsE n Y + t := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨Ψ, hS, ha, hn, hE⟩ := A1_CoreEnergy_holds.2.2 n Y (min δ 1) (lt_min hδ one_pos)
  have h1 := h Ψ hS ha hn (hE.trans (by gcongr; exact min_le_right _ _))
  have h2 := A1_CoreEnergy_holds.2.1 n (insert z Y) Ψ hS ha
  rw [hn, mul_one, formOn_insert Y hz hS] at h2
  linarith [min_le_left δ 1]

theorem extPot_nonneg (A : Arr) (χ : Option (Fin A.m) → E3 → ℝ) (Ψ : Wavefn n) (z : E3) :
    0 ≤ A.extPot χ Ψ z :=
  Finset.sum_nonneg fun _ _ => M5.mean_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity

/-! ## One more hydrogen atom -/

/-- The interaction of the mean charges of two moved cells `(site, isometry, cell)`. -/
noncomputable def cellInt (w : E3 → ℝ) (d : ℝ) (t t' : (Fin 3 → ℤ) × Isom3 × CellData) : ℝ :=
  ∑ a ∈ t.2.2.Y.image (fun a => d • ctr t.1 + t.2.1 a), S1.cPot w d t'.1 t'.2.1 t'.2.2 a
    - mean (tp t.2.1 (d • ctr t.1) (t.2.2.u 0)) fun x => ∑ j, S1.cPot w d t'.1 t'.2.1 t'.2.2 (x j)

/-- `v_{il}` of an array on the lattice depends on the two cells only. -/
theorem latArr_v {m : ℕ} (w : E3 → ℝ) (d : ℝ) (nn : Fin m → Fin 3 → ℤ) (O : Fin m → Isom3)
    (c : Fin m → CellData) (i l : Fin m) :
    (latArr d nn O c).v w i l = cellInt w d (nn i, O i, c i) (nn l, O l, c l) := rfl

theorem sum_pairs_succ {M : ℕ} (f : Fin (M + 1) → Fin (M + 1) → ℝ) :
    ∑ i, ∑ l with i < l, f i l = ∑ i : Fin M, ∑ l with i < l, f i.castSucc l.castSucc
      + ∑ i : Fin M, f i.castSucc (Fin.last M) := by
  have h : ∀ x : Fin M, ¬ Fin.last M < x.castSucc := fun x => (Fin.castSucc_lt_last x).not_gt
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, ite_true, h, lt_irrefl, ite_false, Finset.sum_const_zero,
    add_zero, Finset.sum_add_distrib]

theorem sum_ne_last {M : ℕ} (f : Fin (M + 1) → ℝ) :
    ∑ i : Fin M, f i.castSucc = ∑ l with l ≠ Fin.last M, f l := by
  have h : ∀ x : Fin M, x.castSucc ≠ Fin.last M := fun x => (Fin.castSucc_lt_last x).ne
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [h]

section Shell
variable {q : Quality} {σ : ℤˣ} {p : E3} {b j : ℕ} {P H : CellData} {η d row : ℝ}

/-- One more hydrogen atom adds its energy and its interactions with the other sites to `W`. -/
theorem shellArr_W_succ (w : E3 → ℝ) (σ : ℤˣ) (p : E3) (b : ℕ) (P H : CellData) (j : ℕ) :
    (shellArr σ p b P H (j + 1)).W w = (shellArr σ p b P H j).W w + H.e
      + ∑ i : Fin ((shell (shK p b)).card + j),
        (shellArr σ p b P H (j + 1)).v w i.castSucc (Fin.last _) := by
  have e1 : ∑ i, (shellArr σ p b P H (j + 1)).e i = ∑ i, (shellArr σ p b P H j).e i + H.e := by
    refine (Fin.sum_univ_castSucc (n := (shell (shK p b)).card + j) _).trans ?_
    simp only [shellArr, latArr]
    rw [append_last _ fun _ => H]
    simp only [append_castSucc _ fun _ => H]
    rfl
  have e2 : ∀ i l : Fin ((shell (shK p b)).card + j),
      (shellArr σ p b P H (j + 1)).v w i.castSucc l.castSucc = (shellArr σ p b P H j).v w i l := by
    intro i l
    refine (latArr_v w (shD b) _ _ _ _ _).trans (Eq.trans ?_ (latArr_v w (shD b) _ _ _ _ _).symm)
    rw [append_castSucc _ (cavPt _), append_castSucc _ fun _ => H, append_castSucc _ fun _ => _,
      append_castSucc _ (cavPt _), append_castSucc _ fun _ => H, append_castSucc _ fun _ => _]
  have e3 : ∑ i, ∑ l with i < l, (shellArr σ p b P H (j + 1)).v w i l
      = ∑ i : Fin ((shell (shK p b)).card + j), ∑ l with i < l,
          (shellArr σ p b P H (j + 1)).v w i.castSucc l.castSucc
        + ∑ i : Fin ((shell (shK p b)).card + j),
          (shellArr σ p b P H (j + 1)).v w i.castSucc (Fin.last _) := sum_pairs_succ _
  simp only [e2] at e3
  rw [Arr.W, e1, e3, Arr.W]
  change _ = _ + ∑ i : Fin ((shell (shK p b)).card + j), ∑ l with i < l, _ + H.e + _
  ring

/-- By K10 the interactions of the last atom are at least `-C b² row`. -/
theorem W_succ_ge {w : E3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : (shellArr σ p b P H (j + 1)).Ok q b η d row)
    (hv : ∀ i l, i ≠ l → |(shellArr σ p b P H (j + 1)).v w i l| ≤ C * (b : ℝ) ^ 2
      / ‖(shellArr σ p b P H (j + 1)).y i - (shellArr σ p b P H (j + 1)).y l‖ ^ 3) :
    H.e - C * (b : ℝ) ^ 2 * row
      ≤ (shellArr σ p b P H (j + 1)).W w - (shellArr σ p b P H j).W w := by
  have h1 : |∑ i : Fin ((shell (shK p b)).card + j),
      (shellArr σ p b P H (j + 1)).v w i.castSucc (Fin.last _)| ≤ C * (b : ℝ) ^ 2 * row := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i : Fin ((shell (shK p b)).card + j), C * (b : ℝ) ^ 2 *
          (1 / ‖(shellArr σ p b P H (j + 1)).y (Fin.last _)
            - (shellArr σ p b P H (j + 1)).y i.castSucc‖ ^ 3) :=
          Finset.sum_le_sum fun i _ => by
            have := hv i.castSucc (Fin.last _) (Fin.castSucc_lt_last i).ne
            rwa [norm_sub_rev, ← mul_one_div] at this
      _ ≤ C * (b : ℝ) ^ 2 * row := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (sum_ne_last (M := (shell (shK p b)).card + j) fun l =>
            1 / ‖(shellArr σ p b P H (j + 1)).y (Fin.last _)
              - (shellArr σ p b P H (j + 1)).y l‖ ^ 3).trans_le (h.row_le (Fin.last _))
  rw [shellArr_W_succ]
  linarith [(abs_le.1 h1).1]

/-- The next cavity site has distance at least `d` from all sites. -/
theorem shellArr_dist_next (h : (shellArr σ p b P H (j + 1)).Ok q b η d row)
    (i : Fin ((shell (shK p b)).card + j)) :
    d ≤ ‖shD b • ctr (cavPt (shK p b) j) - (shellArr σ p b P H j).y i‖ := by
  have e1 : (shellArr σ p b P H (j + 1)).y (Fin.last ((shell (shK p b)).card + j))
      = shD b • ctr (cavPt (shK p b) j) :=
    congrArg (fun n => shD b • ctr n) (append_last _ (cavPt _) j)
  have e2 : (shellArr σ p b P H (j + 1)).y (Fin.castSucc i) = (shellArr σ p b P H j).y i :=
    congrArg (fun n => shD b • ctr n) (append_castSucc _ (cavPt _) i)
  exact (h.sep (Fin.last ((shell (shK p b)).card + j)) (Fin.castSucc i)
    (Fin.castSucc_lt_last i).ne').trans_eq (congrArg₂ (fun u v : E3 => ‖u - v‖) e1 e2)

end Shell

/-! ## Averaging -/

/-- If the energies `E_k` are `W_k` up to `Λ` and `W_{k+1} - W_k ≥ -u` for all `k < K`, then some
step `E_{k+1} - E_k` is at least `-u - 2 Λ/K`. -/
theorem averaging (E W : ℕ → ℝ) {K : ℕ} {Λ u : ℝ} (hK : 0 < K) (h0 : E 0 ≤ W 0 + Λ)
    (hK' : W K - Λ ≤ E K) (hW : ∀ k < K, -u ≤ W (k + 1) - W k) :
    ∃ k < K, -u - 2 * Λ / K ≤ E (k + 1) - E k := by
  by_contra! hc
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∑ k ∈ Finset.range K, (E (k + 1) - E k) < ∑ _k ∈ Finset.range K, (-u - 2 * Λ / K) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hK.ne')
      fun k hk => hc k (Finset.mem_range.1 hk)
  have h2 : ∑ _k ∈ Finset.range K, -u ≤ ∑ k ∈ Finset.range K, (W (k + 1) - W k) :=
    Finset.sum_le_sum fun k hk => hW k (Finset.mem_range.1 hk)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  have h3 : (K : ℝ) * (-u - 2 * Λ / K) = K * -u - 2 * Λ := by
    field_simp
  linarith

end D69N.S5
