import Results.Wall.Defs

/-! Package A12: the grid of cubic cells and the nuclei in a cell. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open D69N (E3 Pos Molecule)

noncomputable section

namespace Results.Wall

namespace CellsAux

/-- The corner `s k` of the cell of the grid with index `k`. -/
def gridPt (s : ℝ) (k : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun a => s * (k a : ℝ)

/-- The open cell of the grid of side `s` with index `k`. -/
def K (s : ℝ) (k : Fin 3 → ℤ) : Set E3 := cell s (gridPt s k)

/-- Membership in a cell of the grid, in coordinates. -/
theorem mem_K {s : ℝ} {k : Fin 3 → ℤ} {y : E3} :
    y ∈ K s k ↔ ∀ a, s * (k a : ℝ) < y a ∧ y a < s * (k a : ℝ) + s := Iff.rfl

/-- A coordinate is bounded by the norm. -/
theorem abs_apply_le (y : E3) (a : Fin 3) : |y a| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y a

/-- A cell is measurable. -/
theorem measurableSet_K (s : ℝ) (k : Fin 3 → ℤ) : MeasurableSet (K s k) := by
  have h : K s k = ⋂ a, {y : E3 | s * (k a : ℝ) < y a} ∩ {y : E3 | y a < s * (k a : ℝ) + s} := by
    ext y
    simp [mem_K]
  rw [h]
  refine MeasurableSet.iInter fun a => ?_
  have hm : Measurable fun y : E3 => y a := by fun_prop
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)

/-- A point lies in at most one cell. -/
theorem K_unique {s : ℝ} (hs : 0 < s) {k k' : Fin 3 → ℤ} {y : E3} (h : y ∈ K s k)
    (h' : y ∈ K s k') : k = k' := by
  funext a
  have h1 := (mem_K.1 h) a
  have h2 := (mem_K.1 h') a
  have h3 : (k a : ℝ) < (k' a : ℝ) + 1 :=
    lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; linarith) hs.le
  have h4 : (k' a : ℝ) < (k a : ℝ) + 1 :=
    lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; linarith) hs.le
  have h5 : k a < k' a + 1 := by exact_mod_cast h3
  have h6 : k' a < k a + 1 := by exact_mod_cast h4
  omega

/-- Different cells are disjoint. -/
theorem disjoint_K {s : ℝ} (hs : 0 < s) {k k' : Fin 3 → ℤ} (h : k ≠ k') :
    Disjoint (K s k) (K s k') :=
  Set.disjoint_left.2 fun _ h1 h2 => h (K_unique hs h1 h2)

/-- A coordinate hyperplane is a null set. -/
theorem volume_hyperplane (a : Fin 3) (c : ℝ) : volume {y : E3 | y a = c} = 0 := by
  have h := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (s := {f : Fin 3 → ℝ | f a = c})
    (measurableSet_eq_fun (measurable_pi_apply a) measurable_const).nullMeasurableSet
  refine h.trans ?_
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) a c

/-- Almost every point lies in a cell. -/
theorem ae_exists_K {s : ℝ} (hs : 0 < s) : ∀ᵐ y : E3, ∃ k, y ∈ K s k := by
  have h : ∀ᵐ y : E3, ∀ a : Fin 3, ∀ n : ℤ, y a ≠ s * (n : ℝ) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun n => ?_
    rw [ae_iff]
    simpa using volume_hyperplane a (s * (n : ℝ))
  filter_upwards [h] with y hy
  refine ⟨fun a => ⌊y a / s⌋, mem_K.2 fun a => ?_⟩
  have h1 : (⌊y a / s⌋ : ℝ) * s ≤ y a := (le_div_iff₀ hs).1 (Int.floor_le _)
  have h2 : y a < ((⌊y a / s⌋ : ℝ) + 1) * s := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one _)
  refine ⟨lt_of_le_of_ne (by rw [mul_comm]; exact h1) (Ne.symm (hy a _)), ?_⟩
  rw [add_mul, one_mul, mul_comm] at h2
  exact h2

/-- Almost every configuration has every electron in a cell. -/
theorem ae_forall_exists_K {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∀ᵐ x : Pos n, ∀ i, ∃ k, x i ∈ K s k :=
  ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure E3)) i).ae
      (ae_exists_K hs)

/-! ### Subdivision of a cell into small boxes -/

/-- The label of the box of side `t` with corner lattice at `q` that contains `y`. -/
def lab (t : ℝ) (q y : E3) : Fin 3 → ℕ := fun a => ⌊(y a - q a) / t⌋₊

/-- The labels that occur in a cell of side `s`. -/
def labs (s t : ℝ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (⌊s / t⌋₊ + 1)

/-- Points of a cell have their label in `labs`. -/
theorem lab_mem {s t : ℝ} (ht : 0 < t) {q y : E3} (hy : y ∈ cell s q) :
    lab t q y ∈ labs s t := by
  refine Fintype.mem_piFinset.2 fun a => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
  refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ ht.le)
  have := (hy a).2
  linarith

/-- Two points of a cell with the same label are within `2 t` of each other. -/
theorem norm_sub_le_of_lab {s t : ℝ} (ht : 0 < t) {q y z : E3} (hy : y ∈ cell s q)
    (hz : z ∈ cell s q) (h : lab t q y = lab t q z) : ‖y - z‖ ≤ 2 * t := by
  have hc : ∀ a, |y a - z a| ≤ t := by
    intro a
    have e : ⌊(y a - q a) / t⌋₊ = ⌊(z a - q a) / t⌋₊ := congrFun h a
    have hb : ∀ w : E3, w ∈ cell s q → (⌊(w a - q a) / t⌋₊ : ℝ) * t ≤ w a - q a ∧
        w a - q a < ((⌊(w a - q a) / t⌋₊ : ℝ) + 1) * t := by
      intro w hw
      have h0 : 0 ≤ (w a - q a) / t := div_nonneg (by linarith [(hw a).1]) ht.le
      exact ⟨(le_div_iff₀ ht).1 (Nat.floor_le h0), (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one _)⟩
    have h1 := hb y hy
    have h2 := hb z hz
    rw [e, add_mul, one_mul] at h1
    rw [add_mul, one_mul] at h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsq : ‖y - z‖ ^ 2 ≤ (2 * t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ => t ^ 2) fun a _ => ?_).trans ?_
    · rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc a) 2
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg t]
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 hsq

/-! ### Nuclei in a cell, and a position without nuclei -/

/-- A cell contains a bounded number of nuclei that are `δ`-separated. -/
theorem card_nuclei_le {s δ : ℝ} (hδ : 0 < δ) (mol : Molecule)
    (hsep : ∀ l m, l ≠ m → δ ≤ ‖mol.pos l - mol.pos m‖) (q : E3) (S : Finset (Fin mol.M))
    (hS : ∀ l ∈ S, mol.pos l ∈ cell s q) : S.card ≤ (labs s (δ / 4)).card := by
  have ht : 0 < δ / 4 := by linarith
  refine Finset.card_le_card_of_injOn (fun l => lab (δ / 4) q (mol.pos l))
    (fun l hl => lab_mem ht (hS l hl)) fun l hl m hm h => ?_
  by_contra hne
  have h1 := norm_sub_le_of_lab ht (hS l hl) (hS m hm) h
  have h2 := hsep l m hne
  linarith

/-- The `t`-th relative position seen from a window: a point of the diagonal. -/
def qpt (s : ℝ) (M t : ℕ) : E3 := WithLp.toLp 2 fun _ => -(((t : ℝ) + 1) * (s / ((M : ℝ) + 1)))

/-- The coordinates of `qpt`. -/
theorem qpt_apply (s : ℝ) (M t : ℕ) (a : Fin 3) :
    qpt s M t a = -(((t : ℝ) + 1) * (s / ((M : ℝ) + 1))) := rfl

/-- The window radius that goes with `M` relative positions. -/
def rho (M : ℕ) : ℝ := 1 / (40 * ((M : ℝ) + 1))

/-- The window radius is positive. -/
theorem rho_pos (M : ℕ) : 0 < rho M := by unfold rho; positivity

/-- The window radius is small. -/
theorem rho_lt (M : ℕ) : rho M < 1 / 20 := by
  unfold rho
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- Twenty window radii fit between two neighbouring positions. -/
theorem twenty_rho_le {s : ℝ} (hs : 1 ≤ s) (M : ℕ) : 20 * rho M ≤ s / ((M : ℝ) + 1) := by
  have h : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have e : 20 * rho M = (1 / 2) / ((M : ℝ) + 1) := by
    unfold rho
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) h.le

/-- The window of radius `10 ρ` lies in the cell. -/
theorem ball_subset_cell {s : ℝ} (hs : 1 ≤ s) {M t : ℕ} (ht : t < M) :
    Metric.ball (0 : E3) (10 * rho M) ⊆ cell s (qpt s M t) := by
  intro y hy a
  rw [mem_ball_zero_iff] at hy
  have h1 := abs_le.1 (abs_apply_le y a)
  have h2 := twenty_rho_le hs M
  have h3 := rho_pos M
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hu : 0 ≤ s / ((M : ℝ) + 1) := div_nonneg (by linarith) hM.le
  have hs' : s = ((M : ℝ) + 1) * (s / ((M : ℝ) + 1)) := by field_simp
  have htM : (t : ℝ) + 1 ≤ M := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e1 : s / ((M : ℝ) + 1) ≤ ((t : ℝ) + 1) * (s / ((M : ℝ) + 1)) :=
    le_mul_of_one_le_left hu (by linarith)
  have e2 : ((t : ℝ) + 1) * (s / ((M : ℝ) + 1)) + s / ((M : ℝ) + 1) ≤ s := by
    nlinarith [mul_le_mul_of_nonneg_right htM hu]
  rw [qpt_apply]
  constructor <;> linarith [h1.1, h1.2]

/-- The set of points `y` with `y - p` in the cell seen from the window is the grid cell. -/
theorem shift_cell (s : ℝ) (k : Fin 3 → ℤ) (q : E3) :
    {y : E3 | y - (gridPt s k - q) ∈ cell s q} = K s k := by
  ext y
  refine forall_congr' fun a => ?_
  have e : (y - (gridPt s k - q)) a = y a - (s * (k a : ℝ) - q a) := rfl
  have e' : gridPt s k a = s * (k a : ℝ) := rfl
  rw [e, e']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The window around the site lies in its grid cell. -/
theorem ball_subset_K {s r : ℝ} {k : Fin 3 → ℤ} {q : E3}
    (h : Metric.ball (0 : E3) r ⊆ cell s q) : Metric.ball (gridPt s k - q) r ⊆ K s k := by
  intro y hy
  rw [← shift_cell s k q]
  apply h
  rw [mem_ball_zero_iff, ← dist_eq_norm]
  exact hy

/-- Among `M` positions in a cell with fewer than `M` nuclei, one is free of nuclei. -/
theorem exists_free {s δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) (mol : Molecule)
    (hsep : ∀ l m, l ≠ m → δ ≤ ‖mol.pos l - mol.pos m‖) (k : Fin 3 → ℤ) {M : ℕ}
    (hM : (labs s (δ / 4)).card < M) :
    ∃ t < M, ∀ l, 10 * rho M ≤ ‖mol.pos l - (gridPt s k - qpt s M t)‖ := by
  classical
  by_contra h
  push Not at h
  choose f hf using fun t : Fin M => h t t.isLt
  have hmem : ∀ t : Fin M, mol.pos (f t) ∈ K s k := fun t =>
    ball_subset_K (ball_subset_cell hs t.isLt) (by rw [Metric.mem_ball, dist_eq_norm]; exact hf t)
  have hinj : Function.Injective f := by
    intro t t' e
    by_contra hne
    have h1 := hf t
    have h2 := hf t'
    rw [← e] at h2
    have h3 : ‖(gridPt s k - qpt s M t) - (gridPt s k - qpt s M t')‖ < 20 * rho M := by
      rw [← dist_eq_norm] at h1 h2 ⊢
      have := dist_triangle_left (gridPt s k - qpt s M t) (gridPt s k - qpt s M t')
        (mol.pos (f t))
      linarith
    have h4 := abs_apply_le ((gridPt s k - qpt s M t) - (gridPt s k - qpt s M t')) 0
    have e4 : ((gridPt s k - qpt s M t) - (gridPt s k - qpt s M t')) 0
        = (((t : ℕ) : ℝ) - ((t' : ℕ) : ℝ)) * (s / ((M : ℝ) + 1)) := by
      have e5 : ((gridPt s k - qpt s M t) - (gridPt s k - qpt s M t')) 0
          = (gridPt s k 0 - qpt s M t 0) - (gridPt s k 0 - qpt s M t' 0) := rfl
      rw [e5, qpt_apply, qpt_apply]
      ring
    have hu : 0 ≤ s / ((M : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
    have h5 : (1 : ℝ) ≤ |((t : ℕ) : ℝ) - ((t' : ℕ) : ℝ)| := by
      have hz : ((t : ℕ) : ℤ) - ((t' : ℕ) : ℤ) ≠ 0 := by
        have : (t : ℕ) ≠ (t' : ℕ) := fun e' => hne (Fin.ext e')
        omega
      exact_mod_cast Int.one_le_abs hz
    rw [e4, abs_mul, abs_of_nonneg hu] at h4
    have h6 := le_mul_of_one_le_left hu h5
    have h7 := twenty_rho_le hs M
    linarith
  have hcard := card_nuclei_le hδ mol hsep (gridPt s k) (Finset.univ.image f) (by
    intro l hl
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hl
    exact hmem t)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-! ### The cells near a ball -/

/-- The indices of the cells that can contain a point within `2 s` of `z`. -/
def box (s : ℝ) (z : E3) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun a => Finset.Icc (⌊z a / s⌋ - 3) (⌊z a / s⌋ + 4)

/-- `box` has `8³` elements. -/
theorem card_box (s : ℝ) (z : E3) : (box s z).card = 512 := by
  have h : ∀ n : ℤ, (Finset.Icc (n - 3) (n + 4)).card = 8 := by
    intro n
    rw [Int.card_Icc]
    omega
  simp [box, h]

/-- A cell that contains a point within `2 s` of `z` has its index in `box s z`. -/
theorem mem_box {s : ℝ} (hs : 0 < s) {k : Fin 3 → ℤ} {y z : E3} (hy : y ∈ K s k)
    (h : dist y z ≤ 2 * s) : k ∈ box s z := by
  refine Fintype.mem_piFinset.2 fun a => Finset.mem_Icc.2 ?_
  have h1 := (mem_K.1 hy) a
  have h2 : |y a - z a| ≤ 2 * s := by
    have := abs_apply_le (y - z) a
    rw [← dist_eq_norm] at this
    exact this.trans h
  have h3 := abs_le.1 h2
  have f1 : (⌊z a / s⌋ : ℝ) * s ≤ z a := (le_div_iff₀ hs).1 (Int.floor_le _)
  have f2 : z a < ((⌊z a / s⌋ : ℝ) + 1) * s := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one _)
  have g1 : (k a : ℝ) < (⌊z a / s⌋ : ℝ) + 3 :=
    lt_of_mul_lt_mul_left (by nlinarith [h1.1, h1.2, h3.1, h3.2]) hs.le
  have g2 : (⌊z a / s⌋ : ℝ) < (k a : ℝ) + 4 :=
    lt_of_mul_lt_mul_left (by nlinarith [h1.1, h1.2, h3.1, h3.2]) hs.le
  have g1' : k a < ⌊z a / s⌋ + 3 := by exact_mod_cast g1
  have g2' : ⌊z a / s⌋ < k a + 4 := by exact_mod_cast g2
  omega

end CellsAux

end Results.Wall
