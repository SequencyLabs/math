/-
D69N formalization, the route to `WitnessHartree`: node C8 of `BLUEPRINT.md`, a stretched hydrogen
molecule and a distant hydrogen atom are a good unit, from the nodes C1, C2 (visible hypotheses).
-/
module

public import D69N.Route.HydrogenUnit
public import D69N.Route.UnionFrame
public import D69N.Route.UnionMargins

/-!
# Node C8: dimer plus hydrogen atom is a good unit

`C8_of`: for every dimer unit `D = {0, L e₃}` there are `c' > 0` and `b₄` such that for all natural
`b ≥ b₄` the three protons `P = {0, L e₃, b⁸ e₃}` with three electrons are a good unit on the window
`[.14, .46]` with margin `c'` and with a frame of two ground states.

## Proof

* C2 for the dimer (one ground state) and hydrogen (two ground states, H9) and F1 give orthonormal
  ground states `u_0, …, u_q`, `q + 1 ≤ 2`, with a gap `g > 0` (`unionFrame_of`); C1 gives the
  margin (`trimer_margin_of`).
* `C8.spinMul w Φ` multiplies the spin component `s` of the state `Φ` by `w(s)`, `w` symmetric.
  For `|w|² + |w'|² = 1` energy and norm of `Φ` are the sums over the two products, so both
  products of a ground state are ground states or zero (`C8.energy_spinMul_of_ground`).  With `w`
  the indicator function of `C8.ups s = m` (`m` spins up) this gives a ground state `v` in one
  sector (`C8.exists_sector_ground`).
* The spin flip `Θ` (`C8.spinFlip`) preserves norm and energy and maps the sector `m` to
  `3 - m ≠ m`.  Hence `⟨v, F Θv⟩ = 0` and `⟨Θv, F Θv⟩ = ⟨v, F v⟩` for every real function `F` of
  the positions (`C8.integral_doublet`); for `F = 1` this says that `v, Θv` are orthonormal.
* By the gap the ground states `v, Θv` lie in the span of `u_0, …, u_q`.  Since `q + 1 ≤ 2` the
  spans agree, and the gap holds for the frame `v, Θv` (`C8.sum_inner_sq_le`, `C8.exists_doublet`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C8

variable {N : ℕ}

/-! ## Energy and norm as sums over the spin configurations -/

/-- The energy of the spin component `s`. -/
noncomputable def compEnergy (mol : Molecule) (Φ : H1State N) (s : Spin N) : ℝ :=
  1 / 2 * (∑ j, ∑ a, ∫ x, ‖Φ.grad j a s x‖ ^ 2) + 1 * ∫ x, coulomb mol N x * ‖Φ.ψ s x‖ ^ 2

theorem energy_eq_sum (mol : Molecule) (Φ : H1State N) :
    energy (1 / 2) 1 mol Φ = ∑ s, compEnergy mol Φ s := by
  simp only [energy, H1State.kinetic, H1State.potential, compEnergy, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- The state `w(s) Φ(x, s)`, `w` a symmetric function of the spins. -/
noncomputable def spinMul (w : Spin N → ℂ) (hw : ∀ (π : Equiv.Perm (Fin N)) s, w (s ∘ π) = w s)
    (Φ : H1State N) : H1State N where
  ψ := fun s x => w s * Φ.ψ s x
  grad := fun j a s x => w s * Φ.grad j a s x
  ψ_memLp := fun s => (Φ.ψ_memLp s).const_mul _
  grad_memLp := fun j a s => (Φ.grad_memLp j a s).const_mul _
  weak := fun j a s => StateOps.hasWeakPartial_const_mul _ (Φ.weak j a s)
  antisymm := fun π s x => by
    rw [hw, Φ.antisymm π s x, mul_left_comm]
  coulomb_integrable := fun s => by
    simp only [StateOps.norm_mul_sq, mul_div_assoc]
    exact ⟨fun j y => ((Φ.coulomb_integrable s).1 j y).const_mul _,
      fun j k hjk => ((Φ.coulomb_integrable s).2 j k hjk).const_mul _⟩

section SpinMul

variable {w w' : Spin N → ℂ} (hw : ∀ (π : Equiv.Perm (Fin N)) s, w (s ∘ π) = w s)
  (hw' : ∀ (π : Equiv.Perm (Fin N)) s, w' (s ∘ π) = w' s)

theorem normSq_spinMul (Φ : H1State N) :
    (spinMul w hw Φ).normSq = ∑ s, ‖w s‖ ^ 2 * ∫ x, ‖Φ.ψ s x‖ ^ 2 := by
  simp only [H1State.normSq, spinMul, StateOps.norm_mul_sq, integral_const_mul]

theorem energy_spinMul (mol : Molecule) (Φ : H1State N) :
    energy (1 / 2) 1 mol (spinMul w hw Φ) = ∑ s, ‖w s‖ ^ 2 * compEnergy mol Φ s := by
  rw [energy_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [compEnergy, spinMul, StateOps.norm_mul_sq, integral_const_mul, ← Finset.mul_sum,
    mul_left_comm _ (‖w s‖ ^ 2)]
  ring

include hw' in
/-- If `|w|² + |w'|² = 1` and `Φ` is a multiple of a ground state, then so is `w Φ`. -/
theorem energy_spinMul_of_ground (h1 : ∀ s, ‖w s‖ ^ 2 + ‖w' s‖ ^ 2 = 1) {Y : Finset E3}
    {Φ : H1State N} (hΦ : energy (1 / 2) 1 (ofFinset Y) Φ = gsE N Y * Φ.normSq) :
    energy (1 / 2) 1 (ofFinset Y) (spinMul w hw Φ) = gsE N Y * (spinMul w hw Φ).normSq := by
  have e1 := groundEnergy_mul_normSq_le_energy one_half_pos zero_le_one (ofFinset Y)
    (spinMul w hw Φ)
  have e2 := groundEnergy_mul_normSq_le_energy one_half_pos zero_le_one (ofFinset Y)
    (spinMul w' hw' Φ)
  have e3 : energy (1 / 2) 1 (ofFinset Y) (spinMul w hw Φ)
      + energy (1 / 2) 1 (ofFinset Y) (spinMul w' hw' Φ) = energy (1 / 2) 1 (ofFinset Y) Φ := by
    rw [energy_spinMul, energy_spinMul, energy_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [← add_mul, h1, one_mul]
  have e4 : (spinMul w hw Φ).normSq + (spinMul w' hw' Φ).normSq = Φ.normSq := by
    rw [normSq_spinMul, normSq_spinMul, H1State.normSq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [← add_mul, h1, one_mul]
  have e5 : gsE N Y * (spinMul w hw Φ).normSq + gsE N Y * (spinMul w' hw' Φ).normSq
      = gsE N Y * Φ.normSq := by rw [← mul_add, e4]
  exact le_antisymm (by linarith) e1

end SpinMul

/-! ## Spin flip and spin sectors -/

/-- All spins reversed. -/
def flipS (s : Spin N) : Spin N := fun j => (s j).rev

theorem flipS_flipS (s : Spin N) : flipS (flipS s) = s := funext fun _ => Fin.rev_rev _

/-- The reversal of all spins as a permutation of the spin configurations. -/
def flipEquiv (N : ℕ) : Equiv.Perm (Spin N) := ⟨flipS, flipS, flipS_flipS, flipS_flipS⟩

theorem sum_flipS {M : Type*} [AddCommMonoid M] (f : Spin N → M) :
    ∑ s, f (flipS s) = ∑ s, f s := Equiv.sum_comp (flipEquiv N) f

/-- The state `ΘΦ(x, s) = Φ(x, s̄)`, `s̄` the reversed spins. -/
noncomputable def spinFlip (Φ : H1State N) : H1State N where
  ψ := fun s => Φ.ψ (flipS s)
  grad := fun j a s => Φ.grad j a (flipS s)
  ψ_memLp := fun s => Φ.ψ_memLp (flipS s)
  grad_memLp := fun j a s => Φ.grad_memLp j a (flipS s)
  weak := fun j a s => Φ.weak j a (flipS s)
  antisymm := fun π s x => Φ.antisymm π (flipS s) x
  coulomb_integrable := fun s => Φ.coulomb_integrable (flipS s)

theorem energy_spinFlip (mol : Molecule) (Φ : H1State N) :
    energy (1 / 2) 1 mol (spinFlip Φ) = energy (1 / 2) 1 mol Φ := by
  rw [energy_eq_sum, energy_eq_sum, ← sum_flipS (compEnergy mol Φ)]
  rfl

/-- The number of spins up. -/
def ups (s : Spin N) : ℕ := ∑ j, (s j : ℕ)

theorem ups_comp (π : Equiv.Perm (Fin N)) (s : Spin N) : ups (s ∘ π) = ups s :=
  Equiv.sum_comp π fun j => (s j : ℕ)

/-- For three electrons the flip changes the sector: `3 - m ≠ m`. -/
theorem ups_flipS_ne : ∀ s : Spin 3, ups (flipS s) ≠ ups s := by decide

/-! ## A state in one sector and its flip -/

/-- The pair `v, Θv`. -/
noncomputable def pair (v : H1State 3) : Fin 2 → H1State 3 := ![v, spinFlip v]

/-- Let `v` live in the sector `ups s = m`.  Every real function `F` of the positions acts on the
pair `v, Θv` as the scalar `⟨v, F v⟩`. -/
theorem integral_doublet {v : H1State 3} {m : ℕ} (hv : ∀ s, ups s ≠ m → ∀ x, v.ψ s x = 0)
    (F : Pos 3 → ℝ) (i j : Fin 2) :
    ∑ s, ∫ x, conj ((pair v i).ψ s x) * (F x : ℂ) * (pair v j).ψ s x
      = if i = j then (mean v.ψ F : ℂ) else 0 := by
  have h0 : ∀ s x, v.ψ s x = 0 ∨ v.ψ (flipS s) x = 0 := fun s x => by
    by_cases h : ups s = m
    · exact .inr (hv _ (h ▸ ups_flipS_ne s) x)
    · exact .inl (hv s h x)
  have h1 : ∀ s, ∫ x, conj (v.ψ s x) * (F x : ℂ) * v.ψ s x
      = ((∫ x, F x * ‖v.ψ s x‖ ^ 2 : ℝ) : ℂ) := fun s => by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h := Complex.conj_mul' (v.ψ s x)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← h]
    ring
  have h2 : ∑ s, ∫ x, conj (v.ψ s x) * (F x : ℂ) * v.ψ s x = (mean v.ψ F : ℂ) := by
    rw [mean, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => h1 s
  fin_cases i <;> fin_cases j
  · exact h2
  · refine Finset.sum_eq_zero fun s _ => integral_eq_zero_of_ae (.of_forall fun x => ?_)
    change conj (v.ψ s x) * (F x : ℂ) * v.ψ (flipS s) x = 0
    rcases h0 s x with h | h <;> simp [h]
  · refine Finset.sum_eq_zero fun s _ => integral_eq_zero_of_ae (.of_forall fun x => ?_)
    change conj (v.ψ (flipS s) x) * (F x : ℂ) * v.ψ s x = 0
    rcases h0 s x with h | h <;> simp [h]
  · exact (sum_flipS fun s => ∫ x, conj (v.ψ s x) * (F x : ℂ) * v.ψ s x).trans h2

/-- `v, Θv` is an orthonormal frame. -/
theorem frame_pair {v : H1State 3} {m : ℕ} (hv : ∀ s, ups s ≠ m → ∀ x, v.ψ s x = 0)
    (h1 : v.normSq = 1) : Frame fun i => (pair v i).ψ := by
  refine ⟨fun i => (pair v i).ψ_memLp, fun i j => ?_⟩
  have h := integral_doublet hv (fun _ => 1) i j
  have h2 : mean v.ψ (fun _ => 1) = 1 := by
    simp only [mean, one_mul]
    exact h1
  simp only [h2, Complex.ofReal_one, mul_one] at h
  exact h

/-- Symmetric functions of the positions are scalars on the span of `v, Θv`. -/
theorem scalarOn_pair {v : H1State 3} {m : ℕ} (hv : ∀ s, ups s ≠ m → ∀ x, v.ψ s x = 0) :
    ScalarOn fun i => (pair v i).ψ :=
  fun F _ _ _ => ⟨mean v.ψ F, fun i j => integral_doublet hv F i j⟩

/-! ## Change of the frame -/

/-- If `p ≥ q` orthonormal vectors `v_j` lie in the span of `q` orthonormal vectors `u_i`, the spans
agree, and `∑_i |⟨u_i, x⟩|² ≤ ∑_j |⟨v_j, x⟩|²`. -/
theorem sum_inner_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p q : ℕ}
    {u : Fin q → H} {v : Fin p → H} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (hqp : q ≤ p)
    (h : ∀ j, v j ∈ Submodule.span ℂ (Set.range u)) (x : H) :
    ∑ i, ‖(inner ℂ (u i) x : ℂ)‖ ^ 2 ≤ ∑ j, ‖(inner ℂ (v j) x : ℂ)‖ ^ 2 := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have hs : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range u) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact h j
    · rw [finrank_span_eq_card hu.linearIndependent, finrank_span_eq_card hv.linearIndependent]
      simpa using hqp
  set y : H := ∑ j, (inner ℂ (v j) x : ℂ) • v j with hy
  have h1 : ∀ z ∈ Submodule.span ℂ (Set.range v), (inner ℂ z (x - y) : ℂ) = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [inner_sub_right, hy, hv.inner_right_fintype, sub_self]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have h2 : ∀ i, (inner ℂ (u i) x : ℂ) = inner ℂ (u i) y := fun i => by
    have h3 := h1 (u i) (hs ▸ Submodule.subset_span ⟨i, rfl⟩)
    rwa [inner_sub_right, sub_eq_zero] at h3
  have h4 : ‖y‖ ^ 2 = ∑ j, ‖(inner ℂ (v j) x : ℂ)‖ ^ 2 := by
    have h5 := F1.norm_sub_proj_sq (ι := ContinuousLinearMap.id ℂ H) (u := v) hv x
    have h6 : (inner ℂ y (x - y) : ℂ) = 0 :=
      h1 y (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have h7 := norm_add_sq (𝕜 := ℂ) y (x - y)
    rw [add_sub_cancel, h6, map_zero, mul_zero, add_zero] at h7
    change ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ∑ j, ‖(inner ℂ (v j) x : ℂ)‖ ^ 2 at h5
    linarith
  rw [← h4]
  simp only [h2]
  exact hu.sum_inner_products_le y (s := Finset.univ)

/-- A state without defect lies in the span of the frame. -/
theorem mem_span_of_defect_eq_zero {q : ℕ} {U : Fin q → H1State N} (hU : Frame fun i => (U i).ψ)
    {v : H1State N} (hv : defect (fun i => (U i).ψ) v.ψ = 0) :
    v.toL2 ∈ Submodule.span ℂ (Set.range fun i => (U i).toL2) := by
  have ho : Orthonormal ℂ fun i => (U i).toL2 :=
    orthonormal_iff_ite.2 fun i j => by rw [C1.inner_toL2, hU.2]
  have h := F1.norm_sub_proj_sq (ι := ContinuousLinearMap.id ℂ (AntisymL2 N))
    (u := fun i => (U i).toL2) ho v.toL2
  simp only [ContinuousLinearMap.id_apply, C1.inner_toL2, H1State.norm_toL2_sq] at h
  have h1 : ‖v.toL2 - F1.proj (ContinuousLinearMap.id ℂ (AntisymL2 N)) (fun i => (U i).toL2) v.toL2‖
      ^ 2 = 0 := h.trans hv
  rw [sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ## The doublet -/

/-- Every normalised ground state of three electrons has a component in one sector that is, after
normalisation, a ground state. -/
theorem exists_sector_ground {Y : Finset E3} {Φ : H1State 3} (h1 : Φ.normSq = 1)
    (hE : energy (1 / 2) 1 (ofFinset Y) Φ = gsE 3 Y) : ∃ (m : ℕ) (v : H1State 3),
      (∀ s, ups s ≠ m → ∀ x, v.ψ s x = 0) ∧ v.normSq = 1 ∧
      energy (1 / 2) 1 (ofFinset Y) v = gsE 3 Y := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < ∫ x, ‖Φ.ψ s x‖ ^ 2 := by
    by_contra! h
    have h2 : Φ.normSq ≤ 0 := Finset.sum_nonpos fun s _ => h s
    rw [h1] at h2
    exact absurd h2 (by norm_num)
  let w : Spin 3 → ℂ := fun s => if ups s = ups s₀ then 1 else 0
  let w' : Spin 3 → ℂ := fun s => if ups s = ups s₀ then 0 else 1
  have hw : ∀ (π : Equiv.Perm (Fin 3)) s, w (s ∘ π) = w s := fun π s => by
    simp only [w, ups_comp]
  have hw' : ∀ (π : Equiv.Perm (Fin 3)) s, w' (s ∘ π) = w' s := fun π s => by
    simp only [w', ups_comp]
  have h2 : energy (1 / 2) 1 (ofFinset Y) (spinMul w hw Φ)
      = gsE 3 Y * (spinMul w hw Φ).normSq := by
    refine energy_spinMul_of_ground hw hw' (fun s => ?_) (by rw [hE, h1, mul_one])
    by_cases h : ups s = ups s₀ <;> simp [w, w', h]
  have h3 : 0 < (spinMul w hw Φ).normSq := by
    rw [normSq_spinMul]
    refine Finset.sum_pos' (fun s _ => mul_nonneg (sq_nonneg _)
      (integral_nonneg fun x => sq_nonneg _)) ⟨s₀, Finset.mem_univ _, ?_⟩
    simpa [w] using hs₀
  obtain ⟨c, h4, h5⟩ := (spinMul w hw Φ).exists_smul_normSq_eq_one h3
  refine ⟨ups s₀, (spinMul w hw Φ).smul c, fun s hs x => ?_, h4, ?_⟩
  · change c * (w s * Φ.ψ s x) = 0
    simp [w, hs]
  · rw [h5, h2, mul_div_cancel_right₀ _ h3.ne']

/-- At most two orthonormal ground states of three electrons with a gap: there are exactly two, a
ground state `v` in one sector and its flip `Θv`. -/
theorem exists_doublet {Y : Finset E3} {q : ℕ} (hq : q + 1 ≤ 2)
    {U : Fin (q + 1) → H1State 3} (hU : Frame fun i => (U i).ψ)
    (hE : ∀ i, energy (1 / 2) 1 (ofFinset Y) (U i) = gsE 3 Y) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ Φ : H1State 3, gsE 3 Y * Φ.normSq + g * defect (fun i => (U i).ψ) Φ.ψ
      ≤ energy (1 / 2) 1 (ofFinset Y) Φ) :
    ∃ v : Fin 2 → H1State 3, Frame (fun i => (v i).ψ) ∧ ScalarOn (fun i => (v i).ψ) ∧
      (∀ i, energy (1 / 2) 1 (ofFinset Y) (v i) = gsE 3 Y) ∧
      ∀ Φ : H1State 3, gsE 3 Y * Φ.normSq + g * defect (fun i => (v i).ψ) Φ.ψ
        ≤ energy (1 / 2) 1 (ofFinset Y) Φ := by
  obtain ⟨m, v, hv, hv1, hvE⟩ := exists_sector_ground (C1.nSq_eq_one_of_frame hU 0) (hE 0)
  have hF := frame_pair hv hv1
  have hG : ∀ i, energy (1 / 2) 1 (ofFinset Y) (pair v i) = gsE 3 Y := fun i => by
    fin_cases i
    · exact hvE
    · exact (energy_spinFlip _ v).trans hvE
  refine ⟨pair v, hF, scalarOn_pair hv, hG, fun Φ => le_trans ?_ (hgap Φ)⟩
  have hd : ∀ i, defect (fun i => (U i).ψ) (pair v i).ψ = 0 := fun i => by
    have h1 := hgap (pair v i)
    have h2 : (pair v i).normSq = 1 := C1.nSq_eq_one_of_frame hF i
    rw [hG, h2, mul_one] at h1
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hg)
      (C1.defect_nonneg hU (pair v i).ψ_memLp)
  have h3 := sum_inner_sq_le (u := fun i => (U i).toL2) (v := fun i => (pair v i).toL2)
    (orthonormal_iff_ite.2 fun i j => by rw [C1.inner_toL2, hU.2])
    (orthonormal_iff_ite.2 fun i j => by rw [C1.inner_toL2, hF.2]) hq
    (fun i => mem_span_of_defect_eq_zero hU (hd i)) Φ.toL2
  simp only [C1.inner_toL2] at h3
  have h4 : defect (fun i => (pair v i).ψ) Φ.ψ ≤ defect (fun i => (U i).ψ) Φ.ψ :=
    sub_le_sub_left h3 _
  exact add_le_add_right (mul_le_mul_of_nonneg_left h4 hg.le) _

end C8

open C8 in
/-- **Node C8, dimer plus hydrogen atom is a good unit** (from C1, C2).  For every dimer unit
`D = {0, L e₃}` there are `c' > 0` and `b₄` such that for all natural `b ≥ b₄` the protons
`P = {0, L e₃, b⁸ e₃}` with three electrons are a good unit on the window `[.14, .46]`: there are
two orthonormal ground states `v_0`, `v_1` and `g' > 0` with
`form(Φ) ≥ E_P(3) ‖Φ‖² + g' (‖Φ‖² - ∑_i |⟨v_i, Φ⟩|²)` for all states `Φ`; symmetric functions of the
positions act as scalars on the span of `v_0`, `v_1`; and
`c' |k - 3| ≤ E_P(k) - E_P(3) + t (k - 3)` for all `k` and all `t ∈ [.14, .46]`.  The margin `c'`
does not depend on `b`; the gap `g'` does.  The two ground states are related by the spin flip. -/
theorem C8_of (h1 : C1_UnionMargins) (h2 : C2_UnionGround) : C8_PolarUnitGood := by
  intro L g c u f hD
  obtain ⟨c', hc', b₁, hM⟩ := trimer_margin_of h1 H9_HydrogenUnit_holds hD
  obtain ⟨u', g₁, c₁, hU, -⟩ := H9_HydrogenUnit_holds
  have hU' := M0_Monotone_holds.2 _ _ _ _ _ _ _ _ (135 / 1000) (465 / 1000) hU (by norm_num)
    (by norm_num)
  obtain ⟨b₂, hG⟩ := unionFrame_of (r₁ := 0) (r₂ := 1) h2 hD.good hU' (by norm_num) (by norm_num)
  refine ⟨c', hc', max b₁ b₂, fun b hb => ?_⟩
  obtain ⟨hb1, hb2⟩ := max_le_iff.1 hb
  obtain ⟨hcard, hmargin⟩ := hM b hb1
  obtain ⟨q, hq, U, hU1, hU2, g', hg', hgap⟩ := hG b hb2
  simp only [pairY_trimer] at hU2 hgap
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_doublet hq hU1 hU2 hg' hgap
  exact ⟨g', v, hcard, by norm_num, hg', hc', hv1, hv3, hv4, hv2, hmargin⟩

end D69N
