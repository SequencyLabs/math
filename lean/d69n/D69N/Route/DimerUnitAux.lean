/-
D69N formalization, the route to `WitnessHartree`: auxiliary facts for node C3
(`D69N/Route/DimerUnit.lean`): two electrons with spin and scalar functions of two positions.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.StatementsStage2
public import D69N.Route.Transport
public import D69N.Route.ComponentEquation

/-!
# Two electrons with spin and scalar functions of two positions

The energy of two electrons in the field of the protons `Y` is `form_Y(h) = ½ ‖∇h‖² + ∫ V |h|²` for
scalar functions `h ∈ H¹((ℝ³)²)`, without spin and symmetry.

* `C3.exists_state`: the state with the components `h(x₁,x₂)` for the spins `(↑,↓)`,
  `-h(x₂,x₁)` for `(↓,↑)` and `0` for parallel spins has twice the norm squared and twice the energy
  of `h`.  Hence `form_Y(h) ≥ E_Y(2) ‖h‖²` (`C3.scalar_ge`).
* `C3.sum_sform_comp`: the energy of a state is the sum of the forms of its spin components.  Hence
  every component of a ground state is a scalar minimiser (`C3.sform_comp_eq`).
* `C3.scalar_gap_of_good`: a gap for the states of a dimer gives the same gap for scalar functions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {N r : ℕ}

namespace C3

/-! ## Multiples and transported functions -/

/-- `c f` as an element of `H¹`. -/
noncomputable def scale (c : ℂ) (f : H1Fun N) : H1Fun N where
  ψ := fun x => c * f.ψ x
  grad := fun j a x => c * f.grad j a x
  ψ_memLp := f.ψ_memLp.const_mul c
  grad_memLp := fun j a => (f.grad_memLp j a).const_mul c
  weak := fun j a => StateOps.hasWeakPartial_const_mul c (f.weak j a)

theorem nSq_scale (c : ℂ) (f : H1Fun N) : (scale c f).nSq = ‖c‖ ^ 2 * f.nSq := by
  simp only [H1Fun.nSq, scale, norm_mul, mul_pow, integral_const_mul]

theorem sform_scale (V : Pos N → ℝ) (c : ℂ) (f : H1Fun N) :
    sform V (scale c f) = ‖c‖ ^ 2 * sform V f := by
  have h : ∀ x, V x * (‖c‖ ^ 2 * ‖f.ψ x‖ ^ 2) = ‖c‖ ^ 2 * (V x * ‖f.ψ x‖ ^ 2) := fun x => by ring
  simp only [sform, scale, norm_mul, mul_pow, h, integral_const_mul, ← Finset.mul_sum]
  ring

theorem weakEq_scale {V : Pos N → ℝ} {f : H1Fun N} {e : ℂ} (h : WeakEq V f fun x => e * f.ψ x)
    (c : ℂ) : WeakEq V (scale c f) fun x => e * (scale c f).ψ x := by
  intro φ hφ
  have h1 := congrArg (fun z => c * z) (h φ hφ)
  have a1 : ∀ (j : Fin N) (a : Fin 3) (x : Pos N), conj (partialDeriv φ j a x) * (c * f.grad j a x)
      = c * (conj (partialDeriv φ j a x) * f.grad j a x) := fun j a x => by ring
  have a2 : ∀ x, (V x : ℂ) * (conj (φ x) * (c * f.ψ x))
      = c * ((V x : ℂ) * (conj (φ x) * f.ψ x)) := fun x => by ring
  have a3 : ∀ x, conj (φ x) * (e * (c * f.ψ x)) = c * (conj (φ x) * (e * f.ψ x)) :=
    fun x => by ring
  simp only [scale, a1, a2, a3, integral_const_mul, ← Finset.mul_sum]
  rw [← h1]
  ring

/-- `‖f ∘ T‖ = ‖f‖` for `T = pull O v π`. -/
theorem nSq_pull (f : H1Fun N) (O : Fin N → Isom3) (v : Fin N → E3) (π : Equiv.Perm (Fin N)) :
    (f.pull O v π).nSq = f.nSq :=
  integral_comp_pull O v π fun x => ‖f.ψ x‖ ^ 2

/-- `form_V(f ∘ T) = form_V(f)` for `T = pull O v π` with `V ∘ T = V`. -/
theorem sform_pull {V : Pos N → ℝ} (f : H1Fun N) (O : Fin N → Isom3) (v : Fin N → E3)
    (π : Equiv.Perm (Fin N)) (hV : ∀ x, V (pull O v π x) = V x) :
    sform V (f.pull O v π) = sform V f := by
  have h1 := integral_comp_pull O v π fun x => V x * ‖f.ψ x‖ ^ 2
  simp only [hV] at h1
  have h2 : ∑ j, ∑ a, ∫ x, ‖(f.pull O v π).grad j a x‖ ^ 2
      = ∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2 := by
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [H1Fun.pull_grad]
    exact sum_integral_norm_isoMat_sq O v π (O j) (f.grad_memLp j)
  rw [sform, sform, h2, ← h1]
  rfl

/-! ## The exchange of the two electrons -/

theorem swap_swap (x : Pos 2) : (x ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = x := by
  funext j
  simp

theorem coulOn_swap (Y : Finset E3) (x : Pos 2) :
    coulOn Y Finset.univ (x ∘ Equiv.swap 0 1) = coulOn Y Finset.univ x := by
  simp [coulOn, Finset.sum_filter, Fin.sum_univ_two, norm_sub_rev (x 1) (x 0)]
  ring

/-- `h(x₂, x₁)` as an element of `H¹`. -/
noncomputable def swp (h : H1Fun 2) : H1Fun 2 :=
  h.pull (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun _ => 0) (Equiv.swap 0 1)

theorem swp_ψ (h : H1Fun 2) (x : Pos 2) : (swp h).ψ x = h.ψ (x ∘ Equiv.swap 0 1) :=
  congrArg h.ψ (pull_refl _ x)

theorem nSq_swp (h : H1Fun 2) : (swp h).nSq = h.nSq := nSq_pull h _ _ _

theorem sform_swp (Y : Finset E3) (h : H1Fun 2) :
    sform (coulOn Y Finset.univ) (swp h) = sform (coulOn Y Finset.univ) h :=
  sform_pull h _ _ _ fun x => by rw [pull_refl, coulOn_swap]

/-! ## Spin configurations of two electrons -/

theorem spin2_cases (s : Spin 2) : s = ![1, 0] ∨ s = ![0, 1] ∨ s 0 = s 1 := by
  revert s
  decide

theorem sum_spin2 {M : Type*} [AddCommMonoid M] (F : Spin 2 → M)
    (h : ∀ s : Spin 2, s 0 = s 1 → F s = 0) : ∑ s, F s = F ![1, 0] + F ![0, 1] := by
  have e : (Finset.univ : Finset (Spin 2)) = {![0, 0], ![1, 1], ![1, 0], ![0, 1]} := by decide
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h _ rfl, h _ rfl, zero_add, zero_add]

theorem up_down_swap : (![1, 0] : Spin 2) ∘ Equiv.swap 0 1 = ![0, 1] := by decide

theorem down_up_swap : (![0, 1] : Spin 2) ∘ Equiv.swap 0 1 = ![1, 0] := by decide

/-- `Φ(x₂, s₂, x₁, s₁) = -Φ(x₁, s₁, x₂, s₂)`. -/
theorem state_swap (Φ : H1State 2) (s : Spin 2) (x : Pos 2) :
    Φ.ψ (s ∘ Equiv.swap 0 1) (x ∘ Equiv.swap 0 1) = -Φ.ψ s x := by
  rw [Φ.antisymm, Equiv.Perm.sign_swap (by decide)]
  simp

/-! ## Energies -/

/-- The energy of a state is the sum of the forms of its components. -/
theorem sum_sform_comp (Y : Finset E3) (Φ : H1State N) :
    ∑ s, sform (coulOn Y Finset.univ) (A8.comp Φ s) = energy (1 / 2) 1 (ofFinset Y) Φ := by
  rw [energy_ofFinset]
  simp only [sform, A8.comp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- The state with the components `h(x₁, x₂)` for the spins `(↑, ↓)`, `-h(x₂, x₁)` for `(↓, ↑)` and
`0` for parallel spins has twice the norm squared and twice the energy of `h`. -/
theorem exists_state (h : H1Fun 2) : ∃ Φ : H1State 2,
    (∀ x, Φ.ψ ![1, 0] x = h.ψ x) ∧ (∀ x, Φ.ψ ![0, 1] x = -h.ψ (x ∘ Equiv.swap 0 1)) ∧
    (∀ s, s 0 = s 1 → ∀ x, Φ.ψ s x = 0) ∧ Φ.normSq = 2 * h.nSq ∧
    ∀ Y, energy (1 / 2) 1 (ofFinset Y) Φ = 2 * sform (coulOn Y Finset.univ) h := by
  let K : Spin 2 → H1Fun 2 := fun s => if s = ![1, 0] then h else
    if s = ![0, 1] then scale (-1) (swp h) else scale 0 h
  have p1 : K ![1, 0] = h := ite_eq_left rfl
  have p2 : K ![0, 1] = scale (-1) (swp h) := rfl
  have p3 : ∀ s : Spin 2, s 0 = s 1 → K s = scale 0 h := fun s hs => by
    have a1 : s ≠ ![1, 0] := by rintro rfl; revert hs; decide
    have a2 : s ≠ ![0, 1] := by rintro rfl; revert hs; decide
    simp only [K, a1, a2, ite_false]
  have m4 : ∀ (π : Equiv.Perm (Fin 2)) (s : Spin 2) (x : Pos 2),
      (K (s ∘ π)).ψ (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * (K s).ψ x := fun π s x => by
    have hπ : π = 1 ∨ π = Equiv.swap 0 1 := by revert π; decide
    rcases hπ with rfl | rfl
    · simp
    · have hs1 : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℂ) = -1 := by
        rw [Equiv.Perm.sign_swap (by decide)]
        norm_num
      rw [hs1]
      rcases spin2_cases s with rfl | rfl | hs
      · rw [up_down_swap, p1, p2]
        simp only [scale, swp_ψ, swap_swap]
      · rw [down_up_swap, p1, p2]
        simp only [scale, swp_ψ]
        ring
      · have hs' : (s ∘ Equiv.swap 0 1) 0 = (s ∘ Equiv.swap 0 1) 1 := by simp [hs]
        rw [p3 _ hs', p3 _ hs]
        simp [scale]
  let Φ : H1State 2 := H1State.mk' (fun s => (K s).ψ) (fun j a s => (K s).grad j a)
    (fun s => (K s).ψ_memLp) (fun j a s => (K s).grad_memLp j a) (fun j a s => (K s).weak j a) m4
  refine ⟨Φ, fun x => congrFun (congrArg H1Fun.ψ p1) x, fun x => ?_, fun s hs x => ?_, ?_,
    fun Y => ?_⟩
  · refine (congrFun (congrArg H1Fun.ψ p2) x).trans ?_
    simp only [scale, swp_ψ, neg_one_mul]
  · refine (congrFun (congrArg H1Fun.ψ (p3 s hs)) x).trans ?_
    simp only [scale, zero_mul]
  · have h1 : Φ.normSq = ∑ s, (K s).nSq := rfl
    rw [h1, sum_spin2 _ fun s hs => by rw [p3 s hs, nSq_scale]; simp, p1, p2, nSq_scale, nSq_swp]
    simp only [norm_neg, norm_one]
    ring
  · have h1 : ∀ s, A8.comp Φ s = K s := fun _ => rfl
    rw [← sum_sform_comp]
    simp only [h1]
    rw [sum_spin2 _ fun s hs => by rw [p3 s hs, sform_scale]; simp, p1, p2, sform_scale, sform_swp]
    simp only [norm_neg, norm_one]
    ring

/-- `form_Y(h) ≥ E_Y(2) ‖h‖²` for scalar functions, without spin and symmetry. -/
theorem scalar_ge (Y : Finset E3) (h : H1Fun 2) :
    gsE 2 Y * h.nSq ≤ sform (coulOn Y Finset.univ) h := by
  obtain ⟨Φ, -, -, -, a4, a5⟩ := exists_state h
  have h1 := groundEnergy_mul_normSq_le_energy one_half_pos zero_le_one (ofFinset Y) Φ
  rw [a4, a5] at h1
  change gsE 2 Y * (2 * h.nSq) ≤ _ at h1
  linarith

/-- Every component of a ground state is a scalar minimiser. -/
theorem sform_comp_eq {Y : Finset E3} {Φ : H1State 2}
    (hΦ : energy (1 / 2) 1 (ofFinset Y) Φ = gsE 2 Y * Φ.normSq) (s : Spin 2) :
    sform (coulOn Y Finset.univ) (A8.comp Φ s) = gsE 2 Y * (A8.comp Φ s).nSq := by
  have h1 : ∑ s, gsE 2 Y * (A8.comp Φ s).nSq
      = ∑ s, sform (coulOn Y Finset.univ) (A8.comp Φ s) := by
    rw [sum_sform_comp, hΦ, ← Finset.mul_sum]
    rfl
  exact ((Finset.sum_eq_sum_iff_of_le fun s _ => scalar_ge Y _).1 h1 s (Finset.mem_univ s)).symm

/-! ## The gap for scalar functions -/

/-- **The gap for scalar functions**, the field `gap` of `IsDimerUnit`.  Let the dimer be a good
unit with one ground state `u 0`, and let `f = √2 (u 0)(·, ↑↓)` be symmetric.  Then
`form(h) ≥ E ‖h‖² + g (‖h‖² - |⟨f, h⟩|²)` for all scalar `h ∈ H¹`, with the gap `g` of the unit. -/
theorem scalar_gap_of_good {L g c lo hi : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}
    (good : GoodUnit (r := 0) (dimer L) 2 u g c lo hi)
    (comp : ∀ x, f.ψ x = ((Real.sqrt 2 : ℝ) : ℂ) * (u 0).ψ ![1, 0] x)
    (symm : ∀ᵐ x : Pos 2, f.ψ (x ∘ Equiv.swap 0 1) = f.ψ x) (h : H1Fun 2) :
    gsE 2 (dimer L) * h.nSq + g * (h.nSq - ‖f.ovl h‖ ^ 2)
      ≤ sform (coulOn (dimer L) Finset.univ) h := by
  obtain ⟨Φ, a1, a2, a3, a4, a5⟩ := exists_state h
  have h1 := good.gap Φ
  rw [a4, a5] at h1
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le]
    norm_num
  have o1 : ovl (u 0).ψ Φ.ψ = ((Real.sqrt 2 : ℝ) : ℂ) * f.ovl h := by
    rw [ovl, sum_spin2 _ fun s hs => by simp [a3 s hs]]
    have b1 : ∀ x, (u 0).ψ ![1, 0] x = ((Real.sqrt 2 : ℝ) : ℂ) / 2 * f.ψ x := fun x => by
      rw [comp]
      linear_combination -((u 0).ψ ![1, 0] x / 2) * hs2
    have b2 : ∀ᵐ x : Pos 2, (u 0).ψ ![0, 1] x = -(((Real.sqrt 2 : ℝ) : ℂ) / 2 * f.ψ x) := by
      filter_upwards [symm] with x hxs
      have h1 := state_swap (u 0) ![1, 0] (x ∘ Equiv.swap 0 1)
      rwa [up_down_swap, swap_swap, b1, hxs] at h1
    have c1 : ∫ x, conj ((u 0).ψ ![1, 0] x) * Φ.ψ ![1, 0] x
        = ((Real.sqrt 2 : ℝ) : ℂ) / 2 * f.ovl h := by
      rw [H1Fun.ovl, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [b1, a1, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]
      ring
    have c2 : ∫ x, conj ((u 0).ψ ![0, 1] x) * Φ.ψ ![0, 1] x
        = ((Real.sqrt 2 : ℝ) : ℂ) / 2 * f.ovl h := by
      rw [H1Fun.ovl, ← integral_comp_perm (Equiv.swap 0 1) fun x => conj (f.ψ x) * h.ψ x,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [b2, symm] with x hb hs
      simp only [hb, a2, hs, map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]
      ring
    rw [c1, c2]
    ring
  have o2 : defect (fun i => (u i).ψ) Φ.ψ = 2 * h.nSq - 2 * ‖f.ovl h‖ ^ 2 := by
    have : nSq Φ.ψ = 2 * h.nSq := a4
    simp only [defect, Fin.sum_univ_one, this, o1, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt two_pos.le]
  rw [o2] at h1
  linarith

end C3

end D69N
