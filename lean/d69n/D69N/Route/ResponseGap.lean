/-
D69N formalization, the route to `WitnessHartree`: node Q1 of `BLUEPRINT.md`, parts (a) and (b):
the gap of two labelled hydrogen atoms and the inverse of their Hamiltonian.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.HydrogenGap
public import D69N.Route.StatementsStage1
public import D69N.Route.TensorGap

/-!
# Node Q1, parts (a) and (b)

`T = h_X + h_Y + 1` is the Hamiltonian of two labelled hydrogen atoms, `p(X,Y) = φ(X) φ(Y)`.

* `weakEq_iff_labForm`: `(-½Δ + V) f = G` weakly, `G ∈ L²`, if and only if `a(f, v) = ⟨G, v⟩` for
  all `v ∈ H¹`, where `a` is the form of `-½Δ + V` (test functions are dense in `H¹`, F3).
* `FormGap.exists_solution_of_gap`: if `a ≥ γ (1 - |e⟩⟨e|)`, `a(e, ·) = 0` and `g ⟂ e`, then there
  is `w ⟂ e` with `a(w, v) = ⟨g, v⟩` for all `v`: Lax–Milgram for `a + |e⟩⟨e|`.
* `Q1a_PairGap_holds`: the gap, from H4 (gap of one atom) and F6 (sum of two systems); `⟨φ, f⟩_X`
  vanishes if `f` is odd in `X` (`pin_eq_zero_of_odd`).
* `Q1b_PairSolve_holds`: the inverse of `T` on the orthogonal complement of `p`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {m k n N : ℕ}

/-! ## Solution of `T w = g` from a gap -/

namespace FormGap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : V →L[ℂ] H} {a : V →L⋆[ℂ] V →L[ℂ] ℂ}

/-- **The inverse on the complement of the ground state.**  Let `a ≥ 0` be a bounded Hermitian form
with Gårding's inequality, `‖ι e‖ = 1`, `a(e, ·) = 0` and `γ (‖ι u‖² - |⟪ι e, ι u⟫|²) ≤ a(u,u)` with
`γ > 0`.  For `g ⟂ ι e` there is `w` with `ι w ⟂ ι e` and `a(w, v) = ⟪g, ι v⟫` for all `v`. -/
theorem exists_solution_of_gap [CompleteSpace H] [CompleteSpace V]
    (ha : ∀ u v, a u v = conj (a v u)) (h0 : ∀ u, 0 ≤ (a u u).re)
    (hG : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u, c * ‖u‖ ^ 2 ≤ (a u u).re + C * ‖ι u‖ ^ 2)
    {e : V} (he1 : ‖ι e‖ = 1) (he0 : ∀ v, a e v = 0) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ u, γ * (‖ι u‖ ^ 2 - ‖(inner ℂ (ι e) (ι u) : ℂ)‖ ^ 2) ≤ (a u u).re)
    {g : H} (hg : inner ℂ (ι e) g = 0) :
    ∃ w : V, inner ℂ (ι e) (ι w) = 0 ∧ ∀ v : V, a w v = inner ℂ g (ι v) := by
  -- the form `b = a + |e⟩⟨e|`
  let L : V →L[ℂ] ℂ := (innerSL ℂ (ι e)).comp ι
  let b : V →L⋆[ℂ] V →L[ℂ] ℂ := a + gramForm L
  have hb : ∀ u v, b u v = a u v + conj (inner ℂ (ι e) (ι u) : ℂ) * inner ℂ (ι e) (ι v) :=
    fun u v => by
      change a u v + inner ℂ (inner ℂ (ι e) (ι u) : ℂ) (inner ℂ (ι e) (ι v) : ℂ) = _
      rw [RCLike.inner_apply, mul_comm]
  have hbre : ∀ u, (b u u).re = (a u u).re + ‖(inner ℂ (ι e) (ι u) : ℂ)‖ ^ 2 := fun u => by
    rw [hb, conj_mul_self_eq, Complex.add_re, Complex.ofReal_re]
  have hb0 : ∀ u, min γ 1 * ‖ι u‖ ^ 2 ≤ (b u u).re := fun u => by
    have h1 := hgap u
    have h2 := h0 u
    have h3 : ‖(inner ℂ (ι e) (ι u) : ℂ)‖ ^ 2 ≤ ‖ι u‖ ^ 2 := by
      have := norm_inner_le_norm (𝕜 := ℂ) (ι e) (ι u)
      rw [he1, one_mul] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have h4 := sq_nonneg ‖(inner ℂ (ι e) (ι u) : ℂ)‖
    have h5 : 0 < min γ 1 := lt_min hγ one_pos
    have h6 := mul_le_mul_of_nonneg_right (min_le_left γ 1) (sub_nonneg.2 h3)
    have h7 := mul_le_mul_of_nonneg_right (min_le_right γ 1) h4
    rw [hbre]
    linarith
  obtain ⟨c, hc, C, hC⟩ := hG
  -- coercivity of `b`
  have hμ : 0 < min γ 1 := lt_min hγ one_pos
  have hM : 0 < |C| + min γ 1 := by positivity
  obtain ⟨w, hw⟩ := exists_forall_form_add_eq_inner ι b (c := min γ 1 / (|C| + min γ 1) * c)
    (s := 0) (by positivity) (fun u => by
      have h1 := hC u
      have h2 : (a u u).re ≤ (b u u).re := by
        rw [hbre]
        linarith [sq_nonneg ‖(inner ℂ (ι e) (ι u) : ℂ)‖]
      have h3 : C * ‖ι u‖ ^ 2 ≤ |C| * ‖ι u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left (hb0 u) (abs_nonneg C)
      have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) hμ.le
      rw [zero_mul, add_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hM]
      linarith) g
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hw
  have hee : (inner ℂ (ι e) (ι e) : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he1]
    simp
  -- test with `e`
  have h1 : (inner ℂ (ι e) (ι w) : ℂ) = 0 := by
    have h2 := hw e
    rw [hb, ha, he0, map_zero, zero_add, hee, mul_one, ← inner_conj_symm g, hg, map_zero] at h2
    exact (map_eq_zero _).1 h2
  refine ⟨w, h1, fun v => ?_⟩
  rw [← hw v, hb, h1, map_zero, zero_mul, add_zero]

/-- **Bounds for the solution**: if `a(w, v) = ⟪g, ι v⟫` for all `v`, `ι w ⟂ ι e` and
`γ (‖ι u‖² - |⟪ι e, ι u⟫|²) ≤ a(u,u)`, then `γ ‖ι w‖ ≤ ‖g‖` and `γ a(w,w) ≤ ‖g‖²`. -/
theorem solution_bounds {e : V} {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ u, γ * (‖ι u‖ ^ 2 - ‖(inner ℂ (ι e) (ι u) : ℂ)‖ ^ 2) ≤ (a u u).re)
    {g : H} {w : V} (hwe : inner ℂ (ι e) (ι w) = 0) (hw : ∀ v : V, a w v = inner ℂ g (ι v)) :
    γ * ‖ι w‖ ≤ ‖g‖ ∧ γ * (a w w).re ≤ ‖g‖ ^ 2 := by
  have h1 := hgap w
  rw [hwe, norm_zero, zero_pow two_ne_zero, sub_zero] at h1
  have h2 : (a w w).re ≤ ‖g‖ * ‖ι w‖ := by
    rw [hw]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h3 : γ * ‖ι w‖ ≤ ‖g‖ := by
    rcases (norm_nonneg (ι w)).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h
      linarith
  refine ⟨h3, ?_⟩
  have h4 := mul_le_mul_of_nonneg_left h2 hγ.le
  have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg g)
  linarith

end FormGap

/-! ## The weak equation in terms of the form -/

/-- For `G ∈ L²` the equation `(-½Δ + V) f = G` holds weakly if and only if `a(f, v) = ⟨G, v⟩` for
every `v ∈ H¹`, where `V` is a labelled Coulomb potential and `a` the form of `-½Δ + V`. -/
theorem weakEq_iff_labForm (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ)
    (f : H1Fun N) {G : Pos N → ℂ} (hG : MemLp G 2 volume) :
    WeakEq (labPot C R c) f G ↔ ∀ v : ScalarSpace N,
      ScalarSpace.labForm C R c f.toS v = inner ℂ (hG.toLp G) (scalarIncl N v) := by
  -- for one function `g ∈ H¹`
  have key : ∀ g : H1Fun N,
      (1 / 2 * (∑ j, ∑ a, ∫ x, conj (g.grad j a x) * f.grad j a x)
        + ∫ x, (labPot C R c x : ℂ) * (conj (g.ψ x) * f.ψ x) = ∫ x, conj (g.ψ x) * G x) ↔
      ScalarSpace.labForm C R c f.toS g.toS = inner ℂ (hG.toLp G) (scalarIncl N g.toS) :=
    fun g => by
      rw [← ScalarSpace.labForm_toS, ScalarSpace.labForm_hermitian C R c f.toS,
        ← inner_conj_symm, ScalarSpace.incl_toS, inner_toLp g.ψ_memLp hG]
      exact (RingHom.injective (starRingEnd ℂ)).eq_iff.symm
  constructor
  · intro h v
    refine (dense_testFunctions_scalarSpace N).induction (P := fun v =>
      ScalarSpace.labForm C R c f.toS v = inner ℂ (hG.toLp G) (scalarIncl N v)) ?_ ?_ v
    · rintro _ ⟨g, hg, hgrad, rfl⟩
      refine (key g).1 ?_
      simp only [hgrad]
      exact h g.ψ hg
    · exact isClosed_eq (ScalarSpace.labForm C R c f.toS).continuous
        ((innerSL ℂ (hG.toLp G)).continuous.comp (scalarIncl N).continuous)
  · intro h φ hφ
    exact (key (H1Fun.ofTest φ hφ)).2 (h _)

theorem toLp_zero_fun (h : MemLp (fun _ : Pos N => (0 : ℂ)) 2 volume) : h.toLp _ = 0 :=
  MemLp.toLp_zero h

/-! ## Odd functions -/

/-- The partial inner product `⟨u, F⟩` over a block of electrons vanishes (a.e.) if `u` is even and
`F` is odd (a.e.) under the inversion of that block. -/
theorem pin_eq_zero_of_odd (e : Fin m ⊕ Fin k ≃ Fin n) {u : Pos m → ℂ} {F : Pos n → ℂ}
    (hu : ∀ y, u (-y) = u y)
    (hF : ∀ᵐ x, F (join e (-resL e x) (resR e x)) = -F x) :
    ∀ᵐ z, pin e u F z = 0 := by
  filter_upwards [pin_congr_ae e u hF] with z hz
  have h1 : pin e u (fun x => F (join e (-resL e x) (resR e x))) z = pin e u F z := by
    simp only [pin, resL_join, resR_join]
    rw [← integral_neg_eq_self (fun y : Pos m => conj (u y) * F (join e y z)) volume]
    simp only [hu]
  have h2 : pin e u (fun x => -F x) z = -pin e u F z := by
    simp only [pin, mul_neg, integral_neg]
  rw [h1, h2] at hz
  exact self_eq_neg.1 hz

/-! ## Two labelled hydrogen atoms -/

namespace PairGap

open HydrogenGap

/-- The two electrons as two blocks of one electron. -/
def blocks : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

/-- The form `a(f,g)` of `T = h_X + h_Y + 1` on `H¹((ℝ³)²)`. -/
noncomputable def pairForm : ScalarSpace 2 →L⋆[ℂ] ScalarSpace 2 →L[ℂ] ℂ :=
  ScalarSpace.labForm (fun _ => {0}) ∅ 1

theorem pairForm_self (f : H1Fun 2) : (pairForm f.toS f.toS).re = sform pairPot f := by
  rw [pairForm, ScalarSpace.labForm_self, Complex.ofReal_re, pairPot_eq_labPot]

/-- The ground state `p = φ ⊗ φ` as an element of `H¹`. -/
noncomputable def pairFun : H1Fun 2 := H1Fun.tens blocks hydFun hydFun

theorem pairFun_ψ (x : Pos 2) : pairFun.ψ x = (pairGs x : ℂ) := by
  change hydFun.ψ _ * hydFun.ψ _ = _
  rw [hydFun_ψ, hydFun_ψ, pairGs, Complex.ofReal_mul]
  rfl

theorem pairFun_nSq : pairFun.nSq = 1 := by
  have h := integral_norm_sq_tens blocks hydFun.ψ hydFun.ψ
  have h1 : ∫ y, ‖hydFun.ψ y‖ ^ 2 = 1 := hydFun_nSq
  rw [h1, one_mul] at h
  exact h

/-- `(h + ½) φ = 0` weakly. -/
theorem weakEq_hydFun : WeakEq (labPot (fun _ => {0}) ∅ (1 / 2)) hydFun fun _ => 0 := by
  refine (weakEq_iff_labForm _ _ _ hydFun (MemLp.zero' (p := 2))).2 fun v => ?_
  have h := FormGap.apply_eq_zero (V := ScalarSpace 1) (a := atomForm) atomForm_hermitian
    atomForm_nonneg atomForm_hydFun v
  rw [atomForm] at h
  rw [h, toLp_zero_fun, inner_zero_left]

/-- The potential of `T` is the sum of the potentials of the two atoms. -/
theorem labPot_add_labPot (x : Pos 2) :
    labPot (fun _ => {0}) ∅ (1 / 2) (resL blocks x)
      + labPot (fun _ => {0}) ∅ (1 / 2) (resR blocks x)
      = labPot (fun _ => {0}) ∅ 1 x := by
  rw [labPot_atom, labPot_atom, ← pairPot_eq_labPot]
  exact (pairPot_eq_add x).symm

/-- `T p = 0` weakly. -/
theorem weakEq_pairFun : WeakEq pairPot pairFun fun _ => 0 := by
  have h := weakEq_tens blocks (MemLp.zero' (p := 2)) (MemLp.zero' (p := 2))
    weakEq_hydFun weakEq_hydFun
  simp only [labPot_add_labPot, tens, zero_mul, mul_zero, add_zero] at h
  rw [pairPot_eq_labPot]
  exact h

/-- `⟨p, f⟩` as an inner product in `L²`. -/
theorem inner_pairFun {f : Pos 2 → ℂ} (hf : MemLp f 2 volume) :
    inner ℂ (scalarIncl 2 pairFun.toS) (hf.toLp f) = ovlGs f := by
  rw [ScalarSpace.incl_toS, inner_toLp pairFun.ψ_memLp hf, ovlGs]
  simp only [pairFun_ψ, Complex.conj_ofReal]

/-- H4 in the form in which F6 uses it: `h + ½ ≥ ⅜ (1 - |φ⟩⟨φ|)`. -/
theorem hydrogen_gap (f : H1Fun 1) : 0 * f.nSq + 3 / 8 * (f.nSq - ‖hydFun.ovl f‖ ^ 2)
    ≤ sform (labPot (fun _ => {0}) ∅ (1 / 2)) f := by
  have h := H4_HydrogenGap_holds f
  have h1 : hydFun.ovl f = ∫ x : Pos 1, (hyd (x 0) : ℂ) * f.ψ x := by
    simp only [H1Fun.ovl, hydFun_ψ, Complex.conj_ofReal]
  have h2 : sform (labPot (fun _ => {0}) ∅ (1 / 2)) f = sform atomPot f + 1 / 2 * f.nSq := by
    rw [← atomForm_self, atomForm, ScalarSpace.labForm_self, Complex.ofReal_re]
  rw [h1, h2]
  linarith

/-- `T ≥ ⅜ (1 - P_X) + ⅜ (1 - P_Y)`, where `P_X`, `P_Y` project onto `φ` in one variable. -/
theorem pair_gap_two (f : H1Fun 2) :
    3 / 8 * (f.nSq - ∫ z, ‖pin blocks hydFun.ψ f.ψ z‖ ^ 2)
      + 3 / 8 * (f.nSq - ∫ x, ‖pin (swapB blocks) hydFun.ψ f.ψ x‖ ^ 2)
      ≤ sform pairPot f := by
  have h := claim_one blocks hydFun_nSq hydFun_nSq _ _ _ _ _ _ hydrogen_gap
    hydrogen_gap _ _ _ labPot_add_labPot f
  simp only [labPot_add_labPot] at h
  rw [pairPot_eq_labPot]
  linarith

/-- `‖P_X f‖² + ‖P_Y f‖² ≤ ‖f‖² + |⟨p, f⟩|²`, `‖P_X f‖ ≤ ‖f‖`, `‖P_Y f‖ ≤ ‖f‖`. -/
theorem pair_proj (f : H1Fun 2) :
    (∫ z, ‖pin blocks hydFun.ψ f.ψ z‖ ^ 2)
        + (∫ x, ‖pin (swapB blocks) hydFun.ψ f.ψ x‖ ^ 2)
        ≤ f.nSq + ‖ovlGs f.ψ‖ ^ 2 ∧
      (∫ z, ‖pin blocks hydFun.ψ f.ψ z‖ ^ 2) ≤ f.nSq ∧
      (∫ x, ‖pin (swapB blocks) hydFun.ψ f.ψ x‖ ^ 2) ≤ f.nSq := by
  have h := claim_two blocks hydFun_nSq hydFun_nSq f
  have h1 : ∫ x, conj (tens blocks hydFun.ψ hydFun.ψ x) * f.ψ x = ovlGs f.ψ := by
    rw [ovlGs]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h2 : tens blocks hydFun.ψ hydFun.ψ x = (pairGs x : ℂ) := pairFun_ψ x
    simp only [h2, Complex.conj_ofReal]
  rwa [h1] at h

/-- `T ≥ ⅜ (1 - |p⟩⟨p|)`. -/
theorem pair_gap (f : H1Fun 2) : 3 / 8 * (f.nSq - ‖ovlGs f.ψ‖ ^ 2) ≤ sform pairPot f := by
  have h1 := pair_gap_two f
  have h2 := (pair_proj f).1
  linarith

theorem hydFun_neg (y : Pos 1) : hydFun.ψ (-y) = hydFun.ψ y := by
  rw [hydFun_ψ, hydFun_ψ, hyd, hyd, Pi.neg_apply, norm_neg]

/-- `P_X f = 0` if `f` is odd in `X`. -/
theorem proj_zero {f : H1Fun 2} (h : ∀ᵐ x, f.ψ (negAt 0 x) = -f.ψ x) :
    ∫ z, ‖pin blocks hydFun.ψ f.ψ z‖ ^ 2 = 0 := by
  have e : ∀ x : Pos 2, join blocks (-resL blocks x)
      (resR blocks x) = negAt 0 x := fun x => by
    rw [negAt_zero]
    funext j
    fin_cases j <;> rfl
  refine integral_eq_zero_of_ae ?_
  filter_upwards [pin_eq_zero_of_odd blocks hydFun_neg
    (by simpa only [e] using h)] with z hz
  simp [hz]

/-- `P_Y f = 0` if `f` is odd in `Y`. -/
theorem proj_one {f : H1Fun 2} (h : ∀ᵐ x, f.ψ (negAt 1 x) = -f.ψ x) :
    ∫ x, ‖pin (swapB blocks) hydFun.ψ f.ψ x‖ ^ 2 = 0 := by
  have e : ∀ x : Pos 2, join (swapB blocks)
      (-resL (swapB blocks) x)
      (resR (swapB blocks) x) = negAt 1 x := fun x => by
    rw [negAt_one]
    funext j
    fin_cases j <;> rfl
  refine integral_eq_zero_of_ae ?_
  filter_upwards [pin_eq_zero_of_odd (swapB blocks) hydFun_neg
    (by simpa only [e] using h)] with z hz
  simp [hz]

/-! ## The form on the Hilbert space -/

theorem pairForm_hermitian (u v : ScalarSpace 2) : pairForm u v = conj (pairForm v u) :=
  ScalarSpace.labForm_hermitian _ _ _ u v

theorem pairForm_garding : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ u : ScalarSpace 2,
    c * ‖u‖ ^ 2 ≤ (pairForm u u).re + C * ‖scalarIncl 2 u‖ ^ 2 :=
  ⟨1 / 4, by norm_num, _, ScalarSpace.labForm_garding _ _ _⟩

/-- The gap, for elements of the Hilbert space `H¹`. -/
theorem pairForm_gap (u : ScalarSpace 2) : 3 / 8 * (‖scalarIncl 2 u‖ ^ 2
    - ‖(inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 u) : ℂ)‖ ^ 2) ≤ (pairForm u u).re := by
  obtain ⟨f, rfl⟩ := ScalarSpace.exists_h1Fun u
  rw [ScalarSpace.norm_incl_toS_sq, ScalarSpace.incl_toS f, inner_pairFun, pairForm_self]
  exact pair_gap f

theorem norm_pairFun : ‖scalarIncl 2 pairFun.toS‖ = 1 := by
  have h := ScalarSpace.norm_incl_toS_sq pairFun
  rw [pairFun_nSq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem pairForm_nonneg (u : ScalarSpace 2) : 0 ≤ (pairForm u u).re := by
  have h1 := pairForm_gap u
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (scalarIncl 2 pairFun.toS) (scalarIncl 2 u)
  rw [norm_pairFun, one_mul] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

/-- `T w = G` in terms of the form. -/
theorem weakEq_pairPot_iff (w : H1Fun 2) {G : Pos 2 → ℂ} (hG : MemLp G 2 volume) :
    WeakEq pairPot w G ↔
      ∀ v : ScalarSpace 2, pairForm w.toS v = inner ℂ (hG.toLp G) (scalarIncl 2 v) := by
  rw [pairPot_eq_labPot]
  exact weakEq_iff_labForm _ _ _ w hG

/-- `w` is the response to `G`, in terms of the form. -/
theorem isResponse_iff (w : H1Fun 2) {G : Pos 2 → ℂ} (hG : MemLp G 2 volume) :
    IsResponse G w ↔ inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 w.toS) = 0 ∧
      ∀ v : ScalarSpace 2, pairForm w.toS v = inner ℂ (hG.toLp G) (scalarIncl 2 v) := by
  rw [IsResponse, weakEq_pairPot_iff w hG, ScalarSpace.incl_toS w, inner_pairFun]

theorem pairForm_pairFun (v : ScalarSpace 2) : pairForm pairFun.toS v = 0 := by
  rw [(weakEq_pairPot_iff pairFun (MemLp.zero' (p := 2))).1 weakEq_pairFun v, toLp_zero_fun,
    inner_zero_left]

/-- Bounds for `T w = g`, `w ⟂ p`: `⅜ ‖w‖ ≤ ‖g‖` and `⅜ T(w,w) ≤ ‖g‖²`. -/
theorem pair_solution_bounds {g : Lp ℂ 2 (volume : Measure (Pos 2))} {w : ScalarSpace 2}
    (h1 : inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 w) = 0)
    (h2 : ∀ v : ScalarSpace 2, pairForm w v = inner ℂ g (scalarIncl 2 v)) :
    3 / 8 * ‖scalarIncl 2 w‖ ≤ ‖g‖ ∧ 3 / 8 * (pairForm w w).re ≤ ‖g‖ ^ 2 := by
  have h0 := @FormGap.solution_bounds (Lp ℂ 2 (volume : Measure (Pos 2))) (ScalarSpace 2)
    _ _ _ _ (scalarIncl 2) pairForm
  exact h0 (by norm_num) pairForm_gap h1 h2

end PairGap

/-! ## The nodes -/

open PairGap in
/-- **Q1, part (a): gap of two labelled hydrogen atoms.**  Let `T = h_X + h_Y + 1` on `H¹((ℝ³)²)`,
`h = -½Δ - 1/|x|`, and `p(X,Y) = φ(X) φ(Y)`.  Then `p ∈ H¹`, `‖p‖ = 1`, `T p = 0`;
`T ≥ ⅜ (1 - |p⟩⟨p|)`; `T ≥ ⅜` on the functions that are odd in `X`, and on those that are odd in
`Y`; and `T ≥ ¾` on the functions that are odd in `X` and odd in `Y`. -/
theorem Q1a_PairGap_holds : Q1a_PairGap := by
  refine ⟨⟨pairFun, pairFun_ψ, pairFun_nSq, weakEq_pairFun⟩, pair_gap, fun f i h => ?_,
    fun f h => ?_⟩
  · have h1 := pair_gap_two f
    obtain ⟨-, h2, h3⟩ := pair_proj f
    fin_cases i
    · rw [proj_zero h] at h1
      linarith
    · rw [proj_one h] at h1
      linarith
  · have h1 := pair_gap_two f
    rw [proj_zero (h 0), proj_one (h 1)] at h1
    linarith

open PairGap in
/-- **Q1, part (b): the inverse of `T` on the complement of `p`.**  For `G ∈ L²((ℝ³)²)` with
`⟨p, G⟩ = 0` there is `w ∈ H¹` with `w ⟂ p` and `T w = G` weakly; every such `w` satisfies
`‖w‖ ≤ (8/3) ‖G‖` and `T(w,w) ≤ (8/3) ‖G‖²`; and `w` is unique up to a set of measure zero. -/
theorem Q1b_PairSolve_holds : Q1b_PairSolve := by
  intro G hG hpG
  have hγ : (0 : ℝ) < 3 / 8 := by norm_num
  refine ⟨?_, fun w hw => ?_, fun w w' hw hw' => ?_⟩
  · have h0 := @FormGap.exists_solution_of_gap (Lp ℂ 2 (volume : Measure (Pos 2))) (ScalarSpace 2)
      _ _ _ _ (scalarIncl 2) pairForm _ _
    obtain ⟨u, h1, h2⟩ := h0 pairForm_hermitian pairForm_nonneg pairForm_garding norm_pairFun
      pairForm_pairFun hγ pairForm_gap ((inner_pairFun hG).trans hpG)
    obtain ⟨w, rfl⟩ := ScalarSpace.exists_h1Fun u
    exact ⟨w, (isResponse_iff w hG).2 ⟨h1, h2⟩⟩
  · obtain ⟨h1, h2⟩ := (isResponse_iff w hG).1 hw
    obtain ⟨h3, h4⟩ := pair_solution_bounds h1 h2
    rw [pairForm_self, norm_toLp_sq] at h4
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, ScalarSpace.norm_incl_toS_sq, norm_toLp_sq] at h5
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := (isResponse_iff w hG).1 hw
    obtain ⟨h3, h4⟩ := (isResponse_iff w' hG).1 hw'
    obtain ⟨h5, -⟩ := pair_solution_bounds (g := 0) (w := w.toS - w'.toS)
      (by rw [map_sub, inner_sub_right, h1, h3, sub_self])
      (fun v => by rw [map_sub, sub_apply, h2, h4, sub_self, inner_zero_left])
    rw [norm_zero] at h5
    have h6 : ‖scalarIncl 2 (w.toS - w'.toS)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h5 hγ) (norm_nonneg _)
    have h7 := scalarIncl_injective 2 ((norm_eq_zero.1 h6).trans (map_zero _).symm)
    exact (ScalarSpace.toS_eq_iff w w').1 (sub_eq_zero.1 h7)

end D69N
