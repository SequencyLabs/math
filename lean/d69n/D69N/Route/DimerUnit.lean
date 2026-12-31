/-
D69N formalization, the route to `WitnessHartree`: node C3 of `BLUEPRINT.md`, the stretched
hydrogen molecule is a good unit, from the nodes C1, C2 (visible hypotheses).
-/
module

public import D69N.Route.DimerUnitAux
public import D69N.Route.HydrogenUnit
public import D69N.Route.TwoElectron
public import D69N.Route.UnionFrame
public import D69N.Route.UnionMargins

/-!
# Node C3: the stretched hydrogen molecule is a good unit

`C3_of`: there are `c > 0` and `b₂` such that for every natural `b ≥ b₂` two protons at distance
`L = b⁸` with two electrons are a good unit on the window `[.135, .465]` with margin `c` and with
one ground state.  Its component `(↑, ↓)`, times `√2`, is a normalised scalar function `f > 0`,
invariant under the exchange of the electrons and under the isometries of the dimer, and
`form(h) ≥ E ‖h‖² + g (‖h‖² - |⟨f, h⟩|²)` for all scalar `h ∈ H¹`.

## Proof

* C2 for two hydrogen atoms (H9) and F1 give orthonormal ground states `u_0, …, u_q` with a gap
  `g > 0` (`unionFrame_of`); C1 gives the margin (`dimer_margin_of`).
* The scalar form satisfies `form(h) ≥ E ‖h‖²`, `E = E_Y(2)`, and every component of a ground state
  is a minimiser (`D69N/Route/DimerUnitAux.lean`).  By F5 there is a normalised minimiser `p > 0`,
  and every minimiser is a multiple of `p` (`C3.exists_positive`, `C3.exists_multiple`).
* If a rigid motion or an exchange `T` preserves the potential, `p ∘ T` is a positive normalised
  minimiser, so `p ∘ T = p` (`C3.comp_pull_eq`).
* Every ground state is a multiple of the singlet with the components `p/√2`, `-p/√2`
  (`C3.ground_multiple`): the components with parallel spins are antisymmetric in the positions and
  multiples of the symmetric function `p`, hence zero.  So `q = 0` (`C3.exists_singlet`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C3

/-! ## The positive minimiser -/

/-- `p` is a normalised minimiser of the scalar form, positive almost everywhere. -/
structure IsPos (Y : Finset E3) (p : H1Fun 2) : Prop where
  /-- `‖p‖ = 1`. -/
  norm : p.nSq = 1
  /-- `form(p) = E`. -/
  min : sform (coulOn Y Finset.univ) p = gsE 2 Y
  /-- `p > 0` almost everywhere. -/
  pos : ∀ᵐ x, 0 < (p.ψ x).re ∧ (p.ψ x).im = 0

/-- If there is a minimiser, there is a positive normalised one. -/
theorem exists_positive {Y : Finset E3} {F : H1Fun 2}
    (hF : sform (coulOn Y Finset.univ) F = gsE 2 Y * F.nSq) (h0 : 0 < F.nSq) :
    ∃ p : H1Fun 2, IsPos Y p := by
  obtain ⟨-, θ, hθ, h⟩ := F5_TwoElectronUniqueness_holds Y (gsE 2 Y) (scalar_ge Y) F F hF hF h0
  set a : ℝ := Real.sqrt F.nSq with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 h0
  have hn : ‖conj θ * ((a⁻¹ : ℝ) : ℂ)‖ ^ 2 = F.nSq⁻¹ := by
    rw [norm_mul, RCLike.norm_conj, hθ, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, ha, Real.sq_sqrt h0.le]
  refine ⟨scale (conj θ * ((a⁻¹ : ℝ) : ℂ)) F, ?_, ?_, ?_⟩
  · rw [nSq_scale, hn, inv_mul_cancel₀ h0.ne']
  · rw [sform_scale, hn, hF]
    field_simp
  · filter_upwards [h] with x hx
    have e : (scale (conj θ * ((a⁻¹ : ℝ) : ℂ)) F).ψ x = ((a⁻¹ * ‖F.ψ x‖ : ℝ) : ℂ) := by
      have h1 : conj θ * θ = 1 := by rw [Complex.conj_mul', hθ]; norm_num
      change conj θ * ((a⁻¹ : ℝ) : ℂ) * F.ψ x = _
      rw [Complex.ofReal_mul]
      nth_rw 1 [hx.2]
      linear_combination ((a⁻¹ : ℝ) : ℂ) * (‖F.ψ x‖ : ℂ) * h1
    rw [e, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos (inv_pos.2 ha0) (norm_pos_iff.2 hx.1), rfl⟩

/-- Every minimiser is a multiple of the positive one. -/
theorem exists_multiple {Y : Finset E3} {p g : H1Fun 2}
    (hp : IsPos Y p) (hg : sform (coulOn Y Finset.univ) g = gsE 2 Y * g.nSq) :
    ∃ c : ℂ, ∀ᵐ x, g.ψ x = c * p.ψ x :=
  (F5_TwoElectronUniqueness_holds Y (gsE 2 Y) (scalar_ge Y) p g
    (by rw [hp.min, hp.norm, mul_one]) hg (by rw [hp.norm]; exact one_pos)).1

/-- The positive normalised minimiser is unique. -/
theorem eq_of_isPos {Y : Finset E3} {p g : H1Fun 2}
    (hp : IsPos Y p) (hg : IsPos Y g) : ∀ᵐ x, g.ψ x = p.ψ x := by
  obtain ⟨c, hc⟩ := exists_multiple hp (by rw [hg.min, hg.norm, mul_one])
  have h1 : ‖c‖ ^ 2 = 1 := by
    have h2 : g.nSq = (scale c p).nSq := integral_congr_ae (hc.mono fun x hx => by
      change ‖g.ψ x‖ ^ 2 = ‖c * p.ψ x‖ ^ 2
      rw [hx])
    rwa [nSq_scale, hg.norm, hp.norm, mul_one, eq_comm] at h2
  have h1' : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hc1 : c = 1 := by
    obtain ⟨x, hx, ⟨hp1, hp2⟩, hg1, hg2⟩ := (hc.and (hp.pos.and hg.pos)).exists
    have e1 : p.ψ x = ((p.ψ x).re : ℂ) := Complex.ext rfl (by simp [hp2])
    have e2 : g.ψ x = ((g.ψ x).re : ℂ) := Complex.ext rfl (by simp [hg2])
    have e3 : c = (((g.ψ x).re / (p.ψ x).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ← e1, ← e2, hx, mul_div_cancel_right₀]
      intro h
      rw [h] at hp1
      exact lt_irrefl _ hp1
    have h3 : 0 < (g.ψ x).re / (p.ψ x).re := div_pos hg1 hp1
    rw [e3, Complex.norm_real, Real.norm_of_nonneg h3.le] at h1'
    rw [e3, h1', Complex.ofReal_one]
  filter_upwards [hc] with x hx
  rw [hx, hc1, one_mul]

/-- The positive minimiser is invariant under every map `T = pull O v π` that preserves the
potential. -/
theorem comp_pull_eq {Y : Finset E3} {p : H1Fun 2}
    (hp : IsPos Y p) (O : Fin 2 → Isom3) (v : Fin 2 → E3) (π : Equiv.Perm (Fin 2))
    (hV : ∀ x, coulOn Y Finset.univ (pull O v π x) = coulOn Y Finset.univ x) :
    ∀ᵐ x, p.ψ (pull O v π x) = p.ψ x :=
  eq_of_isPos hp (g := p.pull O v π)
    ⟨(nSq_pull p O v π).trans hp.norm, (sform_pull p O v π hV).trans hp.min,
      (measurePreserving_pull O v π).quasiMeasurePreserving.ae hp.pos⟩

/-- The positive minimiser is symmetric. -/
theorem comp_swap_eq {Y : Finset E3} {p : H1Fun 2}
    (hp : IsPos Y p) : ∀ᵐ x : Pos 2, p.ψ (x ∘ Equiv.swap 0 1) = p.ψ x := by
  have h := comp_pull_eq hp (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun _ => 0)
    (Equiv.swap 0 1) fun x => by rw [pull_refl, coulOn_swap]
  simpa only [pull_refl] using h

/-- The positive minimiser is invariant under the isometries that map the protons onto
themselves. -/
theorem comp_isom_eq {Y : Finset E3} {p : H1Fun 2}
    (hp : IsPos Y p) (O : Isom3) (v : E3) (hY : (Y.image fun a => v + O a) = Y) :
    ∀ᵐ x : Pos 2, p.ψ (fun j => v + O (x j)) = p.ψ x := by
  have e : ∀ x : Pos 2, pull (fun _ => O.symm) (fun _ => -O.symm v) 1 x = fun j => v + O (x j) :=
    fun x => by
      funext j
      simp [pull, add_comm]
  have h := comp_pull_eq hp (fun _ => O.symm) (fun _ => -O.symm v) 1 fun x => by
    have h1 := coulOn_isom O v Y Finset.univ x
    rwa [hY, ← e] at h1
  simpa only [e] using h

/-! ## The ground states -/

/-- `Φ` is the singlet `2^{-1/2} p(x₁, x₂) (δ_{↑↓} - δ_{↓↑})`. -/
structure IsSinglet (p : H1Fun 2) (Φ : H1State 2) : Prop where
  /-- Spins `(↑, ↓)`. -/
  upDown : ∀ x, Φ.ψ ![1, 0] x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * p.ψ x
  /-- Spins `(↓, ↑)`. -/
  downUp : ∀ x, Φ.ψ ![0, 1] x = -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * p.ψ (x ∘ Equiv.swap 0 1))
  /-- Parallel spins. -/
  parallel : ∀ s : Spin 2, s 0 = s 1 → ∀ x, Φ.ψ s x = 0

/-- The singlet of the positive minimiser is a normalised ground state. -/
theorem exists_isSinglet {Y : Finset E3} {p : H1Fun 2} (hp : IsPos Y p) : ∃ Φ : H1State 2,
    IsSinglet p Φ ∧ Φ.normSq = 1 ∧ energy (1 / 2) 1 (ofFinset Y) Φ = gsE 2 Y := by
  obtain ⟨Φ, a1, a2, a3, a4, a5⟩ := exists_state (scale (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) p)
  have h : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt two_pos.le, one_div]
  refine ⟨Φ, ⟨a1, a2, a3⟩, ?_, ?_⟩
  · rw [a4, nSq_scale, h, hp.norm]
    norm_num
  · rw [a5, sform_scale, h, hp.min]
    ring

/-- Every ground state is a multiple of the singlet. -/
theorem ground_multiple {Y : Finset E3} {p : H1Fun 2}
    (hp : IsPos Y p) {Φ : H1State 2} (hΦ : IsSinglet p Φ) {Ψ : H1State 2}
    (hΨ : energy (1 / 2) 1 (ofFinset Y) Ψ = gsE 2 Y * Ψ.normSq) :
    ∃ c : ℂ, ∀ s, ∀ᵐ x, Ψ.ψ s x = c * Φ.ψ s x := by
  have hm : ∀ s, ∃ c : ℂ, ∀ᵐ x, Ψ.ψ s x = c * p.ψ x := fun s =>
    exists_multiple hp (sform_comp_eq hΨ s)
  have hsw : ∀ {P : Pos 2 → Prop}, (∀ᵐ x, P x) → ∀ᵐ x : Pos 2, P (x ∘ Equiv.swap 0 1) :=
    fun h => (measurePreserving_comp_perm (Equiv.swap 0 1)).quasiMeasurePreserving.ae h
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 two_pos).ne', Complex.ofReal_one]
  obtain ⟨c, hc⟩ := hm ![1, 0]
  refine ⟨c * ((Real.sqrt 2 : ℝ) : ℂ), fun s => ?_⟩
  rcases spin2_cases s with rfl | rfl | hs
  · filter_upwards [hc] with x hx
    rw [hx, hΦ.upDown]
    linear_combination -(c * p.ψ x) * hs2
  · filter_upwards [hsw hc] with x hx
    have h1 := state_swap Ψ ![1, 0] (x ∘ Equiv.swap 0 1)
    rw [up_down_swap, swap_swap, hx] at h1
    rw [h1, hΦ.downUp]
    linear_combination (c * p.ψ (x ∘ Equiv.swap 0 1)) * hs2
  · obtain ⟨d, hd⟩ := hm s
    have e : s ∘ Equiv.swap 0 1 = s := by
      funext j
      fin_cases j
      · simpa using hs.symm
      · simpa using hs
    filter_upwards [hd, hsw hd, comp_swap_eq hp] with x h1 h2 h3
    have h4 := state_swap Ψ s x
    rw [e, h2, h3, ← h1] at h4
    rw [hΦ.parallel s hs, mul_zero]
    linear_combination h4 / 2

/-- Orthonormal ground states of two electrons with a gap: there is only one, the singlet. -/
theorem exists_singlet {Y : Finset E3} {q : ℕ}
    {U : Fin (q + 1) → H1State 2} (hU : Frame fun i => (U i).ψ)
    (hE : ∀ i, energy (1 / 2) 1 (ofFinset Y) (U i) = gsE 2 Y) {g : ℝ}
    (hgap : ∀ Φ : H1State 2, gsE 2 Y * Φ.normSq + g * defect (fun i => (U i).ψ) Φ.ψ
      ≤ energy (1 / 2) 1 (ofFinset Y) Φ) :
    ∃ p : H1Fun 2, IsPos Y p ∧ ∃ Φ : H1State 2, IsSinglet p Φ ∧ Φ.normSq = 1 ∧
      energy (1 / 2) 1 (ofFinset Y) Φ = gsE 2 Y ∧
      ∀ Ψ : H1State 2, gsE 2 Y * Ψ.normSq + g * defect (fun _ : Fin 1 => Φ.ψ) Ψ.ψ
        ≤ energy (1 / 2) 1 (ofFinset Y) Ψ := by
  have hU1 : ∀ i, (U i).normSq = 1 := C1.nSq_eq_one_of_frame hU
  have hE' : ∀ i, energy (1 / 2) 1 (ofFinset Y) (U i) = gsE 2 Y * (U i).normSq := fun i => by
    rw [hE, hU1, mul_one]
  -- a component of `U 0` that does not vanish
  obtain ⟨s, hs⟩ : ∃ s, 0 < (A8.comp (U 0) s).nSq := by
    by_contra! h
    have h1 : (U 0).normSq ≤ 0 := Finset.sum_nonpos fun s _ => h s
    rw [hU1] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨p, hp⟩ := exists_positive (sform_comp_eq (hE' 0) s) hs
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_isSinglet hp
  refine ⟨p, hp, Φ, hΦ, h1, h2, ?_⟩
  choose c hc using fun i => ground_multiple hp hΦ (hE' i)
  have ho : ∀ i (f : Wavefn 2), ovl (U i).ψ f = conj (c i) * ovl Φ.ψ f := fun i f => by
    rw [ovl, ovl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ((hc i s).mono fun x hx => ?_)
    simp only [hx, map_mul, mul_assoc]
  have ho' : ∀ i, ovl Φ.ψ (U i).ψ = c i := fun i => by
    have e : ovl Φ.ψ (U i).ψ = c i * ovl Φ.ψ Φ.ψ := by
      rw [ovl, ovl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae ((hc i s).mono fun x hx => ?_)
      simp only [hx]
      ring
    have h3 : nSq Φ.ψ = 1 := h1
    rw [e, ovl_self, h3, Complex.ofReal_one, mul_one]
  have hij : ∀ i j, conj (c i) * c j = if i = j then 1 else 0 := fun i j => by
    rw [← hU.2 i j, ho, ho']
  have hc0 : ∀ i, c i ≠ 0 := fun i h => by
    have h3 := hij i i
    rw [h, mul_zero, ite_eq_left rfl] at h3
    exact zero_ne_one h3
  have hc1 : ∀ i, ‖c i‖ = 1 := fun i => by
    have h3 := congrArg norm (hij i i)
    rw [norm_mul, RCLike.norm_conj, ite_eq_left rfl, norm_one, ← sq] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have hq : ∀ i : Fin (q + 1), i = 0 := fun i => by
    by_contra hne
    have h3 := hij i 0
    rw [ite_eq_right hne] at h3
    exact mul_ne_zero ((map_ne_zero _).2 (hc0 i)) (hc0 0) h3
  have : Subsingleton (Fin (q + 1)) := ⟨fun i j => (hq i).trans (hq j).symm⟩
  intro Ψ
  have h3 := hgap Ψ
  have h4 : defect (fun i => (U i).ψ) Ψ.ψ = defect (fun _ : Fin 1 => Φ.ψ) Ψ.ψ := by
    rw [defect, defect, Fintype.sum_subsingleton _ 0, Fin.sum_univ_one, ho, norm_mul,
      RCLike.norm_conj, hc1, one_mul]
  rwa [h4] at h3

end C3

open C3 in
/-- **Node C3, the stretched dimer is a good unit** (from C1, C2).  There are `c > 0` and
`b₂` such that for every natural `b ≥ b₂` the protons `{0, L e₃}`, `L = b⁸`, with two electrons are
a good unit on the window `[.135, .465]` with margin `c`, a gap `g > 0` and one ground state `u`.
The components of `u` with parallel spins vanish, and `f = √2 u(·, ↑↓)` satisfies: `‖f‖ = 1`,
`f > 0` almost everywhere, `f(x₂, x₁) = f(x₁, x₂)`, `f(Tx₁, Tx₂) = f(x₁, x₂)` for every isometry `T`
that maps the dimer onto itself, `H f = E f` weakly, and
`form(h) ≥ E ‖h‖² + g (‖h‖² - |⟨f, h⟩|²)` for all scalar `h ∈ H¹`.  The margin `c` does not depend
on `b`; the gap `g` may. -/
theorem C3_of (h1 : C1_UnionMargins) (h2 : C2_UnionGround) : C3_DimerUnit := by
  obtain ⟨c, hc, b₁, hM⟩ := dimer_margin_of h1 H9_HydrogenUnit_holds
  obtain ⟨u₁, g₁, c₁, hU, -⟩ := H9_HydrogenUnit_holds
  obtain ⟨b₂, hG⟩ := unionFrame_of h2 hU hU (by norm_num) (by norm_num)
  refine ⟨c, hc, max 1 (max b₁ b₂), fun b hb => ?_⟩
  obtain ⟨hb0, hb'⟩ := max_le_iff.1 hb
  obtain ⟨hb1, hb2⟩ := max_le_iff.1 hb'
  obtain ⟨hcard, hmargin⟩ := hM b hb1
  obtain ⟨q, -, U, hU1, hU2, g, hg, hgap⟩ := hG b hb2
  simp only [pairY_dimer] at hU2 hgap
  have hL : 0 < (b : ℝ) ^ 8 := by
    have : (0 : ℝ) < b := by exact_mod_cast hb0
    positivity
  obtain ⟨p, hp, Φ, hΦ, n1, n2, n3⟩ := exists_singlet hU1 hU2 hgap
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 two_pos).ne', Complex.ofReal_one]
  let f : H1Fun 2 := scale ((Real.sqrt 2 : ℝ) : ℂ) (A8.comp Φ ![1, 0])
  have hcomp : ∀ x, f.ψ x = ((Real.sqrt 2 : ℝ) : ℂ) * Φ.ψ ![1, 0] x := fun _ => rfl
  have hfp : f.ψ = p.ψ := funext fun x => by
    rw [hcomp, hΦ.upDown, ← mul_assoc, hs2, one_mul]
  have hsymm : ∀ᵐ x : Pos 2, f.ψ (x ∘ Equiv.swap 0 1) = f.ψ x := by
    rw [hfp]
    exact comp_swap_eq hp
  have hgood : GoodUnit (r := 0) (dimer ((b : ℝ) ^ 8)) 2 (fun _ => Φ) g c (135 / 1000)
      (465 / 1000) := by
    refine ⟨hcard, two_pos, hg, hc, ⟨fun _ => Φ.ψ_memLp, fun i j => ?_⟩, fun _ => n2, n3,
      scalarOn_fin_one _, hmargin⟩
    have h3 : nSq Φ.ψ = 1 := n1
    rw [ovl_self, h3, ite_eq_left (Subsingleton.elim (α := Fin 1) i j), Complex.ofReal_one]
  refine ⟨g, fun _ => Φ, f, hL, hgood, hcomp, fun s hs => .of_forall (hΦ.parallel s hs), ?_, ?_,
    hsymm, fun O v hO => ?_, weakEq_scale (A8.weakEq_comp _ Φ (by rw [n1, mul_one, n2]) _) _,
    scalar_gap_of_good hgood hcomp hsymm⟩
  · rw [H1Fun.nSq, hfp]
    exact hp.norm
  · rw [hfp]
    exact hp.pos
  · rw [hfp]
    exact comp_isom_eq hp O v hO

end D69N
