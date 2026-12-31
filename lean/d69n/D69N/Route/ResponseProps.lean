/-
D69N formalization, the route to `WitnessHartree`: the parts (c), (d) of node Q1, the responses of
two labelled hydrogen atoms to the dipole–dipole and quadrupole–dipole terms and the errors of
their polynomial approximations; and the whole node.  Everything here is proved; nothing is assumed.
-/
module

public import D69N.Route.ResponsePropsAux
public import D69N.Route.ResponsePropsAuxPoly
public import D69N.Route.Transport

/-!
# Node Q1, parts (c) and (d), and the node

`T = h_X + h_Y + 1` is the shifted Hamiltonian of two hydrogen atoms, `p` its ground state, and
`w_W`, `w_U` are the solutions of `T w = dd p`, `T w = qd p` orthogonal to `p`.

* `Q1c_of`: from the gap (Q1a) and the solvability (Q1b), the properties of `w_W`, `w_U`.
  Existence: `⟨p, dd p⟩ = ⟨p, qd p⟩ = 0` by parity.  Reality and parity: the complex conjugate and
  the reflected function solve the same equation up to sign, and the solution is unique.  Moments:
  the equation is tested with `ρ² w` for bounded smooth `ρ → |X|`, then with `ρ⁴ w`; both functions
  are odd in `Y`, so that `T ≥ 3/8` on them (`ResponseProps.memLp_moment`).
* `Q1d_of`: `certF dd p` and `certG qd p` are sums of products of the explicit functions of H6, so
  that `T (certF dd p) = (dd + resF) p` and `T (certG qd p) = (qd + resG) p` by F7
  (`ResponseProps.isSol_dd`, `ResponseProps.isSol_qd`).  The errors solve `T e = -res p`; `e_W` is
  odd in each variable, so that the gap is `3/4`, and `e_U` is odd in `Y`, with gap `3/8`.
* `Q1_Response_holds`: the node, with the parts (a), (b) of `D69N/Route/ResponseGap.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

namespace ResponseProps

variable {N : ℕ}

/-! ## Reflection of one electron -/

/-- For `f ∈ H¹` the function `x ↦ f(…, -x_i, …)` is in `H¹`, and it solves the reflected
equation. -/
theorem exists_comp_negAt (i : Fin N) (f : H1Fun N) : ∃ g : H1Fun N,
    (∀ x, g.ψ x = f.ψ (negAt i x)) ∧
    ∀ (V : Pos N → ℝ) (G : Pos N → ℂ), WeakEq V f G →
      WeakEq (fun x => V (negAt i x)) g fun x => G (negAt i x) := by
  obtain ⟨g, h1, -, -, -, h5⟩ := (A6_TransportEach_holds N _ (fun _ => 0) 1).2 f
  simp only [negAt_eq_pull]
  exact ⟨g, h1, h5⟩

theorem integral_comp_negAt (i : Fin N) (F : Pos N → ℂ) : ∫ x, F (negAt i x) = ∫ x, F x := by
  simp only [negAt_eq_pull]
  exact (A6_TransportEach_holds N _ (fun _ => 0) 1).1 F

theorem norm_negAt (i j : Fin N) (x : Pos N) : ‖negAt i x j‖ = ‖x j‖ := by
  by_cases h : j = i
  · subst h
    rw [negAt, Function.update_self, norm_neg]
  · rw [negAt, Function.update_of_ne h]

theorem pairGs_negAt (i : Fin 2) (x : Pos 2) : pairGs (negAt i x) = pairGs x := by
  simp only [pairGs, hyd, norm_negAt]

theorem pairPot_negAt (i : Fin 2) (x : Pos 2) : pairPot (negAt i x) = pairPot x := by
  simp only [pairPot, norm_negAt]

/-- `P p` is odd in `X` if `P` is. -/
theorem timesGs_negAt_zero {P : E3 → E3 → ℝ} (h : ∀ X Y, P (-X) Y = -P X Y) (x : Pos 2) :
    timesGs P (negAt 0 x) = -timesGs P x := by
  rw [timesGs, timesGs, pairGs_negAt, negAt_zero]
  simp [h]

/-- `P p` is odd in `Y` if `P` is. -/
theorem timesGs_negAt_one {P : E3 → E3 → ℝ} (h : ∀ X Y, P X (-Y) = -P X Y) (x : Pos 2) :
    timesGs P (negAt 1 x) = -timesGs P x := by
  rw [timesGs, timesGs, pairGs_negAt, negAt_one]
  simp [h]

/-- `P p` is even in `X` if `P` is. -/
theorem timesGs_negAt_zero_even {P : E3 → E3 → ℝ} (h : ∀ X Y, P (-X) Y = P X Y) (x : Pos 2) :
    timesGs P (negAt 0 x) = timesGs P x := by
  rw [timesGs, timesGs, pairGs_negAt, negAt_zero]
  simp [h]

/-- Functions that are odd in one variable are orthogonal to `p`. -/
theorem ovlGs_eq_zero_of_odd {f : Pos 2 → ℂ} (i : Fin 2) (h : ∀ x, f (negAt i x) = -f x) :
    ovlGs f = 0 := by
  have h1 := integral_comp_negAt i fun x => (pairGs x : ℂ) * f x
  simp only [pairGs_negAt, h, mul_neg, integral_neg] at h1
  exact self_eq_neg.1 h1.symm

theorem timesGs_dd_negAt (i : Fin 2) (x : Pos 2) : timesGs dd (negAt i x) = -timesGs dd x := by
  fin_cases i
  · exact timesGs_negAt_zero (fun X Y => (dd_qd_neg X Y).1) x
  · exact timesGs_negAt_one (fun X Y => (dd_qd_neg X Y).2.1) x

/-! ## Moments of the responses -/

/-- Functions `ρ w` with `ρ` even in every variable are odd in the variables in which `w` is. -/
theorem mulR_odd {ρ : Pos 2 → ℝ} (hρ : IsMult ρ) {w : H1Fun 2} {i : Fin 2}
    (he : ∀ x, ρ (negAt i x) = ρ x) (h : ∀ᵐ x, w.ψ (negAt i x) = -w.ψ x) :
    ∀ᵐ x, (mulR hρ w).ψ (negAt i x) = -(mulR hρ w).ψ x := by
  filter_upwards [h] with x hx
  simp only [mulR, he, hx, mul_neg]

theorem wt_negAt (ε : ℝ) (i j : Fin N) (x : Pos N) : wt ε i (negAt j x) = wt ε i x := by
  simp only [wt, CoulombSmooth.regNorm, norm_negAt]

theorem abs_wt_le_pow (i : Fin N) (n : ℕ) (x : Pos N) :
    |wt (eps n) i x| ≤ (‖x i‖ + 1) ^ 1 := by
  rw [pow_one]
  exact abs_wt_le (eps_pos n) (eps_le_one n) i x

/-- Let `T w = P p`, `P` polynomially bounded, and let `w` be odd in one of the two variables.  Then
`|x_i|^m w ∈ L²` for `i = 1, 2` and `m ≤ 2`. -/
theorem memLp_moment (ha : Q1a_PairGap) {P : E3 → E3 → ℝ} (hP : PolyBdd P) {w : H1Fun 2}
    (h : WeakEq pairPot w (timesGs P)) (i₀ : Fin 2) (hodd : ∀ᵐ x, w.ψ (negAt i₀ x) = -w.ψ x)
    (i : Fin 2) {m : ℕ} (hm : m ≤ 2) :
    MemLp (fun x => ((‖x i‖ ^ m : ℝ) : ℂ) * w.ψ x) 2 volume := by
  have hgap : ∀ {ρ : Pos 2 → ℝ} (hρ : IsMult ρ), (∀ x, ρ (negAt i₀ x) = ρ x) →
      3 / 8 * (mulR hρ w).nSq ≤ sform pairPot (mulR hρ w) := fun hρ he =>
    ha.2.2.1 _ i₀ (mulR_odd hρ he hodd)
  rw [pairPot_eq_labPot] at h hgap
  have m1 : MemLp (fun x => ((‖x i‖ : ℝ) : ℂ) * w.ψ x) 2 volume :=
    memLp_of_mults (by norm_num) hP.memLp h (fun n => isMult_wt (eps_pos n) i)
      (fun n => hgap _ (wt_negAt _ i i₀)) (abs_wt_le_pow i) (τ := fun _ => 1)
      (fun n x => by simpa using sum_rd_wt_le (eps_pos n) i x) (hP.memLp_pow i 1)
      (by simpa using w.ψ_memLp) (by fun_prop) (tendsto_wt i)
  interval_cases m
  · simpa using w.ψ_memLp
  · simpa using m1
  · have m2 : MemLp (fun x => ((2 * (‖x i‖ + 1) : ℝ) : ℂ) * w.ψ x) 2 volume := by
      refine ((m1.add w.ψ_memLp).const_mul 2).ae_eq (.of_forall fun x => ?_)
      simp only [Pi.add_apply]
      push_cast
      ring
    refine memLp_of_mults (by norm_num) hP.memLp h
      (fun n => (isMult_wt (eps_pos n) i).mul (isMult_wt (eps_pos n) i))
      (fun n => hgap _ fun x => by rw [wt_negAt]) (σ := fun x => (‖x i‖ + 1) ^ 2)
      (fun n x => ?_) (τ := fun x => 2 * (‖x i‖ + 1)) (fun n x => ?_) (hP.memLp_pow i 2) m2
      (by fun_prop) fun x => ?_
    · rw [abs_mul, sq]
      have h1 := abs_wt_le (eps_pos n) (eps_le_one n) i x
      exact mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
    · have hd := (isMult_wt (N := 2) (eps_pos n) i).smooth.differentiable (n := ∞) (by simp)
      have h1 := abs_wt_le (eps_pos n) (eps_le_one n) i x
      have h2 := sum_rd_wt_le (eps_pos n) i x
      have h3 : wt (eps n) i x ^ 2 ≤ (‖x i‖ + 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have e : ∑ j, ∑ a, rd (fun x => wt (eps n) i x * wt (eps n) i x) j a x ^ 2
          = 4 * wt (eps n) i x ^ 2 * ∑ j, ∑ a, rd (wt (eps n) i) j a x ^ 2 := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
        rw [rd_mul hd hd]
        ring
      rw [e]
      have h4 : 0 ≤ wt (eps n) i x ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h2 h4]
    · rw [sq]
      exact (tendsto_wt i x).mul (tendsto_wt i x)

/-! ## Part (c) -/

/-- The complex conjugate of a response to a real function `P p` is a response to it. -/
theorem isResponse_conj {P : E3 → E3 → ℝ} {w : H1Fun 2} (h : IsResponse (timesGs P) w) :
    IsResponse (timesGs P) (conjH w) := by
  constructor
  · have h1 := congrArg (starRingEnd ℂ) h.1
    simp only [ovlGs, ← integral_conj, map_mul, Complex.conj_ofReal, map_zero] at h1
    exact h1
  · have h1 := weakEq_conjH h.2
    simp only [timesGs, Complex.conj_ofReal] at h1
    exact h1

/-- If `w` is the response to `G` and `G` is odd (even) in one variable, `s = -1` (`s = 1`), then
`s w(…, -x_i, …)` is a response to `G`. -/
theorem exists_isResponse_negAt {G : Pos 2 → ℂ} (hG : MemLp G 2 volume) {w : H1Fun 2}
    (h : IsResponse G w) (i : Fin 2) {s : ℂ} (hs : s * s = 1) (hGi : ∀ x, G (negAt i x) = s * G x) :
    ∃ g : H1Fun 2, IsResponse G g ∧ ∀ x, g.ψ x = s * w.ψ (negAt i x) := by
  obtain ⟨g, hg, he⟩ := exists_comp_negAt i w
  have h1 := he _ _ h.2
  simp only [pairPot_negAt, hGi] at h1
  have hψ : ∀ x, (H1Fun.comb s 0 g g).ψ x = s * w.ψ (negAt i x) := fun x => by
    simp only [H1Fun.comb, hg, zero_mul, add_zero]
  refine ⟨H1Fun.comb s 0 g g, ⟨?_, ?_⟩, hψ⟩
  · have h2 := integral_comp_negAt i fun x => (pairGs x : ℂ) * w.ψ x
    simp only [pairGs_negAt] at h2
    have h3 : ∫ x, (pairGs x : ℂ) * w.ψ (negAt i x) = 0 := h2.trans h.1
    simp only [ovlGs, hψ, mul_left_comm _ s]
    rw [integral_const_mul, h3, mul_zero]
  · have h4 : WeakEq (labPot (fun _ => {0}) ∅ 1) g fun x => s * G x := by
      rw [← pairPot_eq_labPot]
      exact h1
    have h5 := weakEq_comb s 0 (hG.const_mul s) (hG.const_mul s) h4 h4
    rw [← pairPot_eq_labPot] at h5
    simp only [← mul_assoc, hs, one_mul, zero_mul, add_zero] at h5
    exact h5

end ResponseProps

open ResponseProps

/-- **Q1, part (c): the responses `w_W`, `w_U`**, from the gap (Q1a) and the solvability (Q1b).

1. `w_W` and `w_U` are orthogonal to `p` and solve `T w_W = dd p`, `T w_U = qd p`; every other such
   solution agrees with them almost everywhere;
2. they are real almost everywhere;
3. `w_W` is odd in `X` and odd in `Y`; `w_U` is even in `X` and odd in `Y`;
4. `|X|^m w`, `|Y|^m w ∈ L²` for `m ≤ 2` and `w = w_W, w_U`. -/
theorem Q1c_of (ha : Q1a_PairGap) (hb : Q1b_PairSolve) : Q1c_DimerResponses := by
  have oW := timesGs_dd_negAt
  have oU := timesGs_negAt_one (P := qd) fun X Y => (dd_qd_neg X Y).2.2.2
  have eU := timesGs_negAt_zero_even (P := qd) fun X Y => (dd_qd_neg X Y).2.2.1
  obtain ⟨⟨w, hw⟩, -, uW⟩ := hb _ polyBdd_dd.memLp (ovlGs_eq_zero_of_odd 0 (oW 0))
  obtain ⟨⟨w', hw'⟩, -, uU⟩ := hb _ polyBdd_qd.memLp (ovlGs_eq_zero_of_odd 1 oU)
  have rW := isResponse_w_W hw
  have rU := isResponse_w_U hw'
  have pW : ∀ i : Fin 2, ∀ᵐ x, w_W.ψ (negAt i x) = -w_W.ψ x := fun i => by
    obtain ⟨g, hg, hψ⟩ := exists_isResponse_negAt polyBdd_dd.memLp rW i (s := -1) (by norm_num)
      fun x => by rw [oW, neg_one_mul]
    filter_upwards [uW g w_W hg rW] with x hx
    rw [← hx, hψ, neg_one_mul, neg_neg]
  have pU0 : ∀ᵐ x, w_U.ψ (negAt 0 x) = w_U.ψ x := by
    obtain ⟨g, hg, hψ⟩ := exists_isResponse_negAt polyBdd_qd.memLp rU 0 (s := 1) (by norm_num)
      fun x => by rw [eU, one_mul]
    filter_upwards [uU g w_U hg rU] with x hx
    rw [← hx, hψ, one_mul]
  have pU1 : ∀ᵐ x, w_U.ψ (negAt 1 x) = -w_U.ψ x := by
    obtain ⟨g, hg, hψ⟩ := exists_isResponse_negAt polyBdd_qd.memLp rU 1 (s := -1) (by norm_num)
      fun x => by rw [oU, neg_one_mul]
    filter_upwards [uU g w_U hg rU] with x hx
    rw [← hx, hψ, neg_one_mul, neg_neg]
  refine ⟨⟨rW, fun v hv => uW v w_W hv rW⟩, ⟨rU, fun v hv => uU v w_U hv rU⟩, ?_, pW, pU0, pU1,
    fun i m hm => ⟨memLp_moment ha polyBdd_dd rW.2 0 (pW 0) i hm,
      memLp_moment ha polyBdd_qd rU.2 1 pU1 i hm⟩⟩
  filter_upwards [uW _ w_W (isResponse_conj rW) rW, uU _ w_U (isResponse_conj rU) rU] with x h1 h2
  exact ⟨Complex.conj_eq_iff_im.1 h1, Complex.conj_eq_iff_im.1 h2⟩

/-! ## The errors of the approximate responses -/

namespace ResponseProps

/-- The error of an approximate response: if `T w = P p`, `T (F P p) = (P + res) p`, then
`e = w - F P p` is in `H¹` and `T e = -res p`. -/
theorem exists_error {l k : ℕ} {α β : ℝ} {P F res : E3 → E3 → ℝ} (hP : PolyBdd P)
    (h : IsSol l k α β P) (hF : ∀ X Y, F X Y = α + β * (‖X‖ + ‖Y‖))
    (hres : ∀ X Y, fac l k α β X Y * P X Y = P X Y + res X Y) {w : H1Fun 2}
    (hw : WeakEq pairPot w (timesGs P)) : ∃ e : H1Fun 2,
      (∀ x, e.ψ x = w.ψ x - timesGs (fun X Y => F X Y * P X Y) x) ∧
      WeakEq pairPot e fun x => -timesGs res x := by
  obtain ⟨m, f, hf, ef⟩ := h
  rw [pairPot_eq_labPot] at hw ⊢
  refine ⟨H1Fun.comb 1 (-1) w f, fun x => ?_, ?_⟩
  · simp only [H1Fun.comb, hf, hF]
    ring
  · have h1 := weakEq_comb 1 (-1) hP.memLp m hw ef
    convert h1 using 1
    funext x
    simp only [timesGs, hres]
    push_cast
    ring

/-- `T e = G` and `T(e,e) ≥ γ ‖e‖²` give `‖e‖² ≤ γ⁻² ‖G‖²`. -/
theorem nSq_le_of_gap {γ : ℝ} (hγ : 0 < γ) {e : H1Fun 2} {G : Pos 2 → ℂ} (hG : MemLp G 2 volume)
    (h : WeakEq pairPot e G)
    (hgap : ∀ {ρ : Pos 2 → ℝ} (hρ : IsMult ρ), (∀ i x, ρ (negAt i x) = ρ x) →
      γ * (mulR hρ e).nSq ≤ sform pairPot (mulR hρ e)) :
    e.nSq ≤ (1 / γ) ^ 2 * ∫ x, ‖G x‖ ^ 2 := by
  have h1 : IsMult fun _ : Pos 2 => (1 : ℝ) :=
    ⟨contDiff_const, ⟨1, fun _ => by simp⟩, ⟨0, fun j a x => by simp [rd]⟩⟩
  have h2 := hgap h1 fun _ _ => rfl
  rw [pairPot_eq_labPot] at h h2
  have h3 := weighted_bound hG h h1 h2
  have h4 := le_of_mul_le_sqrt hγ (integral_nonneg fun x => by positivity) h3
  rw [Real.sq_sqrt (integral_nonneg fun x => by positivity)] at h4
  simp only [one_pow, one_mul, rd, fderiv_fun_const, zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, integral_zero,
    Finset.sum_const_zero, mul_zero, zero_div, add_zero] at h4
  refine h4.trans (le_of_eq ?_)
  ring

end ResponseProps

/-- **Q1, part (d): errors of the approximate responses**, from the gap (Q1a) and part (c).

The functions `e_W = w_W - certF dd p` and `e_U = w_U - certG qd p` are in `H¹`,
`T e_W = -resF p`, `T e_U = -resG p` weakly, `‖e_W‖ ≤ (4/3) ‖resF p‖`,
`‖e_U‖ ≤ (8/3) ‖resG p‖` (written for the squares), and
`¾ ‖|X| e_W‖² ≤ ‖|X| e_W‖ ‖|X| resF p‖ + ½ ‖e_W‖²`. -/
theorem Q1d_of (ha : Q1a_PairGap) (hc : Q1c_DimerResponses) : Q1d_CertificateErrors := by
  obtain ⟨⟨rW, -⟩, ⟨rU, -⟩, -, pW, -, pU, -⟩ := hc
  obtain ⟨eW, hW, wW⟩ := exists_error polyBdd_dd (isSol_dd (1 / 4) (1 / 6)) (F := certF)
    (fun X Y => by rw [certF]; ring) fac_dd rW.2
  obtain ⟨eU, hU, wU⟩ := exists_error polyBdd_qd (isSol_qd (1 / 6) (1 / 8)) (F := certG)
    (fun X Y => by rw [certG]; ring) fac_qd rU.2
  have oW : ∀ i : Fin 2, ∀ᵐ x, eW.ψ (negAt i x) = -eW.ψ x := fun i => by
    filter_upwards [pW i] with x hx
    have h1 : timesGs (fun X Y => certF X Y * dd X Y) (negAt i x)
        = -timesGs (fun X Y => certF X Y * dd X Y) x := by
      fin_cases i
      · exact timesGs_negAt_zero (fun X Y => by
          rw [certF, certF, norm_neg, (dd_qd_neg X Y).1, mul_neg]) x
      · exact timesGs_negAt_one (fun X Y => by
          rw [certF, certF, norm_neg, (dd_qd_neg X Y).2.1, mul_neg]) x
    rw [hW, hW, hx, h1]
    ring
  have oU : ∀ᵐ x, eU.ψ (negAt 1 x) = -eU.ψ x := by
    filter_upwards [pU] with x hx
    have h1 := timesGs_negAt_one (P := fun X Y => certG X Y * qd X Y) (fun X Y => by
      rw [certG, certG, norm_neg, (dd_qd_neg X Y).2.2.2, mul_neg]) x
    rw [hU, hU, hx, h1]
    ring
  have gW : ∀ {ρ : Pos 2 → ℝ} (hρ : IsMult ρ), (∀ i x, ρ (negAt i x) = ρ x) →
      3 / 4 * (mulR hρ eW).nSq ≤ sform pairPot (mulR hρ eW) := fun hρ he =>
    ha.2.2.2 _ fun i => mulR_odd hρ (he i) (oW i)
  have gU : ∀ {ρ : Pos 2 → ℝ} (hρ : IsMult ρ), (∀ i x, ρ (negAt i x) = ρ x) →
      3 / 8 * (mulR hρ eU).nSq ≤ sform pairPot (mulR hρ eU) := fun hρ he =>
    ha.2.2.1 _ 1 (mulR_odd hρ (he 1) oU)
  have bW := nSq_le_of_gap (by norm_num) polyBdd_resF.memLp.neg wW gW
  have bU := nSq_le_of_gap (by norm_num) polyBdd_resG.memLp.neg wU gU
  simp only [Pi.neg_apply, norm_neg] at bW bU
  refine ⟨eW, eU, hW, hU, wW, wU, bW.trans (le_of_eq (by norm_num)),
    bU.trans (le_of_eq (by norm_num)), ?_⟩
  -- the weighted bound
  have q : ∀ x, -timesGs resF x = timesGs (fun X Y => -resF X Y) x := fun x => by
    simp [timesGs]
  have bn : PolyBdd fun X Y => -resF X Y := by
    obtain ⟨h1, C, k, h2⟩ := polyBdd_resF
    exact ⟨h1.neg, C, k, fun X Y => by rw [abs_neg]; exact h2 X Y⟩
  rw [funext q] at wW
  have m1 := memLp_moment ha bn wW 0 (oW 0) 0 (m := 1) (by norm_num)
  rw [pairPot_eq_labPot] at wW gW
  have h1 := weighted_bound_lim bn.memLp wW (fun n => isMult_wt (eps_pos n) 0)
    (fun n => gW _ fun i x => wt_negAt _ 0 i x) (abs_wt_le_pow 0) (τ := fun _ => 1)
    (fun n x => by simpa using sum_rd_wt_le (eps_pos n) 0 x) (bn.memLp_pow 0 1)
    ((m1.add eW.ψ_memLp).ae_eq (.of_forall fun x => by
      simp only [Pi.add_apply]
      push_cast
      ring)) (by simpa using eW.ψ_memLp) (tendsto_wt 0)
  simp only [← q, norm_neg, one_pow, one_mul] at h1
  exact h1

/-- **Q1, the second-order problem of two labelled hydrogen atoms**: the parts (a) gap, (b) inverse
of `T` on the orthogonal complement of the ground state, (c) responses `w_W`, `w_U`, (d) errors of
the approximate responses. -/
theorem Q1_Response_holds : Q1_Response :=
  have hc := Q1c_of Q1a_PairGap_holds Q1b_PairSolve_holds
  ⟨Q1a_PairGap_holds, Q1b_PairSolve_holds, hc, Q1d_of Q1a_PairGap_holds hc⟩

end D69N
