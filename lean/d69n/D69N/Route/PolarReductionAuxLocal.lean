/-
D69N formalization, node C9 (`C9_PolarReduction`), second part: the local equation of the pieces of
a ground state of the trimer, and second-order perturbation theory for one piece.
Input: C4, as a visible hypothesis.
-/
module

public import D69N.Route.DipoleLaw
public import D69N.Route.HydrogenUnit
public import D69N.Route.Monotone
public import D69N.Route.PolarReductionAuxForm
public import D69N.Route.Tails
public import D69N.Route.Transport

/-!
# C9, second part: the pieces

* `local_of`: C4 for the dimer and a hydrogen atom, in relative coordinates: the bound of the
  interaction `polInt`, the weight of the labellings that are not neutral, the local equation and
  the norm of the pieces `polPiece`.
* `norm_mulB_gs_le`: `‖𝒱 u₀‖ ≤ C R⁻³`, by the moments of `u₀`.
* `exists_piece`: F2 (a), (b) for one piece: `ψ = κ u₀ + ξ`, `‖ξ‖_{H¹} ≤ K (β |κ| + E)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C9

variable {N : ℕ}

/-! ## Shift of the third electron -/

/-- The shift `g(x) = f(x + v)` of a function in `H¹`. -/
theorem exists_shift (f : H1Fun N) (v : Pos N) : ∃ g : H1Fun N,
    (∀ x, g.ψ x = f.ψ (x + v)) ∧ ∀ j a x, g.grad j a x = f.grad j a (x + v) := by
  obtain ⟨g, h1, h2, -⟩ :=
    (A6_TransportEach_holds N (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun j => -v j) 1).2 f
  have hp : ∀ x, pull (fun _ => LinearIsometryEquiv.refl ℝ E3) (fun j => -v j) 1 x = x + v :=
    fun x => by
      funext j
      change x j - -v j = x j + v j
      rw [sub_neg_eq_add]
  refine ⟨g, fun x => by rw [h1, hp], fun j a x => ?_⟩
  have h3 := h2 j a x
  rw [hp, Equiv.Perm.one_apply] at h3
  rw [h3, Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [hc.symm]
  · simp

theorem bform_shift (V : Pos N → ℝ) (v : Pos N) {h f h' f' : H1Fun N}
    (e1 : ∀ x, h'.ψ x = h.ψ (x + v)) (e2 : ∀ j a x, h'.grad j a x = h.grad j a (x + v))
    (e3 : ∀ x, f'.ψ x = f.ψ (x + v)) (e4 : ∀ j a x, f'.grad j a x = f.grad j a (x + v)) :
    bform (fun x => V (x + v)) h' f' = bform V h f := by
  simp only [bform, e1, e2, e3, e4]
  rw [integral_add_right_eq_self (fun x => (V x : ℂ) * (conj (h.ψ x) * f.ψ x)) v]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  exact integral_add_right_eq_self (fun x => conj (h.grad j a x) * f.grad j a x) v

theorem h1N_shift (v : Pos N) {h h' : H1Fun N}
    (e1 : ∀ x, h'.ψ x = h.ψ (x + v)) (e2 : ∀ j a x, h'.grad j a x = h.grad j a (x + v)) :
    h'.h1N = h.h1N := by
  simp only [H1Fun.h1N, H1Fun.nSq, e1, e2]
  rw [integral_add_right_eq_self (fun x => ‖h.ψ x‖ ^ 2) v]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  exact integral_add_right_eq_self (fun x => ‖h.grad j a x‖ ^ 2) v

/-- A local equation, moved to relative coordinates. -/
theorem local_shift {V : Pos N → ℝ} {K : ℝ} (v : Pos N) {f : H1Fun N}
    (h : ∀ h : H1Fun N, ‖bform V h f‖ ≤ K * h.h1N) : ∃ f' : H1Fun N,
      (∀ x, f'.ψ x = f.ψ (x + v)) ∧
      ∀ h : H1Fun N, ‖bform (fun x => V (x + v)) h f'‖ ≤ K * h.h1N := by
  obtain ⟨f', e3, e4⟩ := exists_shift f v
  refine ⟨f', e3, fun h' => ?_⟩
  obtain ⟨h₀, e1, e2⟩ := exists_shift h' (-v)
  have a1 : ∀ x, h'.ψ x = h₀.ψ (x + v) := fun x => by rw [e1, add_neg_cancel_right]
  have a2 : ∀ j a x, h'.grad j a x = h₀.grad j a (x + v) := fun j a x => by
    rw [e2, add_neg_cancel_right]
  rw [bform_shift V v a1 a2 e3 e4, h1N_shift v a1 a2]
  exact h h₀

theorem vec3 (R : ℝ) (x : Pos 3) : x + ![0, 0, ax R] = ![x 0, x 1, ax R + x 2] := by
  funext j
  fin_cases j
  · simp
  · simp
  · simp [add_comm]

/-! ## C4 for dimer and atom -/

section

variable {L g c : ℝ} {u : Fin 1 → H1State 2} {f : H1Fun 2}

/-- The hydrogen unit on the window of the dimer. -/
theorem exists_hydrogen : ∃ (u : Fin 2 → H1State 1) (g c : ℝ),
    GoodUnit (r := 1) {0} 1 u g c (135 / 1000) (465 / 1000) := by
  obtain ⟨uH, gH, cH, hU, -⟩ := H9_HydrogenUnit_holds
  exact ⟨uH, gH, cH, M0_Monotone_holds.2 _ _ _ _ _ _ _ _ (135 / 1000) (465 / 1000) hU
    (by norm_num) (by norm_num)⟩

/-- **C4 for the trimer**: the interaction is `≤ C (1 + S)² R⁻³`; the labellings that are not
neutral have weight `ε_b`; the pieces are in `H¹`, satisfy the local equation, and
`3 ∑_s ‖ψ_s‖² = 1 + ε_b`. -/
theorem local_of (h4 : C4_LocalEquation) (hD : IsDimerUnit L g c u f) {A₀ : ℝ} (hA : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
      (∀ x, |polInt b L ((b : ℝ) ^ 8) x| ≤ C * C10.wt x ^ 2 / ((b : ℝ) ^ 8) ^ 3) ∧
      ∀ χ, IsPartition A₀ b (sites2 ((b : ℝ) ^ 8)) χ →
      ∀ Φ : H1State 3, IsGround (trimer L ((b : ℝ) ^ 8)) Φ →
        ∑ lab : Fin 3 → Option (Fin 2) with ¬NeutralLab 2 1 lab, nSq (branch χ lab Φ.ψ)
          ≤ C * Real.exp (-(b : ℝ) / C) ∧
        ∃ ψ : Spin 3 → H1Fun 3,
        (∀ s x, (ψ s).ψ x = polPiece χ ((b : ℝ) ^ 8) Φ.ψ s x) ∧
        (∀ s, ∀ h : H1Fun 3, ‖bform (fun x => polPot L x + polInt b L ((b : ℝ) ^ 8) x
          - (gsE 3 (trimer L ((b : ℝ) ^ 8)) - gsE 2 (dimer L) + 1 / 2)) h (ψ s)‖
          ≤ C * Real.exp (-(b : ℝ) / C) * h.h1N) ∧
        |3 * ∑ s, (ψ s).nSq - 1| ≤ C * Real.exp (-(b : ℝ) / C) := by
  obtain ⟨uH, gH, cH, hU⟩ := exists_hydrogen
  obtain ⟨C, hC, H⟩ := h4 (dimer L) {0} 2 1 0 1 u uH g gH c cH _ _ A₀ hD.good hU (by norm_num)
    (by norm_num) hA
  have g0 : grp labP (some 0) = {0, 1} := by decide
  have g1 : grp labP (some 1) = {2} := by decide
  refine ⟨C, hC, fun b hb => ?_⟩
  set R : ℝ := (b : ℝ) ^ 8 with hR
  obtain ⟨H1, H⟩ := H b hb
  refine ⟨fun x => ?_, fun χ hχ Φ hΦ => ?_⟩
  · have h1 := H1 labP (by decide) ![x 0, x 1, ax R + x 2]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    rw [cutInt_trimer, g0, g1, Finset.sum_pair h01, Finset.sum_singleton] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← hR, add_sub_cancel_left] at h1
    rwa [← add_assoc 1 ‖x 0‖ ‖x 1‖] at h1
  have hg : IsGround (pairY (dimer L) {0} R) Φ := by
    rw [pairY_trimer]
    exact hΦ
  obtain ⟨H2, H⟩ := H χ hχ Φ hg
  obtain ⟨Hn, H⟩ := H labP (by decide)
  choose ψ₀ e0 Hloc using H
  choose ψ e1 Hloc using fun s => local_shift ![0, 0, ax R] (Hloc s)
  have e2 : ∀ s x, (ψ s).ψ x = polPiece χ R Φ.ψ s x := fun s x => by
    rw [e1, e0, vec3]
    rfl
  refine ⟨H2, ψ, e2, fun s h => ?_, ?_⟩
  · have hV : (fun x : Pos 3 => polPot L x + polInt b L R x
          - (gsE 3 (trimer L R) - gsE 2 (dimer L) + 1 / 2))
        = fun x : Pos 3 => coulOn (dimer L) (grp labP (some 0)) (x + ![0, 0, ax R])
          + coulOn (shiftY R {0}) (grp labP (some 1)) (x + ![0, 0, ax R])
          + cutInt (dimer L) {0} b R labP (x + ![0, 0, ax R])
          - gsE (2 + 1) (pairY (dimer L) {0} R) := by
      funext x
      have h1 := coulOn_labP (L := L) (R := R) x
      have h2 := cutInt_trimer (b := b) (L := L) (R := R) x
      rw [vec3, h2, pairY_trimer]
      linear_combination -h1
    rw [hV]
    exact Hloc s h
  · have h6 : (((2 + 1 : ℕ).choose 2 : ℕ) : ℝ) = 3 := by norm_num [Nat.choose]
    rw [h6] at Hn
    have h7 : ∑ s, (ψ s).nSq = nSq (branch χ labP Φ.ψ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [H1Fun.nSq, e1, e0]
      exact integral_add_right_eq_self (fun x => ‖branch χ labP Φ.ψ s x‖ ^ 2) _
    rw [h7]
    exact Hn

/-! ## The interaction -/

theorem measurable_polInt (b L R : ℝ) : Measurable (polInt b L R) := by
  have m : ∀ j : Fin 3, Measurable fun x : Pos 3 => x j := fun j => measurable_pi_apply j
  have hs : MeasurableSet {x : Pos 3 | ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b} :=
    (measurableSet_le (m 0).norm measurable_const).inter
      ((measurableSet_le (m 1).norm measurable_const).inter
        (measurableSet_le (m 2).norm measurable_const))
  refine Measurable.ite hs ?_ measurable_const
  have m0 := m 0
  have m1 := m 1
  have m2 := m 2
  fun_prop

/-- `|𝒱| ≤ 16 C b² R⁻³` everywhere. -/
theorem abs_polInt_le {C b R : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ b) (hR : 0 < R)
    (h : ∀ x, |polInt b L R x| ≤ C * C10.wt x ^ 2 / R ^ 3) (x : Pos 3) :
    |polInt b L R x| ≤ 16 * C * b ^ 2 / R ^ 3 := by
  by_cases hx : ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b
  · refine (h x).trans ?_
    have h1 : C10.wt x ≤ 4 * b := by
      rw [C10.wt]
      linarith [hx.1, hx.2.1, hx.2.2]
    have h2 : C10.wt x ^ 2 ≤ (4 * b) ^ 2 :=
      pow_le_pow_left₀ (zero_le_one.trans (C10.one_le_wt x)) h1 2
    have h3 : C * C10.wt x ^ 2 ≤ 16 * C * b ^ 2 := by nlinarith
    gcongr
  · rw [polInt, ite_eq_right hx, abs_zero]
    positivity

/-- `u₀` has all moments. -/
theorem integrable_wt_gs (hD : IsDimerUnit L g c u f) (n : ℕ) :
    Integrable fun x => C10.wt x ^ n * ‖polGs f x‖ ^ 2 := by
  refine (C10.moments_prodF (C10.mom_dens T1_Tails_holds hD) C10.sym_wt0 n).congr
    (ae_of_all _ fun x => ?_)
  simp only [C10.prodF, C10.dens, C10.wt0, C10.el, polGs]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

/-- `m₄ = ∫ (1 + S)⁴ |u₀|²`. -/
noncomputable def m4 (f : H1Fun 2) : ℝ := ∫ x, C10.wt x ^ 4 * ‖polGs f x‖ ^ 2

/-- `‖𝒱 u₀‖ ≤ C √m₄ R⁻³`. -/
theorem norm_mulB_gs_le (hD : IsDimerUnit L g c u f) {V : Pos 3 → ℝ} (hV : Measurable V) {M : ℝ}
    (hM : ∀ x, |V x| ≤ M) {t : ℝ} (ht : 0 ≤ t) (h : ∀ x, |V x| ≤ t * C10.wt x ^ 2) :
    ‖mulB hV hM (scalarIncl 3 (gs f).toS)‖ ≤ t * Real.sqrt (m4 f) := by
  have h0 : 0 ≤ m4 f := integral_nonneg fun x => by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg ht (Real.sqrt_nonneg _))
  rw [ScalarSpace.incl_toS, mulB_toLp hV hM (gs f).ψ_memLp, norm_toLp_sq, mul_pow,
    Real.sq_sqrt h0, m4, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((integrable_wt_gs hD 4).const_mul _) (ae_of_all _ fun x => ?_)
  change ‖(V x : ℂ) * (gs f).ψ x‖ ^ 2 ≤ t ^ 2 * (C10.wt x ^ 4 * ‖polGs f x‖ ^ 2)
  rw [gs_ψ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc |V x| ^ 2 ≤ (t * C10.wt x ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ = _ := by ring

/-! ## Second-order perturbation theory for one piece -/

/-- F2 for the form `T` of dimer and atom, with a constant that depends on the dimer only. -/
theorem perturb_core (hD : IsDimerUnit L g c u f) : ∃ C : ℝ, 0 < C ∧
    ∀ (B : Lp ℂ 2 (volume : Measure (Pos 3)) →L[ℂ] Lp ℂ 2 (volume : Measure (Pos 3)))
      (M δ ε : ℝ) (κ : ℂ) (χ : ScalarSpace 3), IsSelfAdjoint B → ‖B‖ ≤ M →
      M + |δ| ≤ min g (3 / 8) / 8 → 0 ≤ ε →
      inner ℂ (scalarIncl 3 (gs f).toS) (scalarIncl 3 χ) = 0 →
      (∀ v, ‖polForm L v (κ • (gs f).toS + χ)
        + inner ℂ (scalarIncl 3 v) (B (scalarIncl 3 (κ • (gs f).toS + χ))
          - (δ : ℂ) • scalarIncl 3 (κ • (gs f).toS + χ))‖
            ≤ ε * tNorm (scalarIncl 3) (polForm L) v) →
      tNorm (scalarIncl 3) (polForm L) χ ≤ C * (‖B (scalarIncl 3 (gs f).toS)‖ * ‖κ‖ + ε) ∧
      ‖κ‖ * ‖(δ : ℂ) - inner ℂ (scalarIncl 3 (gs f).toS) (B (scalarIncl 3 (gs f).toS))‖
        ≤ ‖B (scalarIncl 3 (gs f).toS)‖ * ‖scalarIncl 3 χ‖ + ε ∧
      ∀ (k : ScalarSpace 3) (G : Lp ℂ 2 (volume : Measure (Pos 3))),
        inner ℂ (scalarIncl 3 (gs f).toS) (scalarIncl 3 k) = 0 →
        (∀ v, polForm L v k = inner ℂ (scalarIncl 3 v) G) →
        ‖inner ℂ G (scalarIncl 3 χ) + κ * inner ℂ (scalarIncl 3 k) (B (scalarIncl 3 (gs f).toS))
          + inner ℂ (B (scalarIncl 3 k)) (scalarIncl 3 χ)
          - (δ : ℂ) * inner ℂ (scalarIncl 3 k) (scalarIncl 3 χ)‖
          ≤ ε * tNorm (scalarIncl 3) (polForm L) k := by
  obtain ⟨C, hC, F2⟩ := F2_SecondOrder_holds _ (gap_pos hD)
  refine ⟨C, hC, fun B M δ ε κ χ hB hBM hMδ hε hχ H => ?_⟩
  have F3 := @F2 (ScalarSpace 3) (Lp ℂ 2 (volume : Measure (Pos 3))) _ _ _ _ _ _
    (scalarIncl 3) (polForm L) B (gs f).toS χ κ δ ε
  have F4 := F3 polForm_hermitian hB (norm_gs hD) (polForm_gs hD) (polForm_gap hD) hχ
    ((add_le_add hBM le_rfl).trans hMδ) hε
  obtain ⟨r1, r2, -, r4⟩ := F4 fun v => H v
  exact ⟨r1, r2, fun k G h1 h2 => r4 k G h1 h2⟩

/-- **F2 (a), (b) for one piece.**  If `ψ` satisfies `(T + V - δ) ψ = O(E)` with `|V| ≤ M`,
`M + |δ| ≤ γ/8` and `‖V u₀‖ ≤ β`, then `ψ = κ u₀ + ξ`, `ξ ⟂ u₀`, `‖ξ‖_{H¹} ≤ K (β |κ| + E)`, and
`|κ| |δ| ≤ β |κ| + K β (β |κ| + E) + K E`. -/
theorem exists_piece (hD : IsDimerUnit L g c u f) : ∃ K : ℝ, 0 < K ∧ ∀ (V : Pos 3 → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : ∀ x, |V x| ≤ M) (δ E β : ℝ), 0 ≤ E →
    ‖mulB hV hM (scalarIncl 3 (gs f).toS)‖ ≤ β → M + |δ| ≤ min g (3 / 8) / 8 → ∀ ψ : H1Fun 3,
    (∀ h : H1Fun 3, ‖bform (fun x => polPot L x + V x - δ) h ψ‖ ≤ E * h.h1N) →
    ∃ (κ : ℂ) (ξ : H1Fun 3), (∀ x, ψ.ψ x = κ * polGs f x + ξ.ψ x) ∧
      ∫ x, conj (polGs f x) * ξ.ψ x = 0 ∧ ξ.h1N ≤ K * (β * ‖κ‖ + E) ∧
      ‖κ‖ * |δ| ≤ β * ‖κ‖ + K * β * (β * ‖κ‖ + E) + K * E ∧
      ψ.nSq = ‖κ‖ ^ 2 + ξ.nSq := by
  obtain ⟨C, hC, H⟩ := perturb_core hD
  have hK := kT_ge_two L
  have hK0 : 0 < kT L := by linarith
  refine ⟨kT L * (C * kT L) + C * kT L + kT L, by positivity,
    fun V hV M hM δ E β hE hβ hs ψ hψ => ?_⟩
  set K : ℝ := kT L * (C * kT L) + C * kT L + kT L with hKdef
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  -- the decomposition
  set κ : ℂ := (gs f).ovl ψ with hκ
  set ξ : H1Fun 3 := H1Fun.comb 1 (-κ) ψ (gs f) with hξ
  have e1 : ∀ x, ψ.ψ x = κ * polGs f x + ξ.ψ x := fun x => by
    change _ = κ * polGs f x + (1 * ψ.ψ x + -κ * (gs f).ψ x)
    rw [gs_ψ]
    ring
  have e2 := toS_eq_add e1
  have hu := norm_gs hD
  have huu : (inner ℂ (scalarIncl 3 (gs f).toS) (scalarIncl 3 (gs f).toS) : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]
    simp
  have e3 : inner ℂ (scalarIncl 3 (gs f).toS) (scalarIncl 3 ξ.toS) = 0 := by
    have h1 : scalarIncl 3 ψ.toS = κ • scalarIncl 3 (gs f).toS + scalarIncl 3 ξ.toS := by
      rw [e2, map_add, map_smul]
    have h2 : inner ℂ (scalarIncl 3 (gs f).toS) (scalarIncl 3 ψ.toS) = κ :=
      ScalarSpace.inner_incl_toS _ _
    rw [h1, inner_add_right, inner_smul_right, huu, mul_one] at h2
    exact left_eq_add.1 h2.symm
  have hres := residual_le hD hV hM hE hψ
  rw [e2] at hres
  obtain ⟨a1, a2, -⟩ := H (mulB hV hM) M δ (E * kT L) κ ξ.toS (isSelfAdjoint_mulB hV hM)
    (norm_mulB_le hV hM) hs (by positivity) e3 hres
  set B := mulB hV hM (scalarIncl 3 (gs f).toS)
  have hE1 : E ≤ E * kT L := le_mul_of_one_le_right hE (by linarith)
  have a3 : tNorm (scalarIncl 3) (polForm L) ξ.toS ≤ C * kT L * (β * ‖κ‖ + E) := by
    refine a1.trans ?_
    have h1 : ‖B‖ * ‖κ‖ ≤ kT L * (β * ‖κ‖) := by
      have h2 : ‖B‖ * ‖κ‖ ≤ β * ‖κ‖ := by gcongr
      have h3 : 0 ≤ β * ‖κ‖ := by positivity
      nlinarith
    calc C * (‖B‖ * ‖κ‖ + E * kT L) ≤ C * (kT L * (β * ‖κ‖) + E * kT L) := by gcongr
      _ = _ := by ring
  have hx0 : 0 ≤ β * ‖κ‖ + E := by positivity
  have a4 : ‖scalarIncl 3 ξ.toS‖ ≤ K * (β * ‖κ‖ + E) := by
    refine (norm_incl_le_tNorm hD _).trans (a3.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hx0
    have : 0 ≤ kT L * (C * kT L) := by positivity
    linarith
  refine ⟨κ, ξ, e1, ?_, ?_, ?_, ?_⟩
  · have h1 := ScalarSpace.inner_incl_toS (gs f) ξ
    rw [e3] at h1
    rw [H1Fun.ovl] at h1
    simp only [gs_ψ] at h1
    exact h1.symm
  · rw [← norm_toS]
    refine (norm_le_tNorm hD _).trans ?_
    calc kT L * tNorm (scalarIncl 3) (polForm L) ξ.toS
        ≤ kT L * (C * kT L * (β * ‖κ‖ + E)) := by gcongr
      _ = kT L * (C * kT L) * (β * ‖κ‖ + E) := by ring
      _ ≤ K * (β * ‖κ‖ + E) := by
        refine mul_le_mul_of_nonneg_right ?_ hx0
        have : 0 ≤ C * kT L := by positivity
        linarith
  · have h1 : ‖(inner ℂ (scalarIncl 3 (gs f).toS) B : ℂ)‖ ≤ β := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hu, one_mul]
      exact hβ
    have h2 : |δ| ≤ ‖(δ : ℂ) - inner ℂ (scalarIncl 3 (gs f).toS) B‖ + β := by
      have h3 := norm_sub_norm_le (δ : ℂ) (inner ℂ (scalarIncl 3 (gs f).toS) B)
      rw [Complex.norm_real, Real.norm_eq_abs] at h3
      linarith
    have h4 : ‖B‖ * ‖scalarIncl 3 ξ.toS‖ ≤ β * (K * (β * ‖κ‖ + E)) := by gcongr
    have h5 : E * kT L ≤ K * E := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hE
      have : 0 ≤ C * kT L := by positivity
      have : 0 ≤ kT L * (C * kT L) := by positivity
      linarith
    calc ‖κ‖ * |δ| ≤ ‖κ‖ * (‖(δ : ℂ) - inner ℂ (scalarIncl 3 (gs f).toS) B‖ + β) := by gcongr
      _ = ‖κ‖ * ‖(δ : ℂ) - inner ℂ (scalarIncl 3 (gs f).toS) B‖ + β * ‖κ‖ := by ring
      _ ≤ (‖B‖ * ‖scalarIncl 3 ξ.toS‖ + E * kT L) + β * ‖κ‖ := by gcongr
      _ ≤ (β * (K * (β * ‖κ‖ + E)) + K * E) + β * ‖κ‖ := by gcongr
      _ = _ := by ring
  · have h1 := norm_add_sq (𝕜 := ℂ) (κ • scalarIncl 3 (gs f).toS) (scalarIncl 3 ξ.toS)
    rw [inner_smul_left, e3, mul_zero, map_zero, mul_zero, add_zero, norm_smul, hu, mul_one,
      ← map_smul, ← map_add, ← e2, ScalarSpace.norm_incl_toS_sq,
      ScalarSpace.norm_incl_toS_sq] at h1
    exact h1

end

end C9

end D69N
