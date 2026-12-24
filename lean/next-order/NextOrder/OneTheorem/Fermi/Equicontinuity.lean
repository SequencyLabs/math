module

public import NextOrder.OneTheorem.Fermi.ShortTimes

/-!
# Lemma 9, second part: equicontinuity in the potential (package C6)

`Setup.equi`: the quadratic forms with the kernels `h^{d-1}|Q²(H/h)(x,y)|²` for the potentials
`W + hV` and `W + hV'` differ by at most `A sup|V - V'| ‖g‖²`, uniformly for small `h`.

**Proof.** `H/h - H'/h = V' - V` does not contain `h`; so `D = Q(H/h) - Q(H'/h)` has the norm
`≤ L sup|V - V'|` by Duhamel's formula (`norm_fcal_sub_le`).  Then
`Q²(H/h) - Q²(H'/h) = D Q(H'/h) + Q(H/h) D`.  For the kernel `a₁` of the first operator
`sup_y ∫|a₁|²dx` is small, for the kernel `a₂` of the second one `sup_x ∫|a₂|²dy`; the other
integrals are only bounded.  This is enough for Schur's test `abs_frm_le`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Topology Set Complex
open Kinetic (Pos fourierMul)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper.C6

/-! ## 1. Functions of two operators that are close to each other -/

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Duhamel's formula: `‖e^{itA} - e^{itA'}‖ ≤ |t| ‖A - A'‖`. -/
theorem norm_prop_sub_le {A A' : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A') (t : ℝ)
    (u : E) : ‖prop A t u - prop A' t u‖ ≤ |t| * (‖A - A'‖ * ‖u‖) := by
  have h1 := Op.duhamel_error hA (ψ := fun s => prop A' s u)
    (r := fun s => I • (A' - A) (prop A' s u)) (fun s => by
      refine (Op.hasDerivAt_prop_apply A' u s).congr_deriv ?_
      rw [sub_apply, smul_sub, add_sub_cancel]) (s := t) (M := ‖A - A'‖ * ‖u‖) fun s _ => by
      rw [norm_smul, norm_I, one_mul, ← Op.norm_prop_apply hA' s u, norm_sub_rev A A']
      exact (A' - A).le_opNorm _
  simpa [Op.prop_zero] using h1

/-- `‖Q(A) - Q(A')‖ ≤ L ‖A - A'‖` for band limited `Q`; `L` depends on `Q` only. -/
theorem norm_fcal_sub_le {Q : ℝ → ℝ} (hQ : Band Q) {A A' : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hA' : IsSelfAdjoint A') :
    ‖fcal Q A - fcal Q A'‖ ≤ (∫ t, ‖hatR Q t‖ * |t|) * ‖A - A'‖ := by
  set L := ∫ t, ‖hatR Q t‖ * |t| with hL
  have hL0 : 0 ≤ L := integral_nonneg fun t => by positivity
  have hc := hQ.continuous_hatR
  have hi : Integrable fun t => ‖hatR Q t‖ * |t| :=
    (hc.norm.mul continuous_abs).integrable_of_hasCompactSupport hQ.compact.norm.mul_right
  have hpi : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have key : ∀ u v : E, ‖⟪u, (fcal Q A - fcal Q A') v⟫_ℂ‖ ≤ L * ‖A - A'‖ * ‖u‖ * ‖v‖ := by
    intro u v
    have i1 : ∀ T : E →L[ℂ] E, Integrable fun t => hatR Q t * ⟪u, prop T t v⟫_ℂ := fun T =>
      (hc.mul (continuous_const.inner
        (Op.continuous_prop_apply T v))).integrable_of_hasCompactSupport hQ.compact.mul_right
    rw [sub_apply, inner_sub_right, Op.inner_fcal_band hQ hA, Op.inner_fcal_band hQ hA', ← mul_sub,
      ← integral_sub (i1 A) (i1 A'), norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hpi).trans ?_
    rw [mul_assoc, mul_assoc, hL, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hi.mul_const _) (.of_forall fun t => ?_)
    rw [← mul_sub, ← inner_sub_right, norm_mul, mul_assoc]
    gcongr
    calc _ ≤ ‖u‖ * ‖prop A t v - prop A' t v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (|t| * (‖A - A'‖ * ‖v‖)) := by gcongr; exact norm_prop_sub_le hA hA' t v
      _ = _ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set x := (fcal Q A - fcal Q A') v with hx
  have h1 := key x v
  rw [← hx, inner_self_eq_norm_sq_to_K, norm_pow, norm_algebraMap', norm_norm] at h1
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
      _ ≤ _ := h1
      _ = _ := by ring

end Duhamel

/-! ## 2. Equicontinuity of the forms -/

section Equi

variable {d : ℕ} {R : ℝ}

theorem smul_alg {E : Type*} [AddCommGroup E] [Module ℂ E] {z : ℂ} (hz : z ≠ 0) (a b c d : E) :
    z⁻¹ • (a - (b + z • c)) - z⁻¹ • (a - (b + z • d)) = -(c - d) := by
  rw [← smul_sub, sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, ← smul_sub, smul_smul,
    inv_mul_cancel₀ hz, one_smul, neg_sub]

/-- The operators `H/h` for two potentials `W + hV`, `W + hV'` differ by `V' - V`. -/
theorem norm_hamh_sub_le {W V V' : Pos d → ℝ} {B b : ℕ → ℝ} (hW : CbB 1 B W) (hV : CbB 1 b V)
    (hV' : CbB 1 b V') {h : ℝ} (hh : 0 < h) (m : Pos d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x, |V x - V' x| ≤ δ) :
    ‖hamh h m (fun x => W x + h * V x) - hamh h m (fun x => W x + h * V' x)‖ ≤ δ := by
  have h1 : hamh h m (fun x => W x + h * V x) - hamh h m (fun x => W x + h * V' x) =
      -opX (fun x => V x - V' x) := by
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [hamh, hamh, ham, ham, Op.opX_add_mul hW hV, Op.opX_add_mul hW hV', Op.opX_sub hV hV',
      ofReal_inv]
    exact smul_alg hh' _ _ _ _
  rw [h1, norm_neg]
  exact ContinuousLinearMap.opNorm_le_bound _ hδ fun u => Op.norm_opX_le hδ hd u

theorem point_equi {n n' a₁ a₂ : ℂ} (hn : n - n' = a₁ + a₂) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε)
    (s t : ℝ) : |s * t * (H * ‖n‖ ^ 2 - H * ‖n'‖ ^ 2)| ≤
      s ^ 2 * (ε * (H * ‖n‖ ^ 2 + H * ‖n'‖ ^ 2) + ε⁻¹ * (H * ‖a₂‖ ^ 2)) +
        t ^ 2 * (ε * (H * ‖n‖ ^ 2 + H * ‖n'‖ ^ 2) + ε⁻¹ * (H * ‖a₁‖ ^ 2)) := by
  have h1 : |‖n‖ ^ 2 - ‖n'‖ ^ 2| ≤ (‖a₁‖ + ‖a₂‖) * (‖n‖ + ‖n'‖) := by
    have e1 : |‖n‖ - ‖n'‖| ≤ ‖a₁‖ + ‖a₂‖ :=
      (abs_norm_sub_norm_le n n').trans (hn ▸ norm_add_le _ _)
    rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ ‖n‖ + ‖n'‖)]
    gcongr
  have amgm : ∀ x y : ℝ, 2 * (x * y) ≤ ε * x ^ 2 + ε⁻¹ * y ^ 2 := fun x y => by
    have e1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have e2 : 0 ≤ ε⁻¹ * (ε * x - y) ^ 2 := by positivity
    have e3 : ε⁻¹ * (ε * x - y) ^ 2 = (ε * ε⁻¹) * (ε * x ^ 2) -
      (ε * ε⁻¹) * (2 * (x * y)) + ε⁻¹ * y ^ 2 := by ring
    rw [e1] at e3
    linarith
  have g1 := amgm (|s| * ‖n‖) (|t| * ‖a₁‖)
  have g2 := amgm (|s| * ‖n'‖) (|t| * ‖a₁‖)
  have g3 := amgm (|t| * ‖n‖) (|s| * ‖a₂‖)
  have g4 := amgm (|t| * ‖n'‖) (|s| * ‖a₂‖)
  simp only [mul_pow, sq_abs] at g1 g2 g3 g4
  have g5 : 0 ≤ ε * (s ^ 2 * (‖n‖ ^ 2 + ‖n'‖ ^ 2)) := by positivity
  have g6 : 0 ≤ ε * (t ^ 2 * (‖n‖ ^ 2 + ‖n'‖ ^ 2)) := by positivity
  have h2 : |s| * |t| * ((‖a₁‖ + ‖a₂‖) * (‖n‖ + ‖n'‖)) ≤
      s ^ 2 * (ε * (‖n‖ ^ 2 + ‖n'‖ ^ 2) + ε⁻¹ * ‖a₂‖ ^ 2) +
        t ^ 2 * (ε * (‖n‖ ^ 2 + ‖n'‖ ^ 2) + ε⁻¹ * ‖a₁‖ ^ 2) := by linarith
  rw [← mul_sub, abs_mul, abs_mul H, abs_of_nonneg hH, abs_mul]
  calc |s| * |t| * (H * |‖n‖ ^ 2 - ‖n'‖ ^ 2|)
      ≤ |s| * |t| * (H * ((‖a₁‖ + ‖a₂‖) * (‖n‖ + ‖n'‖))) := by gcongr
    _ = H * (|s| * |t| * ((‖a₁‖ + ‖a₂‖) * (‖n‖ + ‖n'‖))) := by ring
    _ ≤ H * _ := mul_le_mul_of_nonneg_left h2 hH
    _ = _ := by ring

variable {χ : 𝓢(Pos d, ℂ)}

/-- **Two potentials.**  With `D = Q(H/h) - Q(H'/h)` one has `Q²(H/h) - Q²(H'/h) = D Q(H'/h) +
Q(H/h) D`.  For the first kernel the integral over `x`, for the second one the integral over `y` is
of the order `‖D‖²`; for each of them only one of the two integrals is small. -/
theorem frm_equi {h : ℝ} (hh : 0 < h) (hχ : ∀ p, conj (χ p) = χ p) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p, ‖χ p‖ ≤ M) (m U U' : Pos d → ℝ) {Q : ℝ → ℝ} (hQ : Continuous Q)
    {D ε : ℝ} (hε : 0 < ε) (hd : ‖fcal Q (hamh h m U) - fcal Q (hamh h m U')‖ ≤ ε)
    (h2 : ∀ x, h ^ (d - 1) * dens h m U χ (fun s => Q s ^ 2) x ≤ D)
    (h2' : ∀ x, h ^ (d - 1) * dens h m U' χ (fun s => Q s ^ 2) x ≤ D)
    (h4 : ∀ x, h ^ (d - 1) * dens h m U χ (fun s => (Q s ^ 2) ^ 2) x ≤ D)
    (h4' : ∀ x, h ^ (d - 1) * dens h m U' χ (fun s => (Q s ^ 2) ^ 2) x ≤ D) (g : LR d R) :
    |frm R (ker2 h m U χ fun s => Q s ^ 2) g - frm R (ker2 h m U' χ fun s => Q s ^ 2) g| ≤
      6 * M ^ 2 * D * ε * ‖g‖ ^ 2 := by
  set P := fcal Q (hamh h m U) with hP
  set P' := fcal Q (hamh h m U') with hP'
  set H := h ^ (d - 1) with hH
  have hH0 : 0 ≤ H := by positivity
  have hPs : IsSelfAdjoint P := Asm.isSelfAdjoint_fcal _ _
  have hPs' : IsSelfAdjoint P' := Asm.isSelfAdjoint_fcal _ _
  have hPP : fcal (fun s => Q s ^ 2) (hamh h m U) = P * P := by
    rw [hP, ← Asm.fcal_mul hQ hQ]; simp only [sq]
  have hPP' : fcal (fun s => Q s ^ 2) (hamh h m U') = P' * P' := by
    rw [hP', ← Asm.fcal_mul hQ hQ]; simp only [sq]
  have hQ2 : Continuous fun s => Q s ^ 2 := hQ.pow 2
  obtain ⟨A, hA⟩ := exists_ker2_le hh m U χ fun s => Q s ^ 2
  obtain ⟨A', hA'⟩ := exists_ker2_le hh m U' χ fun s => Q s ^ 2
  have hm := measurable_ker2 h m U χ fun s => Q s ^ 2
  have hm' := measurable_ker2 h m U' χ fun s => Q s ^ 2
  rw [frm_sub g hm hA hm' hA']
  set a₁ := kerT h χ ((P - P') * P') with ha₁
  set a₂ := kerT h χ (P * (P - P')) with ha₂
  have hma : ∀ T : L2 d →L[ℂ] L2 d,
      Measurable (Function.uncurry fun x y => H * ‖kerT h χ T x y‖ ^ 2) := fun T =>
    (continuous_const.mul ((continuous_kerT h χ T).norm.pow 2)).measurable
  -- one integral of each of the two kernels
  have b0 : ∀ (P₁ : L2 d →L[ℂ] L2 d) (y : Pos d), H * ‖P₁ (pt h y χ)‖ ^ 2 ≤ D →
      Bd (fun x => H * ‖kerT h χ ((P - P') * P₁) x y‖ ^ 2) (M ^ 2 * D * ε ^ 2) := by
    intro P₁ y hy
    refine ((bd_inner hh hχ hM0 hM (((P - P') * P₁) (pt h y χ))).const_mul hH0).mono ?_
    have e1 : ‖((P - P') * P₁) (pt h y χ)‖ ≤ ε * ‖P₁ (pt h y χ)‖ :=
      ((P - P').le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    calc H * (M ^ 2 * ‖((P - P') * P₁) (pt h y χ)‖ ^ 2)
        ≤ H * (M ^ 2 * (ε * ‖P₁ (pt h y χ)‖) ^ 2) := by gcongr
      _ = M ^ 2 * (H * ‖P₁ (pt h y χ)‖ ^ 2) * ε ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b1 : ∀ y, Bd (fun x => H * ‖a₁ x y‖ ^ 2) (M ^ 2 * D * ε ^ 2) := fun y =>
    b0 P' y (by rw [norm_fcal_sq hQ]; exact h2' y)
  have b2 : ∀ x, Bd (fun y => H * ‖a₂ x y‖ ^ 2) (M ^ 2 * D * ε ^ 2) := fun x => by
    have e1 : ∀ y, ‖a₂ x y‖ = ‖kerT h χ ((P - P') * P) y x‖ := fun y => by
      have e2 : a₂ x y = ⟪((P - P') * P) (pt h x χ), pt h y χ⟫_ℂ := by
        change ⟪pt h x χ, P ((P - P') (pt h y χ))⟫_ℂ = ⟪(P - P') (P (pt h x χ)), pt h y χ⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_left, hPs.adjoint_eq,
          ← ContinuousLinearMap.adjoint_inner_left, (hPs.sub hPs').adjoint_eq]
      rw [e2, norm_inner_symm]; rfl
    simp_rw [e1]
    exact b0 P x (by rw [norm_fcal_sq hQ]; exact h2 x)
  have hn : ∀ x y, wker h m U χ (fun s => Q s ^ 2) x y - wker h m U' χ (fun s => Q s ^ 2) x y =
      a₁ x y + a₂ x y := fun x y => by
    rw [wker, wker, hPP, hPP', ha₁, ha₂, kerT, kerT, ← inner_sub_right, ← inner_add_right,
      ← sub_apply, ← add_apply]
    congr 2
    noncomm_ring
  set k : Pos d → Pos d → ℝ := fun x y =>
    ker2 h m U χ (fun s => Q s ^ 2) x y + ker2 h m U' χ (fun s => Q s ^ 2) x y with hk
  have hk0 : ∀ x y, 0 ≤ k x y := fun x y =>
    add_nonneg (ker2_nonneg hh _ _ _ _ _ _) (ker2_nonneg hh _ _ _ _ _ _)
  have hkm : Measurable (Function.uncurry k) := hm.add hm'
  have hpm : ∀ T : L2 d →L[ℂ] L2 d, Measurable
      (Function.uncurry fun x y => ε * k x y + ε⁻¹ * (H * ‖kerT h χ T x y‖ ^ 2)) := fun T =>
    (hkm.const_mul ε).add ((hma T).const_mul ε⁻¹)
  have hc : ε * (M ^ 2 * D + M ^ 2 * D) + ε⁻¹ * (M ^ 2 * D * ε ^ 2) = 3 * M ^ 2 * D * ε := by
    field_simp; ring
  have key := abs_frm_le (c := 3 * M ^ 2 * D * ε) (c' := 3 * M ^ 2 * D * ε) g
    (N := fun x y => ker2 h m U χ (fun s => Q s ^ 2) x y - ker2 h m U' χ (fun s => Q s ^ 2) x y)
    (p := fun x y => ε * k x y + ε⁻¹ * (H * ‖a₂ x y‖ ^ 2))
    (p' := fun x y => ε * k x y + ε⁻¹ * (H * ‖a₁ x y‖ ^ 2)) (hm.sub hm') (hpm _) (hpm _)
    (fun x y => by have := hk0 x y; positivity) (fun x y => by have := hk0 x y; positivity)
    (fun x y s t => point_equi (hn x y) hH0 hε s t) (fun x => ?_) (fun y => ?_)
  · exact key.trans (le_of_eq (by ring))
  · rw [← hc]
    exact (((bd_wker hh hχ hM0 hM m U hQ2 (h4 x)).2.add
      (bd_wker hh hχ hM0 hM m U' hQ2 (h4' x)).2).const_mul hε.le).add
      ((b2 x).const_mul (inv_pos.2 hε).le)
  · rw [← hc]
    exact (((bd_wker hh hχ hM0 hM m U hQ2 (h4 y)).1.add
      (bd_wker hh hχ hM0 hM m U' hQ2 (h4' y)).1).const_mul hε.le).add
      ((b1 y).const_mul (inv_pos.2 hε).le)

variable {V₁ v₀ K t₀ : ℝ} {W m : Pos d → ℝ} {B₁ B : ℕ → ℝ} {κ : ℝ → ℝ}

/-- **Equicontinuity**: the forms for the potentials `W + hV`, `W + hV'` differ by at most
`A sup|V - V'| ‖g‖²`, uniformly for small `h`.  `A` depends neither on `V`, `V'` nor on the bounded
set. -/
theorem Setup.equi (hd : 1 ≤ d) (S : Setup V₁ v₀ K t₀ W m B₁ B χ κ) {Q : ℝ → ℝ} (hQ : Band Q)
    (hQR : Rapid Q) : ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℕ → ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ V V' : Pos d → ℝ, CbB 1 b V → CbB 1 b V' → ∀ δ : ℝ, 0 < δ → (∀ x, |V x - V' x| ≤ δ) →
        ∀ h, 0 < h → h ≤ h₀ → ∀ g : LR d R,
          |frm R (ker2 h m (fun x => W x + h * V x) χ fun s => Q s ^ 2) g -
            frm R (ker2 h m (fun x => W x + h * V' x) χ fun s => Q s ^ 2) g| ≤
              A * δ * ‖g‖ ^ 2 := by
  obtain ⟨C, hC, hw⟩ := S.window hd
  obtain ⟨M, hM0, hM⟩ := exists_bound_χ χ
  obtain ⟨a, ha⟩ := (rapid_sq hQR).exists_window fun s => sq_nonneg (Q s)
  obtain ⟨a', ha'⟩ := (rapid_sq (rapid_sq hQR)).exists_window fun s => sq_nonneg (Q s ^ 2)
  have ha0 : 0 ≤ ∑' n, a n := tsum_nonneg fun n =>
    (ha.nonneg n).trans (ha.le n n ⟨le_rfl, by linarith⟩)
  have ha0' : 0 ≤ ∑' n, a' n := tsum_nonneg fun n =>
    (ha'.nonneg n).trans (ha'.le n n ⟨le_rfl, by linarith⟩)
  set D := C * ∑' n, a n + C * ∑' n, a' n with hD
  have hD1 : C * ∑' n, a n ≤ D := le_add_of_nonneg_right (by positivity)
  have hD2 : C * ∑' n, a' n ≤ D := le_add_of_nonneg_left (by positivity)
  set L := ∫ t, ‖hatR Q t‖ * |t| with hL
  have hL0 : 0 ≤ L := integral_nonneg fun t => by positivity
  refine ⟨6 * M ^ 2 * D * (L + 1), by positivity, fun b => ?_⟩
  obtain ⟨h₁, hh₁, h1⟩ := hw _ a (hQ.cont.pow 2) ha b
  obtain ⟨h₂, hh₂, h2⟩ := hw _ a' ((hQ.cont.pow 2).pow 2) ha' b
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun V V' hV hV' δ hδ hVV h hh hh' g => ?_⟩
  have e1 := hh'.trans (min_le_left _ _)
  have e2 := hh'.trans (min_le_right _ _)
  have e3 := (norm_fcal_sub_le hQ (Op.isSelfAdjoint_hamh h m fun x => W x + h * V x)
    (Op.isSelfAdjoint_hamh h m fun x => W x + h * V' x)).trans
      (mul_le_mul_of_nonneg_left (norm_hamh_sub_le S.hW hV hV' hh m hδ.le hVV) hL0)
  have e4 := frm_equi (R := R) hh S.real hM0 hM m _ _ hQ.cont (ε := (L + 1) * δ) (by positivity)
    (e3.trans (by gcongr; linarith)) (fun x => (h1 V hV h hh e1 x).trans hD1)
    (fun x => (h1 V' hV' h hh e1 x).trans hD1) (fun x => (h2 V hV h hh e2 x).trans hD2)
    (fun x => (h2 V' hV' h hh e2 x).trans hD2) g
  exact e4.trans (le_of_eq (by ring))

end Equi

end NextOrder.OneTheorem.Upper.C6
