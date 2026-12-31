import Results.Wall.SmoothStep.Terms

/-! The Coulomb term of (13.4) and the change of the nuclear potential. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The term `∫ conj ψ u / |x|`: the boundary condition at `x = 0`. -/
theorem bound_cou (hρ : 0 < ρ) {I i m : ℕ} (hi : i ≤ I) {h : ℝ} (h0 : 0 < h) {a eb : E3 → ℂ}
    (has : ∀ x, a x ≠ 0 → ‖x‖ < h)
    (hcou : MemLp (fun x => a x * (cou x : ℂ)) 2 volume) {T₁ N κ : ℝ} (hT1 : 0 ≤ T₁)
    (hN0 : 0 ≤ N) (hκ : 0 ≤ κ)
    (hn1 : (∫ x, ‖a x * (cou x : ℂ)‖ ^ 2) ≤ (h⁻¹ * T₁) ^ 2)
    (heb : MemLp eb 2 volume) (hebn : (∫ x, ‖eb x‖ ^ 2) = 1) (hebs : ∀ x, eb x ≠ 0 → ‖x‖ < h)
    (hbi : ∀ F, IsPoly (2 * m) F → ∫ x, conj (a x * (cou x : ℂ)) * F x
      = ((h⁻¹ : ℝ) : ℂ) * ∫ x, conj (eb x) * F x)
    (Ξ : ZState r n) (ΞnN : ∑ l, ∫ z, ‖Ξ.w l z‖ ^ 2 ≤ N ^ 2)
    (um : ∀ l, MemLp (u l) 2 volume) {p : Lab r n → Pos (n + 2) → ℂ}
    (ppoly : ∀ l z, IsPoly (2 * m) fun x => p l (Function.update z 0 x))
    (r1m : ∀ l, MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ)
      * ((zet ρ I i z : ℂ) * (u l z - p l z))) 2 volume)
    (r1n : ∑ l, ∫ z, ‖((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * (u l z - p l z))‖ ^ 2
      ≤ κ ^ 2) :
    ∃ E1 E2 : ℂ,
      ∑ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z)
        = ((h⁻¹ : ℝ) : ℂ) * (∑ l, ∫ z, conj (Ξ.w l z)
            * ten (bb h) (fun x => conj (eb x)) (fun y => (zet ρ I i y : ℂ) * u l y) z)
          - ((h⁻¹ : ℝ) : ℂ) * E1 + E2
      ∧ ‖E1‖ ≤ N * (1 * κ) ∧ ‖E2‖ ≤ N * ((h⁻¹ * T₁) * κ) := by
  obtain ⟨sZ, _, pZ⟩ := zet_props hρ hi n
  have mZ : Measurable (zet ρ I i : Pos (n + 2) → ℝ) := sZ.1.continuous.measurable
  have aZ : ∀ z : Pos (n + 2), |zet ρ I i z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have hee := memLp_bb h
  have Zx : ∀ (z : Pos (n + 2)) x, zet ρ I i (Function.update z 0 x) = zet ρ I i z :=
    fun z x => zet_update I i z x
  set r1 : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * (u l z - p l z)) with hr1
  set zu : Lab r n → Pos (n + 2) → ℂ := fun l z => (zet ρ I i z : ℂ) * u l z with hzu
  set v₀ : Lab r n → Pos (n + 2) → ℂ := fun l => ten (bb h) (fun x => conj (eb x)) (zu l) with hv0
  have zmass : ∀ l, MemLp (zu l) 2 volume := fun l => memLp_rmul mZ aZ (um l)
  have mv : ∀ l, MemLp (v₀ l) 2 volume := fun l =>
    (ten_bound hee (memLp_conj heb) (zmass l)).1
  set c : E3 → ℂ := fun x => a x * (cou x : ℂ) with hc
  have cs : ∀ x, c x ≠ 0 → ‖x‖ < h := fun x hx => has x (left_ne_zero_of_mul hx)
  have mr1 : ∀ (b : E3 → ℂ), MemLp b 2 volume → ∀ l,
      MemLp (ten (bb h) (fun x => conj (b x)) (r1 l)) 2 volume := fun b mb l =>
    (ten_bound hee (memLp_conj mb) (r1m l)).1
  have I1 : ∀ (l : Lab r n) (F : Pos (n + 2) → ℂ), MemLp F 2 volume →
      Integrable fun z => conj (Ξ.w l z) * F z := fun l F mF => int_conj_mul (Ξ.w_memLp l) mF
  have one : ∀ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z)
      = ((h⁻¹ : ℝ) : ℂ) * (∫ z, conj (Ξ.w l z) * v₀ l z)
      - ((h⁻¹ : ℝ) : ℂ) * (∫ z, conj (ten eb (bb h) (Ξ.w l) z) * r1 l z)
      + ∫ z, conj (ten c (bb h) (Ξ.w l) z) * r1 l z := by
    intro l
    have e0 : ∫ z, conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z)
        = ∫ z, conj (ten c (bb h) (Ξ.w l) z) * zu l z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have e1 : ten c (bb h) (Ξ.w l) z = (cou (z 0) : ℂ) * ten a (bb h) (Ξ.w l) z := by
        unfold ten
        rw [hc]
        ring
      dsimp only
      rw [e1, hzu]
      simp only [Psi, map_mul, Complex.conj_ofReal]
      ring
    set Pp : Pos (n + 2) → ℂ := fun z =>
      ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * p l z) with hPp
    have mixu : MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ) * zu l z) 2 volume := by
      have mix : Measurable fun z : Pos (n + 2) => ix h (z 0) :=
        (measurable_ix h).comp (measurable_pi_apply 0)
      refine memLp_rmul mix (B := 1) (fun z => ?_) (zmass l)
      rcases ix_cases h (z 0) with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e]
    have split : ∀ (b : E3 → ℂ), MemLp b 2 volume → (∀ x, b x ≠ 0 → ‖x‖ < h) →
        ∀ᵐ z, ten (bb h) (fun x => conj (b x)) (zu l) z
          = ten (bb h) (fun x => conj (b x)) Pp z
            + ten (bb h) (fun x => conj (b x)) (r1 l) z := by
      intro b mb bs
      have s := ten_split (χ := bb h) (θ := fun x => conj (b x)) (P := Pp) (R := r1 l)
        (memLp_conj mb) mixu (r1m l) (fun z _ => by
          simp only [hzu, hPp, hr1]
          ring)
      filter_upwards [s] with z hz
      rw [← ten_ix (h := h) (fun x hx => bs x (by simpa using hx)), hz]
    have bio : ∀ z, ten (bb h) (fun x => conj (c x)) Pp z
        = ((h⁻¹ : ℝ) : ℂ) * ten (bb h) (fun x => conj (eb x)) Pp z := by
      intro z
      have e : ∀ (b : E3 → ℂ), (∀ x, b x ≠ 0 → ‖x‖ < h) →
          xint (fun x => conj (b x)) Pp z
            = (zet ρ I i z : ℂ) * ∫ x, conj (b x) * p l (Function.update z 0 x) := by
        intro b bs
        unfold xint
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : b x = 0
        · simp [hx]
        · have e1 : ix h x = 1 := by
            rcases ix_cases h x with ⟨_, e⟩ | ⟨e, _⟩
            · exact e
            · exact absurd (bs x hx) e
          simp only [hPp, Function.update_self, e1, Complex.ofReal_one, one_mul, Zx]
          ring
      unfold ten
      rw [e c cs, e eb hebs, hc]
      rw [hbi _ (ppoly l z)]
      ring
    have key2 : ∀ᵐ z, ten (bb h) (fun x => conj (c x)) (zu l) z
        = ((h⁻¹ : ℝ) : ℂ) * (v₀ l z - ten (bb h) (fun x => conj (eb x)) (r1 l) z)
          + ten (bb h) (fun x => conj (c x)) (r1 l) z := by
      filter_upwards [split c hcou cs, split eb heb hebs] with z h1 h2
      rw [h1, bio, hv0]
      dsimp only
      rw [h2, add_sub_cancel_right]
    have i1 := I1 l _ (mv l)
    have i2 := I1 l _ (mr1 eb heb l)
    have i3 := I1 l _ (mr1 c hcou l)
    have i4 : Integrable fun z => ((h⁻¹ : ℝ) : ℂ) * (conj (Ξ.w l z) * v₀ l z) :=
      i1.const_mul _
    have i5 : Integrable fun z => ((h⁻¹ : ℝ) : ℂ)
        * (conj (Ξ.w l z) * ten (bb h) (fun x => conj (eb x)) (r1 l) z) := i2.const_mul _
    have i6 : Integrable fun z => ((h⁻¹ : ℝ) : ℂ) * (conj (Ξ.w l z) * v₀ l z)
        - ((h⁻¹ : ℝ) : ℂ)
          * (conj (Ξ.w l z) * ten (bb h) (fun x => conj (eb x)) (r1 l) z) := i4.sub i5
    rw [e0, pair_move hcou hee (conj_bb h) (Ξ.w_memLp l) (zmass l),
      pair_move heb hee (conj_bb h) (Ξ.w_memLp l) (r1m l),
      pair_move hcou hee (conj_bb h) (Ξ.w_memLp l) (r1m l)]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i4 i5, ← integral_add i6 i3]
    refine integral_congr_ae ?_
    filter_upwards [key2] with z hz
    rw [hz]
    ring
  refine ⟨∑ l, ∫ z, conj (ten eb (bb h) (Ξ.w l) z) * r1 l z,
    ∑ l, ∫ z, conj (ten c (bb h) (Ξ.w l) z) * r1 l z, ?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l _ => one l, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · exact pair_bound heb h0 Ξ.w_memLp r1m hN0 zero_le_one hκ ΞnN (by rw [hebn, one_pow]) r1n
  · exact pair_bound hcou h0 Ξ.w_memLp r1m hN0 (mul_nonneg (inv_nonneg.2 h0.le) hT1) hκ ΞnN
      hn1 r1n

/-- The term with `W(x) - W(0)`. -/
theorem bound_w (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) (hK : 0 < K₀) {I i : ℕ} (hi : i < I)
    {h : ℝ} (h0 : 0 < h) (hh1 : h ≤ 1) (hhρ : h ≤ ρ / 2) {a : E3 → ℂ} (ma : MemLp a 2 volume)
    (has : ∀ x, a x ≠ 0 → ‖x‖ < h) {Ce CL L T₀ N M : ℝ} (hCe : 0 ≤ Ce) (hCL : 0 ≤ CL)
    (hL : 0 ≤ L) (hT0 : 0 ≤ T₀) (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hn0 : (∫ x, ‖a x‖ ^ 2) ≤ T₀ ^ 2)
    (pe : ∀ w w' : ZState r n,
      (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ h ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
      (∀ l z, w'.w l z ≠ 0 → ‖z 0‖ ≤ h ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
      ‖∑ l, ∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
          * (conj (w.w l z) * w'.w l z)‖
        ≤ Ce * h ^ 2 * Real.sqrt (A.q (fun _ => 0) w) * Real.sqrt (A.q (fun _ => 0) w'))
    (cl : ∀ w v : ZState r n, (∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ) →
      (∀ l z, v.w l z = (zet ρ I (i + 1) z : ℂ) * w.w l z) →
      (∀ j a l z, v.g j a l z = (zet ρ I (i + 1) z : ℂ) * w.g j a l z
        + (pd (zet ρ I (i + 1)) j.succ a z : ℂ) * w.w l z) →
      A.q (fun _ => 0) v ≤ L * A.q (fun _ => 0) w)
    (Ξ : ZState r n) (Ξ3 : ∀ l z, Ξ.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ)
    (Ξw : ∀ l, Ξ.w l =ᵐ[volume] ten (bb h) (bb h) (Ξ.w l))
    (q0Ξ : A.q (fun _ => 0) Ξ ≤ N ^ 2 / h ^ 3) (wh : ZState r n)
    (hwh : ∀ l z, wh.w l z = ((ix h (z 0) * zet ρ I i z : ℝ) : ℂ) * u l z)
    (qwh : A.q (fun _ => 0) wh ≤ CL * (h⁻¹ ^ 2 * M + ε ^ 2)) :
    ‖∑ l, ∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
        * (conj (Psi ρ I i h a Ξ l z) * u l z)‖
      ≤ Ce * (T₀ * Real.sqrt L * Real.sqrt CL) * N
        * (Real.sqrt h⁻¹ * Real.sqrt M + |ε|) := by
  set Z : Pos (n + 2) → ℝ := zet ρ I i with hZ
  set Z' : Pos (n + 2) → ℝ := zet ρ I (i + 1) with hZ'
  obtain ⟨sZ, bZ, pZ⟩ := zet_props hρ (le_of_lt hi) n
  obtain ⟨sZ', bZ', pZ'⟩ := zet_props hρ (Nat.succ_le_of_lt hi) n
  have ZZ' : ∀ z, Z z ≠ 0 → Z' z = 1 := fun z hz => ((pZ z).2.2.2 hz).1
  have Z'x : ∀ z x, Z' (Function.update z 0 x) = Z' z := fun z x => zet_update I (i + 1) z x
  set Kw : ℝ := Ce * (T₀ * Real.sqrt L * Real.sqrt CL) with hKw
  have hKw0 : 0 ≤ Kw := by positivity
  set P := tenZ a (bb h) ma (memLp_bb h) Ξ with hP
  have psis : ∀ l z, Psi ρ I i h a Ξ l z ≠ 0 → ‖z 0‖ < h ∧ Z z ≠ 0 ∧ z ∈ pairJ ρ n :=
    fun l z hz => psi_supp hρ (le_of_lt hi) hhρ has hz
  set Wt : Lab r n → ℂ := fun l => ∫ z,
    ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
      * (conj (Psi ρ I i h a Ξ l z) * u l z) with hWt
  show ‖∑ l, Wt l‖ ≤ Kw * N * (Real.sqrt h⁻¹ * Real.sqrt M + |ε|)
  obtain ⟨w, w1, w2⟩ := ZState.exists_mul P (θ := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) sZ' bZ'.1
  obtain ⟨Y, Y1, Y2⟩ := ZState.exists_mul Ξ (θ := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) sZ' bZ'.1
  simp only [one_mul] at w1 w2 Y1 Y2
  have qY : A.q (fun _ => 0) Y ≤ L * (N ^ 2 / h ^ 3) :=
    (cl Ξ Y Ξ3 Y1 Y2).trans (mul_le_mul_of_nonneg_left q0Ξ hL)
  have Yfac : ∀ l, Y.w l =ᵐ[volume] ten (bb h) (bb h) (Y.w l) := by
    intro l
    have e : ∀ z, ten (bb h) (bb h) (Y.w l) z = (Z' z : ℂ) * ten (bb h) (bb h) (Ξ.w l) z := by
      intro z
      rw [show Y.w l = fun y => (Z' y : ℂ) * Ξ.w l y from funext (Y1 l)]
      exact ten_mul (F := fun y => (Z' y : ℂ)) (fun z x => by simp only [Z'x]) _ z
    filter_upwards [Ξw l] with z hz
    rw [e, Y1, ← hz]
  have wfac : ∀ l, w.w l = ten a (bb h) (Y.w l) := by
    intro l
    funext z
    have e : ten a (bb h) (Y.w l) z = (Z' z : ℂ) * ten a (bb h) (Ξ.w l) z := by
      rw [show Y.w l = fun y => (Z' y : ℂ) * Ξ.w l y from funext (Y1 l)]
      exact ten_mul (F := fun y => (Z' y : ℂ)) (fun z x => by simp only [Z'x]) _ z
    rw [e, w1]
    rfl
  have qw : A.q (fun _ => 0) w ≤ T₀ ^ 2 * (L * (N ^ 2 / h ^ 3)) := by
    rw [q_ten_a A h0 ma Yfac wfac]
    have qY0 : 0 ≤ A.q (fun _ => 0) Y := by
      refine q_nonneg A hK measurable_const fun l z hz => ⟨by rw [norm_zero]; linarith, ?_⟩
      rw [Y1] at hz
      exact Ξ3 l z (right_ne_zero_of_mul hz)
    exact mul_le_mul hn0 qY qY0 (sq_nonneg _)
  have wsupp : ∀ l z, w.w l z ≠ 0 →
      ‖z 0‖ ≤ h ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ b, 4 * ρ ≤ ‖spec z b‖ := by
    intro l z hz
    rw [w1] at hz
    have h1 : Z' z ≠ 0 := fun e => hz (by rw [← hZ', e]; simp)
    have h2 : a (z 0) ≠ 0 := fun e => hz (by
      show (Z' z : ℂ) * ten a (bb h) (Ξ.w l) z = 0
      simp [ten, e])
    have h4 := (pZ' z).2.2.2 h1
    exact ⟨(has _ h2).le, by linarith [h4.2.1], fun b => (h4.2.2 b).le⟩
  have whsupp : ∀ l z, wh.w l z ≠ 0 →
      ‖z 0‖ ≤ h ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ b, 4 * ρ ≤ ‖spec z b‖ := by
    intro l z hz
    rw [hwh] at hz
    have h1 : ix h (z 0) * Z z ≠ 0 := fun e => hz (by rw [e]; simp)
    have h2 := right_ne_zero_of_mul h1
    have h3 := left_ne_zero_of_mul h1
    have h4 := (pZ z).2.2.2 h2
    refine ⟨?_, by linarith [h4.2.1], fun b => (h4.2.2 b).le⟩
    rcases ix_cases h (z 0) with ⟨hx, _⟩ | ⟨_, e⟩
    · exact hx.le
    · exact absurd e h3
  have e : ∑ l, Wt l = ∑ l, ∫ z,
      ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
        * (conj (w.w l z) * wh.w l z) := by
    refine Finset.sum_congr rfl fun l _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e1 : conj (Psi ρ I i h a Ξ l z) * u l z = conj (w.w l z) * wh.w l z := by
      by_cases h1 : Psi ρ I i h a Ξ l z = 0
      · rw [h1, map_zero, zero_mul]
        change (Z z : ℂ) * ten a (bb h) (Ξ.w l) z = 0 at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · have h3 : wh.w l z = 0 := by
            rw [hwh, Complex.ofReal_eq_zero.1 h2]
            simp
          rw [h3, mul_zero]
        · have h3 : w.w l z = 0 := by
            rw [w1]
            show (Z' z : ℂ) * ten a (bb h) (Ξ.w l) z = 0
            rw [h2, mul_zero]
          rw [h3, map_zero, zero_mul]
      · obtain ⟨h2, h3, _⟩ := psis l z h1
        have h4 : ix h (z 0) = 1 := by
          rcases ix_cases h (z 0) with ⟨_, e⟩ | ⟨e, _⟩
          · exact e
          · exact absurd h2 e
        have h5 : w.w l z = ten a (bb h) (Ξ.w l) z := by
          rw [w1, ← hZ', ZZ' z h3, Complex.ofReal_one, one_mul]
          rfl
        rw [show Psi ρ I i h a Ξ l z = (Z z : ℂ) * ten a (bb h) (Ξ.w l) z from rfl, hwh, h4,
          one_mul, h5, map_mul, Complex.conj_ofReal]
        ring
    dsimp only
    rw [e1]
  have h1 := pe w wh wsupp whsupp
  rw [← e] at h1
  refine h1.trans ?_
  have s1 : Real.sqrt (A.q (fun _ => 0) w)
      ≤ T₀ * Real.sqrt L * N * (Real.sqrt (h ^ 3))⁻¹ := by
    refine (Real.sqrt_le_sqrt qw).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT0, Real.sqrt_mul hL,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hN0]
    ring
  have s2 : Real.sqrt (A.q (fun _ => 0) wh)
      ≤ Real.sqrt CL * (h⁻¹ * Real.sqrt M + |ε|) := by
    refine (Real.sqrt_le_sqrt qwh).trans ?_
    rw [Real.sqrt_mul hCL]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h2 : 0 ≤ h⁻¹ * Real.sqrt M := mul_nonneg (inv_nonneg.2 h0.le) (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_left (add_nonneg h2 (abs_nonneg _))).2 ?_
    rw [add_sq, mul_pow, Real.sq_sqrt hM0, sq_abs]
    have := mul_nonneg (mul_nonneg zero_le_two h2) (abs_nonneg ε)
    linarith
  have s3 : h ^ 2 * (Real.sqrt (h ^ 3))⁻¹ = Real.sqrt h := by
    have e1 : Real.sqrt (h ^ 3) = h * Real.sqrt h := by
      rw [pow_succ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le]
    have e2 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    rw [e1]
    field_simp
    rw [Real.sq_sqrt h0.le]
  have s4 : Real.sqrt h * h⁻¹ = Real.sqrt h⁻¹ := by
    have e2 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    rw [Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt h0.le]
  have s5 : Real.sqrt h ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hh1
  have s6 : Real.sqrt h * (h⁻¹ * Real.sqrt M + |ε|)
      ≤ Real.sqrt h⁻¹ * Real.sqrt M + |ε| := by
    rw [mul_add, ← mul_assoc, s4]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) s5)
  have h2 := mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCe (sq_nonneg h))
  have h4 := mul_le_mul_of_nonneg_left s6 (mul_nonneg hKw0 hN0)
  refine le_trans (le_of_eq (by ring)) (h3.trans (le_trans (le_of_eq ?_) h4))
  rw [hKw, ← s3]
  ring

end Results.Wall.SS
