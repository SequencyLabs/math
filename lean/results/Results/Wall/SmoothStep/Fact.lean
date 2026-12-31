import Results.Wall.SmoothStep.Ident

/-! The form on functions that factorise in `x`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- `∫ conj a a = ‖a‖²`. -/
theorem int_conj_self3 (a : E3 → ℂ) :
    ∫ x, conj (a x) * a x = ((∫ x, ‖a x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.conj_mul']
  push_cast
  rfl

/-- `ten χ θ` of a factor that does not see the spectators beyond `3ρ` in `c`. -/
theorem ten_supp_c {χ θ : E3 → ℂ} {G : Pos (n + 2) → ℂ} {T : ℝ}
    (h : ∀ z, G z ≠ 0 → ‖z 1‖ ≤ T) (z : Pos (n + 2)) (hz : ten χ θ G z ≠ 0) : ‖z 1‖ ≤ T := by
  by_contra hc
  refine hz ?_
  have e : ∀ x, G (Function.update z 0 x) = 0 := by
    intro x
    by_contra hx
    have := h _ hx
    rw [Function.update_of_ne one_ne_zero] at this
    exact hc this
  simp [ten, xint, e]

/-- Projecting in `x` on a normalised function does not increase the form. -/
theorem q_ten_le (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) (hK : 0 < K₀) {h : ℝ} (h0 : 0 < h)
    {eb : E3 → ℂ} (heb : MemLp eb 2 volume) (hn : ∫ x, ‖eb x‖ ^ 2 = 1) {w v : ZState r n}
    (hw : ∀ l z, w.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ)
    (hv : ∀ l, v.w l = ten (bb h) (fun x => conj (eb x)) (w.w l)) :
    A.q (fun _ => 0) v ≤ A.q (fun _ => 0) w := by
  have hee := memLp_bb h
  have heb' := memLp_conj heb
  have nn1 : ∫ x, conj (eb x) * eb x = 1 := by rw [int_conj_self3, hn, Complex.ofReal_one]
  have hcj : (fun x => conj (conj (eb x))) = eb := funext fun x => Complex.conj_conj _
  have vg : ∀ j a l, v.g j a l =ᵐ[volume] ten (bb h) (fun x => conj (eb x)) (w.g j a l) :=
    fun j a l => uniq_g (Y₀ := w) hee heb' (fun l => (hv l) ▸ EventuallyEq.refl _ _) j a l
  set s := tenZ eb (fun x => conj (eb x)) heb heb' w with hs
  set t := tenZ eb (bb h) heb hee v with ht
  -- `q(v) = ⟨w, s⟩`
  have e1 : A.qf v v = A.qf w t := by
    refine qf_adj A hee heb' (w₀ := w) (w₁ := v) (w₂ := t) (w' := v)
      (fun l => (hv l) ▸ EventuallyEq.refl _ _) vg (fun l => ?_) (fun j a l => ?_)
    · rw [hcj, conj_bb_fun]
      exact EventuallyEq.refl _ _
    · rw [hcj, conj_bb_fun]
      exact EventuallyEq.refl _ _
  have tw : ∀ l, t.w l =ᵐ[volume] fun z => ((1 : ℝ) : ℂ) * s.w l z := by
    intro l
    refine Eventually.of_forall fun z => ?_
    show ten eb (bb h) (v.w l) z = ((1 : ℝ) : ℂ) * ten eb (fun x => conj (eb x)) (w.w l) z
    rw [hv l, ten_ten, int_bb h0, one_mul, Complex.ofReal_one, one_mul]
  have tg : ∀ j a l, t.g j a l =ᵐ[volume] fun z => ((1 : ℝ) : ℂ) * s.g j a l z := by
    intro j a l
    filter_upwards [ten_congr (χ := eb) (θ := bb h) (vg j a l)] with z hz
    show ten eb (bb h) (v.g j a l) z = ((1 : ℝ) : ℂ) * ten eb (fun x => conj (eb x)) (w.g j a l) z
    rw [hz, ten_ten, int_bb h0, one_mul, Complex.ofReal_one, one_mul]
  have e2 : A.qf v v = A.qf w s := by
    rw [e1, qf_smul_right A w t s 1 tw tg, Complex.ofReal_one, one_mul]
  -- `⟨s, s⟩ = ⟨w, s⟩`
  set s' := tenZ eb (fun x => conj (eb x)) heb heb' s with hs'
  have e3 : A.qf s s = A.qf w s' := by
    refine qf_adj A heb heb' (w₀ := w) (w₁ := s) (w₂ := s') (w' := s)
      (fun l => EventuallyEq.refl _ _) (fun j a l => EventuallyEq.refl _ _)
      (fun l => ?_) (fun j a l => ?_)
    · rw [hcj]
      exact EventuallyEq.refl _ _
    · rw [hcj]
      exact EventuallyEq.refl _ _
  have sw : ∀ (G : Pos (n + 2) → ℂ) (z : Pos (n + 2)),
      ten eb (fun x => conj (eb x)) (ten eb (fun x => conj (eb x)) G) z
        = ((1 : ℝ) : ℂ) * ten eb (fun x => conj (eb x)) G z := by
    intro G z
    rw [ten_ten, nn1, one_mul, Complex.ofReal_one, one_mul]
  have e4 : A.qf s s = A.qf w s := by
    rw [e3, qf_smul_right A w s' s 1 (fun l => Eventually.of_forall (sw (w.w l)))
      (fun j a l => Eventually.of_forall (sw (w.g j a l))), Complex.ofReal_one, one_mul]
  have hsupp : ∀ l z, (subZ w s).w l z ≠ 0 → ‖(0 : E3)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ := by
    intro l z hz
    refine ⟨by rw [norm_zero]; linarith, ?_⟩
    by_cases h1 : w.w l z = 0
    · have h2 : s.w l z ≠ 0 := fun e => hz (by
        show w.w l z - s.w l z = 0
        rw [h1, e, sub_zero])
      exact ten_supp_c (G := w.w l) (hw l) z h2
    · exact hw l z h1
  have p := q_nonneg A hK (T := fun _ => 0) measurable_const (w := subZ w s) hsupp
  rw [q0_sub, ← e4, qf_self_re] at p
  rw [← qf_self_re A v, e2, ← e4, qf_self_re]
  linarith

/-- The form of `a(x) η` in terms of the form of `bb(x) η`. -/
theorem q_ten_a (A : PairSys ρ R C₁ K₀ ε u) {h : ℝ} (h0 : 0 < h) {a : E3 → ℂ}
    (ha : MemLp a 2 volume) {w Y : ZState r n}
    (hY : ∀ l, Y.w l =ᵐ[volume] ten (bb h) (bb h) (Y.w l))
    (hw : ∀ l, w.w l = ten a (bb h) (Y.w l)) :
    A.q (fun _ => 0) w = (∫ x, ‖a x‖ ^ 2) * A.q (fun _ => 0) Y := by
  have hee := memLp_bb h
  have ha' := memLp_conj ha
  have wg : ∀ j b l, w.g j b l =ᵐ[volume] ten a (bb h) (Y.g j b l) :=
    fun j b l => uniq_g (Y₀ := Y) ha hee (fun l => (hw l) ▸ EventuallyEq.refl _ _) j b l
  have Yg : ∀ j b l, Y.g j b l =ᵐ[volume] ten (bb h) (bb h) (Y.g j b l) :=
    fun j b l => uniq_g (Y₀ := Y) hee hee hY j b l
  set t := tenZ (bb h) (fun x => conj (a x)) hee ha' w with ht
  have e1 : A.qf w w = A.qf Y t := by
    refine qf_adj A ha hee (w₀ := Y) (w₁ := w) (w₂ := t) (w' := w)
      (fun l => (hw l) ▸ EventuallyEq.refl _ _) wg (fun l => ?_) (fun j b l => ?_)
    · rw [conj_bb_fun]
      exact EventuallyEq.refl _ _
    · rw [conj_bb_fun]
      exact EventuallyEq.refl _ _
  have key : ∀ (G : Pos (n + 2) → ℂ) (z : Pos (n + 2)),
      ten (bb h) (fun x => conj (a x)) (ten a (bb h) G) z
        = ((∫ x, ‖a x‖ ^ 2 : ℝ) : ℂ) * ten (bb h) (bb h) G z := by
    intro G z
    rw [ten_ten, int_conj_self3]
  have tw : ∀ l, t.w l =ᵐ[volume] fun z => ((∫ x, ‖a x‖ ^ 2 : ℝ) : ℂ) * Y.w l z := by
    intro l
    filter_upwards [hY l] with z hz
    show ten (bb h) (fun x => conj (a x)) (w.w l) z = _
    rw [hw l, key, ← hz]
  have tg : ∀ j b l, t.g j b l =ᵐ[volume]
      fun z => ((∫ x, ‖a x‖ ^ 2 : ℝ) : ℂ) * Y.g j b l z := by
    intro j b l
    filter_upwards [ten_congr (χ := bb h) (θ := fun x => conj (a x)) (wg j b l), Yg j b l]
      with z hz hz'
    show ten (bb h) (fun x => conj (a x)) (w.g j b l) z = _
    rw [hz, key, ← hz']
  rw [← qf_self_re, ← qf_self_re, e1, qf_smul_right A Y t Y _ tw tg, Complex.re_ofReal_mul]

end Results.Wall.SS
