module

public import NextOrder.Locality.Tile

/-!
# Gluing: the lowest energy is at most the inner plus the outer energy
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Kinetic Set Filter Topology FourierTransform
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder.Loc

variable {d : ℕ}

section Glue

variable {A : Type} [AddCommGroup A] {v : A →+ Pos d} {Q : Set (Pos d)}

theorem dirichlet_coe_zero : dirichlet ((0 : L2 d) : Pos d → ℂ) = 0 :=
  (dirichlet_congr (Lp.coeFn_zero ℂ 2 volume)).trans dirichlet_zero

theorem ae_shift {p : Pos d → Prop} (hp : ∀ᵐ x, p x) (a : Pos d) : ∀ᵐ x, p (x + a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hp

/-- Families of generators with any countable index set may be used in `latInf`. -/
theorem latInf_le {ι : Type} [Countable ι] {ρ : Pos d → ℝ} {g : ι → L2 d}
    (hg : IsBessel (orbit v g))
    (hρ : ∀ᵐ x, ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) :
    latInf v ρ ≤ ∑' n, dirichlet (g n : Pos d → ℂ) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have he' : Function.Injective (Prod.map (id : A → A) e) := Function.injective_id.prodMap he
  have h1 : orbit v (Function.extend e g 0) = Function.extend (Prod.map id e) (orbit v g) 0 := by
    funext ⟨a, n⟩
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      change _ = Function.extend (Prod.map id e) (orbit v g) 0 (Prod.map id e (a, i))
      rw [he'.extend_apply, orbit, orbit, he.extend_apply]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨b, i⟩, h⟩; exact hn ⟨i, congrArg Prod.snd h⟩),
        orbit, Function.extend_apply' _ _ _ hn, Pi.zero_apply, map_zero, Pi.zero_apply]
  rw [← tsum_comp_extend he g (fun f => dirichlet (f : Pos d → ℂ)) dirichlet_coe_zero, latInf]
  refine iInf_le_of_le (Function.extend e g 0) (iInf_le_of_le (by rw [h1]; exact hg.extend he')
    (iInf_le_of_le ?_ le_rfl))
  filter_upwards [hρ] with x hx
  rw [h1, tsum_comp_extend he' (orbit v g) (fun f => ‖f x‖ₑ ^ 2) (by simp), hx]

theorem memLp_ofReal {χ : Pos d → ℝ} (hm : Measurable χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) :
    MemLp (fun x => (χ x : ℂ)) ∞ (volume : Measure (Pos d)) := memLp_top_ofReal hm hC

/-- Multiplication by a bounded real function, as an operator on `L²`. -/
def mulL (χ : Pos d → ℝ) : L2 d →L[ℂ] L2 d := mulFn fun x => (χ x : ℂ)

theorem mulL_ae {χ : Pos d → ℝ} (hm : Measurable χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (f : L2 d) :
    mulL χ f =ᵐ[volume] mulR χ f := mulFn_ae (memLp_ofReal hm hC) f

theorem inner_mulL_left (χ : Pos d → ℝ) (f g : L2 d) : ⟪mulL χ f, g⟫_ℂ = ⟪f, mulL χ g⟫_ℂ := by
  rw [mulL, inner_mulFn_left]
  simp_rw [Complex.conj_ofReal]

theorem enorm_mulL_sq {χ : Pos d → ℝ} (hm : Measurable χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (f : L2 d) :
    ‖mulL χ f‖ₑ ^ 2 = ∫⁻ x, ENNReal.ofReal (χ x ^ 2) * ‖f x‖ₑ ^ 2 := by
  rw [lp_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [mulL_ae hm hC f] with x hx
  rw [hx, mulR, eNorm_mul, mul_pow, ← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem shift_mulL {χ : Pos d → ℝ} (hm : Measurable χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C) (a : Pos d)
    (f : L2 d) : shift a (mulL χ f) = mulL (fun x => χ (x - a)) (shift a f) :=
  shift_mulFn (memLp_ofReal hm hC) a f

/-- **Gluing.**  If `∑_a χ(x + v a)² + X(x)² = 1`, the lowest energy is at most the inner energy
with the cutoff `χ` plus the outer energy with the cutoff `X`. -/
theorem latInf_le_inner_add_outer (h : IsTiling v Q) {χ X : Pos d → ℝ} (hχ : Measurable χ)
    (hX : Measurable X) (hχ1 : ∀ x, |χ x| ≤ 1) (hX1 : ∀ x, |X x| ≤ 1)
    (hXp : ∀ a x, X (x + v a) = X x)
    (hsum : ∀ x, ∑' a, ENNReal.ofReal (χ (x + v a) ^ 2) + ENNReal.ofReal (X x ^ 2) = 1)
    {ρ : Pos d → ℝ} (hρ : ∀ a, ∀ᵐ x, ρ (x + v a) = ρ x) :
    latInf v ρ ≤ innerInf χ ρ + outerInf v X ρ := by
  have hA := h.countable
  simp only [innerInf, outerInf, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun g₂ => le_iInf fun hg₂ => le_iInf fun hd₂ => le_iInf fun g₁ =>
    le_iInf fun hg₁ => le_iInf fun hd₁ => ?_
  let g : ℕ ⊕ ℕ → L2 d := Sum.elim (fun j => mulL χ (g₁ j)) fun n => mulL X (g₂ n)
  have e1 : ∀ a j, orbit v g (a, .inl j) = mulL (fun x => χ (x - v a)) (shift (v a) (g₁ j)) :=
    fun a j => shift_mulL hχ hχ1 _ _
  have e2 : ∀ a n, orbit v g (a, .inr n) = mulL X (orbit v g₂ (a, n)) := fun a n => by
    refine (shift_mulL hX hX1 _ _).trans ?_
    have : (fun x => X (x - v a)) = X := funext fun x => by
      rw [← hXp a (x - v a), sub_add_cancel]
    rw [this]; rfl
  have hms : ∀ a, Measurable fun x => χ (x - v a) := fun a => hχ.comp (measurable_sub_const _)
  have hsum' : ∀ x, ∑' a, ENNReal.ofReal (χ (x - v a) ^ 2) + ENNReal.ofReal (X x ^ 2) = 1 :=
    fun x => by
      rw [← hsum x, ← (Equiv.neg A).tsum_eq]
      simp [sub_eq_add_neg]
  have split : ∀ F : A × (ℕ ⊕ ℕ) → ℝ≥0∞, ∑' p, F p =
      ∑' a, ∑' j, F (a, .inl j) + ∑' a, ∑' n, F (a, .inr n) := fun F => by
    rw [tsum_prod', ← tsum_add]
    exact tsum_congr fun a => CompleteLattice.summable.tsum_sum CompleteLattice.summable
  have hB : IsBessel (orbit v g) := fun k => by
    rw [split]
    simp_rw [e1, e2, inner_mulL_left]
    have a1 : ∑' a, ∑' j, ‖⟪shift (v a) (g₁ j), mulL (fun x => χ (x - v a)) k⟫_ℂ‖ₑ ^ 2 ≤
        ∑' a, ‖mulL (fun x => χ (x - v a)) k‖ₑ ^ 2 := tsum_le_tsum fun a =>
      (hg₁.map_isometry (shift (v a)).toLinearIsometry) _
    have a2 := hg₂ (mulL X k)
    rw [tsum_prod'] at a2
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    have m1 : ∀ a, AEMeasurable (fun x => ENNReal.ofReal (χ (x - v a) ^ 2) * ‖k x‖ₑ ^ 2) :=
      fun a => ((hms a).pow_const 2).ennreal_ofReal.aemeasurable.mul (aemeasurable_enorm_sq k)
    have m2 : AEMeasurable (fun x => ENNReal.ofReal (X x ^ 2) * ‖k x‖ₑ ^ 2) :=
      (hX.pow_const 2).ennreal_ofReal.aemeasurable.mul (aemeasurable_enorm_sq k)
    rw [enorm_mulL_sq hX hX1, tsum_congr fun a => enorm_mulL_sq (hms a) (fun x => hχ1 _) k,
      ← lintegral_tsum m1, ← lintegral_add_right' _ m2, lp_enorm_sq]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_right, ← add_mul, hsum', one_mul]
  refine (latInf_le hB ?_).trans_eq ?_
  · have b1 : ∀ᵐ x, ∀ a j, orbit v g (a, .inl j) x = (χ (x - v a) : ℂ) * g₁ j (x - v a) :=
      ae_all_iff.2 fun a => ae_all_iff.2 fun j => by
        filter_upwards [mulL_ae (hms a) (fun x => hχ1 _) (shift (v a) (g₁ j)),
          shift_ae (v a) (g₁ j)] with x h1 h2
        rw [e1, h1, mulR, h2]
    have b2 : ∀ᵐ x, ∀ a n, orbit v g (a, .inr n) x = (X x : ℂ) * orbit v g₂ (a, n) x :=
      ae_all_iff.2 fun a => ae_all_iff.2 fun n => by
        filter_upwards [mulL_ae hX hX1 (orbit v g₂ (a, n))] with x h1
        rw [e2, h1, mulR]
    have b3 : ∀ᵐ x, ∀ a, χ (x - v a) ≠ 0 →
        ∑' j, ‖g₁ j (x - v a)‖ₑ ^ 2 = ENNReal.ofReal (ρ (x - v a)) :=
      ae_all_iff.2 fun a => by simpa only [sub_eq_add_neg] using ae_shift hd₁ (-v a)
    have b4 : ∀ᵐ x, ∀ a, ρ (x - v a) = ρ x := ae_all_iff.2 fun a => by
      simpa only [sub_eq_add_neg, map_neg] using hρ (-a)
    have sq : ∀ (r : ℝ) (z : ℂ), ‖(r : ℂ) * z‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) * ‖z‖ₑ ^ 2 :=
      fun r z => by
        rw [eNorm_mul, mul_pow, ← ofReal_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    filter_upwards [b1, b2, b3, b4, hd₂] with x h1 h2 h3 h4 h5
    rw [split]
    simp_rw [h1, h2, sq, ENNReal.tsum_mul_left]
    have c1 : ∀ a, ENNReal.ofReal (χ (x - v a) ^ 2) * ∑' j, ‖g₁ j (x - v a)‖ₑ ^ 2 =
        ENNReal.ofReal (χ (x - v a) ^ 2) * ENNReal.ofReal (ρ x) := fun a => by
      by_cases h0 : χ (x - v a) = 0
      · simp [h0]
      · rw [h3 a h0, h4]
    have c2 : ENNReal.ofReal (X x ^ 2) * ∑' a, ∑' n, ‖orbit v g₂ (a, n) x‖ₑ ^ 2 =
        ENNReal.ofReal (X x ^ 2) * ENNReal.ofReal (ρ x) := by
      by_cases h0 : X x = 0
      · simp [h0]
      · rw [← h5 h0, tsum_prod']
    rw [tsum_congr c1, ENNReal.tsum_mul_right, c2, ← add_mul, hsum', one_mul]
  · rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    congr 1
    · exact tsum_congr fun j => dirichlet_congr (mulL_ae hχ hχ1 _)
    · exact tsum_congr fun j => dirichlet_congr (mulL_ae hX hX1 _)

end Glue

end NextOrder.Loc
