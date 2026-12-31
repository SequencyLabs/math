import Results.Exchange.Cluster.Types
import Results.Exchange.Channels
import Results.Exchange.Upper
import Results.Exchange.GroundState
import Results.Exchange.Localise

/-! Package B18, the facts about a ground state for large `a`, and the level of a symmetry type. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ComplexConjugate

namespace Results.Exchange.Cluster

variable {n : ℕ} {a : ℝ} {C : Fin n → E3}

/-- What is used about a ground state when `a` is large. -/
structure Good (G : Ground C a) : Prop where
  small : Real.exp (-a) ≤ 1 / 100
  far : ∀ σ τ : Equiv.Perm (Fin n), σ ≠ 1 → τ ≠ 1 → J1 G σ τ ≤ Real.exp (-(3 * a))
  two : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → Tint G σ ≤ Real.exp (-(3 / 2 * a))
  three : ∀ σ : Equiv.Perm (Fin n), 3 ≤ (Finset.univ.filter fun j => σ.symm j ≠ j).card →
    Tint G σ ≤ Real.exp (-(11 / 4 * a))
  overlap : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → ∫ x, G.φ x * G.φ (x ∘ σ) ≤ Real.exp (-a)
  gap : ∀ w : H1Fun n, (∀ r, H1Fun.ovl (gq G r) w = 0) →
    (E1 C a + 1 / 10) * w.nSq ≤ sform (pot C a) w

/-- The product of the hydrogen functions is in `L²`. -/
theorem memLp_Uprod (C : Fin n → E3) : MemLp (Uprod C) 2 volume := by
  have hm : AEStronglyMeasurable (Uprod C) volume := by
    have : Continuous (Uprod C) := by
      unfold Uprod hyd
      exact continuous_finsetProd _ fun i _ =>
        (Real.continuous_exp.comp ((continuous_apply i).sub continuous_const).norm.neg).div_const _
    exact this.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have h1 : ∀ c : E3, Integrable fun z : E3 => hyd (z - c) ^ 2 := by
    intro c
    have h : Integrable fun z : E3 => hyd z ^ 2 := by
      refine Integrable.of_integral_ne_zero ?_
      rw [integral_hyd_sq]
      exact one_ne_zero
    exact h.comp_sub_right c
  have h2 : Integrable fun x : Pos n => ∏ i, hyd (x i - C i) ^ 2 :=
    Integrable.fintype_prod (f := fun i (z : E3) => hyd (z - C i) ^ 2) fun i => h1 (C i)
  refine h2.congr (.of_forall fun x => ?_)
  simp only [Uprod, Finset.prod_pow]

/-- The gap on the orthogonal complement of the copies. -/
theorem gap_of (G : Ground C a) {Af Ac : ℝ} (hAf : 0 ≤ Af)
    (hgap : ∀ f : H1Fun n, (E1 C a + 1 / 5) * f.nSq ≤ sform (pot C a) f
      + Af * ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod C (x ∘ q) : ℂ) * f.ψ x‖ ^ 2)
    (hclose : ∫ x, (G.φ x - Uprod C x) ^ 2 ≤ Ac * a ^ (-(4 / 3) : ℝ))
    (hsmall : Af * (Fintype.card (Equiv.Perm (Fin n)) * (Ac * a ^ (-(4 / 3) : ℝ))) ≤ 1 / 10)
    (w : H1Fun n) (hw : ∀ r, H1Fun.ovl (gq G r) w = 0) :
    (E1 C a + 1 / 10) * w.nSq ≤ sform (pot C a) w := by
  set κ : ℝ := Ac * a ^ (-(4 / 3) : ℝ) with hκ
  have hW := nSq_nonneg w
  have hd : MemLp (fun x => ((Uprod C x - G.φ x : ℝ) : ℂ)) 2 volume :=
    ((memLp_Uprod C).sub (memLp_phi G)).ofReal
  have hterm : ∀ q : Equiv.Perm (Fin n),
      ‖∫ x, (Uprod C (x ∘ q) : ℂ) * w.ψ x‖ ^ 2 ≤ κ * w.nSq := by
    intro q
    have hdq : MemLp (fun x => ((Uprod C (x ∘ q) - G.φ (x ∘ q) : ℝ) : ℂ)) 2 volume :=
      hd.comp_measurePreserving (measurePreserving_comp_perm q)
    have hφq : MemLp (fun x => (G.φ (x ∘ q) : ℂ)) 2 volume :=
      ((memLp_phi G).comp_measurePreserving (measurePreserving_comp_perm q)).ofReal
    have e : ∫ x, (Uprod C (x ∘ q) : ℂ) * w.ψ x
        = ∫ x, conj (((Uprod C (x ∘ q) - G.φ (x ∘ q) : ℝ) : ℂ)) * w.ψ x := by
      have h0 : ∫ x, conj ((G.φ (x ∘ q) : ℂ)) * w.ψ x = 0 := by
        refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (hw q⁻¹)
        rw [gq_psi, inv_inv]
      have i1 := integrable_conj_mul hdq w.ψ_memLp
      have i2 := integrable_conj_mul hφq w.ψ_memLp
      have h := integral_add i1 i2
      rw [h0, add_zero] at h
      rw [← h]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Complex.conj_ofReal]
      push_cast
      ring
    rw [e]
    have h1 := norm_integral_conj_mul_le hdq w.ψ_memLp
    have h2 : ∫ x, ‖((Uprod C (x ∘ q) - G.φ (x ∘ q) : ℝ) : ℂ)‖ ^ 2
        = ∫ x, (G.φ x - Uprod C x) ^ 2 := by
      rw [← integral_perm q fun x => (G.φ x - Uprod C x) ^ 2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [h2] at h1
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : 0 ≤ ∫ x, (G.φ x - Uprod C x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt h4] at h3
    have h5 : √(∫ x, ‖w.ψ x‖ ^ 2) ^ 2 = w.nSq := Real.sq_sqrt hW
    rw [h5] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hclose hW)
  have hsum : ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod C (x ∘ q) : ℂ) * w.ψ x‖ ^ 2
      ≤ Fintype.card (Equiv.Perm (Fin n)) * (κ * w.nSq) := by
    refine (Finset.sum_le_card_nsmul _ _ (κ * w.nSq) fun q _ => hterm q).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
  have h1 := mul_le_mul_of_nonneg_left hsum hAf
  have h2 := mul_le_mul_of_nonneg_right hsmall hW
  have h3 := hgap w
  linarith

/-- For large `a` every ground state is good. -/
theorem eventually_good (hn : n = 2 ∨ n = 3) : ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ G : Ground C a, Good G := by
  obtain ⟨c, hc⟩ := channels hn
  obtain ⟨A₀, hcr⟩ := crude_bound hn hc
  obtain ⟨Ac₀, hclose⟩ := ground_close hn
  obtain ⟨Af₀, hgap⟩ := form_gap hn
  set A := max A₀ 0 with hAdef
  set Ac := max Ac₀ 0 with hAcdef
  set Af := max Af₀ 0 with hAfdef
  have hA : 0 ≤ A := le_max_right _ _
  have hAf : 0 ≤ Af := le_max_right _ _
  set V := volume.real (Metric.ball (0 : E3) 1) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  have hK20 := K20_nonneg
  set K := (1 + V) ^ 3 * (1 + K20) ^ 3 with hKdef
  have hK : 0 < K := by positivity
  have hlog : ∀ᶠ a : ℝ in atTop, Real.log K + 4 * A + (2 * A + 9) * Real.log a ≤ a / 10 := by
    have h1 := Real.isLittleO_log_id_atTop.def (c := 1 / (20 * (2 * A + 9)))
      (by positivity)
    filter_upwards [h1, eventually_ge_atTop (20 * (Real.log K + 4 * A)),
      eventually_ge_atTop (1 : ℝ)] with a h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id_eq, Real.norm_of_nonneg (by linarith)] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * A + 9 by linarith)
    have e : (2 * A + 9) * (1 / (20 * (2 * A + 9)) * a) = a / 20 := by
      have : 2 * A + 9 ≠ 0 := by positivity
      field_simp
    linarith
  have hpow : ∀ᶠ a : ℝ in atTop, Af * (6 * (Ac * a ^ (-(4 / 3) : ℝ))) ≤ 1 / 10 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 3 by norm_num)).const_mul Ac
      |>.const_mul 6).const_mul Af
    rw [mul_zero, mul_zero, mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  have hexp : ∀ᶠ a : ℝ in atTop, Real.exp (-a) ≤ 1 / 100 :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (by norm_num)
  filter_upwards [hcr, hclose, hgap, hlog, hpow, hexp, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * A)] with a hcr hclose hgap hlog hpow hexp ha1 haA C hC G
  have ha : 0 < a := by linarith
  have hA2 : A ≤ a / 2 := by linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hcrude : Crude C a A G.φ := by
    refine (hcr C hC G).mono fun x hx => hx.trans (Real.exp_le_exp.2 ?_)
    have hA0 : A₀ ≤ A := le_max_left _ _
    refine add_le_add (mul_le_mul_of_nonneg_right hA0 hla) (Finset.sum_le_sum fun i _ => ?_)
    have := mul_le_mul_of_nonneg_right hA0 (norm_nonneg (x i - C i))
    exact add_le_add le_rfl (div_le_div_of_nonneg_right this ha.le)
  -- one bound for all the integrals
  have main : ∀ x W t : ℝ, x ≤ 2 * A * Real.log a + 4 * A - t → 0 ≤ W →
      W ≤ K * Real.exp (9 * Real.log a) → Real.exp x * W ≤ Real.exp (a / 10 - t) := by
    intro x W t hx hW0 hW
    refine (mul_le_mul (Real.exp_le_exp.2 hx) hW hW0 (Real.exp_pos _).le).trans ?_
    conv_lhs => rw [← Real.exp_log hK]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hn3 : n ≤ 3 := by omega
  have h9 : Real.exp (9 * Real.log a) = a ^ 9 := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log ha]
  have hW : ((a / 8) ^ 3 * V) ^ n ≤ K * Real.exp (9 * Real.log a) := by
    have h1 : (a / 8) ^ 3 * V ≤ a ^ 3 * (1 + V) := by
      have : (a / 8) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      exact mul_le_mul this (by linarith) hV (by positivity)
    have h2 : (1 : ℝ) ≤ a ^ 3 * (1 + V) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha1) (by linarith)
    refine (pow_le_pow_left₀ (by positivity) h1 n).trans ((pow_le_pow_right₀ h2 hn3).trans ?_)
    have e : (a ^ 3 * (1 + V)) ^ 3 = (1 + V) ^ 3 * a ^ 9 := by ring
    rw [e, h9, hKdef]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) (by positivity)
  have hWK : K20 ^ n ≤ K * Real.exp (9 * Real.log a) := by
    have h1 : K20 ^ n ≤ (1 + K20) ^ 3 :=
      (pow_le_pow_left₀ hK20 (by linarith) n).trans (pow_le_pow_right₀ (by linarith) hn3)
    have h2 : (1 + K20) ^ 3 ≤ K := by
      rw [hKdef]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
    refine (h1.trans h2).trans (le_mul_of_one_le_right hK.le (Real.one_le_exp ?_))
    linarith
  have hAa : A / a * a = A := div_mul_cancel₀ A ha.ne'
  have hV0 : 0 ≤ ((a / 8) ^ 3 * V) ^ n := by positivity
  have hfar : ∀ σ τ : Equiv.Perm (Fin n), σ ≠ 1 → τ ≠ 1 → J1 G σ τ ≤ Real.exp (-(3 * a)) := by
    intro σ τ hσ hτ
    refine (int_far hC hcrude G.nonneg ha hA2 hσ hτ).trans ?_
    refine (main _ _ (7 / 2 * a) ?_ hV0 hW).trans (Real.exp_le_exp.2 (by linarith))
    have e : (1 - A / a) * (7 / 2 * a) = 7 / 2 * a - 7 / 2 * A := by
      linear_combination (-(7 / 2) : ℝ) * hAa
    linarith
  have hex : ∀ (σ : Equiv.Perm (Fin n)) (m : ℕ), m ≤ 3 →
      m ≤ (Finset.univ.filter fun j => σ.symm j ≠ j).card →
      Tint G σ ≤ Real.exp (a / 10 - a * m) := by
    intro σ m hm3 hm
    have h1 := int_exchange hC hcrude G.nonneg ha hA2 σ hm
    have h2 : Tint G σ ≤ ∫ x in {x | InN C a 1 x}, G.φ x * G.φ (x ∘ σ) := by
      have : 0 ≤ ∫ x in {x | InN C a 1 x}, G.φ x * G.φ (x ∘ σ) :=
        integral_nonneg fun _ => mul_nonneg (G.nonneg _) (G.nonneg _)
      unfold Tint
      linarith
    refine (h2.trans h1).trans (main _ _ (a * m) ?_ hV0 hW)
    have hm' : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    have e : (1 - A / a) * (a * m) = a * m - A * m := by
      linear_combination (-(m : ℝ)) * hAa
    have := mul_le_mul_of_nonneg_left hm' hA
    linarith
  refine ⟨hexp, hfar, fun σ hσ => ?_, fun σ h3 => ?_, fun σ hσ => ?_, fun w hw => ?_⟩
  · refine (hex σ 2 (by norm_num) (two_le_moved hσ)).trans (Real.exp_le_exp.2 ?_)
    push_cast
    linarith
  · refine (hex σ 3 le_rfl h3).trans (Real.exp_le_exp.2 ?_)
    push_cast
    linarith
  · refine (int_overlap hC hcrude G.nonneg ha hA2 hσ).trans ?_
    refine (main _ _ (9 / 5 * a) ?_ (pow_nonneg hK20 _) hWK).trans
      (Real.exp_le_exp.2 (by linarith))
    have e : (1 - A / a) * (9 / 5 * a) = 9 / 5 * a - 9 / 5 * A := by
      linear_combination (-(9 / 5) : ℝ) * hAa
    linarith
  · have hpa : 0 ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha.le _
    have hcard : Fintype.card (Equiv.Perm (Fin n)) ≤ 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.factorial_le hn3
    refine gap_of G (Af := Af) (Ac := Ac) hAf (fun f => ?_) ?_ ?_ w hw
    · refine ((hgap C hC).2.2 f).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact (hclose C hC G).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpa)
    · refine le_trans ?_ hpow
      refine mul_le_mul_of_nonneg_left ?_ hAf
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg (le_max_right _ _) hpa)

/-- The Gram matrix of the copies. -/
theorem gram_near (G : Ground C a) (hG : Good G) (r s : Equiv.Perm (Fin n)) :
    ‖H1Fun.ovl (gq G r) (gq G s) - if r = s then 1 else 0‖ ≤ Real.exp (-a) := by
  split_ifs with h
  · subst h
    have h1 : (gq G r).nSq = 1 := by
      have : (gq G r).nSq = G.u.nSq := integral_perm r⁻¹ fun x => ‖G.u.ψ x‖ ^ 2
      rw [this, G.unit]
    rw [h1_ovl_self, h1]
    simp [(Real.exp_pos _).le]
  · rw [sub_zero]
    have hσ : r * s⁻¹ ≠ 1 := fun h' => h (mul_inv_eq_one.1 h')
    have e : H1Fun.ovl (gq G r) (gq G s) = ((∫ x, G.φ x * G.φ (x ∘ ⇑(r * s⁻¹)) : ℝ) : ℂ) := by
      unfold H1Fun.ovl
      rw [← integral_complex_ofReal, ← integral_perm r]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have e1 : (x ∘ ⇑r) ∘ ⇑r⁻¹ = x := by
        funext i
        simp
      have e2 : (x ∘ ⇑r) ∘ ⇑s⁻¹ = x ∘ ⇑(r * s⁻¹) := rfl
      simp only [gq_psi, Complex.conj_ofReal, e1, e2]
      push_cast
      rfl
    have h0 : 0 ≤ ∫ x, G.φ x * G.φ (x ∘ ⇑(r * s⁻¹)) :=
      integral_nonneg fun _ => mul_nonneg (G.nonneg _) (G.nonneg _)
    rw [e, Complex.norm_real, Real.norm_of_nonneg h0]
    exact hG.overlap _ hσ

/-- `Re ∑ₛ conj c(σs) c(s)`. -/
def Xs (c : Equiv.Perm (Fin n) → ℂ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∑ s, conj (c (σ * s)) * c s).re

/-- The matrix of `H - E` on the span: minus the exchange integrals, up to a small error. -/
theorem quad_bound (hn : n = 2 ∨ n = 3) (hC : Equi a C) (G : Ground C a) (hG : Good G)
    (c : Equiv.Perm (Fin n) → ℂ) :
    |(∑ r, ∑ s, conj (c r) * c s
        * (bform (pot C a) (gq G r) (gq G s) - (E1 C a : ℂ) * H1Fun.ovl (gq G r) (gq G s))).re
      + ∑ σ ∈ Finset.univ.erase 1, Tint G σ * Xs c σ|
        ≤ 12 * Real.exp (-(3 * a)) * ∑ r, ‖c r‖ ^ 2 := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) ≤ 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_le (by omega : n ≤ 3)
  have hcardR : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 6 := by exact_mod_cast hcard
  set M := Real.exp (-(3 * a)) with hM
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  set T : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ := fun r s =>
    if r = s then 0 else (Tint G (r * s⁻¹) : ℂ) with hT
  set e : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ := fun r s =>
    (bform (pot C a) (gq G r) (gq G s) - (E1 C a : ℂ) * H1Fun.ovl (gq G r) (gq G s)) + T r s
    with he
  have hebound : ∀ r s, ‖e r s‖ ≤ 2 * M := by
    intro r s
    have h := matrix_error G hG.far hM0 r s
    have h' : e r s = ((-(1 / 4 * ∑ p ∈ Finset.univ.erase s, Jint G p r s)
        + (if r = s then 0 else Tint G (r * s⁻¹)) : ℝ) : ℂ) := by
      rw [he]
      change (bform (pot C a) (gq G r) (gq G s) - (E1 C a : ℂ) * H1Fun.ovl (gq G r) (gq G s))
        + T r s = _
      rw [matrix_entry hC, hT]
      change _ + (if r = s then (0 : ℂ) else (Tint G (r * s⁻¹) : ℂ)) = _
      split_ifs <;> push_cast <;> ring
    rw [h', Complex.norm_real, Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hM0)
    linarith
  have hmain : ∑ r, ∑ s, conj (c r) * c s * T r s
      = ∑ σ ∈ Finset.univ.erase 1, (Tint G σ : ℂ) * ∑ s, conj (c (σ * s)) * c s := by
    rw [Finset.sum_comm]
    have h1 : ∀ s, ∑ r, conj (c r) * c s * T r s
        = ∑ σ ∈ Finset.univ.erase 1, (Tint G σ : ℂ) * (conj (c (σ * s)) * c s) := by
      intro s
      rw [← Equiv.sum_comp (Equiv.mulRight s) fun r => conj (c r) * c s * T r s]
      rw [← Finset.sum_erase (a := (1 : Equiv.Perm (Fin n))) Finset.univ]
      · refine Finset.sum_congr rfl fun σ hσ => ?_
        have h2 : σ * s ≠ s := fun h => (Finset.mem_erase.1 hσ).1 (mul_eq_right.1 h)
        change conj (c (σ * s)) * c s * T (σ * s) s = _
        rw [hT]
        change _ * (if σ * s = s then (0 : ℂ) else (Tint G (σ * s * s⁻¹) : ℂ)) = _
        rw [ite_eq_right h2, mul_inv_cancel_right]
        ring
      · change conj (c (1 * s)) * c s * T (1 * s) s = 0
        rw [hT]
        change _ * (if 1 * s = s then (0 : ℂ) else (Tint G (1 * s * s⁻¹) : ℂ)) = 0
        rw [ite_eq_left (one_mul s), mul_zero]
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  have hsplit : ∑ r, ∑ s, conj (c r) * c s
        * (bform (pot C a) (gq G r) (gq G s) - (E1 C a : ℂ) * H1Fun.ovl (gq G r) (gq G s))
      = (∑ r, ∑ s, conj (c r) * c s * e r s) - ∑ r, ∑ s, conj (c r) * c s * T r s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [he]
    ring
  have hre : (∑ σ ∈ Finset.univ.erase 1, (Tint G σ : ℂ) * ∑ s, conj (c (σ * s)) * c s).re
      = ∑ σ ∈ Finset.univ.erase 1, Tint G σ * Xs c σ := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [Complex.re_ofReal_mul]; rfl
  rw [hsplit, hmain, Complex.sub_re, hre, sub_add_cancel]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h1 : ‖∑ r, ∑ s, conj (c r) * c s * e r s‖ ≤ (∑ r, ‖c r‖) ^ 2 * (2 * M) := by
    have h2 : (∑ r, ‖c r‖) ^ 2 * (2 * M) = ∑ r, ∑ s, ‖c r‖ * ‖c s‖ * (2 * M) := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
    rw [h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hebound r s) (by positivity)
  have h3 : (∑ r, ‖c r‖) ^ 2 ≤ 6 * ∑ r, ‖c r‖ ^ 2 := by
    refine le_trans (by simpa using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => ‖c r‖)) ?_
    exact mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine h1.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq (by ring)))

/-- The level of a type, given the value of the main part of the matrix on it. -/
theorem level_of_good (hn : n = 2 ∨ n = 3) (hC : Equi a C) (G : Ground C a) (hG : Good G)
    (P : (Pos n → ℂ) → Prop) (T : (Equiv.Perm (Fin n) → ℂ) → Prop) {lam κ : ℝ} (hκ : 0 ≤ κ)
    (hlam : |lam| ≤ 3 * Real.exp (-(3 / 2 * a)))
    (hQ : ∀ c, T c → |(∑ σ ∈ Finset.univ.erase 1, Tint G σ * Xs c σ) + lam * ∑ r, ‖c r‖ ^ 2|
      ≤ κ * ∑ r, ‖c r‖ ^ 2)
    (hT : ∀ f : H1Fun n, P f.ψ → ∀ c,
        (∀ r, H1Fun.ovl (gq G r) (lin c (gq G)) = H1Fun.ovl (gq G r) f) → T c)
    (hP : ∀ c, T c → P (lin c (gq G)).ψ)
    (hsm : ∀ c (t : ℂ), T c → T fun r => t * c r)
    (h0 : ∃ c, T c ∧ c ≠ 0) (ha : 0 ≤ a) :
    |level P (pot C a) - (E1 C a + lam)| ≤ 2 * κ + 1600 * Real.exp (-(5 / 2) * a) := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) ≤ 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_le (by omega : n ≤ 3)
  have hcardR : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 6 := by exact_mod_cast hcard
  have hsmall := hG.small
  have hmono : ∀ x y : ℝ, x * a ≤ y * a → Real.exp (x * a) ≤ Real.exp (y * a) :=
    fun _ _ => Real.exp_le_exp.2
  have h32 : Real.exp (-(3 / 2 * a)) ≤ 1 / 100 :=
    (Real.exp_le_exp.2 (by linarith)).trans hsmall
  set M := Real.exp (-(3 * a)) with hM
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  set X := Real.exp (-(5 / 2) * a) with hX
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hMX : M ≤ X := Real.exp_le_exp.2 (by linarith)
  have hlamX : |lam| * Real.exp (-a) ≤ 3 * X := by
    refine (mul_le_mul_of_nonneg_right hlam (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, hX]
    congr 2
    ring
  refine level_near (V := pot C a) integrable_pot (gq G) (E := E1 C a)
    (η := √(Fintype.card (Equiv.Perm (Fin n)) * M)) (ε := Real.exp (-a)) (κ := 12 * M + κ)
    (lam := lam) P T (Real.sqrt_nonneg _) (Real.exp_pos _).le (by positivity)
    (fun r w => eta_bound hC G hG.far hM0 r w) hG.gap (gram_near G hG) ?_ ?_ ?_ hT hP hsm h0 ?_
  · exact (mul_le_mul hcardR hsmall (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  · intro c hc
    have h1 := abs_le.1 (quad_bound hn hC G hG c)
    have h2 := abs_le.1 (hQ c hc)
    rw [← hM] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · linarith
  · rw [Real.sq_sqrt (by positivity)]
    have h1 : |lam| * (Fintype.card (Equiv.Perm (Fin n)) * Real.exp (-a)) ≤ 18 * X := by
      have h2 := mul_le_mul hcardR hlamX (by positivity) (by norm_num)
      have e : |lam| * (Fintype.card (Equiv.Perm (Fin n)) * Real.exp (-a))
          = Fintype.card (Equiv.Perm (Fin n)) * (|lam| * Real.exp (-a)) := by ring
      rw [e]
      linarith
    have h3 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
        * (Fintype.card (Equiv.Perm (Fin n)) * M) ≤ 36 * X := by
      have h4 := mul_le_mul hcardR (mul_le_mul hcardR hMX hM0 (by norm_num))
        (by positivity) (by norm_num)
      linarith
    linarith

end Results.Exchange.Cluster
