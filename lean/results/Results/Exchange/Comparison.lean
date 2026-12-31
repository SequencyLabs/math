import Results.Exchange.Defs
import Results.Exchange.RealSobolev
import Results.Exchange.Comparison.Super

/-! Comparison theorems (package B3 of `notes/B/PLAN.md`). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- `S` is locally Lipschitz on `W`, and `C²` where no two particles coincide. -/
structure Nice (C : Fin n → E3) (W : Set (Pos n)) (S : Pos n → ℝ) : Prop where
  lip : LocallyLipschitzOn W S
  smooth : ∀ x ∈ W, x ∉ sing C → ContDiffAt ℝ 2 S x

namespace Cmp

/-! ## The potential -/

/-- The potential of `H₁` is measurable. -/
theorem measurable_pot1 (C : Fin n → E3) (a : ℝ) : Measurable (pot1 C a) := by
  have h : Measurable (pot C a) := by
    have e : pot C a = fun x => -(∑ j, ∑ y ∈ Finset.univ.image C, 1 / ‖x j - y‖)
        + (∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖) + (n * (n - 1) / (2 * a) : ℝ) := by
      funext x
      rw [pot, labPot]
    rw [e]
    fun_prop
  exact h.add (RealSob.measurable_pen C a)

/-- The potential of `H₁` is bounded by the weight and a constant. -/
theorem abs_pot1_le (C : Fin n → E3) (a : ℝ) (x : Pos n) :
    |pot1 C a x| ≤ Qw C x + (|(n * (n - 1) / (2 * a) : ℝ)| + 1 / 4) := by
  have hpen : |pen C a x| ≤ 1 / 4 := by
    rw [pen]
    split_ifs <;> norm_num
  have h1 : ∑ j : Fin n, ∑ y ∈ Finset.univ.image C, 1 / ‖x j - y‖
      ≤ ∑ p : Fin n × Fin n, 1 / ‖dv C (.inl p) x‖ := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun j _ =>
      Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
  have h2 : ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖
      ≤ ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, 1 / ‖dv C (.inr p) x‖ := by
    simp only [dv_inr]
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
      (fun p => by simp) (fun p => 1 / ‖x p.1 - x p.2‖)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
    simp only [allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ne_of_lt hp
  have h3 : |pot C a x| ≤ Qw C x + |(n * (n - 1) / (2 * a) : ℝ)| := by
    have a1 : 0 ≤ ∑ j : Fin n, ∑ y ∈ Finset.univ.image C, 1 / ‖x j - y‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have a2 : 0 ≤ ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [Qw, Fintype.sum_sum_type, pot, labPot]
    refine (abs_add_le _ _).trans (add_le_add (abs_le.2 ⟨?_, ?_⟩) le_rfl)
    · linarith
    · linarith
  refine (abs_add_le _ _).trans ((add_le_add h3 hpen).trans_eq ?_)
  ring

/-- The bound for the shifted potential. -/
theorem abs_pot1_sub_le (C : Fin n → E3) (a E : ℝ) (x : Pos n) :
    |pot1 C a x - E| ≤ Qw C x + (|(n * (n - 1) / (2 * a) : ℝ)| + 1 / 4 + |E|) := by
  refine (abs_sub _ _).trans ((add_le_add (abs_pot1_le C a x) le_rfl).trans_eq ?_)
  ring

/-! ## Real functions and the ground state -/

/-- The weak gradient of a real function is its real part a.e. -/
theorem grad_eq_gr (w : H1Fun n) {f : Pos n → ℝ} (hf : ∀ x, w.ψ x = f x) (p : Fin n × Fin 3) :
    ∀ᵐ x, w.grad p.1 p.2 x = (gr w p x : ℂ) :=
  RealSob.grad_ae_re w f hf p.1 p.2

/-- The equation of the ground state, tested against a real function. -/
theorem ground_zero {C : Fin n → E3} {a : ℝ} (G : Ground C a) (w : H1Fun n) {f : Pos n → ℝ}
    (hf : ∀ x, w.ψ x = f x) :
    1 / 2 * (∑ p : Fin n × Fin 3, ∫ x, gr w p x * G.dφ p.1 p.2 x)
      + ∫ x, (pot1 C a x - E1 C a) * (f x * G.φ x) = 0 := by
  have hu : ∀ x, G.u.ψ x = G.φ x := G.u_eq
  have hre : ∀ x, (w.ψ x).re = f x := fun x => by rw [hf, Complex.ofReal_re]
  have hre' : ∀ x, (G.u.ψ x).re = G.φ x := fun x => by rw [hu, Complex.ofReal_re]
  have i1 : Integrable fun x => pot1 C a x * (f x * G.φ x) := by
    simpa only [hre, hre'] using
      integrable_V_mul C (measurable_pot1 C a) (abs_pot1_le C a) w G.u
  have i2 : Integrable fun x => f x * G.φ x := by
    have h := w.ψ_memLp.re.integrable_mul G.u.ψ_memLp.re
    refine h.congr (.of_forall fun x => ?_)
    change (w.ψ x).re * (G.u.ψ x).re = f x * G.φ x
    rw [hre, hre']
  have h := G.eq w
  have e1 : ∀ (j : Fin n) (b : Fin 3), ∫ x, (starRingEnd ℂ) (w.grad j b x) * G.u.grad j b x
      = ((∫ x, gr w (j, b) x * G.dφ j b x : ℝ) : ℂ) := fun j b => by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [grad_eq_gr w hf (j, b)] with x hx
    rw [hx, G.grad_eq, Complex.conj_ofReal, Complex.ofReal_mul]
  have e2 : ∫ x, (pot1 C a x : ℂ) * ((starRingEnd ℂ) (w.ψ x) * G.u.ψ x)
      = ((∫ x, pot1 C a x * (f x * G.φ x) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hf, hu, Complex.conj_ofReal, Complex.ofReal_mul]
  have e3 : w.ovl G.u = ((∫ x, f x * G.φ x : ℝ) : ℂ) := by
    rw [H1Fun.ovl, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hf, hu, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [bform] at h
  simp only [e1, e2, e3] at h
  have h' : 1 / 2 * (∑ j, ∑ b, ∫ x, gr w (j, b) x * G.dφ j b x)
      + ∫ x, pot1 C a x * (f x * G.φ x) = E1 C a * ∫ x, f x * G.φ x := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul (1 / 2 : ℝ), Complex.ofReal_mul (E1 C a),
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    simp only [Complex.ofReal_sum]
    exact h
  have e4 : ∫ x, (pot1 C a x - E1 C a) * (f x * G.φ x)
      = (∫ x, pot1 C a x * (f x * G.φ x)) - E1 C a * ∫ x, f x * G.φ x := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e4, Fintype.sum_prod_type]
  linarith

/-- The energy of a real function, shifted by `E`. -/
theorem energy_eq (C : Fin n → E3) (a E : ℝ) (w : H1Fun n) {f : Pos n → ℝ}
    (hf : ∀ x, w.ψ x = f x) :
    sform (pot1 C a) w - E * w.nSq
      = 1 / 2 * (∑ p, ∫ x, gr w p x * gr w p x) + ∫ x, (pot1 C a x - E) * (f x * f x) := by
  have hre : ∀ x, (w.ψ x).re = f x := fun x => by rw [hf, Complex.ofReal_re]
  have hn : ∀ x, ‖w.ψ x‖ ^ 2 = f x * f x := fun x => by
    rw [hf, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have i1 : Integrable fun x => pot1 C a x * (f x * f x) := by
    simpa only [hre] using integrable_V_mul C (measurable_pot1 C a) (abs_pot1_le C a) w w
  have i2 : Integrable fun x => f x * f x := by
    have h := w.ψ_memLp.re.integrable_mul w.ψ_memLp.re
    refine h.congr (.of_forall fun x => ?_)
    change (w.ψ x).re * (w.ψ x).re = f x * f x
    rw [hre]
  have e1 : ∀ (j : Fin n) (b : Fin 3),
      ∫ x, ‖w.grad j b x‖ ^ 2 = ∫ x, gr w (j, b) x * gr w (j, b) x := fun j b => by
    refine integral_congr_ae ?_
    filter_upwards [grad_eq_gr w hf (j, b)] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have e2 : ∫ x, (pot1 C a x - E) * (f x * f x)
      = (∫ x, pot1 C a x * (f x * f x)) - E * ∫ x, f x * f x := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [sform, H1Fun.nSq, e2, Fintype.sum_prod_type]
  simp only [e1, hn]
  ring

/-- A real function in `H¹` that vanishes a.e. on `K_s` and has no excess energy is zero. -/
theorem gap_zero {C : Fin n → E3} {a g : ℝ}
    (hpos : ∀ w : H1Fun n, (∀ᵐ x, x ∈ Ks C a → w.ψ x = 0) →
      (E1 C a + g) * w.nSq ≤ sform (pot1 C a) w)
    (w : H1Fun n) {f : Pos n → ℝ} (hf : ∀ x, w.ψ x = f x) (hfK : ∀ᵐ x, x ∈ Ks C a → f x = 0) :
    g * (∫ x, f x * f x) ≤ sform (pot1 C a) w - E1 C a * w.nSq := by
  have h := hpos w (by
    filter_upwards [hfK] with x hx hxK
    rw [hf, hx hxK, Complex.ofReal_zero])
  have hn : w.nSq = ∫ x, f x * f x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hf, Complex.norm_real, Real.norm_eq_abs, sq, abs_mul_abs_self]
  rw [← hn]
  linarith

/-- `K_s` is measurable. -/
theorem measurableSet_Ks (C : Fin n → E3) (a : ℝ) : MeasurableSet (Ks C a) := by
  have e : Ks C a = ⋂ i, {x : Pos n | ‖x i - C i‖ ≤ 2 * Rs a} := by
    ext x
    simp [Ks]
  rw [e]
  exact (isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).sub continuous_const).norm continuous_const).measurableSet

/-- The classical derivative of an `H¹` function with `L²` gradient, componentwise. -/
theorem memLp_fderiv_bv {S : Pos n → ℝ} (hd : MemLp (fun x => ‖fderiv ℝ S x‖) 2 volume)
    (p : Fin n × Fin 3) : MemLp (fun x => fderiv ℝ S x (bv p)) 2 volume := by
  refine (hd.const_mul ‖(bv p : Pos n)‖).mono
    (measurable_fderiv_apply_const ℝ S _).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul, norm_norm, norm_norm, mul_comm]
  exact (fderiv ℝ S x).le_opNorm _

/-- The supersolution inequality against a nonnegative function of `H¹`, on the whole space. -/
theorem weak_global (C : Fin n → E3) {V : Pos n → ℝ} (hVm : Measurable V) {c : ℝ}
    (hV : ∀ x, |V x| ≤ Qw C x + c) {S : Pos n → ℝ} (hS : LocallyLipschitz S)
    (hS2 : ∀ x, x ∉ sing C → ContDiffAt ℝ 2 S x) (vS : H1Fun n) (hvS : ∀ x, vS.ψ x = S x)
    (hd : MemLp (fun x => ‖fderiv ℝ S x‖) 2 volume) {Z : Set (Pos n)} (hZ : MeasurableSet Z)
    (hsup : ∀ x, x ∉ sing C → x ∉ Z → 0 ≤ -(1 / 2) * lapR S x + V x * S x)
    (w : H1Fun n) {f : Pos n → ℝ} (hf : ∀ x, w.ψ x = f x) (h0 : ∀ x, 0 ≤ f x)
    (hfZ : ∀ᵐ x, x ∈ Z → f x = 0) :
    0 ≤ 1 / 2 * (∑ p, ∫ x, gr w p x * fderiv ℝ S x (bv p)) + ∫ x, V x * (f x * S x) := by
  have hfm : AEStronglyMeasurable f volume := by
    have e : f = fun x => (w.ψ x).re := funext fun x => by rw [hf, Complex.ofReal_re]
    rw [e]
    exact Complex.continuous_re.comp_aestronglyMeasurable w.ψ_memLp.aestronglyMeasurable
  have hR : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by positivity
  set χ : ℕ → Pos n → ℝ := fun m => cutoff n ((m : ℝ) + 1) with hχ
  have hχ0 : ∀ m x, 0 ≤ χ m x := fun m x => (cutoff_mem_Icc' n _ x).1
  have hχ1 : ∀ m x, χ m x ≤ 1 := fun m x => (cutoff_mem_Icc' n _ x).2
  have hcut : ∀ m x, (ScalarSpace.cut w m).ψ x = ((χ m x * f x : ℝ) : ℂ) := fun m x => by
    change (χ m x : ℂ) * w.ψ x = _
    rw [hf, Complex.ofReal_mul]
  have hineq : ∀ m, 0 ≤ 1 / 2 * (∑ p, ∫ x, gr (ScalarSpace.cut w m) p x * fderiv ℝ S x (bv p))
      + ∫ x, V x * (χ m x * f x * S x) := fun m => by
    refine weak_super C hVm hV isOpen_univ
      (isCompact_closedBall (0 : Pos n) (2 * ((m : ℝ) + 1))) (Set.subset_univ _)
      (hS.locallyLipschitzOn) (fun x _ hx => hS2 x hx) hZ (fun x _ h1 h2 => hsup x h1 h2)
      (ScalarSpace.cut w m) (hcut m) (fun x => mul_nonneg (hχ0 m x) (h0 x)) (fun x hx => ?_) ?_
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity), not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      have : χ m x = 0 := cutoff_eq_zero n (hR m) x j (not_le.1 hj)
      rw [this, zero_mul]
    · filter_upwards [hfZ] with x hx hxZ
      rw [hx hxZ, mul_zero]
  have lim1 : ∀ p, Tendsto (fun m => ∫ x, gr (ScalarSpace.cut w m) p x * fderiv ℝ S x (bv p))
      atTop (𝓝 (∫ x, gr w p x * fderiv ℝ S x (bv p))) := fun p =>
    tendsto_integral_mul_L2 (u := fun m => gr (ScalarSpace.cut w m) p) (f := gr w p)
      (fun m => memLp_gr _ p) (memLp_gr w p) (memLp_fderiv_bv hd p)
      (tendsto_re (fun m => (ScalarSpace.cut w m).grad_memLp p.1 p.2) (w.grad_memLp p.1 p.2)
        (ScalarSpace.tendsto_cut_grad w p.1 p.2))
  have i1 : Integrable fun x => V x * (f x * S x) := by
    have h := integrable_V_mul C hVm hV w vS
    refine h.congr (.of_forall fun x => ?_)
    change V x * ((w.ψ x).re * (vS.ψ x).re) = V x * (f x * S x)
    rw [hf, hvS, Complex.ofReal_re, Complex.ofReal_re]
  have lim2 : Tendsto (fun m => ∫ x, V x * (χ m x * f x * S x)) atTop
      (𝓝 (∫ x, V x * (f x * S x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖V x * (f x * S x)‖)
      (fun m => ?_) i1.norm (fun m => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · exact hVm.aestronglyMeasurable.mul
        (((cutoff_contDiff' n _).continuous.aestronglyMeasurable.mul hfm).mul
          hS.continuous.aestronglyMeasurable)
    · have e : V x * (χ m x * f x * S x) = χ m x * (V x * (f x * S x)) := by ring
      rw [e, norm_mul, Real.norm_of_nonneg (hχ0 m x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 m x)
    · refine tendsto_const_nhds.congr' ?_
      have h : ∀ᶠ m : ℕ in atTop, ‖x‖ ≤ (m : ℝ) + 1 :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop _
      filter_upwards [h] with m hm
      have : χ m x = 1 := cutoff_eq_one n (hR m) x fun j => (norm_le_pi_norm x j).trans hm
      rw [this, one_mul]
  exact ge_of_tendsto' (((tendsto_finsetSum Finset.univ fun p _ => lim1 p).const_mul _).add lim2)
    hineq

end Cmp

open Cmp

/-- **Comparison from above** (Lemma 4 and the passage from pointwise to weak inequalities). -/
theorem le_of_super {C : Fin n → E3} {a : ℝ} (G : Ground C a) {g : ℝ} (hg : 0 < g)
    (hpos : ∀ w : H1Fun n, (∀ᵐ x, x ∈ Ks C a → w.ψ x = 0) →
      (E1 C a + g) * w.nSq ≤ sform (pot1 C a) w)
    {S : Pos n → ℝ} (hS : Nice C Set.univ S) (h2 : MemLp S 2 volume)
    (hd : MemLp (fun x => ‖fderiv ℝ S x‖) 2 volume)
    (hsup : ∀ x, x ∉ sing C → x ∉ Ks C a → E1 C a * S x ≤ Hcl (pot1 C a) S x)
    (h0 : ∀ x, 0 ≤ S x) (hK : ∀ᵐ x, x ∈ Ks C a → G.φ x ≤ S x) : ∀ᵐ x, G.φ x ≤ S x := by
  -- the statement assumes `S ≥ 0`; the proof does not need it
  have _ := h0
  have hSl : LocallyLipschitz S := locallyLipschitzOn_univ.1 hS.lip
  obtain ⟨vS, hvS, hvSg⟩ := exists_ofLip hSl h2 hd
  set u : H1Fun n := H1Fun.comb 1 (-1) G.u vS with hu
  have huv : ∀ x, u.ψ x = ((G.φ x - S x : ℝ) : ℂ) := fun x => by
    change (1 : ℂ) * G.u.ψ x + (-1) * vS.ψ x = _
    rw [G.u_eq, hvS, Complex.ofReal_sub]
    ring
  obtain ⟨w, hw, hwg⟩ := exists_posPart u (fun x => G.φ x - S x) huv
  set f : Pos n → ℝ := fun x => max (G.φ x - S x) 0 with hfdef
  have hf : ∀ x, w.ψ x = f x := hw
  have hfK : ∀ᵐ x, x ∈ Ks C a → f x = 0 := by
    filter_upwards [hK] with x hx hxK
    exact max_eq_right (sub_nonpos.2 (hx hxK))
  have hVm : Measurable fun x => pot1 C a x - E1 C a :=
    (measurable_pot1 C a).sub measurable_const
  have hV := abs_pot1_sub_le C a (E1 C a)
  have hsuper := weak_global C hVm hV hSl (fun x hx => hS.smooth x (Set.mem_univ x) hx) vS hvS hd
    (measurableSet_Ks C a) (fun x h1 h2 => by
      have h := hsup x h1 h2
      rw [Hcl] at h
      linarith) w hf (fun x => le_max_right _ _) hfK
  -- the energy of the positive part
  have hgr : ∀ p : Fin n × Fin 3, ∀ᵐ x, gr w p x * gr w p x
      = gr w p x * G.dφ p.1 p.2 x - gr w p x * fderiv ℝ S x (bv p) := fun p => by
    filter_upwards [hwg p.1 p.2] with x hx
    by_cases h : 0 < G.φ x - S x
    · have e : gr w p x = G.dφ p.1 p.2 x - fderiv ℝ S x (bv p) := by
        rw [gr, hx, ite_eq_left h]
        change ((1 : ℂ) * G.u.grad p.1 p.2 x + (-1) * vS.grad p.1 p.2 x).re = _
        rw [G.grad_eq, hvSg, one_mul, neg_one_mul, ← sub_eq_add_neg, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_re]
        rfl
      rw [e]
      ring
    · have e : gr w p x = 0 := by rw [gr, hx, ite_eq_right h, Complex.zero_re]
      rw [e]
      ring
  have hff : ∀ x, (pot1 C a x - E1 C a) * (f x * f x)
      = (pot1 C a x - E1 C a) * (f x * G.φ x) - (pot1 C a x - E1 C a) * (f x * S x) := by
    intro x
    have : f x * f x = f x * (G.φ x - S x) := by
      by_cases h : 0 ≤ G.φ x - S x
      · rw [hfdef]
        dsimp only
        rw [max_eq_left h]
      · have e : f x = 0 := max_eq_right (not_le.1 h).le
        rw [e, zero_mul, zero_mul]
    rw [this]
    ring
  have hre : ∀ x, (w.ψ x).re = f x := fun x => by rw [hf, Complex.ofReal_re]
  have i1 : Integrable fun x => (pot1 C a x - E1 C a) * (f x * G.φ x) := by
    refine (integrable_V_mul C hVm hV w G.u).congr (.of_forall fun x => ?_)
    change _ * ((w.ψ x).re * (G.u.ψ x).re) = _
    rw [hre, G.u_eq, Complex.ofReal_re]
  have i2 : Integrable fun x => (pot1 C a x - E1 C a) * (f x * S x) := by
    refine (integrable_V_mul C hVm hV w vS).congr (.of_forall fun x => ?_)
    change _ * ((w.ψ x).re * (vS.ψ x).re) = _
    rw [hre, hvS, Complex.ofReal_re]
  have i3 : ∀ p : Fin n × Fin 3, Integrable fun x => gr w p x * G.dφ p.1 p.2 x := fun p => by
    refine ((memLp_gr w p).integrable_mul (memLp_gr G.u p)).congr (.of_forall fun x => ?_)
    change gr w p x * (G.u.grad p.1 p.2 x).re = _
    rw [G.grad_eq, Complex.ofReal_re]
  have i4 : ∀ p : Fin n × Fin 3, Integrable fun x => gr w p x * fderiv ℝ S x (bv p) := fun p =>
    (memLp_gr w p).integrable_mul (memLp_fderiv_bv hd p)
  have hq : sform (pot1 C a) w - E1 C a * w.nSq ≤ 0 := by
    have e1 : ∀ p : Fin n × Fin 3, ∫ x, gr w p x * gr w p x
        = (∫ x, gr w p x * G.dφ p.1 p.2 x) - ∫ x, gr w p x * fderiv ℝ S x (bv p) := fun p => by
      rw [← integral_sub (i3 p) (i4 p)]
      exact integral_congr_ae (hgr p)
    have e2 : ∫ x, (pot1 C a x - E1 C a) * (f x * f x)
        = (∫ x, (pot1 C a x - E1 C a) * (f x * G.φ x))
          - ∫ x, (pot1 C a x - E1 C a) * (f x * S x) := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (.of_forall hff)
    have hz := ground_zero G w hf
    rw [energy_eq C a (E1 C a) w hf, e2]
    simp only [e1]
    rw [Finset.sum_sub_distrib]
    linarith
  have hgap := gap_zero hpos w hf hfK
  have i5 : Integrable fun x => f x * f x := by
    refine (w.ψ_memLp.re.integrable_mul w.ψ_memLp.re).congr (.of_forall fun x => ?_)
    change (w.ψ x).re * (w.ψ x).re = _
    rw [hre]
  have h00 : ∫ x, f x * f x = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => mul_self_nonneg _)
    by_contra h
    have := mul_pos hg (not_le.1 h)
    linarith
  rw [integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x)) i5] at h00
  filter_upwards [h00] with x hx
  have h1 : f x = 0 := mul_self_eq_zero.1 hx
  have h3 : G.φ x - S x ≤ f x := le_max_left _ _
  linarith

/-- **Comparison from below**, on an open set `W`; `z < 0` near the boundary of `W`. -/
theorem ge_of_sub {C : Fin n → E3} {a : ℝ} (G : Ground C a) {g : ℝ} (hg : 0 < g)
    (hpos : ∀ w : H1Fun n, (∀ᵐ x, x ∈ Ks C a → w.ψ x = 0) →
      (E1 C a + g) * w.nSq ≤ sform (pot1 C a) w)
    {W : Set (Pos n)} (hW : IsOpen W) {z : Pos n → ℝ} (hz : Nice C W z)
    (hc : IsCompact {x | x ∈ W ∧ 0 ≤ z x})
    (hsub : ∀ x ∈ W, x ∉ sing C → x ∉ Ks C a → 0 < z x →
      Hcl (pot1 C a) z x ≤ E1 C a * z x)
    (hK : ∀ᵐ x, x ∈ Ks C a → x ∈ W → z x ≤ G.φ x) : ∀ᵐ x, x ∈ W → z x ≤ G.φ x := by
  set K0 : Set (Pos n) := {x | x ∈ W ∧ 0 ≤ z x} with hK0
  -- the positive part of `z`, extended by zero
  set y : Pos n → ℝ := W.indicator fun x => max (z x) 0 with hy
  have hyW : ∀ x ∈ W, y x = max (z x) 0 := fun x hx => Set.indicator_of_mem hx _
  have hy0 : ∀ x, 0 ≤ y x := fun x => Set.indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hypos : ∀ x, 0 < y x → x ∈ W ∧ z x = y x := fun x hx => by
    by_cases hxW : x ∈ W
    · rw [hyW x hxW] at hx ⊢
      have : 0 < z x := by
        rcases lt_max_iff.1 hx with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact ⟨hxW, (max_eq_left this.le).symm⟩
    · rw [hy, Set.indicator_of_notMem hxW] at hx
      exact absurd hx (lt_irrefl _)
  have hyK : ∀ x ∉ K0, y x = 0 := fun x hx => by
    refine le_antisymm (not_lt.1 fun h => hx ?_) (hy0 x)
    obtain ⟨h1, h2⟩ := hypos x h
    exact ⟨h1, h2 ▸ h.le⟩
  have hm1 : LipschitzWith 1 (fun t : ℝ => max t 0) := LipschitzWith.id.max_const 0
  have hyl : LocallyLipschitz y := fun x => by
    by_cases hx : x ∈ W
    · obtain ⟨L, t, ht, hL⟩ := hz.lip hx
      rw [hW.nhdsWithin_eq hx] at ht
      refine ⟨1 * L, t ∩ W, inter_mem ht (hW.mem_nhds hx), ?_⟩
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      rw [hyW p hp.2, hyW q hq.2]
      exact (hm1.comp_lipschitzOnWith hL).dist_le_mul p hp.1 q hq.1
    · have hxK : x ∈ K0ᶜ := fun h => hx h.1
      refine ⟨0, K0ᶜ, hc.isClosed.isOpen_compl.mem_nhds hxK, ?_⟩
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      rw [hyK p hp, hyK q hq, dist_self]
      positivity
  -- the truncations `(y - ε)₊`
  set yt : ℝ → Pos n → ℝ := fun ε x => max (y x - ε) 0 with hyt
  have hytl : ∀ ε, LocallyLipschitz (yt ε) := fun ε =>
    (hm1.comp ((LipschitzWith.id.sub (LipschitzWith.const ε)))).locallyLipschitz.comp hyl
  have hytK : ∀ ε, 0 ≤ ε → ∀ x ∉ K0, yt ε x = 0 := fun ε hε x hx => by
    rw [hyt]
    dsimp only
    rw [hyK x hx]
    exact max_eq_right (by linarith)
  have hytsupp : ∀ ε, 0 ≤ ε → tsupport (yt ε) ⊆ K0 := fun ε hε =>
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (hytK ε hε x h)) hc.isClosed
  have hyt2 : ∀ ε, 0 ≤ ε → MemLp (yt ε) 2 volume := fun ε hε =>
    (hytl ε).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc
        ((subset_tsupport _).trans (hytsupp ε hε)))
  have hytd : ∀ ε, 0 ≤ ε → MemLp (fun x => ‖fderiv ℝ (yt ε) x‖) 2 volume := fun ε hε => by
    obtain ⟨L, hL0, hL⟩ := exists_fderiv_bound isOpen_univ hc (Set.subset_univ _)
      (hytl ε).locallyLipschitzOn
    refine memLp_of_bound_compact hc (measurable_fderiv ℝ (yt ε)).norm.aestronglyMeasurable
      (M := L) (fun x hx => ?_) fun x hx => ?_
    · rw [abs_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun v => ?_
      rw [Real.norm_eq_abs]
      exact hL x hx v
    · rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hytsupp ε hε h)), norm_zero]
  -- the ground state and the test functions
  have hφm : AEStronglyMeasurable G.φ volume := by
    have e : G.φ = fun x => (G.u.ψ x).re := funext fun x => by rw [G.u_eq, Complex.ofReal_re]
    rw [e]
    exact Complex.continuous_re.comp_aestronglyMeasurable G.u.ψ_memLp.aestronglyMeasurable
  set F : ℝ → Pos n → ℝ := fun ε x => max (yt ε x - G.φ x) 0 with hF
  have hVm : Measurable fun x => pot1 C a x - E1 C a :=
    (measurable_pot1 C a).sub measurable_const
  obtain ⟨c, hc0, hV⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |pot1 C a x - E1 C a| ≤ Qw C x + c :=
    ⟨_, by positivity, abs_pot1_sub_le C a (E1 C a)⟩
  obtain ⟨v0, hv0, -⟩ : ∃ v : H1Fun n, (∀ x, v.ψ x = y x) ∧ True := by
    have e : yt 0 = y := funext fun x => by
      rw [hyt]
      dsimp only
      rw [sub_zero]
      exact max_eq_left (hy0 x)
    have h1 := hyt2 0 le_rfl
    have h2 := hytd 0 le_rfl
    rw [e] at h1 h2
    obtain ⟨v, hv, -⟩ := exists_ofLip hyl h1 h2
    exact ⟨v, hv, trivial⟩
  obtain ⟨φ1, hφ1⟩ := exists_one_on hc
  set M : ℝ := ∫ x, (Qw C x * (‖v0.ψ x‖ * ‖φ1.ψ x‖) + c * (‖v0.ψ x‖ * ‖φ1.ψ x‖)) with hM
  have iM : Integrable fun x =>
      Qw C x * (‖v0.ψ x‖ * ‖φ1.ψ x‖) + c * (‖v0.ψ x‖ * ‖φ1.ψ x‖) :=
    (integrable_Qw_mul C v0 φ1).add ((integrable_norm_mul v0 φ1).const_mul c)
  have hFy : ∀ ε, 0 ≤ ε → ∀ x, F ε x ≤ y x := fun ε hε x => by
    refine max_le ?_ (hy0 x)
    have h1 : yt ε x ≤ y x := max_le (by linarith) (hy0 x)
    linarith [G.nonneg x]
  -- the key estimate
  have key : ∀ ε, 0 < ε → g * (∫ x, F ε x * F ε x) ≤ ε * M := by
    intro ε hε
    obtain ⟨vε, hvε, hvεg⟩ := exists_ofLip (hytl ε) (hyt2 ε hε.le) (hytd ε hε.le)
    set u : H1Fun n := H1Fun.comb 1 (-1) vε G.u with hu
    have huv : ∀ x, u.ψ x = ((yt ε x - G.φ x : ℝ) : ℂ) := fun x => by
      change (1 : ℂ) * vε.ψ x + (-1) * G.u.ψ x = _
      rw [G.u_eq, hvε, Complex.ofReal_sub]
      ring
    obtain ⟨w, hw, hwg⟩ := exists_posPart u (fun x => yt ε x - G.φ x) huv
    have hf : ∀ x, w.ψ x = F ε x := hw
    have hre : ∀ x, (w.ψ x).re = F ε x := fun x => by rw [hf, Complex.ofReal_re]
    have hFpos : ∀ x, 0 < yt ε x - G.φ x →
        ε < y x ∧ x ∈ W ∧ z x = y x ∧ F ε x = z x - ε - G.φ x := by
      intro x hx
      have h1 : 0 < yt ε x := by linarith [G.nonneg x]
      have h2 : ε < y x := by
        rcases lt_max_iff.1 h1 with h | h
        · linarith
        · exact absurd h (lt_irrefl _)
      obtain ⟨h3, h4⟩ := hypos x (hε.trans h2)
      have h5 : yt ε x = y x - ε := max_eq_left (by linarith)
      refine ⟨h2, h3, h4, ?_⟩
      rw [hF]
      dsimp only
      rw [max_eq_left hx.le, h5, h4]
    have hF0 : ∀ x, ¬ 0 < yt ε x - G.φ x → F ε x = 0 := fun x hx =>
      max_eq_right (not_lt.1 hx)
    have hfZ : ∀ᵐ x, x ∈ Ks C a → F ε x = 0 := by
      filter_upwards [hK] with x hx hxK
      refine hF0 x fun h => ?_
      obtain ⟨h1, h2, h3, -⟩ := hFpos x h
      have h4 : yt ε x = y x - ε := max_eq_left (by linarith)
      have h5 := hx hxK h2
      linarith
    -- the subsolution inequality
    have hsuper : 0 ≤ 1 / 2 * (∑ p, ∫ x, gr w p x * fderiv ℝ (-z) x (bv p))
        + ∫ x, (pot1 C a x - E1 C a) * (F ε x * (-z) x) := by
      have hΩW : {x | ε / 2 < y x} ⊆ W := fun x (hx : ε / 2 < y x) =>
        (hypos x (lt_trans (half_pos hε) hx)).1
      have hKc : IsCompact (K0 ∩ {x | ε ≤ y x}) :=
        hc.inter_right (isClosed_le continuous_const hyl.continuous)
      refine weak_super C hVm hV (isOpen_lt continuous_const hyl.continuous) hKc
        (fun x hx => lt_of_lt_of_le (half_lt_self hε) hx.2) ((hz.lip.mono hΩW).neg)
        (fun x hx h => (hz.smooth x (hΩW hx) h).neg) (measurableSet_Ks C a) (fun x hx h1 h2 => ?_)
        w hf (fun x => le_max_right _ _) (fun x hx => ?_) hfZ
      · have hx' : ε / 2 < y x := hx
        obtain ⟨h3, h4⟩ := hypos x (lt_trans (half_pos hε) hx')
        have h5 := hsub x h3 h1 h2 (by rw [h4]; exact lt_trans (half_pos hε) hx')
        have h6 : lapR (-z) x = -lapR z x := by
          simp only [lapR, iteratedFDeriv_neg_apply, neg_apply, Finset.sum_neg_distrib]
        rw [Hcl] at h5
        rw [h6, Pi.neg_apply]
        linarith
      · refine hF0 x fun h => hx ?_
        obtain ⟨h1, h2, h3, -⟩ := hFpos x h
        exact ⟨⟨h2, by rw [h3]; exact hy0 x⟩, h1.le⟩
    -- the gradient of the test function
    have hgr : ∀ p : Fin n × Fin 3, ∀ᵐ x,
        gr w p x * fderiv ℝ (-z) x (bv p) = -(gr w p x * fderiv ℝ y x (bv p)) ∧
        gr w p x * gr w p x
          = gr w p x * fderiv ℝ y x (bv p) - gr w p x * G.dφ p.1 p.2 x := fun p => by
      filter_upwards [hwg p.1 p.2] with x hx
      by_cases h : 0 < yt ε x - G.φ x
      · obtain ⟨h1, -, -, -⟩ := hFpos x h
        have hnhds : ∀ᶠ t in 𝓝 x, ε < y t :=
          (isOpen_lt continuous_const hyl.continuous).mem_nhds h1
        have e1 : yt ε =ᶠ[𝓝 x] fun t => y t - ε := by
          filter_upwards [hnhds] with t ht
          exact max_eq_left (by linarith)
        have e2 : z =ᶠ[𝓝 x] y := by
          filter_upwards [hnhds] with t ht
          exact (hypos t (hε.trans ht)).2
        have d1 : fderiv ℝ (yt ε) x = fderiv ℝ y x := by
          rw [e1.fderiv_eq, fderiv_sub_const]
        have d2 : fderiv ℝ (-z) x = -fderiv ℝ y x := by rw [fderiv_neg, e2.fderiv_eq]
        have e : gr w p x = fderiv ℝ y x (bv p) - G.dφ p.1 p.2 x := by
          rw [gr, hx, ite_eq_left h]
          change ((1 : ℂ) * vε.grad p.1 p.2 x + (-1) * G.u.grad p.1 p.2 x).re = _
          rw [G.grad_eq, hvεg, one_mul, neg_one_mul, ← sub_eq_add_neg, Complex.sub_re,
            Complex.ofReal_re, Complex.ofReal_re, d1]
          rfl
        refine ⟨?_, ?_⟩
        · rw [d2, neg_apply, mul_neg]
        · rw [e]
          ring
      · have e : gr w p x = 0 := by rw [gr, hx, ite_eq_right h, Complex.zero_re]
        simp only [e, zero_mul, neg_zero, sub_zero, and_self]
    -- integrability
    have i1 : Integrable fun x => (pot1 C a x - E1 C a) * (F ε x * y x) := by
      refine (integrable_V_mul C hVm hV w v0).congr (.of_forall fun x => ?_)
      change _ * ((w.ψ x).re * (v0.ψ x).re) = _
      rw [hre, hv0, Complex.ofReal_re]
    have i2 : Integrable fun x => (pot1 C a x - E1 C a) * (F ε x * G.φ x) := by
      refine (integrable_V_mul C hVm hV w G.u).congr (.of_forall fun x => ?_)
      change _ * ((w.ψ x).re * (G.u.ψ x).re) = _
      rw [hre, G.u_eq, Complex.ofReal_re]
    have hbound : ∀ x, ‖(pot1 C a x - E1 C a) * F ε x‖
        ≤ Qw C x * (‖v0.ψ x‖ * ‖φ1.ψ x‖) + c * (‖v0.ψ x‖ * ‖φ1.ψ x‖) := fun x => by
      have hQ := Qw_nonneg C x
      have h1 : F ε x ≤ ‖v0.ψ x‖ * ‖φ1.ψ x‖ := by
        rw [hv0, Complex.norm_real, Real.norm_of_nonneg (hy0 x)]
        by_cases hx : x ∈ K0
        · rw [hφ1 x hx, mul_one]
          exact hFy ε hε.le x
        · have := hFy ε hε.le x
          rw [hyK x hx] at this ⊢
          rwa [zero_mul]
      rw [← add_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (show 0 ≤ F ε x from le_max_right _ _)]
      exact mul_le_mul (hV x) h1 (le_max_right _ _) (by positivity)
    have i3 : Integrable fun x => (pot1 C a x - E1 C a) * F ε x := by
      refine iM.mono' (hVm.aestronglyMeasurable.mul ?_) (.of_forall hbound)
      exact (w.ψ_memLp.re.aestronglyMeasurable).congr (.of_forall hre)
    have i4 : ∀ p : Fin n × Fin 3, Integrable fun x => gr w p x * fderiv ℝ y x (bv p) :=
      fun p => by
      have h := hytd 0 le_rfl
      have e : yt 0 = y := funext fun x => by
        rw [hyt]
        dsimp only
        rw [sub_zero]
        exact max_eq_left (hy0 x)
      rw [e] at h
      exact (memLp_gr w p).integrable_mul (memLp_fderiv_bv h p)
    have i5 : ∀ p : Fin n × Fin 3, Integrable fun x => gr w p x * G.dφ p.1 p.2 x := fun p => by
      refine ((memLp_gr w p).integrable_mul (memLp_gr G.u p)).congr (.of_forall fun x => ?_)
      change gr w p x * (G.u.grad p.1 p.2 x).re = _
      rw [G.grad_eq, Complex.ofReal_re]
    -- assembling
    have s1 : ∑ p, ∫ x, gr w p x * fderiv ℝ (-z) x (bv p)
        = -∑ p, ∫ x, gr w p x * fderiv ℝ y x (bv p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← integral_neg]
      exact integral_congr_ae ((hgr p).mono fun x hx => hx.1)
    have s2 : ∫ x, (pot1 C a x - E1 C a) * (F ε x * (-z) x)
        = -∫ x, (pot1 C a x - E1 C a) * (F ε x * y x) := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases h : 0 < yt ε x - G.φ x
      · obtain ⟨-, -, h3, -⟩ := hFpos x h
        change _ * (F ε x * -z x) = -(_ * (F ε x * y x))
        rw [h3]
        ring
      · simp [hF0 x h]
    have s3 : ∑ p, ∫ x, gr w p x * gr w p x
        = (∑ p, ∫ x, gr w p x * fderiv ℝ y x (bv p))
          - ∑ p : Fin n × Fin 3, ∫ x, gr w p x * G.dφ p.1 p.2 x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← integral_sub (i4 p) (i5 p)]
      exact integral_congr_ae ((hgr p).mono fun x hx => hx.2)
    have s4 : ∫ x, (pot1 C a x - E1 C a) * (F ε x * F ε x)
        = (∫ x, (pot1 C a x - E1 C a) * (F ε x * y x))
          - (∫ x, (pot1 C a x - E1 C a) * (F ε x * G.φ x))
          - ε * ∫ x, (pot1 C a x - E1 C a) * F ε x := by
      rw [← integral_const_mul, ← integral_sub i1 i2]
      rw [← integral_sub]
      rotate_left
      · exact i1.sub i2
      · exact i3.const_mul _
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases h : 0 < yt ε x - G.φ x
      · obtain ⟨-, -, h3, h4⟩ := hFpos x h
        have h5 : F ε x = y x - ε - G.φ x := by rw [h4, h3]
        have h6 : F ε x * F ε x = F ε x * y x - F ε x * G.φ x - ε * F ε x := by
          nth_rewrite 2 [h5]
          ring
        change _ * (F ε x * F ε x) = _ * (F ε x * y x) - _ * (F ε x * G.φ x) - ε * (_ * F ε x)
        rw [h6]
        ring
      · simp [hF0 x h]
    have s5 : -∫ x, (pot1 C a x - E1 C a) * F ε x ≤ M := by
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs, hM]
      exact norm_integral_le_of_norm_le iM (.of_forall hbound)
    have hz' := ground_zero G w hf
    have hgap := gap_zero hpos w hf hfZ
    rw [energy_eq C a (E1 C a) w hf, s3, s4] at hgap
    rw [s1, s2] at hsuper
    have h6 := mul_le_mul_of_nonneg_left s5 hε.le
    linarith
  -- the limit `ε → 0`
  set ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hε
  have hε0 : ∀ m, 0 < ε m := fun m => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy2 : Integrable fun x => y x * y x := by
    refine (v0.ψ_memLp.re.integrable_mul v0.ψ_memLp.re).congr (.of_forall fun x => ?_)
    change (v0.ψ x).re * (v0.ψ x).re = _
    rw [hv0, Complex.ofReal_re]
  have hFm : ∀ e, AEStronglyMeasurable (F e) volume := fun e =>
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hytl e).continuous.aestronglyMeasurable.sub hφm)
  have hbd : ∀ e, 0 ≤ e → ∀ x, ‖F e x * F e x‖ ≤ y x * y x := fun e he x => by
    have h0' : 0 ≤ F e x := le_max_right _ _
    rw [Real.norm_of_nonneg (mul_nonneg h0' h0')]
    exact mul_le_mul (hFy e he x) (hFy e he x) h0' (hy0 x)
  have i0 : Integrable fun x => F 0 x * F 0 x :=
    hy2.mono' ((hFm 0).mul (hFm 0)) (.of_forall (hbd 0 le_rfl))
  have lim : Tendsto (fun m => ∫ x, F (ε m) x * F (ε m) x) atTop (𝓝 (∫ x, F 0 x * F 0 x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => y x * y x)
      (fun m => (hFm _).mul (hFm _)) hy2 (fun m => .of_forall (hbd _ (hε0 m).le))
      (.of_forall fun x => ?_)
    have hcont : Continuous fun e : ℝ => F e x := by
      simp only [hF, hyt]
      fun_prop
    have h := (hcont.tendsto 0).comp hεt
    exact h.mul h
  have h00 : ∫ x, F 0 x * F 0 x = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => mul_self_nonneg _)
    have h1 : g * ∫ x, F 0 x * F 0 x ≤ 0 * M :=
      le_of_tendsto_of_tendsto' (lim.const_mul g) (hεt.mul_const M) fun m => key _ (hε0 m)
    rw [zero_mul] at h1
    by_contra h
    have := mul_pos hg (not_le.1 h)
    linarith
  rw [integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (F 0 x)) i0] at h00
  filter_upwards [h00] with x hx hxW
  have h1 : F 0 x = 0 := mul_self_eq_zero.1 hx
  have h2 : yt 0 x = y x := by
    rw [hyt]
    dsimp only
    rw [sub_zero]
    exact max_eq_left (hy0 x)
  have h3 : yt 0 x - G.φ x ≤ F 0 x := le_max_left _ _
  have h4 : z x ≤ y x := by
    rw [hyW x hxW]
    exact le_max_left _ _
  linarith

end Results.Exchange
