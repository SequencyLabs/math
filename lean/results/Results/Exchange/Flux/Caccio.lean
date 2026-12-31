import Results.Exchange.Flux.Basic

/-! Package B19: Caccioppoli's inequality with the weight `ω`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Flux

variable {n : ℕ}

/-! ### The smoothed weight -/

/-- The smoothed distance `√(|x_p - c|² + 1)` of electron `p`. -/
def sm (c : E3) (p : Fin n) (x : Pos n) : ℝ := √(‖x p - c‖ ^ 2 + 1)

/-- The smoothed distance lies between `r` and `r + 1`. -/
theorem sm_bounds (c : E3) (p : Fin n) (x : Pos n) :
    ‖x p - c‖ ≤ sm c p x ∧ sm c p x ≤ ‖x p - c‖ + 1 := by
  have h := norm_nonneg (x p - c)
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-- The smoothed distance is `C¹`. -/
theorem contDiff_sm (c : E3) (p : Fin n) : ContDiff ℝ 1 (sm c p) := by
  unfold sm
  refine ContDiff.sqrt ?_ fun x => by positivity
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p).contDiff.sub
    contDiff_const).norm_sq ℝ).add contDiff_const

/-- The derivatives of the smoothed distance are at most `1`. -/
theorem abs_rd_sm (c : E3) (p j : Fin n) (b : Fin 3) (x : Pos n) : |rd (sm c p) j b x| ≤ 1 := by
  have h1 : HasFDerivAt (fun x : Pos n => x p - c)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p).hasFDerivAt).sub_const c
  have hpos : 0 < ‖x p - c‖ ^ 2 + 1 := by positivity
  have h2 := (h1.norm_sq.add_const (1 : ℝ)).sqrt hpos.ne'
  set v : Pos n := Pi.single j (EuclideanSpace.single b 1) with hv
  have hvp : ‖v p‖ ≤ 1 := by
    refine (norm_le_pi_norm v p).trans ?_
    simp [hv, Pi.norm_single]
  have e : rd (sm c p) j b x = inner ℝ (x p - c) (v p) / sm c p x := by
    have h3 : HasFDerivAt (sm c p) _ x := h2
    rw [rd, h3.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, sm, ← hv]
    push_cast
    ring
  have hs : 0 < sm c p x := Real.sqrt_pos.2 hpos
  rw [e, abs_div, abs_of_pos hs, div_le_one hs]
  calc |inner ℝ (x p - c) (v p)| ≤ ‖x p - c‖ * ‖v p‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x p - c‖ * 1 := mul_le_mul_of_nonneg_left hvp (norm_nonneg _)
    _ ≤ sm c p x := by rw [mul_one]; exact (sm_bounds c p x).1

/-- The smoothed logarithm of the weight. -/
def lw (C : Fin n → E3) (p q : Fin n) (x : Pos n) : ℝ :=
  sm (C p) p x + sm (C q) q x - sm (C q) p x - sm (C p) q x

/-- `lw` is `C¹`. -/
theorem contDiff_lw (C : Fin n → E3) (p q : Fin n) : ContDiff ℝ 1 (lw C p q) :=
  (((contDiff_sm _ _).add (contDiff_sm _ _)).sub (contDiff_sm _ _)).sub (contDiff_sm _ _)

/-- The derivatives of `lw` are at most `4`. -/
theorem abs_rd_lw (C : Fin n → E3) (p q j : Fin n) (b : Fin 3) (x : Pos n) :
    |rd (lw C p q) j b x| ≤ 4 := by
  have d : ∀ c i, DifferentiableAt ℝ (sm (n := n) c i) x := fun c i =>
    ((contDiff_sm c i).differentiable one_ne_zero) x
  have e : rd (lw C p q) j b x = rd (sm (C p) p) j b x + rd (sm (C q) q) j b x
      - rd (sm (C q) p) j b x - rd (sm (C p) q) j b x := by
    have h := (((d (C p) p).hasFDerivAt.add (d (C q) q).hasFDerivAt).sub
      (d (C q) p).hasFDerivAt).sub (d (C p) q).hasFDerivAt
    have h' : HasFDerivAt (lw C p q) _ x := h
    rw [rd, h'.fderiv]
    rfl
  have h1 := abs_le.1 (abs_rd_sm (C p) p j b x)
  have h2 := abs_le.1 (abs_rd_sm (C q) q j b x)
  have h3 := abs_le.1 (abs_rd_sm (C q) p j b x)
  have h4 := abs_le.1 (abs_rd_sm (C p) q j b x)
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- `ω` and `exp lw` agree up to the factor `e²`, and `ω` is bounded. -/
theorem omg_bounds (C : Fin n → E3) (p q : Fin n) (x : Pos n) :
    omg C p q x ≤ Real.exp 2 * Real.exp (lw C p q x) ∧
      Real.exp (lw C p q x) ≤ Real.exp 2 * omg C p q x ∧
      omg C p q x ≤ Real.exp (2 * ‖C p - C q‖) ∧ lw C p q x ≤ 2 * ‖C p - C q‖ + 2 := by
  have h1 := sm_bounds (C p) p x
  have h2 := sm_bounds (C q) q x
  have h3 := sm_bounds (C q) p x
  have h4 := sm_bounds (C p) q x
  have t1 : ‖x p - C p‖ ≤ ‖x p - C q‖ + ‖C p - C q‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (x p) (C q) (C p)
    rwa [norm_sub_rev (C q)] at h
  have t2 : ‖x q - C q‖ ≤ ‖x q - C p‖ + ‖C p - C q‖ :=
    norm_sub_le_norm_sub_add_norm_sub (x q) (C p) (C q)
  unfold omg lw
  refine ⟨?_, ?_, Real.exp_le_exp.2 (by linarith), by linarith [h1.2, h2.2, h3.1, h4.1]⟩
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [h1.1, h2.1, h3.2, h4.2])
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [h1.2, h2.2, h3.1, h4.1])

/-- `ω` is continuous. -/
theorem continuous_omg (C : Fin n → E3) (p q : Fin n) : Continuous (omg C p q) := by
  unfold omg
  fun_prop

/-! ### The inequality for one multiplier -/

variable {C : Fin n → E3} {a : ℝ}

/-- The energy identity of `φ` tested with `η² φ`, with the Coulomb attraction estimated. -/
theorem energy_bound (G : Ground C a) (hn : 0 < n) (hE : |E1 C a| ≤ n) (ha : 0 ≤ a)
    {η : Pos n → ℝ} (hη : IsC1Mult η) :
    ∑ j, ∑ b, ∫ x, (η x * G.dφ j b x) ^ 2
      ≤ 9 * (∑ j, ∑ b, ∫ x, (rd η j b x * G.φ x) ^ 2)
        + (4 * n + 16 * n ^ 3) * ∫ x, (η x * G.φ x) ^ 2 := by
  have hφ := memLp_phi G
  have hg : ∀ j b, MemLp (fun x => η x * G.dφ j b x) 2 volume := fun j b => by
    obtain ⟨M, hM⟩ := hη.bdd
    refine (memLp_dphi G j b).of_le_mul (c := M)
      (hη.smooth.continuous.aestronglyMeasurable.mul (memLp_dphi G j b).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hmul : ∀ m : Pos n → ℝ, Continuous m → (∃ M, ∀ x, |m x| ≤ M) →
      MemLp (fun x => m x * G.φ x) 2 volume := fun m hm ⟨M, hM⟩ => by
    refine hφ.of_le_mul (c := M) (hm.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hh : ∀ j b, MemLp (fun x => rd η j b x * G.φ x) 2 volume := fun j b =>
    hmul _ (hη.continuous_rd j b) (hη.bdd'.imp fun _ h => h j b)
  have hw : MemLp (fun x => η x * G.φ x) 2 volume := hmul _ hη.smooth.continuous hη.bdd
  set W : ℝ := ∫ x, (η x * G.φ x) ^ 2 with hW
  set g : Fin n → Fin 3 → ℝ := fun j b => ∫ x, (η x * G.dφ j b x) ^ 2 with hgdef
  set h : Fin n → Fin 3 → ℝ := fun j b => ∫ x, (rd η j b x * G.φ x) ^ 2 with hhdef
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  -- the two elements of `H¹`
  have hρ := hη.mul hη
  have hd := hη.smooth.differentiable one_ne_zero
  have vψ : ∀ x, (mulC1 hρ G.u).ψ x = ((η x * η x * G.φ x : ℝ) : ℂ) := fun x => by
    simp [mulC1, G.u_eq]
  have vg : ∀ j b x, (mulC1 hρ G.u).grad j b x
      = ((η x * η x * G.dφ j b x + 2 * (η x * rd η j b x) * G.φ x : ℝ) : ℂ) := fun j b x => by
    simp only [mulC1, G.u_eq, G.grad_eq, rd_mul hd hd]
    push_cast
    ring
  have wψ : ∀ x, (mulC1 hη G.u).ψ x = ((η x * G.φ x : ℝ) : ℂ) := fun x => by
    simp [mulC1, G.u_eq]
  have wg : ∀ j b x, (mulC1 hη G.u).grad j b x
      = ((η x * G.dφ j b x + rd η j b x * G.φ x : ℝ) : ℂ) := fun j b x => by
    simp [mulC1, G.u_eq, G.grad_eq]
  have eq := real_eq G _ vψ vg
  have hEW : E1 C a * ∫ x, η x * η x * G.φ x * G.φ x = E1 C a * W := by
    rw [hW]
    congr 1
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [hEW] at eq
  -- the kinetic part
  have kin : ∀ j b, 3 / 4 * g j b - 4 * h j b
      ≤ ∫ x, (η x * η x * G.dφ j b x + 2 * (η x * rd η j b x) * G.φ x) * G.dφ j b x := by
    intro j b
    have i1 := (hg j b).integrable_sq
    have i2 := (hh j b).integrable_sq
    have i3 : Integrable fun x => (η x * G.dφ j b x) * (rd η j b x * G.φ x) :=
      (hg j b).integrable_mul (hh j b)
    have e : ∫ x, (η x * η x * G.dφ j b x + 2 * (η x * rd η j b x) * G.φ x) * G.dφ j b x
        = ∫ x, ((η x * G.dφ j b x) ^ 2 + 2 * ((η x * G.dφ j b x) * (rd η j b x * G.φ x))) :=
      integral_congr_ae (.of_forall fun x => by ring)
    rw [e]
    simp only [hgdef, hhdef]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    refine integral_mono ((i1.const_mul _).sub (i2.const_mul _)) (i1.add (i3.const_mul 2))
      fun x => ?_
    simp only []
    nlinarith [sq_nonneg (η x * G.dφ j b x / 2 + 2 * (rd η j b x * G.φ x))]
  -- the attraction
  have coul : ∀ (j : Fin n) (c : E3),
      Integrable (fun x : Pos n => (η x * G.φ x) ^ 2 / ‖x j - c‖) ∧
      ∫ x, (η x * G.φ x) ^ 2 / ‖x j - c‖
        ≤ (∑ b, (g j b + h j b)) / (8 * n) + 4 * n * W := by
    intro j c
    have key := coulomb_le_of_hasWeakPartial (mulC1 hη G.u).ψ (fun b => (mulC1 hη G.u).grad j b) j
      (mulC1 hη G.u).ψ_memLp (fun b => (mulC1 hη G.u).grad_memLp j b)
      (fun b => (mulC1 hη G.u).weak j b) c
    have e1 : ∀ x, ‖(mulC1 hη G.u).ψ x‖ ^ 2 = (η x * G.φ x) ^ 2 := fun x => by
      rw [wψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e2 : ∀ b x, ‖(mulC1 hη G.u).grad j b x‖ ^ 2
        = (η x * G.dφ j b x + rd η j b x * G.φ x) ^ 2 := fun b x => by
      rw [wg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [e1, e2] at key
    refine ⟨key.1, key.2.trans ?_⟩
    have s : ∑ b, ∫ x, (η x * G.dφ j b x + rd η j b x * G.φ x) ^ 2
        ≤ 2 * ∑ b, (g j b + h j b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have i1 := (hg j b).integrable_sq
      have i2 := (hh j b).integrable_sq
      simp only [hgdef, hhdef]
      rw [← integral_add i1 i2, ← integral_const_mul]
      refine integral_mono ((hg j b).add (hh j b)).integrable_sq ((i1.add i2).const_mul _)
        fun x => ?_
      simp only []
      nlinarith [sq_nonneg (η x * G.dφ j b x - rd η j b x * G.φ x)]
    have hS : 0 ≤ ∑ b, (g j b + h j b) := Finset.sum_nonneg fun b _ =>
      add_nonneg (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt s) (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul hW0]
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (div_nonneg hS (by positivity)) (by positivity), ?_⟩
    have e : ((∑ b, (g j b + h j b)) / (8 * n) + 4 * n * W) ^ 2
        = ((∑ b, (g j b + h j b)) / (8 * n) - 4 * n * W) ^ 2
          + W * (2 * ∑ b, (g j b + h j b)) := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have pot : -(∑ j : Fin n, ∑ c ∈ Finset.univ.image C, ∫ x, (η x * G.φ x) ^ 2 / ‖x j - c‖)
      ≤ ∫ x, pot1 C a x * (η x * η x * G.φ x * G.φ x) := by
    have i1 := integrable_pot1_mul G _ vψ
    have i2 : Integrable fun x : Pos n =>
        ∑ j : Fin n, ∑ c ∈ Finset.univ.image C, (η x * G.φ x) ^ 2 / ‖x j - c‖ :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun c _ => (coul j c).1
    have e : ∑ j : Fin n, ∑ c ∈ Finset.univ.image C, ∫ x, (η x * G.φ x) ^ 2 / ‖x j - c‖
        = ∫ x, ∑ j : Fin n, ∑ c ∈ Finset.univ.image C, (η x * G.φ x) ^ 2 / ‖x j - c‖ := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun c _ => (coul j c).1]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun c _ => (coul j c).1).symm
    rw [e, ← integral_neg]
    refine integral_mono i2.neg i1 fun x => ?_
    have low : -(∑ j : Fin n, ∑ c ∈ Finset.univ.image C, 1 / ‖x j - c‖) ≤ pot1 C a x := by
      have r : 0 ≤ ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ :=
        Finset.sum_nonneg fun _ _ => by positivity
      have cst : (0 : ℝ) ≤ n * (n - 1) / (2 * a) := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      have p0 : 0 ≤ pen C a x := by
        unfold pen
        split_ifs <;> norm_num
      simp only [pot1, Exchange.pot, labPot]
      linarith
    have s : ∑ j : Fin n, ∑ c ∈ Finset.univ.image C, (η x * G.φ x) ^ 2 / ‖x j - c‖
        = (∑ j : Fin n, ∑ c ∈ Finset.univ.image C, 1 / ‖x j - c‖) * (η x * G.φ x) ^ 2 := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
    have := mul_le_mul_of_nonneg_right low (sq_nonneg (η x * G.φ x))
    simp only [s]
    calc _ = -(∑ j : Fin n, ∑ c ∈ Finset.univ.image C, 1 / ‖x j - c‖)
          * (η x * G.φ x) ^ 2 := by ring
      _ ≤ pot1 C a x * (η x * G.φ x) ^ 2 := this
      _ = _ := by ring
  -- assembly
  set Sg : ℝ := ∑ j, ∑ b, g j b with hSg
  set Sh : ℝ := ∑ j, ∑ b, h j b with hSh
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have kin' : 3 / 4 * Sg - 4 * Sh ≤ ∑ j, ∑ b,
      ∫ x, (η x * η x * G.dφ j b x + 2 * (η x * rd η j b x) * G.φ x) * G.dφ j b x := by
    simp only [hSg, hSh, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => kin j b
  have pot' : ∑ j : Fin n, ∑ c ∈ Finset.univ.image C, ∫ x, (η x * G.φ x) ^ 2 / ‖x j - c‖
      ≤ (Sg + Sh) / 8 + 4 * n ^ 3 * W := by
    have hj : ∀ j : Fin n, ∑ c ∈ Finset.univ.image C, ∫ x, (η x * G.φ x) ^ 2 / ‖x j - c‖
        ≤ (∑ b, (g j b + h j b)) / 8 + 4 * n ^ 2 * W := by
      intro j
      refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => (coul j c).2).trans ?_
      have hc : ((Finset.univ.image C).card : ℝ) ≤ n := by
        have h := Finset.card_image_le (s := Finset.univ) (f := C)
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact_mod_cast h
      have h0 : 0 ≤ (∑ b, (g j b + h j b)) / (8 * n) + 4 * n * W := by
        refine add_nonneg (div_nonneg (Finset.sum_nonneg fun b _ => add_nonneg
          (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _))
          (by positivity)) (by positivity)
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc h0).trans (le_of_eq ?_)
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hSg, hSh, ← Finset.sum_add_distrib]
    simp only [Finset.sum_add_distrib]
    ring
  have hEn : E1 C a * W ≤ n * W :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans hE) hW0
  have hSh0 : 0 ≤ Sh := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
    integral_nonneg fun x => sq_nonneg _
  change Sg ≤ 9 * Sh + (4 * n + 16 * n ^ 3) * W
  linarith

/-! ### Caccioppoli -/

/-- Caccioppoli's inequality with the weight `ω`. -/
theorem caccio (n : ℕ) : ∃ A : ℝ, ∀ a : ℝ, 1 ≤ a → ∀ C : Fin n → E3, Equi a C →
    |E1 C a| ≤ n → ∀ (G : Ground C a) (p q : Fin n) (θ θ₁ : Pos n → ℝ), ContDiff ℝ 1 θ →
    Continuous θ₁ → (∀ x, ‖fderiv ℝ θ x‖ ≤ θ₁ x) → (∃ M, ∀ x, |θ x| ≤ M ∧ θ₁ x ≤ M) →
    Integrable (fun x => θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2) ∧
    ∫ x, θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2
      ≤ A * ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2 := by
  refine ⟨Real.exp 2 * Real.exp 2 * (220 * n + 16 * n ^ 3), ?_⟩
  intro a ha C _ hE G p q θ θ₁ hθ hθ₁ hder ⟨M, hM⟩
  have hn : 0 < n := Fin.pos p
  have hθ₁0 : ∀ x, 0 ≤ θ₁ x := fun x => (norm_nonneg _).trans (hder x)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  have hθc : Continuous θ := hθ.continuous
  have hL := contDiff_lw C p q
  have hLc : Continuous (lw C p q) := hL.continuous
  have hdθ := hθ.differentiable one_ne_zero
  have hdL := hL.differentiable one_ne_zero
  set B : ℝ := 2 * ‖C p - C q‖ + 2 with hB
  set η : Pos n → ℝ := fun x => θ x * Real.exp (lw C p q x / 2) with hηdef
  have hrd : ∀ j b x, rd η j b x
      = Real.exp (lw C p q x / 2) * (rd θ j b x + θ x * rd (lw C p q) j b x / 2) := by
    intro j b x
    have h1 : HasFDerivAt (fun x => Real.exp (lw C p q x / 2))
        (Real.exp (lw C p q x / 2) • ((1 / 2 : ℝ) • fderiv ℝ (lw C p q) x)) x := by
      have h := (((hdL x).hasFDerivAt).const_mul (1 / 2 : ℝ)).exp
      have e : ∀ y : Pos n, 1 / 2 * lw C p q y = lw C p q y / 2 := fun y => by ring
      simpa only [e] using h
    have h2 := (hdθ x).hasFDerivAt.mul h1
    have h3 : HasFDerivAt η _ x := h2
    rw [rd, h3.fderiv]
    simp only [rd, add_apply, smul_apply, smul_eq_mul]
    ring
  have hθrd : ∀ j b x, |rd θ j b x| ≤ θ₁ x := by
    intro j b x
    have h := (fderiv ℝ θ x).le_opNorm (Pi.single j (EuclideanSpace.single b (1 : ℝ)))
    have e : ‖(Pi.single j (EuclideanSpace.single b (1 : ℝ)) : Pos n)‖ = 1 := by
      simp [Pi.norm_single]
    rw [e, mul_one, Real.norm_eq_abs] at h
    exact h.trans (hder x)
  have hinner : ∀ j b x, |rd θ j b x + θ x * rd (lw C p q) j b x / 2| ≤ θ₁ x + 2 * |θ x| := by
    intro j b x
    refine (abs_add_le _ _).trans (add_le_add (hθrd j b x) ?_)
    rw [abs_div, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left (abs_rd_lw C p q j b x) (abs_nonneg (θ x))
    linarith
  have hexp : ∀ x, Real.exp (lw C p q x / 2) ≤ Real.exp (B / 2) := fun x =>
    Real.exp_le_exp.2 (by linarith [(omg_bounds C p q x).2.2.2])
  have hη : IsC1Mult η := by
    refine ⟨hθ.mul (Real.contDiff_exp.comp (hL.div_const 2)), ⟨M * Real.exp (B / 2), fun x => ?_⟩,
      ⟨Real.exp (B / 2) * (M + 2 * M), fun j b x => ?_⟩⟩
    · rw [hηdef]
      simp only []
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul (hM x).1 (hexp x) (Real.exp_nonneg _) hM0
    · rw [hrd, abs_mul, Real.abs_exp]
      refine mul_le_mul (hexp x) ((hinner j b x).trans ?_) (abs_nonneg _) (Real.exp_nonneg _)
      linarith [(hM x).1, (hM x).2]
  have main := energy_bound G hn hE (zero_le_one.trans ha) hη
  have hsq : ∀ x, Real.exp (lw C p q x / 2) ^ 2 = Real.exp (lw C p q x) := fun x => by
    rw [sq, ← Real.exp_add, add_halves]
  -- integrability
  have hφ2 : Integrable fun x => G.φ x ^ 2 := (memLp_phi G).integrable_sq
  have hbd : ∀ m : Pos n → ℝ, Continuous m → (∀ x, 0 ≤ m x) → (∃ K, ∀ x, m x ≤ K) →
      ∀ f : Pos n → ℝ, Integrable f → Integrable fun x => m x * f x := by
    intro m hm h0 ⟨K, hK⟩ f hf
    refine hf.bdd_mul (c := K) hm.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact hK x
  have hθ2 : ∀ x, θ x ^ 2 ≤ M ^ 2 := fun x => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x).1 2
  have hθ12 : ∀ x, θ₁ x ^ 2 ≤ M ^ 2 := fun x => pow_le_pow_left₀ (hθ₁0 x) (hM x).2 2
  have homg : ∀ x, 0 ≤ omg C p q x := fun x => Real.exp_nonneg _
  have homgc := continuous_omg C p q
  have expL : ∀ x, Real.exp (lw C p q x) ≤ Real.exp B := fun x =>
    Real.exp_le_exp.2 (omg_bounds C p q x).2.2.2
  set m : Pos n → ℝ := fun x => (θ x ^ 2 + θ₁ x ^ 2) * Real.exp (lw C p q x) with hmdef
  have hQ : Integrable fun x => m x * G.φ x ^ 2 := by
    refine hbd m (((hθc.pow 2).add (hθ₁.pow 2)).mul (Real.continuous_exp.comp hLc))
      (fun x => by positivity) ⟨(M ^ 2 + M ^ 2) * Real.exp B, fun x => ?_⟩ _ hφ2
    exact mul_le_mul (add_le_add (hθ2 x) (hθ12 x)) (expL x) (Real.exp_nonneg _) (by positivity)
  have hR : Integrable fun x => (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2 := by
    refine hbd (fun x => (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x)
      (((hθc.pow 2).add (hθ₁.pow 2)).mul homgc)
      (fun x => mul_nonneg (by positivity) (homg x))
      ⟨(M ^ 2 + M ^ 2) * Real.exp (2 * ‖C p - C q‖), fun x => ?_⟩ _ hφ2
    exact mul_le_mul (add_le_add (hθ2 x) (hθ12 x)) (omg_bounds C p q x).2.2.1 (homg x)
      (by positivity)
  have hg : ∀ j b, Integrable fun x => (η x * G.dφ j b x) ^ 2 := by
    intro j b
    have e : ∀ x, (η x * G.dφ j b x) ^ 2
        = (θ x ^ 2 * Real.exp (lw C p q x)) * G.dφ j b x ^ 2 := fun x => by
      rw [← hsq, hηdef]
      ring
    simp only [e]
    refine hbd (fun x => θ x ^ 2 * Real.exp (lw C p q x))
      ((hθc.pow 2).mul (Real.continuous_exp.comp hLc)) (fun x => by positivity)
      ⟨M ^ 2 * Real.exp B, fun x => ?_⟩ _ (memLp_dphi G j b).integrable_sq
    exact mul_le_mul (hθ2 x) (expL x) (Real.exp_nonneg _) (by positivity)
  have hL1 : Integrable fun x => θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2 := by
    refine hbd (fun x => θ x ^ 2 * omg C p q x) ((hθc.pow 2).mul homgc)
      (fun x => mul_nonneg (sq_nonneg _) (homg x))
      ⟨M ^ 2 * Real.exp (2 * ‖C p - C q‖), fun x => ?_⟩ _
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ =>
        (memLp_dphi G j b).integrable_sq)
    exact mul_le_mul (hθ2 x) (omg_bounds C p q x).2.2.1 (homg x) (by positivity)
  refine ⟨hL1, ?_⟩
  set Q : ℝ := ∫ x, m x * G.φ x ^ 2 with hQdef
  have hW : ∫ x, (η x * G.φ x) ^ 2 ≤ Q := by
    refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) hQ (.of_forall fun x => ?_)
    have e : (η x * G.φ x) ^ 2 = (θ x ^ 2 * Real.exp (lw C p q x)) * G.φ x ^ 2 := by
      rw [← hsq, hηdef]
      ring
    simp only [e, hmdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_nonneg _)) (sq_nonneg _)
  have hH : ∑ j, ∑ b, ∫ x, (rd η j b x * G.φ x) ^ 2 ≤ 24 * n * Q := by
    have h1 : ∀ j b, ∫ x, (rd η j b x * G.φ x) ^ 2 ≤ 8 * Q := by
      intro j b
      rw [hQdef, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) (hQ.const_mul _)
        (.of_forall fun x => ?_)
      have h2 : (rd θ j b x + θ x * rd (lw C p q) j b x / 2) ^ 2
          ≤ 8 * (θ x ^ 2 + θ₁ x ^ 2) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hinner j b x) 2).trans ?_
        rw [← sq_abs (θ x)]
        nlinarith [sq_nonneg (2 * θ₁ x - |θ x|), sq_nonneg (θ₁ x), sq_nonneg |θ x|]
      have e : (rd η j b x * G.φ x) ^ 2 = (rd θ j b x + θ x * rd (lw C p q) j b x / 2) ^ 2
          * (Real.exp (lw C p q x) * G.φ x ^ 2) := by
        rw [hrd, ← hsq]
        ring
      simp only [e, hmdef]
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => h1 j b).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hQR : Q ≤ Real.exp 2 * ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2 := by
    rw [hQdef, ← integral_const_mul]
    refine integral_mono hQ (hR.const_mul _) fun x => ?_
    simp only [hmdef]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (omg_bounds C p q x).2.1
      (by positivity)) (sq_nonneg _)).trans (le_of_eq (by ring))
  have hLG : ∫ x, θ x ^ 2 * omg C p q x * ∑ j, ∑ b, G.dφ j b x ^ 2
      ≤ Real.exp 2 * ∑ j, ∑ b, ∫ x, (η x * G.dφ j b x) ^ 2 := by
    have e : ∑ j, ∑ b, ∫ x, (η x * G.dφ j b x) ^ 2
        = ∫ x, ∑ j, ∑ b, (η x * G.dφ j b x) ^ 2 := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => hg j b]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun b _ => hg j b).symm
    rw [e, ← integral_const_mul]
    refine integral_mono hL1 ((integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun b _ => hg j b).const_mul _) fun x => ?_
    have e' : ∑ j, ∑ b, (η x * G.dφ j b x) ^ 2
        = (θ x ^ 2 * Real.exp (lw C p q x)) * ∑ j, ∑ b, G.dφ j b x ^ 2 := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← hsq, hηdef]
      ring
    simp only [e']
    have h0 : 0 ≤ ∑ j, ∑ b, G.dφ j b x ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (omg_bounds C p q x).1
      (sq_nonneg _)) h0).trans (le_of_eq (by ring))
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => mul_nonneg
    (mul_nonneg (by positivity) (Real.exp_nonneg _)) (sq_nonneg _)
  have hSg : ∑ j, ∑ b, ∫ x, (η x * G.dφ j b x) ^ 2 ≤ (220 * n + 16 * n ^ 3) * Q := by
    have h1 := mul_le_mul_of_nonneg_left hW
      (show (0 : ℝ) ≤ 4 * n + 16 * n ^ 3 by positivity)
    linarith
  calc _ ≤ Real.exp 2 * ∑ j, ∑ b, ∫ x, (η x * G.dφ j b x) ^ 2 := hLG
    _ ≤ Real.exp 2 * ((220 * n + 16 * n ^ 3) * (Real.exp 2
        * ∫ x, (θ x ^ 2 + θ₁ x ^ 2) * omg C p q x * G.φ x ^ 2)) :=
      mul_le_mul_of_nonneg_left (hSg.trans (mul_le_mul_of_nonneg_left hQR (by positivity)))
        (Real.exp_nonneg _)
    _ = _ := by ring

end Results.Exchange.Flux
