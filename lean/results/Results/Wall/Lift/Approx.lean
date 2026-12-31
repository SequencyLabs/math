import Results.Wall.Defs

/-! Package A38: test functions, antisymmetric in the spectators, are dense in `H¹`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open D69N (E3 Pos Spin HasWeakPartial partialDeriv IsTestFunction cutoff mollify)

noncomputable section

namespace Results.Wall.LiftAux

variable {r n m : ℕ}

/-- A function of `H¹` is approximated by test functions, with all first derivatives. -/
theorem exists_test_near (u : H1Fun m) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : Pos m → ℂ, IsTestFunction φ ∧ eLpNorm (φ - u.u) 2 volume ≤ ε ∧
      ∀ j a, eLpNorm (partialDeriv φ j a - u.d j a) 2 volume ≤ ε := by
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  have h4 : ε / 2 / 2 ≠ 0 := (ENNReal.half_pos h2).ne'
  have p2 : (0 : ℝ≥0∞) < ε / 2 := pos_iff_ne_zero.2 h2
  have p4 : (0 : ℝ≥0∞) < ε / 2 / 2 := pos_iff_ne_zero.2 h4
  -- cut off
  have e1 := (D69N.tendsto_eLpNorm_cutoff_mul_sub u.u_memLp).eventually_le_const p2
  have e2 : ∀ᶠ k : ℕ in atTop, ∀ j a,
      eLpNorm (fun x => (cutoff m ((k : ℝ) + 1) x : ℂ) * u.d j a x - u.d j a x) 2 volume
        ≤ ε / 2 / 2 := by
    simp only [eventually_all]
    exact fun j a => (D69N.tendsto_eLpNorm_cutoff_mul_sub (u.d_memLp j a)).eventually_le_const p4
  have e3 : ∀ᶠ k : ℕ in atTop, ∀ j a,
      eLpNorm (fun x => partialDeriv (fun x => (cutoff m ((k : ℝ) + 1) x : ℂ)) j a x * u.u x) 2
        volume ≤ ε / 2 / 2 := by
    simp only [eventually_all]
    exact fun j a => (D69N.tendsto_eLpNorm_cutoff_deriv_mul u.u_memLp j a).eventually_le_const p4
  obtain ⟨k, k1, k2, k3⟩ := (e1.and (e2.and e3)).exists
  set χ : Pos m → ℂ := fun x => (cutoff m ((k : ℝ) + 1) x : ℂ) with hχ
  have hR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hχs : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (D69N.cutoff_contDiff m hR)
  have hχc : HasCompactSupport χ :=
    (D69N.cutoff_hasCompactSupport m hR).comp_left Complex.ofReal_zero
  set v : Pos m → ℂ := fun x => χ x * u.u x with hv
  set w : Fin m → Fin 3 → Pos m → ℂ :=
    fun j a x => χ x * u.d j a x + partialDeriv χ j a x * u.u x with hw
  have hvL : MemLp v 2 volume := by
    have : MemLp χ ∞ volume := hχs.continuous.memLp_of_hasCompactSupport hχc
    exact this.mul u.u_memLp
  have hwL : ∀ j a, MemLp (w j a) 2 volume := fun j a => by
    have h0 : MemLp χ ∞ volume := hχs.continuous.memLp_of_hasCompactSupport hχc
    have h1 : MemLp (partialDeriv χ j a) ∞ volume := by
      refine Continuous.memLp_of_hasCompactSupport ?_ ?_
      · exact (hχs.continuous_fderiv (by simp)).clm_apply continuous_const
      · exact hχc.fderiv_apply (𝕜 := ℝ) (Pi.single j (EuclideanSpace.single a (1 : ℝ)))
    exact (h0.mul (u.d_memLp j a)).add (h1.mul u.u_memLp)
  have hvc : HasCompactSupport v := hχc.mul_right
  have hvi : LocallyIntegrable v volume := hvL.locallyIntegrable one_le_two
  have hweak : ∀ j a, HasWeakPartial v (w j a) j a := fun j a =>
    D69N.HasWeakPartial.smooth_mul χ hχs (u.u_memLp.locallyIntegrable one_le_two)
      ((u.d_memLp j a).locallyIntegrable one_le_two) (u.weak j a)
  -- mollify
  have f1 := (D69N.tendsto_eLpNorm_mollify_sub hvL).eventually_le_const p2
  have f2 : ∀ᶠ i : ℕ in atTop, ∀ j a,
      eLpNorm (mollify i (w j a) - w j a) 2 volume ≤ ε / 2 := by
    simp only [eventually_all]
    exact fun j a => (D69N.tendsto_eLpNorm_mollify_sub (hwL j a)).eventually_le_const p2
  obtain ⟨i, i1, i2⟩ := (f1.and f2).exists
  have hφ : IsTestFunction (mollify i v) := D69N.isTestFunction_mollify i hvi hvc
  have hm : ∀ (g : Pos m → ℂ), MemLp g 2 volume → MemLp (mollify i g) 2 volume :=
    fun g hg => D69N.mollify_memLp i hg
  refine ⟨mollify i v, hφ, ?_, fun j a => ?_⟩
  · have e : mollify i v - u.u = (mollify i v - v) + (v - u.u) := by abel
    rw [e, ← ENNReal.add_halves ε]
    refine (eLpNorm_add_le one_le_two).trans ?_
    exact add_le_add i1 k1
  · rw [D69N.partialDeriv_mollify_of_hasWeakPartial i hvi (hweak j a)]
    have e : mollify i (w j a) - u.d j a
        = (mollify i (w j a) - w j a) + (w j a - u.d j a) := by abel
    rw [e, ← ENNReal.add_halves ε]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine add_le_add (i2 j a) ?_
    have e' : w j a - u.d j a = (fun x => χ x * u.d j a x - u.d j a x)
        + fun x => partialDeriv χ j a x * u.u x := by
      funext x
      simp only [hw, Pi.sub_apply, Pi.add_apply]
      ring
    rw [e', ← ENNReal.add_halves (ε / 2)]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (k2 j a) (k3 j a))

/-! ### Antisymmetrisation in the spectators -/

/-- `liftP π` as a permutation of all indices. -/
def liftE (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) where
  toFun := liftP π
  invFun := liftP π.symm
  left_inv i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rfl
    · rfl
    · simp [liftP]
  right_inv i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rfl
    · rfl
    · simp [liftP]

/-- `liftE π` is `liftP π`. -/
theorem coe_liftE (π : Equiv.Perm (Fin n)) : ⇑(liftE π) = liftP π := rfl

/-- `liftP` is multiplicative. -/
theorem liftP_mul (σ π : Equiv.Perm (Fin n)) : liftP (σ * π) = liftP σ ∘ liftP π := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rfl
  · rfl
  · simp [liftP]

/-- The signs `±1` as complex numbers. -/
def sg (π : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

/-- The sign is multiplicative. -/
theorem sg_mul (σ π : Equiv.Perm (Fin n)) : sg (σ * π) = sg σ * sg π := by
  simp [sg]

/-- The sign squares to one. -/
theorem sg_sq (π : Equiv.Perm (Fin n)) : sg π * sg π = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [sg, h]

/-- The sign has norm one. -/
theorem norm_sg (π : Equiv.Perm (Fin n)) : ‖sg π‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [sg, h]

/-- The average over the spectator permutations, with signs. -/
def asym (f : Lab r n → Pos (n + 2) → ℂ) (l : Lab r n) : Pos (n + 2) → ℂ := fun z =>
  (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), sg π * f (l.1, l.2 ∘ liftP π) (z ∘ liftP π)

/-- The average is antisymmetric everywhere. -/
theorem asym_anti (f : Lab r n → Pos (n + 2) → ℂ) (σ : Equiv.Perm (Fin n)) (a : Fin r)
    (s : Spin (n + 2)) (z : Pos (n + 2)) :
    asym f (a, s ∘ liftP σ) (z ∘ liftP σ) = sg σ * asym f (a, s) z := by
  unfold asym
  rw [mul_left_comm, Finset.mul_sum (s := Finset.univ) (a := sg σ)]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  change sg π * f (a, (s ∘ liftP σ) ∘ liftP π) ((z ∘ liftP σ) ∘ liftP π)
    = sg σ * (sg (σ * π) * f (a, s ∘ liftP (σ * π)) (z ∘ liftP (σ * π)))
  rw [liftP_mul, sg_mul, ← mul_assoc, ← mul_assoc, sg_sq, one_mul]
  rfl

/-- The average of an antisymmetric family is the family. -/
theorem asym_eq_self {f : Lab r n → Pos (n + 2) → ℂ} (hf : TailAnti f) (l : Lab r n) :
    asym f l =ᵐ[volume] f l := by
  have h : ∀ᵐ z, ∀ π : Equiv.Perm (Fin n),
      f (l.1, l.2 ∘ liftP π) (z ∘ liftP π) = sg π * f l z := by
    rw [ae_all_iff]
    exact fun π => hf π l.1 l.2
  filter_upwards [h] with z hz
  have e : ∀ π : Equiv.Perm (Fin n),
      sg π * f (l.1, l.2 ∘ liftP π) (z ∘ liftP π) = f l z := fun π => by
    rw [hz π, ← mul_assoc, sg_sq, one_mul]
  simp only [asym, e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_mul]

/-- The average of test functions is a test function. -/
theorem isTest_asym {f : Lab r n → Pos (n + 2) → ℂ} (hf : ∀ l, IsTestFunction (f l))
    (l : Lab r n) : IsTestFunction (asym f l) := by
  have h : ∀ π : Equiv.Perm (Fin n),
      IsTestFunction fun z => sg π * f (l.1, l.2 ∘ liftP π) (z ∘ liftP π) := fun π => by
    have h1 := (hf (l.1, l.2 ∘ liftP π)).comp_perm (liftE π)
    exact ⟨contDiff_const.mul h1.1, h1.2.mul_left⟩
  have hs : ∀ s : Finset (Equiv.Perm (Fin n)),
      IsTestFunction fun z => ∑ π ∈ s, sg π * f (l.1, l.2 ∘ liftP π) (z ∘ liftP π) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
    | insert π s hπ ih =>
      simp only [Finset.sum_insert hπ]
      exact ⟨(h π).1.add ih.1, (h π).2.add ih.2⟩
  exact ⟨contDiff_const.mul (hs _).1, (hs _).2.mul_left⟩

/-- The average of the derivatives. -/
def dsym (d : Fin (n + 2) → Fin 3 → Lab r n → Pos (n + 2) → ℂ) (j : Fin (n + 2)) (a : Fin 3)
    (l : Lab r n) : Pos (n + 2) → ℂ := fun z =>
  (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    sg π * d ((liftE π).symm j) a (l.1, l.2 ∘ liftP π) (z ∘ liftP π)

/-- The derivative of an average. -/
theorem partialDeriv_asym {f : Lab r n → Pos (n + 2) → ℂ} (hf : ∀ l, IsTestFunction (f l))
    (l : Lab r n) (j : Fin (n + 2)) (a : Fin 3) :
    partialDeriv (asym f l) j a = dsym (fun j a l => partialDeriv (f l) j a) j a l := by
  funext z
  have hd : ∀ π : Equiv.Perm (Fin n), Differentiable ℝ
      fun z : Pos (n + 2) => f (l.1, l.2 ∘ liftP π) (z ∘ liftP π) := fun π =>
    ((hf (l.1, l.2 ∘ liftP π)).comp_perm (liftE π)).1.differentiable (by simp)
  have h1 : ∀ π : Equiv.Perm (Fin n), HasFDerivAt
      (fun z : Pos (n + 2) => sg π * f (l.1, l.2 ∘ liftP π) (z ∘ liftP π))
      (sg π • fderiv ℝ (fun z => f (l.1, l.2 ∘ liftP π) (z ∘ liftP π)) z) z := fun π =>
    (hd π z).hasFDerivAt.const_mul (sg π)
  have h2 := (HasFDerivAt.fun_sum (u := Finset.univ) fun π _ => h1 π).const_mul
    ((n.factorial : ℂ)⁻¹)
  have h3 : fderiv ℝ (asym f l) z = _ := h2.fderiv
  rw [partialDeriv, h3]
  simp only [dsym, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  have h4 := D69N.partialDeriv_comp_perm (ψ := f (l.1, l.2 ∘ liftP π)) (liftE π) z
    ((hf _).1.differentiable (by simp) _) ((liftE π).symm j) a
  rw [Equiv.apply_symm_apply] at h4
  exact h4

/-- Composition with a permutation keeps the `L²` seminorm. -/
theorem eLpNorm_comp_liftP {g : Pos (n + 2) → ℂ} (hg : AEStronglyMeasurable g volume)
    (π : Equiv.Perm (Fin n)) :
    eLpNorm (fun z => g (z ∘ liftP π)) 2 volume = eLpNorm g 2 volume :=
  eLpNorm_comp_measurePreserving hg (D69N.measurePreserving_comp_perm (liftE π))

/-- A measurable function stays measurable after a permutation. -/
theorem aesm_comp_liftP {g : Pos (n + 2) → ℂ} (hg : AEStronglyMeasurable g volume)
    (π : Equiv.Perm (Fin n)) : AEStronglyMeasurable (fun z => g (z ∘ liftP π)) volume :=
  hg.comp_measurePreserving (D69N.measurePreserving_comp_perm (liftE π))

/-- A signed average of permuted functions tends to zero if the functions do. -/
theorem tendsto_avg (g : ℕ → Equiv.Perm (Fin n) → Pos (n + 2) → ℂ)
    (hg : ∀ k π, AEStronglyMeasurable (g k π) volume)
    (h : ∀ π, Tendsto (fun k => eLpNorm (g k π) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun z => (n.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), sg π * g k π (z ∘ liftP π)) 2 volume) atTop (𝓝 0) := by
  have hb : ∀ k, eLpNorm (fun z => (n.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), sg π * g k π (z ∘ liftP π)) 2 volume
        ≤ ‖(n.factorial : ℂ)⁻¹‖ₑ * ∑ π : Equiv.Perm (Fin n), eLpNorm (g k π) 2 volume := by
    intro k
    have e : (fun z => (n.factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), sg π * g k π (z ∘ liftP π))
        = (n.factorial : ℂ)⁻¹ •
          ∑ π : Equiv.Perm (Fin n), (fun z => sg π * g k π (z ∘ liftP π)) := by
      funext z
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [e, eLpNorm_const_smul]
    refine mul_le_mul_right ((eLpNorm_sum_le one_le_two).trans
      (Finset.sum_le_sum fun π _ => ?_)) _
    · rw [show (fun z => sg π * g k π (z ∘ liftP π)) = sg π • fun z => g k π (z ∘ liftP π)
        from rfl, eLpNorm_const_smul, ← ofReal_norm, norm_sg, ENNReal.ofReal_one, one_mul,
        eLpNorm_comp_liftP (hg k π)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
  have h0 := tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n))) fun π _ => h π
  rw [Finset.sum_const_zero] at h0
  have h1 := ENNReal.Tendsto.const_mul (a := ‖(n.factorial : ℂ)⁻¹‖ₑ) h0 (Or.inr eNorm_ne_top)
  rwa [mul_zero] at h1

/-- The weak derivatives of an antisymmetric family are permuted with the family. -/
theorem dsym_eq_self (u : Lab r n → H1Fun (n + 2)) (hu : TailAnti fun l => (u l).u)
    (j : Fin (n + 2)) (a : Fin 3) (l : Lab r n) :
    dsym (fun j a l => (u l).d j a) j a l =ᵐ[volume] (u l).d j a := by
  set t : Equiv.Perm (Fin n) → Pos (n + 2) → ℂ := fun π z =>
    sg π * (u (l.1, l.2 ∘ liftP π)).u (z ∘ liftP π) with ht
  set t' : Equiv.Perm (Fin n) → Pos (n + 2) → ℂ := fun π z =>
    sg π * (u (l.1, l.2 ∘ liftP π)).d ((liftE π).symm j) a (z ∘ liftP π) with ht'
  have hL : ∀ π, MemLp (t π) 2 volume := fun π =>
    ((u _).u_memLp.comp_measurePreserving
      (D69N.measurePreserving_comp_perm (liftE π))).const_mul _
  have hL' : ∀ π, MemLp (t' π) 2 volume := fun π =>
    (((u _).d_memLp _ a).comp_measurePreserving
      (D69N.measurePreserving_comp_perm (liftE π))).const_mul _
  have hw : ∀ π, HasWeakPartial (t π) (t' π) j a := fun π =>
    (((u (l.1, l.2 ∘ liftP π)).weak ((liftE π).symm j) a).comp_perm_symm (liftE π)).const_mul _
  have hs : ∀ s : Finset (Equiv.Perm (Fin n)),
      HasWeakPartial (fun z => ∑ π ∈ s, t π z) (fun z => ∑ π ∈ s, t' π z) j a
        ∧ MemLp (fun z => ∑ π ∈ s, t π z) 2 volume
        ∧ MemLp (fun z => ∑ π ∈ s, t' π z) 2 volume := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨fun φ _ => by simp, MemLp.zero, MemLp.zero⟩
    | insert π s hπ ih =>
      simp only [Finset.sum_insert hπ]
      refine ⟨D69N.HasWeakPartial.add ?_ ?_ ?_ ?_ (hw π) ih.1, (hL π).add ih.2.1,
        (hL' π).add ih.2.2⟩
      · exact (hL π).locallyIntegrable one_le_two
      · exact (hL' π).locallyIntegrable one_le_two
      · exact ih.2.1.locallyIntegrable one_le_two
      · exact ih.2.2.locallyIntegrable one_le_two
  have h1 := (hs Finset.univ).1.const_mul (n.factorial : ℂ)⁻¹
  have h2 : HasWeakPartial (u l).u (dsym (fun j a l => (u l).d j a) j a l) j a := by
    intro φ hφ
    have h3 := h1 φ hφ
    have e : ∫ x, (u l).u x * partialDeriv φ j a x
        = ∫ x, ((n.factorial : ℂ)⁻¹ * ∑ π, t π x) * partialDeriv φ j a x := by
      refine integral_congr_ae ?_
      filter_upwards [asym_eq_self hu l] with x hx
      rw [← hx]
      rfl
    rw [e]
    exact h3
  refine D69N.HasWeakPartial.ae_eq h2 ((u l).weak j a) ?_ ?_
  · exact (MemLp.const_mul (hs Finset.univ).2.2 _).locallyIntegrable one_le_two
  · exact ((u l).d_memLp j a).locallyIntegrable one_le_two

/-- An antisymmetric `H¹` family is approximated by antisymmetric test functions. -/
theorem exists_approx (u : Lab r n → H1Fun (n + 2)) (hu : TailAnti fun l => (u l).u) :
    ∃ φ : ℕ → Lab r n → Pos (n + 2) → ℂ,
      (∀ k l, IsTestFunction (φ k l)) ∧ (∀ k, TailAnti (φ k)) ∧
      (∀ l, Tendsto (fun k => eLpNorm (φ k l - (u l).u) 2 volume) atTop (𝓝 0)) ∧
      ∀ j a l, Tendsto (fun k => eLpNorm (partialDeriv (φ k l) j a - (u l).d j a) 2 volume)
        atTop (𝓝 0) := by
  have hex : ∀ (k : ℕ) (l : Lab r n), ∃ ψ : Pos (n + 2) → ℂ, IsTestFunction ψ ∧
      eLpNorm (ψ - (u l).u) 2 volume ≤ (k : ℝ≥0∞)⁻¹ ∧
      ∀ j a, eLpNorm (partialDeriv ψ j a - (u l).d j a) 2 volume ≤ (k : ℝ≥0∞)⁻¹ :=
    fun k l => exists_test_near (u l) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  choose ψ h1 h2 h3 using hex
  have lim : ∀ g : ℕ → ℝ≥0∞, (∀ k, g k ≤ (k : ℝ≥0∞)⁻¹) → Tendsto g atTop (𝓝 0) := fun g hg =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => zero_le) hg
  have m0 : ∀ k l, AEStronglyMeasurable (ψ k l - (u l).u) volume := fun k l =>
    (h1 k l).1.continuous.aestronglyMeasurable.sub (u l).u_memLp.aestronglyMeasurable
  have m1 : ∀ k j a l,
      AEStronglyMeasurable (partialDeriv (ψ k l) j a - (u l).d j a) volume := fun k j a l =>
    (((h1 k l).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
      ((u l).d_memLp j a).aestronglyMeasurable
  refine ⟨fun k => asym (ψ k), fun k l => isTest_asym (h1 k) l,
    fun k π a s => Eventually.of_forall fun z => asym_anti (ψ k) π a s z, fun l => ?_,
    fun j a l => ?_⟩
  · have t := tendsto_avg (fun k π => ψ k (l.1, l.2 ∘ liftP π) - (u (l.1, l.2 ∘ liftP π)).u)
      (fun k π => m0 k _) (fun π => lim _ fun k => h2 k _)
    refine t.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [asym_eq_self hu l] with z hz
    rw [Pi.sub_apply, ← hz]
    simp only [asym, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  · have t := tendsto_avg (fun k π => partialDeriv (ψ k (l.1, l.2 ∘ liftP π)) ((liftE π).symm j) a
        - (u (l.1, l.2 ∘ liftP π)).d ((liftE π).symm j) a)
      (fun k π => m1 k _ a _) (fun π => lim _ fun k => h3 k _ _ a)
    refine t.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [dsym_eq_self u hu j a l] with z hz
    rw [Pi.sub_apply, partialDeriv_asym (h1 k), ← hz]
    simp only [dsym, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end Results.Wall.LiftAux
