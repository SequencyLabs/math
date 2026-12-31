import Results.Wall.Fields

/-! Algebra of multiplication operators by real, bounded, symmetric functions. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate
open D69N (E3 Pos Spin AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.TwoCharge

variable {n : ℕ}

/-- The component `s` of `a` as a function. -/
abbrev cf (a : Sec n) (s : Spin n) : Pos n → ℂ := ((a : L2Spin n) s : Pos n → ℂ)

theorem memLp_cf (a : Sec n) (s : Spin n) : MemLp (cf a s) 2 volume := Lp.memLp _

/-- Elements of `Sec n` with the same components almost everywhere are equal. -/
theorem sec_ext {a b : Sec n} (h : ∀ s, cf a s =ᵐ[volume] cf b s) : a = b := by
  refine Subtype.ext (PiLp.ext fun s => ?_)
  exact Lp.ext (h s)

theorem cf_add (a b : Sec n) (s : Spin n) : cf (a + b) s =ᵐ[volume] cf a s + cf b s :=
  Lp.coeFn_add _ _

theorem cf_sub (a b : Sec n) (s : Spin n) : cf (a - b) s =ᵐ[volume] cf a s - cf b s :=
  Lp.coeFn_sub _ _

theorem cf_zero (s : Spin n) : cf (0 : Sec n) s =ᵐ[volume] 0 :=
  Lp.coeFn_zero ℂ 2 (volume : Measure (Pos n))

/-- The inner product in `Sec n` as a sum of integrals. -/
theorem inner_sec (a b : Sec n) :
    inner ℂ a b = ∑ s, ∫ x, conj (cf a s x) * cf b s x := by
  change inner ℂ (a : L2Spin n) (b : L2Spin n) = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [RCLike.inner_apply]
    ring)

theorem integrable_conj_mul (a b : Sec n) (s : Spin n) :
    Integrable (fun x => conj (cf a s x) * cf b s x) :=
  (memLp_cf a s).star.integrable_mul (memLp_cf b s)

theorem integrable_norm_sq (a : Sec n) (s : Spin n) : Integrable (fun x => ‖cf a s x‖ ^ 2) :=
  (memLp_cf a s).integrable_norm_pow two_ne_zero

theorem norm_sq_sec (a : Sec n) : ‖a‖ ^ 2 = ∑ s, ∫ x, ‖cf a s x‖ ^ 2 := by
  have h : ((‖a‖ ^ 2 : ℝ) : ℂ) = ((∑ s, ∫ x, ‖cf a s x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a).symm.trans ?_
    rw [inner_sec, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  exact_mod_cast h

/-- Real functions of the positions that are measurable, bounded and symmetric. -/
structure Good (F : Pos n → ℝ) : Prop where
  meas : Measurable F
  bdd : ∃ C, ∀ x, |F x| ≤ C
  symm : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x

/-- Multiplication by a real function. -/
def mo (F : Pos n → ℝ) : Sec n →L[ℂ] Sec n := mulOp fun x => (F x : ℂ)

theorem mo_spec {F : Pos n → ℝ} (hF : Good F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    IsMul (fun x => (F x : ℂ)) (mo F) ∧ ‖mo F‖ ≤ max C 0 := by
  have hm : Measurable fun x => (F x : ℂ) := Complex.measurable_ofReal.comp hF.meas
  have hs : ∀ (π : Equiv.Perm (Fin n)) x, (F (x ∘ π) : ℂ) = (F x : ℂ) :=
    fun π x => by rw [hF.symm]
  refine isMul_mulOp hm (C := C) (fun x => ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hC x

/-- The components of `mo F a`. -/
theorem cf_mo {F : Pos n → ℝ} (hF : Good F) (a : Sec n) (s : Spin n) :
    cf (mo F a) s =ᵐ[volume] fun x => (F x : ℂ) * cf a s x := by
  obtain ⟨C, hC⟩ := hF.bdd
  exact (mo_spec hF hC).1 a s

theorem norm_mo_le {F : Pos n → ℝ} (hF : Good F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (hC0 : 0 ≤ C)
    (a : Sec n) : ‖mo F a‖ ≤ C * ‖a‖ := by
  refine (mo F).le_of_opNorm_le ((mo_spec hF hC).2.trans_eq (max_eq_left hC0)) a

theorem Good.mul {F G : Pos n → ℝ} (hF : Good F) (hG : Good G) : Good (fun x => F x * G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  refine ⟨hF.meas.mul hG.meas, ⟨C * D, fun x => ?_⟩, fun π x => by rw [hF.symm, hG.symm]⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem Good.add {F G : Pos n → ℝ} (hF : Good F) (hG : Good G) : Good (fun x => F x + G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  exact ⟨hF.meas.add hG.meas, ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩,
    fun π x => by rw [hF.symm, hG.symm]⟩

theorem Good.sub {F G : Pos n → ℝ} (hF : Good F) (hG : Good G) : Good (fun x => F x - G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  exact ⟨hF.meas.sub hG.meas, ⟨C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩,
    fun π x => by rw [hF.symm, hG.symm]⟩

theorem Good.const (c : ℝ) : Good (fun _ : Pos n => c) :=
  ⟨measurable_const, ⟨|c|, fun _ => le_rfl⟩, fun _ _ => rfl⟩

theorem Good.sum {ι : Type*} {t : Finset ι} {F : ι → Pos n → ℝ} (hF : ∀ i ∈ t, Good (F i)) :
    Good (fun x => ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Good.const (n := n) 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem mo_mo {F G : Pos n → ℝ} (hF : Good F) (hG : Good G) (a : Sec n) :
    mo F (mo G a) = mo (fun x => F x * G x) a := by
  refine sec_ext fun s => ?_
  filter_upwards [cf_mo hF (mo G a) s, cf_mo hG a s, cf_mo (hF.mul hG) a s] with x h1 h2 h3
  rw [h1, h2, h3, Complex.ofReal_mul, mul_assoc]

theorem mo_add {F G : Pos n → ℝ} (hF : Good F) (hG : Good G) (a : Sec n) :
    mo (fun x => F x + G x) a = mo F a + mo G a := by
  refine sec_ext fun s => ?_
  filter_upwards [cf_add (mo F a) (mo G a) s, cf_mo hF a s, cf_mo hG a s,
    cf_mo (hF.add hG) a s] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, Complex.ofReal_add, add_mul]

theorem mo_sub {F G : Pos n → ℝ} (hF : Good F) (hG : Good G) (a : Sec n) :
    mo (fun x => F x - G x) a = mo F a - mo G a := by
  refine sec_ext fun s => ?_
  filter_upwards [cf_sub (mo F a) (mo G a) s, cf_mo hF a s, cf_mo hG a s,
    cf_mo (hF.sub hG) a s] with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3, Complex.ofReal_sub, sub_mul]

theorem mo_zero (a : Sec n) : mo (fun _ => (0 : ℝ)) a = 0 := by
  refine sec_ext fun s => ?_
  filter_upwards [cf_mo (Good.const (n := n) 0) a s, cf_zero (n := n) s] with x h1 h2
  rw [h1, h2]
  simp

theorem mo_sum {ι : Type*} {t : Finset ι} {F : ι → Pos n → ℝ} (hF : ∀ i ∈ t, Good (F i))
    (a : Sec n) : mo (fun x => ∑ i ∈ t, F i x) a = ∑ i ∈ t, mo (F i) a := by
  classical
  induction t using Finset.induction with
  | empty => simpa using mo_zero a
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := hF i (Finset.mem_insert_self _ _)
    have h2 : ∀ j ∈ t, Good (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [mo_add h1 (Good.sum h2), ih h2]

/-- Pointwise domination of the functions gives domination of the norms. -/
theorem norm_mo_le_mo {F G : Pos n → ℝ} (hF : Good F) (hG : Good G) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ x, |F x| ≤ S * |G x|) (a : Sec n) : ‖mo F a‖ ≤ S * ‖mo G a‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hS (norm_nonneg _)) ?_
  rw [mul_pow, norm_sq_sec, norm_sq_sec, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_norm_sq _ s) ((integrable_norm_sq _ s).const_mul _) ?_
  filter_upwards [cf_mo hF a s, cf_mo hG a s] with x h1 h2
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)) 2

/-- `⟨a, F b⟩` as integrals. -/
theorem inner_mo {F : Pos n → ℝ} (hF : Good F) (a b : Sec n) :
    inner ℂ a (mo F b) = ∑ s, ∫ x, (F x : ℂ) * (conj (cf a s x) * cf b s x) := by
  rw [inner_sec]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [cf_mo hF b s] with x h
  rw [h]
  ring

theorem integrable_mul_conj {F : Pos n → ℝ} (hF : Good F) (a b : Sec n) (s : Spin n) :
    Integrable (fun x => (F x : ℂ) * (conj (cf a s x) * cf b s x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine (integrable_conj_mul a b s).bdd_mul (c := C)
    (Complex.measurable_ofReal.comp hF.meas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hC x

end Results.Wall.TwoCharge
