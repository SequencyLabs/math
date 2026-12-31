import Results.Wall.Regularity

/-! Package A42, helpers: convergence in `Lᵖ`, approximation of `H²` functions, bounded smooth
coefficients. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos partialDeriv IsTestFunction HasWeakPartial)

noncomputable section

namespace Results.Wall.Vir

variable {m : ℕ}

/-- The indices `(j, a)` of the coordinates. -/
abbrev Ix (m : ℕ) : Type := Fin m × Fin 3

/-- The unit vector of the coordinate `i`. -/
def ev (i : Ix m) : Pos m := Pi.single i.1 (EuclideanSpace.single i.2 1)

/-- The derivative along `v`. -/
def Dv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Pos m) (f : Pos m → F) :
    Pos m → F := fun z => fderiv ℝ f z v

/-! ### Convergence in `Lᵖ` -/

/-- `F n → f` in `Lᵖ`. -/
def LT (p : ℝ≥0∞) (F : ℕ → Pos m → ℂ) (f : Pos m → ℂ) : Prop :=
  (∀ n, MemLp (F n) p volume) ∧ MemLp f p volume ∧
    Tendsto (fun n => eLpNorm (F n - f) p volume) atTop (𝓝 0)

variable {p : ℝ≥0∞} {F G : ℕ → Pos m → ℂ} {f g : Pos m → ℂ}

/-- Sum of two convergent sequences. -/
theorem LT.add (hp : 1 ≤ p) (hF : LT p F f) (hG : LT p G g) :
    LT p (fun n z => F n z + G n z) (fun z => f z + g z) := by
  refine ⟨fun n => (hF.1 n).add (hG.1 n), hF.2.1.add hG.2.1, ?_⟩
  have h := hF.2.2.add hG.2.2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  have e : ((fun z => F n z + G n z) - fun z => f z + g z) = (F n - f) + (G n - g) := by
    funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [e]
  exact eLpNorm_add_le hp

/-- The zero sequence. -/
theorem LT.zero : LT p (fun _ (_ : Pos m) => (0 : ℂ)) (fun _ => 0) := by
  refine ⟨fun _ => MemLp.zero, MemLp.zero, ?_⟩
  simp

/-- Finite sums of convergent sequences. -/
theorem LT.sum {ι : Type*} (s : Finset ι) (hp : 1 ≤ p) {F : ι → ℕ → Pos m → ℂ}
    {f : ι → Pos m → ℂ} (h : ∀ i ∈ s, LT p (F i) (f i)) :
    LT p (fun n z => ∑ i ∈ s, F i n z) (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using LT.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hp
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Multiplication by a bounded continuous real coefficient. -/
theorem LT.coeff {c : Pos m → ℝ} (hc : Continuous c) {C : ℝ} (hC : ∀ z, ‖c z‖ ≤ C)
    (hF : LT p F f) : LT p (fun n z => (c z : ℂ) * F n z) (fun z => (c z : ℂ) * f z) := by
  have mc : AEStronglyMeasurable (fun z => (c z : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  have mem : ∀ {h : Pos m → ℂ}, MemLp h p volume → MemLp (fun z => (c z : ℂ) * h z) p volume := by
    intro h hh
    refine MemLp.of_le_mul (c := C) hh (mc.mul hh.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
  refine ⟨fun n => mem (hF.1 n), mem hF.2.1, ?_⟩
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hF.2.2
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((mem (hF.1 n)).sub (mem hF.2.1)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_) p
  simp only [Pi.sub_apply, ← mul_sub, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

/-- Complex conjugation. -/
theorem LT.conj (hF : LT p F f) :
    LT p (fun n z => starRingEnd ℂ (F n z)) (fun z => starRingEnd ℂ (f z)) := by
  have mem : ∀ {h : Pos m → ℂ}, MemLp h p volume →
      MemLp (fun z => starRingEnd ℂ (h z)) p volume := by
    intro h hh
    refine MemLp.of_le hh
      (Complex.continuous_conj.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (ae_of_all _ fun z => by simp)
  refine ⟨fun n => mem (hF.1 n), mem hF.2.1, ?_⟩
  refine hF.2.2.congr fun n => ?_
  refine eLpNorm_congr_norm_ae ((hF.1 n).sub hF.2.1).aestronglyMeasurable
    ((mem (hF.1 n)).sub (mem hF.2.1)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply, ← map_sub, Complex.norm_conj]

/-- A product of two sequences convergent in `L²` converges in `L¹`. -/
theorem LT.mul (hF : LT 2 F f) (hG : LT 2 G g) :
    LT 1 (fun n z => F n z * G n z) (fun z => f z * g z) := by
  have holder : ∀ {a b : Pos m → ℂ}, MemLp a 2 volume → MemLp b 2 volume →
      eLpNorm (fun z => a z * b z) 1 volume ≤ eLpNorm a 2 volume * eLpNorm b 2 volume := by
    intro a b ha hb
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) ha.aestronglyMeasurable
      hb.aestronglyMeasurable
    exact this
  have mem : ∀ {a b : Pos m → ℂ}, MemLp a 2 volume → MemLp b 2 volume →
      MemLp (fun z => a z * b z) 1 volume := fun ha hb =>
    memLp_one_iff_integrable.2 (ha.integrable_mul hb)
  refine ⟨fun n => mem (hF.1 n) (hG.1 n), mem hF.2.1 hG.2.1, ?_⟩
  -- bound on the norms of `G n`
  have hGb : ∀ᶠ n in atTop, eLpNorm (G n) 2 volume ≤ 1 + eLpNorm g 2 volume := by
    filter_upwards [hG.2.2.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))] with n hn
    have e : G n = (G n - g) + g := by funext z; simp
    calc eLpNorm (G n) 2 volume = eLpNorm ((G n - g) + g) 2 volume := by rw [← e]
      _ ≤ eLpNorm (G n - g) 2 volume + eLpNorm g 2 volume := eLpNorm_add_le one_le_two
      _ ≤ 1 + eLpNorm g 2 volume := add_le_add hn.le le_rfl
  have h1 := ENNReal.Tendsto.mul_const (b := 1 + eLpNorm g 2 volume) hF.2.2
    (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hG.2.1.eLpNorm_ne_top⟩))
  have h2 := ENNReal.Tendsto.const_mul (a := eLpNorm f 2 volume) hG.2.2
    (Or.inr hF.2.1.eLpNorm_ne_top)
  have h := h1.add h2
  rw [zero_mul, mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hGb] with n hn
  have e : ((fun z => F n z * G n z) - fun z => f z * g z)
      = (fun z => (F n - f) z * G n z) + fun z => f z * (G n - g) z := by
    funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [e]
  have mF := (hF.1 n).sub hF.2.1
  have mG := (hG.1 n).sub hG.2.1
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ (holder hF.2.1 mG))
  exact (holder mF (hG.1 n)).trans (mul_le_mul_right hn _)

/-- Integrals converge along `L¹` convergence. -/
theorem LT.integral (hF : LT 1 F f) : Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (∫ z, f z)) :=
  tendsto_integral_of_L1' f (Eventually.of_forall fun n => memLp_one_iff_integrable.1 (hF.1 n))
    hF.2.2

/-- `∫ |F n - f|² ≤ 1/(n+1)` gives convergence in `L²`. -/
theorem LT.of_sq (hF : ∀ n, MemLp (F n) 2 volume) (hf : MemLp f 2 volume)
    (h : ∀ n : ℕ, ∫ z, ‖F n z - f z‖ ^ 2 ≤ 1 / ((n : ℝ) + 1)) : LT 2 F f := by
  refine ⟨hF, hf, ?_⟩
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (2 : ℝ)⁻¹)) atTop
      (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h0
    simpa using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le)
    fun n => ?_
  rw [((hF n).sub hf).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun z => sq_nonneg _) (h n)
    (by norm_num))

/-! ### Approximation of `H²` functions -/

/-- An `H²` function is the limit in `H²` of test functions. -/
theorem exists_approx (W : H2Fun m) : ∃ φ : ℕ → Pos m → ℂ,
    (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧ LT 2 φ W.u ∧
      (∀ i : Ix m, LT 2 (fun n => Dv (ev i) (φ n)) (W.d i.1 i.2)) ∧
      ∀ i k : Ix m, LT 2 (fun n => Dv (ev k) (Dv (ev i) (φ n))) (W.dd i.1 i.2 k.1 k.2) := by
  have h := fun n : ℕ => h2_approx W (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose φ hφ h0 h1 h2 _ using h
  have s1 : ∀ (f : Pos m → ℂ), ContDiff ℝ ∞ f → ∀ i : Ix m, ContDiff ℝ ∞ (Dv (ev i) f) :=
    fun f hf i => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have c1 : ∀ (f : Pos m → ℂ), HasCompactSupport f → ∀ i : Ix m,
      HasCompactSupport (Dv (ev i) f) := fun f hf i => hf.fderiv_apply (𝕜 := ℝ) (ev i)
  have mem : ∀ f : Pos m → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → MemLp f 2 volume :=
    fun f hf hc => hf.continuous.memLp_of_hasCompactSupport hc
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · exact LT.of_sq (fun n => mem _ (hφ n).1 (hφ n).2) W.u_memLp h0
  · intro i
    exact LT.of_sq (fun n => mem _ (s1 _ (hφ n).1 i) (c1 _ (hφ n).2 i)) (W.d_memLp i.1 i.2)
      fun n => h1 n i.1 i.2
  · intro i k
    exact LT.of_sq (fun n => mem _ (s1 _ (s1 _ (hφ n).1 i) k) (c1 _ (c1 _ (hφ n).2 i) k))
      (W.dd_memLp i.1 i.2 k.1 k.2) fun n => h2 n i.1 i.2 k.1 k.2

/-! ### Bounded smooth coefficients -/

/-- `f` is smooth and bounded together with its derivatives of order at most `k`. -/
def Bd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : Pos m → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ j ≤ k, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ C

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ}

/-- `SmoothBdd` is `Bd 3`. -/
theorem bd_of_smoothBdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Pos m → F}
    (hf : SmoothBdd f) : Bd 3 f := hf

/-- A `Bd` function is bounded. -/
theorem Bd.bound {f : Pos m → F} (hf : Bd k f) : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 0 (Nat.zero_le _)
  exact ⟨C, fun z => by simpa using hC z⟩

/-- A `Bd` function is continuous. -/
theorem Bd.continuous {f : Pos m → F} (hf : Bd k f) : Continuous f := hf.1.continuous

/-- A `Bd` function is differentiable. -/
theorem Bd.diff {f : Pos m → F} (hf : Bd k f) : Differentiable ℝ f := hf.1.differentiable (by simp)

/-- Composition with a continuous linear map. -/
theorem Bd.clm {f : Pos m → E} (L : E →L[ℝ] F) (hf : Bd k f) : Bd k (fun z => L (f z)) := by
  refine ⟨L.contDiff.comp hf.1, fun j hj => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 j hj
  refine ⟨‖L‖ * C, fun z => ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (n := j) (hf.1.contDiffAt (x := z))
    (by exact_mod_cast le_top)
  exact h.trans (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _))

/-- A directional derivative loses one order. -/
theorem Bd.dv {f : Pos m → F} (hf : Bd (k + 1) f) (v : Pos m) : Bd k (Dv v f) := by
  have h : Bd k (fderiv ℝ f) := by
    refine ⟨hf.1.fderiv_right (m := ∞) (by simp), fun j hj => ?_⟩
    obtain ⟨C, hC⟩ := hf.2 (j + 1) (by omega)
    exact ⟨C, fun z => by rw [norm_iteratedFDeriv_fderiv]; exact hC z⟩
  exact h.clm (ContinuousLinearMap.apply ℝ F v)

/-- Lowering the order. -/
theorem Bd.mono {f : Pos m → F} {l : ℕ} (hf : Bd k f) (h : l ≤ k) : Bd l f :=
  ⟨hf.1, fun j hj => hf.2 j (hj.trans h)⟩

/-- Sums. -/
theorem Bd.sum {ι : Type*} (s : Finset ι) {f : ι → Pos m → F} (hf : ∀ i ∈ s, Bd k (f i)) :
    Bd k (fun z => ∑ i ∈ s, f i z) := by
  refine ⟨ContDiff.sum fun i hi => (hf i hi).1, fun j hj => ?_⟩
  have h : ∀ i, ∃ C : ℝ, i ∈ s → ∀ z, ‖iteratedFDeriv ℝ j (f i) z‖ ≤ C := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨C, hC⟩ := (hf i hi).2 j hj
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose C hC using h
  refine ⟨∑ i ∈ s, C i, fun z => ?_⟩
  rw [iteratedFDeriv_sum fun i hi => (hf i hi).1.of_le (by exact_mod_cast le_top),
    Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hC i hi z)

/-- Products. -/
theorem Bd.mul {f g : Pos m → ℝ} (hf : Bd k f) (hg : Bd k g) : Bd k (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun j hj => ?_⟩
  have h : ∀ {h : Pos m → ℝ}, Bd k h → ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ j, ∀ z,
      ‖iteratedFDeriv ℝ i h z‖ ≤ C := by
    intro h hh
    have c : ∀ i, ∃ C : ℝ, i ≤ j → ∀ z, ‖iteratedFDeriv ℝ i h z‖ ≤ C := by
      intro i
      by_cases hi : i ≤ j
      · obtain ⟨C, hC⟩ := hh.2 i (hi.trans hj)
        exact ⟨C, fun _ => hC⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose C hC using c
    refine ⟨∑ i ∈ Finset.range (j + 1), |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun i hi z => (hC i hi z).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  obtain ⟨A, hA0, hA⟩ := h hf
  obtain ⟨B, hB0, hB⟩ := h hg
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B, fun z => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (N := ∞) hf.1 hg.1 z (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ j := by
    have := Finset.mem_range.1 hi
    omega
  refine mul_le_mul (mul_le_mul_of_nonneg_left (hA i hi' z) (Nat.cast_nonneg _))
    (hB (j - i) (Nat.sub_le _ _) z) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA0)

/-! ### Integrals of derivatives -/

/-- The integral of a derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_dv_eq_zero {f : Pos m → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : Pos m) : ∫ z, Dv v f z = 0 := by
  have i1 : Integrable fun z => fderiv ℝ f z v :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  have i0 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : Pos m => (1 : ℝ)) (g := f) (v := v) (by simp) (by simpa using i1)
    (by simpa using i0) (fun _ _ => differentiableAt_const _)
    (fun z _ => hf.differentiable one_ne_zero z)
  simpa [Dv] using h

/-- The integral of a divergence of a compactly supported `C¹` field vanishes. -/
theorem integral_sum_dv_eq_zero {ι : Type*} [Fintype ι] {f : ι → Pos m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i)) (v : ι → Pos m) :
    ∫ z, ∑ i, Dv (v i) (f i) z = 0 := by
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_dv_eq_zero (hf i) (hc i) (v i)
  · intro i _
    exact (((hf i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hc i).fderiv_apply (𝕜 := ℝ) (v i))

end Results.Wall.Vir
