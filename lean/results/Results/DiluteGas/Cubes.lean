import Results.DiluteGas.Defs
import Results.DiluteGas.Cubes.Profile
import D69N.Foundations.Cutoff

/-! Localisation into cubes, one coordinate at a time (package C5 of `notes/C/PLAN.md`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- The partial derivatives of a test function are continuous with compact support. -/
theorem integrable_partialDeriv_sq {N : ℕ} {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ) (k : Fin N)
    (d : Fin 3) : Integrable (fun x => ‖partialDeriv ψ k d x‖ ^ 2) := by
  have h1 : Continuous (partialDeriv ψ k d) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : HasCompactSupport (partialDeriv ψ k d) := hψ.2.fderiv_apply ℝ _
  exact (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1
    (h1.memLp_of_hasCompactSupport h2)

/-- `|ψ|²` of a test function is integrable. -/
theorem integrable_norm_sq {N : ℕ} {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ) :
    Integrable (fun x => ‖ψ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm hψ.1.continuous.aestronglyMeasurable).1
    (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2)

/-- The cut-off function of the coordinate `(j, a)` with index `m`. -/
def cubeCut {N : ℕ} (b : ℝ) (j : Fin N) (a : Fin 3) (m : ℤ) (x : Pos N) : ℝ :=
  cubeZeta (4 * x j a / b - m)

/-- The cut-off function is smooth. -/
theorem contDiff_cubeCut {N : ℕ} (b : ℝ) (j : Fin N) (a : Fin 3) (m : ℤ) :
    ContDiff ℝ ∞ (cubeCut b j a m) := by
  have h : ContDiff ℝ ∞ fun x : Pos N => x j a :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := a)).comp
      (contDiff_apply ℝ (fun _ : Fin N => E3) j)
  exact contDiff_cubeZeta.comp (((contDiff_const.mul h).div_const b).sub contDiff_const)

/-- A cut piece of a test function is a test function. -/
theorem isTestFunction_cut {N : ℕ} {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ) (b : ℝ) (j : Fin N)
    (a : Fin 3) (m : ℤ) : IsTestFunction (fun x => (cubeCut b j a m x : ℂ) * ψ x) :=
  ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_cubeCut b j a m)).mul hψ.1, hψ.2.mul_left⟩

/-- Leibniz rule for a cut piece. -/
theorem partialDeriv_cut {N : ℕ} {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ) (b : ℝ) (j : Fin N)
    (a : Fin 3) (m : ℤ) (k : Fin N) (d : Fin 3) (x : Pos N) :
    partialDeriv (fun x => (cubeCut b j a m x : ℂ) * ψ x) k d x
      = (cubeCut b j a m x : ℂ) * partialDeriv ψ k d x
        + ((if k = j ∧ d = a then deriv cubeZeta (4 * x j a / b - m) * (4 / b) else 0 : ℝ) : ℂ)
          * ψ x := by
  set L : Pos N →L[ℝ] ℝ := (EuclideanSpace.proj a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j) with hL
  have hg : HasFDerivAt (fun x : Pos N => 4 * x j a / b - m) ((4 / b) • L) x := by
    have e : (fun x : Pos N => 4 * x j a / b - m) = fun x => ((4 / b) • L) x - m := by
      funext y
      simp [hL, div_mul_eq_mul_div]
    rw [e]
    exact ((4 / b) • L).hasFDerivAt.sub_const _
  have h1 : HasFDerivAt (cubeCut b j a m)
      (deriv cubeZeta (4 * x j a / b - m) • (4 / b) • L) x :=
    ((contDiff_cubeZeta.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hg
  have h2 : HasFDerivAt (fun x => (cubeCut b j a m x : ℂ))
      (Complex.ofRealCLM.comp (deriv cubeZeta (4 * x j a / b - m) • (4 / b) • L)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  rw [D69N.partialDeriv_mul h2.differentiableAt (hψ.1.differentiable (by simp) x)]
  congr 2
  have e : L (Pi.single k (EuclideanSpace.single d 1)) = if k = j ∧ d = a then 1 else 0 := by
    by_cases hk : k = j
    · subst hk
      by_cases hd : d = a
      · subst hd; simp [hL]
      · simp [hL, hd, Ne.symm hd]
    · simp [hL, hk, Ne.symm hk]
  rw [partialDeriv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, e, smul_eq_mul, Complex.ofRealCLM_apply]
  split_ifs <;> simp

/-- `|r z + t w|²` for real `r`, `t`. -/
theorem norm_sq_add_real (r t : ℝ) (z w : ℂ) : ‖(r : ℂ) * z + (t : ℂ) * w‖ ^ 2
    = r ^ 2 * ‖z‖ ^ 2 + (r * t) * (2 * (z.re * w.re + z.im * w.im)) + t ^ 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- `|r z|² = r² |z|²`. -/
theorem norm_sq_real_mul (r : ℝ) (z : ℂ) : ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The derivatives of the cut pieces, summed: the old one plus an error of order `b⁻²`. -/
theorem sum_norm_sq_partialDeriv_cut {N : ℕ} {ψ : Pos N → ℂ} (hψ : IsTestFunction ψ) {b K R : ℝ}
    (hb : 0 < b) (hK : ∀ t, |deriv cubeZeta t| ≤ K) (hR : ∀ x ∈ tsupport ψ, ‖x‖ ≤ R) (j : Fin N)
    (a : Fin 3) (k : Fin N) (d : Fin 3) (x : Pos N) :
    ∑ m ∈ cubeRange (4 * R / b), ‖partialDeriv (fun x => (cubeCut b j a m x : ℂ) * ψ x) k d x‖ ^ 2
      ≤ ‖partialDeriv ψ k d x‖ ^ 2
        + (if k = j ∧ d = a then 64 * K ^ 2 / b ^ 2 else 0) * ‖ψ x‖ ^ 2 := by
  simp only [partialDeriv_cut hψ]
  by_cases hx : x ∈ tsupport ψ
  swap
  · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h1 : partialDeriv ψ k d x = 0 := by
      rw [partialDeriv, fderiv_of_notMem_tsupport ℝ hx]
      rfl
    simp [h0, h1]
  have ht : |4 * x j a / b| ≤ 4 * R / b := by
    rw [abs_div, abs_of_pos hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (x j) a).trans ((norm_le_pi_norm x j).trans (hR x hx))
  have h1 : ∑ m ∈ cubeRange (4 * R / b), cubeCut b j a m x ^ 2 = 1 :=
    sum_cubeRange (by linarith)
  have h2 := sum_cubeRange_mul_deriv ht
  have h3 := sum_deriv_cubeZeta_sq_le hK (cubeRange (4 * R / b)) (4 * x j a / b)
  simp only [norm_sq_add_real]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, h1, one_mul]
  split_ifs with h
  · have e : ∑ m ∈ cubeRange (4 * R / b),
        cubeCut b j a m x * (deriv cubeZeta (4 * x j a / b - m) * (4 / b)) = 0 := by
      simp only [cubeCut, ← mul_assoc]
      rw [← Finset.sum_mul, h2, zero_mul]
    rw [e, zero_mul, add_zero]
    gcongr
    simp only [mul_pow]
    rw [← Finset.sum_mul]
    calc _ ≤ 4 * K ^ 2 * (4 / b) ^ 2 := by gcongr
      _ = 64 * K ^ 2 / b ^ 2 := by ring
  · simp

/-- One step: cut one coordinate into an interval of length `b / 2`. -/
theorem exists_cut {N : ℕ} {ψ : Pos N → ℂ} {W : Pos N → ℝ} {b h K : ℝ} (hψ : Unit1 ψ)
    (hW : Integrable (fun x => W x * ‖ψ x‖ ^ 2)) (hb : 0 < b)
    (hK : ∀ t, |deriv cubeZeta t| ≤ K) (j : Fin N) (a : Fin 3) :
    ∃ (c : ℝ) (ψ' : Pos N → ℂ), Unit1 ψ' ∧ Integrable (fun x => W x * ‖ψ' x‖ ^ 2) ∧
      (∀ x, ψ' x ≠ 0 → ψ x ≠ 0 ∧ |x j a - c| ≤ b / 4) ∧
      en h W Finset.univ ψ' ≤ en h W Finset.univ ψ + 64 * K ^ 2 * h ^ 2 / b ^ 2 := by
  obtain ⟨R, hR⟩ := hψ.test.2.isCompact.isBounded.exists_norm_le
  set S := cubeRange (4 * R / b) with hS
  set φ : ℤ → Pos N → ℂ := fun m x => (cubeCut b j a m x : ℂ) * ψ x with hφ
  have htest : ∀ m, IsTestFunction (φ m) := fun m => isTestFunction_cut hψ.test b j a m
  -- the squares of the cut-offs add up to one
  have hsum : ∀ x, ∑ m ∈ S, ‖φ m x‖ ^ 2 = ‖ψ x‖ ^ 2 := by
    intro x
    simp only [hφ, norm_sq_real_mul]
    by_cases hx : ψ x = 0
    · simp [hx]
    have ht : |4 * x j a / b| ≤ 4 * R / b := by
      rw [abs_div, abs_of_pos hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      gcongr
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (x j) a).trans
        ((norm_le_pi_norm x j).trans (hR x (subset_tsupport _ hx)))
    have h1 : ∑ m ∈ S, cubeCut b j a m x ^ 2 = 1 := sum_cubeRange (by linarith)
    rw [← Finset.sum_mul, h1, one_mul]
  have hmass : ∑ m ∈ S, ∫ x, ‖φ m x‖ ^ 2 = 1 := by
    rw [← integral_finsetSum _ fun m _ => integrable_norm_sq (htest m)]
    simp only [hsum, hψ.mass]
  have hWm : ∀ m, Integrable (fun x => W x * ‖φ m x‖ ^ 2) := by
    intro m
    have e : (fun x => W x * ‖φ m x‖ ^ 2)
        = fun x => cubeCut b j a m x ^ 2 * (W x * ‖ψ x‖ ^ 2) := by
      funext x
      simp only [hφ, norm_sq_real_mul]
      ring
    rw [e]
    refine hW.bdd_mul (c := 1) ((contDiff_cubeCut b j a m).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact cubeZeta_sq_le _
  have hpot : ∑ m ∈ S, ∫ x, W x * ‖φ m x‖ ^ 2 = ∫ x, W x * ‖ψ x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun m _ => hWm m]
    simp only [← Finset.mul_sum, hsum]
  have hder : ∀ (k : Fin N) (d : Fin 3),
      ∑ m ∈ S, ∫ x, ‖partialDeriv (φ m) k d x‖ ^ 2
        ≤ (∫ x, ‖partialDeriv ψ k d x‖ ^ 2)
          + (if k = j ∧ d = a then 64 * K ^ 2 / b ^ 2 else 0) := by
    intro k d
    have i1 := integrable_partialDeriv_sq hψ.test k d
    have i2 := (integrable_norm_sq hψ.test).const_mul
      (if k = j ∧ d = a then 64 * K ^ 2 / b ^ 2 else 0)
    rw [← integral_finsetSum _ fun m _ => integrable_partialDeriv_sq (htest m) k d]
    refine (integral_mono (integrable_finsetSum _ fun m _ =>
      integrable_partialDeriv_sq (htest m) k d) (i1.add i2) fun x => ?_).trans_eq ?_
    · exact sum_norm_sq_partialDeriv_cut hψ.test hb hK hR j a k d x
    · rw [integral_add' i1 i2, integral_const_mul, hψ.mass, mul_one]
  have hkin : ∑ m ∈ S, kinS Finset.univ (φ m)
      ≤ kinS Finset.univ ψ + 64 * K ^ 2 / b ^ 2 := by
    have e : ∑ m ∈ S, kinS Finset.univ (φ m)
        = ∑ k, ∑ d, ∑ m ∈ S, ∫ x, ‖partialDeriv (φ m) k d x‖ ^ 2 := by
      simp only [kinS]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have e2 : ∑ k : Fin N, ∑ d : Fin 3, (if k = j ∧ d = a then 64 * K ^ 2 / b ^ 2 else 0)
        = 64 * K ^ 2 / b ^ 2 := by
      simp [ite_and, Finset.sum_ite_irrel]
    rw [e, kinS, ← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ => hder k d
  set E := en h W Finset.univ ψ + 64 * K ^ 2 * h ^ 2 / b ^ 2 with hE
  have htot : ∑ m ∈ S, en h W Finset.univ (φ m) ≤ E := by
    simp only [en, Finset.sum_add_distrib, ← Finset.mul_sum, hpot, hE]
    have := mul_le_mul_of_nonneg_left hkin (sq_nonneg h)
    have e : h ^ 2 * (kinS Finset.univ ψ + 64 * K ^ 2 / b ^ 2)
        = h ^ 2 * kinS Finset.univ ψ + 64 * K ^ 2 * h ^ 2 / b ^ 2 := by ring
    linarith
  -- a piece with positive mass and small quotient
  have hpick : ∃ m ∈ S, 0 < (∫ x, ‖φ m x‖ ^ 2) ∧
      en h W Finset.univ (φ m) ≤ E * ∫ x, ‖φ m x‖ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ m, (∫ x, ‖φ m x‖ ^ 2) = 0 → en h W Finset.univ (φ m) = 0 := by
      intro m hm
      have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖φ m x‖)
        (integrable_norm_sq (htest m))).1 hm
      have h0 : φ m = fun _ => 0 := by
        refine ((htest m).1.continuous.ae_eq_iff_eq volume continuous_const).1 ?_
        filter_upwards [hae] with x hx
        simpa using hx
      simp [en, kinS, h0, partialDeriv]
    have hnn : ∀ m, 0 ≤ ∫ x, ‖φ m x‖ ^ 2 := fun m => integral_nonneg fun _ => sq_nonneg _
    have hle : ∀ m ∈ S, E * (∫ x, ‖φ m x‖ ^ 2) ≤ en h W Finset.univ (φ m) := by
      intro m hm
      rcases (hnn m).lt_or_eq with hp | hp
      · exact (hcon m hm hp).le
      · rw [hzero m hp.symm, ← hp, mul_zero]
    obtain ⟨m, hm, hp⟩ : ∃ m ∈ S, 0 < ∫ x, ‖φ m x‖ ^ 2 := by
      by_contra hn
      push Not at hn
      have := Finset.sum_nonpos hn
      linarith
    have := Finset.sum_lt_sum hle ⟨m, hm, hcon m hm hp⟩
    rw [← Finset.mul_sum, hmass, mul_one] at this
    linarith
  obtain ⟨m, _, hp, hq⟩ := hpick
  set p := ∫ x, ‖φ m x‖ ^ 2 with hpdef
  set r : ℝ := (Real.sqrt p)⁻¹ with hr
  have hr2 : r ^ 2 = p⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hp.le]
  set ψ' : Pos N → ℂ := fun x => (r : ℂ) * φ m x with hψ'
  have htest' : IsTestFunction ψ' := ⟨contDiff_const.mul (htest m).1, (htest m).2.mul_left⟩
  have hsq : ∀ x, ‖ψ' x‖ ^ 2 = p⁻¹ * ‖φ m x‖ ^ 2 := fun x => by
    rw [hψ', norm_sq_real_mul, hr2]
  have hWsq : (fun x => W x * ‖ψ' x‖ ^ 2) = fun x => p⁻¹ * (W x * ‖φ m x‖ ^ 2) := by
    funext x
    rw [hsq]
    ring
  have hd : ∀ (k : Fin N) (d : Fin 3) x,
      ‖partialDeriv ψ' k d x‖ ^ 2 = p⁻¹ * ‖partialDeriv (φ m) k d x‖ ^ 2 := by
    intro k d x
    have e : partialDeriv ψ' k d x = (r : ℂ) * partialDeriv (φ m) k d x := by
      rw [partialDeriv, hψ', fderiv_const_mul ((htest m).1.differentiable (by simp) x)]
      rfl
    rw [e, norm_sq_real_mul, hr2]
  have hen : en h W Finset.univ ψ' = p⁻¹ * en h W Finset.univ (φ m) := by
    simp only [en, kinS, hd, hWsq, integral_const_mul, ← Finset.mul_sum]
    ring
  refine ⟨m * b / 4, ψ', ⟨htest', ?_⟩, ?_, ?_, ?_⟩
  · simp only [hsq, integral_const_mul, ← hpdef]
    exact inv_mul_cancel₀ hp.ne'
  · rw [hWsq]
    exact (hWm m).const_mul _
  · intro x hx
    have h1 : φ m x ≠ 0 := right_ne_zero_of_mul hx
    have h2 : cubeCut b j a m x ≠ 0 := by
      intro h0
      exact h1 (by simp [hφ, h0])
    refine ⟨right_ne_zero_of_mul h1, ?_⟩
    have h3 : |4 * x j a / b - m| < 1 := by
      by_contra h4
      exact h2 (cubeZeta_eq_zero (not_lt.1 h4))
    have e : x j a - m * b / 4 = (4 * x j a / b - m) * (b / 4) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < b / 4)]
    exact mul_le_of_le_one_left (by positivity) h3.le
  · rw [hen, inv_mul_le_iff₀ hp, mul_comm]
    exact hq

/-- Cutting all coordinates of a finite set, one after the other. -/
theorem exists_cuts {N : ℕ} {ψ : Pos N → ℂ} {W : Pos N → ℝ} {b h K : ℝ} (hψ : Unit1 ψ)
    (hW : Integrable (fun x => W x * ‖ψ x‖ ^ 2)) (hb : 0 < b)
    (hK : ∀ t, |deriv cubeZeta t| ≤ K) (s : Finset (Fin N × Fin 3)) :
    ∃ (c : Fin N × Fin 3 → ℝ) (ψ' : Pos N → ℂ), Unit1 ψ' ∧
      Integrable (fun x => W x * ‖ψ' x‖ ^ 2) ∧
      (∀ x, ψ' x ≠ 0 → ψ x ≠ 0 ∧ ∀ q ∈ s, |x q.1 q.2 - c q| ≤ b / 4) ∧
      en h W Finset.univ ψ' ≤ en h W Finset.univ ψ + s.card * (64 * K ^ 2 * h ^ 2 / b ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, ψ, hψ, hW, fun x hx => ⟨hx, by simp⟩, by simp⟩
  | insert q s hq ih =>
    obtain ⟨c, ψ₁, h1, h2, h3, h4⟩ := ih
    obtain ⟨c₀, ψ₂, g1, g2, g3, g4⟩ := exists_cut (h := h) h1 h2 hb hK q.1 q.2
    refine ⟨Function.update c q c₀, ψ₂, g1, g2, fun x hx => ?_, ?_⟩
    · obtain ⟨hx1, hx2⟩ := g3 x hx
      obtain ⟨hx3, hx4⟩ := h3 x hx1
      refine ⟨hx3, fun q' hq' => ?_⟩
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hq' hq)]
        exact hx4 q' hq'
    · rw [Finset.card_insert_of_notMem hq]
      push_cast
      linarith

/-- Localisation into cubes of side `b / 2`, at a cost of order `N h² / b²`. -/
theorem exists_cubes : ∃ C ≥ 0, ∀ {N : ℕ} {ψ : Pos N → ℂ} {W : Pos N → ℝ} {b h : ℝ}, Unit1 ψ →
    Integrable (fun x => W x * ‖ψ x‖ ^ 2) → 0 < b →
    ∃ (c : Fin N → E3) (ψ' : Pos N → ℂ), Unit1 ψ' ∧
      Integrable (fun x => W x * ‖ψ' x‖ ^ 2) ∧
      (∀ x, ψ' x ≠ 0 → ψ x ≠ 0 ∧ ∀ j a, |x j a - c j a| ≤ b / 4) ∧
      en h W Finset.univ ψ' ≤ en h W Finset.univ ψ + C * N * h ^ 2 / b ^ 2 := by
  obtain ⟨K, hK⟩ := exists_deriv_cubeZeta_bound
  refine ⟨192 * K ^ 2, by positivity, fun {N ψ W b h} hψ hW hb => ?_⟩
  obtain ⟨c, ψ', h1, h2, h3, h4⟩ := exists_cuts (h := h) hψ hW hb hK Finset.univ
  refine ⟨fun j => WithLp.toLp 2 fun a => c (j, a), ψ', h1, h2, fun x hx => ?_, ?_⟩
  · exact ⟨(h3 x hx).1, fun j a => (h3 x hx).2 (j, a) (Finset.mem_univ _)⟩
  · refine h4.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring

end Results.DiluteGas
