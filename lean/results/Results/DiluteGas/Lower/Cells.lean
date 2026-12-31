import Results.DiluteGas.Defs

/-! Cells and the choice of a spin component for the lower bound (package C11). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- The closed cube of side `b/2` about `c`. -/
def cube (c : E3) (b : ℝ) : Set E3 := {u | ∀ a, |u a - c a| ≤ b / 4}

/-- The cube is closed. -/
theorem isClosed_cube (c : E3) (b : ℝ) : IsClosed (cube c b) := by
  have e : cube c b = ⋂ a, (fun u : E3 => |u a - c a|) ⁻¹' Set.Iic (b / 4) := by
    ext u; simp [cube]
  rw [e]
  exact isClosed_iInter fun a => isClosed_Iic.preimage (by fun_prop)

/-- The cube is convex. -/
theorem convex_cube (c : E3) (b : ℝ) : Convex ℝ (cube c b) := by
  have e : cube c b
      = ⋂ a, (EuclideanSpace.proj (𝕜 := ℝ) a).toLinearMap ⁻¹' Metric.closedBall (c a) (b / 4) := by
    ext u; simp [cube, Real.dist_eq]
  rw [e]
  exact convex_iInter fun a => (convex_closedBall _ _).linear_preimage _

/-- A point of the cube is within `b/2` of the centre. -/
theorem norm_sub_le_of_mem_cube {c u : E3} {b : ℝ} (hb : 0 ≤ b) (hu : u ∈ cube c b) :
    ‖u - c‖ ≤ b / 2 := by
  have h1 : ‖u - c‖ ^ 2 ≤ (b / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h2 : ∀ a, (u - c) a ^ 2 ≤ (b / 4) ^ 2 := fun a => by
      have := pow_le_pow_left₀ (abs_nonneg _) (hu a) 2
      rwa [sq_abs] at this
    refine (Finset.sum_le_sum fun a _ => h2 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    nlinarith [sq_nonneg b]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1

/-- A maximal set of indices whose centres are at distance at least `r`. -/
theorem exists_maximal_sep {N : ℕ} (c : Fin N → E3) {r : ℝ} :
    ∃ J : Finset (Fin N), (∀ i ∈ J, ∀ j ∈ J, i ≠ j → r ≤ ‖c i - c j‖) ∧
      ∀ i ∉ J, ∃ j ∈ J, ‖c j - c i‖ < r := by
  classical
  set P : Finset (Finset (Fin N)) := Finset.univ.filter
    fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → r ≤ ‖c i - c j‖ with hP
  have hne : P.Nonempty := ⟨∅, by simp [hP]⟩
  obtain ⟨J, hJ, hmax⟩ := P.exists_max_image Finset.card hne
  have hJ' := (Finset.mem_filter.1 hJ).2
  refine ⟨J, hJ', fun i hi => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert i J ∈ P := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k hk l hl hkl => ?_⟩
    rcases Finset.mem_insert.1 hk with h1 | h1 <;> rcases Finset.mem_insert.1 hl with h2 | h2
    · exact absurd (h1.trans h2.symm) hkl
    · rw [h1, norm_sub_rev]; exact hcon l h2
    · rw [h2]; exact hcon k h1
    · exact hJ' k h1 l h2 hkl
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hi] at this
  omega

/-- Some spin component, normalised, has energy at most the energy of the whole state. -/
theorem exists_component {q N : ℕ} {h : ℝ} {W : Pos N → ℝ}
    {Ψ : (Fin N → Fin q) → Pos N → ℂ} (hΨ : ∀ s, IsTestFunction (Ψ s))
    (hm : ∑ s, ∫ x, ‖Ψ s x‖ ^ 2 = 1) :
    ∃ s, ∃ φ : Pos N → ℂ, Unit1 φ ∧ tsupport φ ⊆ tsupport (Ψ s) ∧
      en h W Finset.univ φ ≤ enS h W Ψ := by
  set m : (Fin N → Fin q) → ℝ := fun s => ∫ x, ‖Ψ s x‖ ^ 2 with hmdef
  set e : (Fin N → Fin q) → ℝ := fun s => en h W Finset.univ (Ψ s) with hedef
  have hE : enS h W Ψ = ∑ s, e s := rfl
  have hm0 : ∀ s, 0 ≤ m s := fun s => integral_nonneg fun x => sq_nonneg _
  have hzero : ∀ s, m s = 0 → e s = 0 := by
    intro s hs
    have hc : Continuous fun x => ‖Ψ s x‖ ^ 2 := (hΨ s).1.continuous.norm.pow 2
    have hi : Integrable fun x => ‖Ψ s x‖ ^ 2 :=
      hc.integrable_of_hasCompactSupport
        ((hΨ s).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).1 hs
    have h0 : Ψ s = fun _ => 0 := by
      have := (hc.ae_eq_iff_eq volume continuous_const).1 hae
      funext x
      have := congrFun this x
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
    simp [hedef, en, kinS, partialDeriv, h0]
  have hex : ∃ s, 0 < m s ∧ e s ≤ (∑ t, e t) * m s := by
    by_contra hcon
    push Not at hcon
    have hge : ∀ s, 0 ≤ e s - (∑ t, e t) * m s := by
      intro s
      rcases (hm0 s).eq_or_lt with hs | hs
      · rw [← hs, hzero s hs.symm]; simp
      · exact sub_nonneg.2 (hcon s hs).le
    have hpos : ∃ s, 0 < m s := by
      by_contra h0
      push Not at h0
      have : ∑ s, m s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (h0 s) (hm0 s)
      rw [show ∑ s, m s = 1 from hm] at this
      exact one_ne_zero this
    obtain ⟨s, hs⟩ := hpos
    have hlt : 0 < ∑ s, (e s - (∑ t, e t) * m s) :=
      Finset.sum_pos' (fun s _ => hge s) ⟨s, Finset.mem_univ _, sub_pos.2 (hcon s hs)⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ s, m s = 1 from hm, mul_one,
      sub_self] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨s, hs, hes⟩ := hex
  set k : ℝ := (√(m s))⁻¹ with hk
  have hk2 : k ^ 2 = (m s)⁻¹ := by rw [hk, inv_pow, Real.sq_sqrt (hm0 s)]
  set φ : Pos N → ℂ := fun x => (k : ℂ) * Ψ s x with hφ
  have hnorm : ∀ z : ℂ, ‖(k : ℂ) * z‖ ^ 2 = (m s)⁻¹ * ‖z‖ ^ 2 := by
    intro z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hk2]
  have hder : ∀ j a x, partialDeriv φ j a x = (k : ℂ) * partialDeriv (Ψ s) j a x := by
    intro j a x
    have hd : DifferentiableAt ℝ (Ψ s) x := ((hΨ s).1.differentiable (by simp)) x
    simp only [partialDeriv, hφ]
    rw [fderiv_const_mul hd]
    rfl
  have htest : IsTestFunction φ := ⟨contDiff_const.mul (hΨ s).1, (hΨ s).2.mul_left⟩
  have hmass : ∫ x, ‖φ x‖ ^ 2 = 1 := by
    simp only [hφ, hnorm]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hs.ne'
  have hen : en h W Finset.univ φ = (m s)⁻¹ * e s := by
    have h1 : kinS Finset.univ φ = (m s)⁻¹ * kinS Finset.univ (Ψ s) := by
      simp only [kinS, hder, hnorm, integral_const_mul, ← Finset.mul_sum]
    have h2 : ∫ x, W x * ‖φ x‖ ^ 2 = (m s)⁻¹ * ∫ x, W x * ‖Ψ s x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hφ, hnorm]
      ring
    simp only [hedef, en, h1, h2]
    ring
  refine ⟨s, φ, ⟨htest, hmass⟩, tsupport_mul_subset_right, ?_⟩
  rw [hen, hE, inv_mul_le_iff₀ hs, mul_comm]
  exact hes

/-- The step `b = h^(2/5)`, `s = √h`: the elementary facts for small `h`. -/
theorem small_h {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1 / 10 ^ 8) :
    h ^ (2 / 5 : ℝ) ≤ 1 / 1000 ∧ √h ≤ h ^ (2 / 5 : ℝ) / 2 ∧
      h ^ 2 / (h ^ (2 / 5 : ℝ)) ^ 2 = h ^ (6 / 5 : ℝ) ∧
      (h ^ (2 / 5 : ℝ)) ^ 3 = h ^ (6 / 5 : ℝ) := by
  have hpow : ∀ n : ℕ, (h ^ (2 / 5 : ℝ)) ^ n = h ^ (2 / 5 * n : ℝ) := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
  have hb : 0 < h ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hh _
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ hb.le (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
    rw [hpow, show (2 / 5 * (5 : ℕ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    refine (pow_le_pow_left₀ hh.le h1 2).trans (by norm_num)
  · refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg h) (by positivity)
      (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    have e1 : √h ^ 10 = h ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hh.le]
    have e2 : (h ^ (2 / 5 : ℝ)) ^ 10 = h ^ 4 := by
      rw [hpow, show (2 / 5 * (10 : ℕ) : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    rw [div_pow, e1, e2, le_div_iff₀ (by norm_num)]
    have h2 : h * 2 ^ 10 ≤ 1 := by
      have : h * 2 ^ 10 ≤ 1 / 10 ^ 8 * 2 ^ 10 := by gcongr
      exact this.trans (by norm_num)
    calc h ^ 5 * 2 ^ 10 = h ^ 4 * (h * 2 ^ 10) := by ring
      _ ≤ h ^ 4 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = h ^ 4 := mul_one _
  · rw [hpow, ← Real.rpow_natCast h 2, ← Real.rpow_sub hh]
    norm_num
  · rw [hpow]
    norm_num

end Results.DiluteGas
