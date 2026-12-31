import Results.Exchange.Defs
import D69N.StatementSanity0

/-! Package B3: the singular set, the weight `∑ 1/r` and cut-offs away from the singular set. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Cmp

variable {n : ℕ}

/-- Indices of the singularities: electron–nucleus pairs and ordered pairs of electrons. -/
abbrev Idx (n : ℕ) := (Fin n × Fin n) ⊕ {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The linear part of the difference vector of a singularity. -/
def dL : Idx n → Pos n →L[ℝ] E3
  | .inl p => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p.1
  | .inr p => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p.1.1
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) p.1.2

/-- The constant part of the difference vector of a singularity. -/
def dc (C : Fin n → E3) : Idx n → E3
  | .inl p => C p.2
  | .inr _ => 0

/-- The difference vector of a singularity. -/
def dv (C : Fin n → E3) (k : Idx n) (x : Pos n) : E3 := dL k x - dc C k

/-- The difference vector for an electron and a nucleus. -/
theorem dv_inl (C : Fin n → E3) (p : Fin n × Fin n) (x : Pos n) :
    dv C (.inl p) x = x p.1 - C p.2 := rfl

/-- The difference vector for two electrons. -/
theorem dv_inr (C : Fin n → E3) (p : {p : Fin n × Fin n // p.1 ≠ p.2}) (x : Pos n) :
    dv C (.inr p) x = x p.1.1 - x p.1.2 := by simp [dv, dL, dc]

/-- The difference vectors are continuous. -/
theorem continuous_dv (C : Fin n → E3) (k : Idx n) : Continuous (dv C k) :=
  (dL k).continuous.sub continuous_const

/-- A point is singular when a difference vector vanishes. -/
theorem mem_sing_iff (C : Fin n → E3) (x : Pos n) : x ∈ sing C ↔ ∃ k, dv C k x = 0 := by
  constructor
  · rintro (⟨i, j, h⟩ | ⟨i, j, hij, h⟩)
    · exact ⟨.inl (i, j), by rw [dv_inl]; exact sub_eq_zero.2 h⟩
    · exact ⟨.inr ⟨(i, j), hij⟩, by rw [dv_inr]; exact sub_eq_zero.2 h⟩
  · rintro ⟨p | p, h⟩
    · rw [dv_inl] at h
      exact Or.inl ⟨p.1, p.2, sub_eq_zero.1 h⟩
    · rw [dv_inr] at h
      exact Or.inr ⟨p.1.1, p.1.2, p.2, sub_eq_zero.1 h⟩

/-- The singular set is closed. -/
theorem isClosed_sing (C : Fin n → E3) : IsClosed (sing C) := by
  have h : sing C = ⋃ k, {x | dv C k x = 0} := by
    ext x
    simp [mem_sing_iff]
  rw [h]
  exact isClosed_iUnion_of_finite fun k => isClosed_eq (continuous_dv C k) continuous_const

/-- The singular set has measure zero. -/
theorem volume_sing (C : Fin n → E3) : volume (sing C) = 0 := by
  have h : sing C = ⋃ k, {x | dv C k x = 0} := by
    ext x
    simp [mem_sing_iff]
  rw [h]
  refine measure_iUnion_null fun k => ?_
  rcases k with p | p
  · have e : {x : Pos n | dv C (.inl p) x = 0} = {x : Pos n | x p.1 = C p.2} := by
      ext x
      simp [dv_inl, sub_eq_zero]
    rw [e]
    exact volume_electron_at n p.1 (C p.2)
  · have e : {x : Pos n | dv C (.inr p) x = 0} = {x : Pos n | x p.1.1 = x p.1.2} := by
      ext x
      simp [dv_inr, sub_eq_zero]
    rw [e]
    exact volume_electrons_coincide n p.2

/-- The weight `∑ 1/r` over all singularities. -/
def Qw (C : Fin n → E3) (x : Pos n) : ℝ := ∑ k, 1 / ‖dv C k x‖

/-- The weight is nonnegative. -/
theorem Qw_nonneg (C : Fin n → E3) (x : Pos n) : 0 ≤ Qw C x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The weight is form bounded. -/
theorem isWeight_Qw (C : Fin n → E3) : ScalarSpace.IsWeight (Qw C) := by
  refine ScalarSpace.IsWeight.sum Finset.univ fun k => ?_
  rcases k with p | p
  · exact ScalarSpace.isWeight_attraction p.1 (C p.2)
  · have e : (fun x => 1 / ‖dv C (.inr p) x‖) = fun x : Pos n => 1 / ‖x p.1.1 - x p.1.2‖ := by
      funext x
      rw [dv_inr]
    rw [e]
    exact ScalarSpace.isWeight_repulsion p.1.1 p.1.2

/-- Away from the singular set the weight is bounded. -/
theorem Qw_le_of_away (C : Fin n → E3) {ρ : ℝ} (hρ : 0 < ρ) {x : Pos n}
    (h : ∀ k, ρ ≤ ‖dv C k x‖) : Qw C x ≤ ∑ _k : Idx n, 1 / ρ :=
  Finset.sum_le_sum fun k _ => one_div_le_one_div_of_le hρ (h k)

/-! ## The cut-off -/

/-- The cut-off of one singularity: `0` for `r ≤ ρ` and `1` for `r ≥ 2ρ`. -/
def eta1 (C : Fin n → E3) (ρ : ℝ) (k : Idx n) (x : Pos n) : ℝ :=
  1 - cutoffProfile (ρ⁻¹ • dv C k x)

/-- The cut-off away from the singular set. -/
def eta (C : Fin n → E3) (ρ : ℝ) (x : Pos n) : ℝ := ∏ k, eta1 C ρ k x

/-- The cut-off is between `0` and `1`, factor by factor. -/
theorem eta1_mem (C : Fin n → E3) (ρ : ℝ) (k : Idx n) (x : Pos n) :
    0 ≤ eta1 C ρ k x ∧ eta1 C ρ k x ≤ 1 := by
  have h1 := cutoffProfile_nonneg (ρ⁻¹ • dv C k x)
  have h2 := cutoffProfile_le_one (ρ⁻¹ • dv C k x)
  unfold eta1
  constructor <;> linarith

/-- The cut-off is nonnegative. -/
theorem eta_nonneg (C : Fin n → E3) (ρ : ℝ) (x : Pos n) : 0 ≤ eta C ρ x :=
  Finset.prod_nonneg fun k _ => (eta1_mem C ρ k x).1

/-- The cut-off is at most `1`. -/
theorem eta_le_one (C : Fin n → E3) (ρ : ℝ) (x : Pos n) : eta C ρ x ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ => (eta1_mem C ρ k x).1) fun k _ => (eta1_mem C ρ k x).2

/-- The cut-off is smooth. -/
theorem contDiff_eta (C : Fin n → E3) (ρ : ℝ) : ContDiff ℝ ∞ (eta C ρ) :=
  contDiff_prod fun k _ => contDiff_const.sub
    (cutoffProfile_contDiff.comp (((dL k).contDiff.sub contDiff_const).const_smul ρ⁻¹))

/-- The norm of the rescaled difference vector. -/
theorem norm_scaled {ρ : ℝ} (hρ : 0 < ρ) (v : E3) : ‖ρ⁻¹ • v‖ = ‖v‖ / ρ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div]

/-- The cut-off vanishes near the singular set. -/
theorem eta_eq_zero (C : Fin n → E3) {ρ : ℝ} (hρ : 0 < ρ) {x : Pos n} {k : Idx n}
    (h : ‖dv C k x‖ ≤ ρ) : eta C ρ x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have h1 : cutoffProfile (ρ⁻¹ • dv C k x) = 1 :=
    cutoffProfile_eq_one (by rw [norm_scaled hρ, div_le_one hρ]; exact h)
  rw [eta1, h1, sub_self]

/-- A point with `η ≠ 0` is away from the singular set. -/
theorem away_of_eta_ne_zero (C : Fin n → E3) {ρ : ℝ} (hρ : 0 < ρ) {x : Pos n}
    (h : eta C ρ x ≠ 0) (k : Idx n) : ρ ≤ ‖dv C k x‖ := by
  by_contra hc
  exact h (eta_eq_zero C hρ (not_le.1 hc).le)

/-- The support of the cut-off stays away from the singular set. -/
theorem tsupport_eta_subset (C : Fin n → E3) {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (eta C ρ) ⊆ {x | ∀ k, ρ ≤ ‖dv C k x‖} := by
  refine closure_minimal (fun x hx k => away_of_eta_ne_zero C hρ hx k) ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_dv C k).norm

/-- A point away from the singular set is not singular. -/
theorem not_sing_of_away (C : Fin n → E3) {ρ : ℝ} (hρ : 0 < ρ) {x : Pos n}
    (h : ∀ k, ρ ≤ ‖dv C k x‖) : x ∉ sing C := by
  rw [mem_sing_iff]
  rintro ⟨k, hk⟩
  have := h k
  rw [hk, norm_zero] at this
  linarith

/-- The derivative of the profile vanishes outside `1 ≤ r ≤ 2`. -/
theorem fderiv_profile_ne_zero {y : E3} (h : fderiv ℝ cutoffProfile y ≠ 0) :
    1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 := by
  constructor
  · by_contra hc
    push Not at hc
    have he : cutoffProfile =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hc] with z hz
      exact cutoffProfile_eq_one (le_of_lt hz)
    exact h (by rw [he.fderiv_eq]; simp)
  · by_contra hc
    push Not at hc
    have he : cutoffProfile =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show y ∈ {z : E3 | (2 : ℝ) < ‖z‖} from hc)] with z hz
      exact cutoffProfile_eq_zero (le_of_lt hz)
    exact h (by rw [he.fderiv_eq]; simp)

/-- The linear parts have norm at most `2`. -/
theorem norm_dL_apply_le (k : Idx n) (v : Pos n) : ‖dL k v‖ ≤ 2 * ‖v‖ := by
  rcases k with p | p
  · change ‖v p.1‖ ≤ 2 * ‖v‖
    linarith [norm_le_pi_norm v p.1, norm_nonneg v]
  · change ‖v p.1.1 - v p.1.2‖ ≤ 2 * ‖v‖
    linarith [norm_sub_le (v p.1.1) (v p.1.2), norm_le_pi_norm v p.1.1, norm_le_pi_norm v p.1.2]

/-- The derivative of one factor. -/
theorem hasFDerivAt_eta1 (C : Fin n → E3) (ρ : ℝ) (k : Idx n) (x : Pos n) :
    HasFDerivAt (eta1 C ρ k)
      (-((fderiv ℝ cutoffProfile (ρ⁻¹ • dv C k x)).comp (ρ⁻¹ • dL k))) x := by
  have h1 : HasFDerivAt (fun x => ρ⁻¹ • dv C k x) (ρ⁻¹ • dL k) x :=
    ((dL k).hasFDerivAt.sub_const (dc C k)).const_smul ρ⁻¹
  have h2 := ((cutoffProfile_contDiff.differentiable (by simp))
    (ρ⁻¹ • dv C k x)).hasFDerivAt.comp x h1
  exact h2.const_sub 1

/-- The derivative of one factor is bounded by a multiple of `1/r`, uniformly in `ρ`. -/
theorem abs_fderiv_eta1_le (C : Fin n → E3) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y : E3, ‖fderiv ℝ cutoffProfile y‖ ≤ M) {ρ : ℝ} (hρ : 0 < ρ) (k : Idx n)
    (x v : Pos n) : |fderiv ℝ (eta1 C ρ k) x v| ≤ 4 * M * ‖v‖ * (1 / ‖dv C k x‖) := by
  rw [(hasFDerivAt_eta1 C ρ k x).fderiv]
  by_cases h : fderiv ℝ cutoffProfile (ρ⁻¹ • dv C k x) = 0
  · rw [h]
    simp only [ContinuousLinearMap.zero_comp, neg_zero, zero_apply, abs_zero]
    positivity
  · obtain ⟨h1, h2⟩ := fderiv_profile_ne_zero h
    rw [norm_scaled hρ] at h1 h2
    rw [one_le_div hρ] at h1
    rw [div_le_iff₀ hρ] at h2
    have hd : 0 < ‖dv C k x‖ := lt_of_lt_of_le hρ h1
    have hinv : ρ⁻¹ ≤ 2 * (1 / ‖dv C k x‖) := by
      rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ hρ hd]
      linarith
    simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply, abs_neg, map_smul,
      smul_eq_mul, abs_mul, abs_inv, abs_of_pos hρ]
    have h3 : |fderiv ℝ cutoffProfile (ρ⁻¹ • dv C k x) (dL k v)| ≤ M * (2 * ‖v‖) := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hM _) (norm_dL_apply_le k v) (norm_nonneg _) hM0)
    refine (mul_le_mul hinv h3 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring

/-- The derivative of the cut-off is bounded by a multiple of the weight, uniformly in `ρ`. -/
theorem exists_fderiv_eta_bound (C : Fin n → E3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ : ℝ, 0 < ρ → ∀ x v : Pos n,
      |fderiv ℝ (eta C ρ) x v| ≤ M * ‖v‖ * Qw C x := by
  obtain ⟨M, hM0, hM⟩ := exists_fderiv_cutoffProfile_bound
  refine ⟨4 * M, by positivity, fun ρ hρ x v => ?_⟩
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun k => eta1 C ρ k) (x := x)
    fun k _ => (hasFDerivAt_eta1 C ρ k x).differentiableAt.hasFDerivAt
  have e : eta C ρ = fun x => ∏ k, eta1 C ρ k x := rfl
  rw [e, h.fderiv, sum_apply, Qw, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [smul_apply, smul_eq_mul, abs_mul]
  have h1 : |∏ j ∈ Finset.univ.erase k, eta1 C ρ j x| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (eta1_mem C ρ j x).1)]
    exact Finset.prod_le_one₀ (fun j _ => (eta1_mem C ρ j x).1) fun j _ => (eta1_mem C ρ j x).2
  refine (mul_le_mul h1 (abs_fderiv_eta1_le C hM0 hM hρ k x v) (abs_nonneg _) zero_le_one).trans
    (le_of_eq (one_mul _))

/-- Off the singular set the cut-off is eventually `1`, with derivative `0`. -/
theorem eventually_eta (C : Fin n → E3) {x : Pos n} (hx : x ∉ sing C) {ρ : ℕ → ℝ}
    (hρ0 : ∀ m, 0 < ρ m) (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ m in atTop, eta C (ρ m) x = 1 ∧ fderiv ℝ (eta C (ρ m)) x = 0 := by
  have h : ∀ᶠ m in atTop, ∀ k, 2 * ρ m < ‖dv C k x‖ := by
    rw [eventually_all]
    intro k
    have hd : 0 < ‖dv C k x‖ := by
      rw [norm_pos_iff]
      exact fun h0 => hx ((mem_sing_iff C x).2 ⟨k, h0⟩)
    have h2 : Tendsto (fun m => 2 * ρ m) atTop (𝓝 0) := by simpa using hρ.const_mul 2
    exact h2.eventually_lt_const hd
  filter_upwards [h] with m hm
  have hopen : IsOpen {y | ∀ k, 2 * ρ m < ‖dv C k y‖} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_dv C k).norm
  have h1 : ∀ y, (∀ k, 2 * ρ m < ‖dv C k y‖) → eta C (ρ m) y = 1 := fun y hy => by
    refine Finset.prod_eq_one fun k _ => ?_
    have h0 : cutoffProfile ((ρ m)⁻¹ • dv C k y) = 0 :=
      cutoffProfile_eq_zero (by rw [norm_scaled (hρ0 m), le_div_iff₀ (hρ0 m)]; exact (hy k).le)
    rw [eta1, h0, sub_zero]
  have he : eta C (ρ m) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hopen.mem_nhds hm] with y hy using h1 y hy
  exact ⟨h1 x hm, by rw [he.fderiv_eq]; simp⟩

end Cmp
end Results.Exchange
