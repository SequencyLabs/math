import Results.Exchange.Comparison.Weak

/-! Package B3: the weak inequality for a function that is a supersolution off a set where the
test function vanishes. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange
namespace Cmp

variable {n : ℕ}

/-! ## The bounded factors of a cut-off test function -/

/-- Away from the singular set, the derivative of the cut-off is bounded. -/
theorem abs_fderiv_eta_le_away (C : Fin n → E3) {ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hM : ∀ ρ : ℝ, 0 < ρ → ∀ x v : Pos n, |fderiv ℝ (eta C ρ) x v| ≤ M * ‖v‖ * Qw C x)
    (x v : Pos n) : |fderiv ℝ (eta C ρ) x v| ≤ M * ‖v‖ * ∑ _k : Idx n, 1 / ρ := by
  have hN0 : (0 : ℝ) ≤ ∑ _k : Idx n, 1 / ρ := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hx : x ∈ tsupport (eta C ρ)
  · exact (hM ρ hρ x v).trans (mul_le_mul_of_nonneg_left
      (Qw_le_of_away C hρ (tsupport_eta_subset C hρ hx)) (by positivity))
  · rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply, abs_zero]
    positivity

/-- The potential times the cut-off is bounded. -/
theorem abs_V_eta_le (C : Fin n → E3) {V : Pos n → ℝ} {c : ℝ} (hV : ∀ x, |V x| ≤ Qw C x + c)
    {ρ : ℝ} (hρ : 0 < ρ) (x : Pos n) : |V x * eta C ρ x| ≤ (∑ _k : Idx n, 1 / ρ) + |c| := by
  have hN0 : (0 : ℝ) ≤ ∑ _k : Idx n, 1 / ρ := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hx : eta C ρ x = 0
  · rw [hx, mul_zero, abs_zero]
    positivity
  · have h1 : |V x| ≤ (∑ _k : Idx n, 1 / ρ) + |c| := (hV x).trans
      (add_le_add (Qw_le_of_away C hρ (away_of_eta_ne_zero C hρ hx)) (le_abs_self c))
    rw [abs_mul, abs_of_nonneg (eta_nonneg C ρ x)]
    refine (mul_le_mul h1 (eta_le_one C ρ x) (eta_nonneg C ρ x) (by positivity)).trans_eq ?_
    rw [mul_one]

/-- The factor of the derivative of the test function. -/
def fac1 (C : Fin n → E3) (ρ : ℝ) (K : Set (Pos n)) (S : Pos n → ℝ) (p : Fin n × Fin 3) :
    Pos n → ℝ :=
  K.indicator fun x => 1 / 2 * (eta C ρ x * fderiv ℝ S x (bv p))

/-- The part of the second factor that comes from the derivative of the cut-off. -/
def fac2 (C : Fin n → E3) (ρ : ℝ) (K : Set (Pos n)) (S : Pos n → ℝ) : Pos n → ℝ :=
  K.indicator fun x => 1 / 2 * ∑ p, fderiv ℝ (eta C ρ) x (bv p) * fderiv ℝ S x (bv p)

/-- The part of the second factor that comes from the potential. -/
def fac3 (C : Fin n → E3) (ρ : ℝ) (K : Set (Pos n)) (V S : Pos n → ℝ) : Pos n → ℝ :=
  K.indicator fun x => V x * eta C ρ x * S x

/-- The first factor is in `L²`. -/
theorem memLp_fac1 (C : Fin n → E3) (ρ : ℝ) {K : Set (Pos n)} (hK : IsCompact K)
    {S : Pos n → ℝ} {L : ℝ} (hL : ∀ x ∈ K, ∀ v : Pos n, |fderiv ℝ S x v| ≤ L * ‖v‖)
    (p : Fin n × Fin 3) : MemLp (fac1 C ρ K S p) 2 volume := by
  refine memLp_of_bound_compact hK ?_ (M := L * ‖(bv p : Pos n)‖) (fun x hx => ?_)
    fun x hx => Set.indicator_of_notMem hx _
  · exact ((measurable_const.mul ((contDiff_eta C ρ).continuous.measurable.mul
      (measurable_fderiv_apply_const ℝ S _))).indicator hK.measurableSet).aestronglyMeasurable
  · rw [fac1, Set.indicator_of_mem hx]
    have h1 := hL x hx (bv p)
    have h2 : |eta C ρ x| ≤ 1 := by
      rw [abs_of_nonneg (eta_nonneg C ρ x)]
      exact eta_le_one C ρ x
    have h3 := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    have h4 := mul_nonneg (abs_nonneg (eta C ρ x)) (abs_nonneg (fderiv ℝ S x (bv p)))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith

/-- The second factor is in `L²`. -/
theorem memLp_fac2 (C : Fin n → E3) {ρ : ℝ} (hρ : 0 < ρ) {K : Set (Pos n)} (hK : IsCompact K)
    {S : Pos n → ℝ} {L : ℝ} (hL : ∀ x ∈ K, ∀ v : Pos n, |fderiv ℝ S x v| ≤ L * ‖v‖) :
    MemLp (fac2 C ρ K S) 2 volume := by
  obtain ⟨M, hM0, hM⟩ := exists_fderiv_eta_bound C
  have hN0 : (0 : ℝ) ≤ ∑ _k : Idx n, 1 / ρ := Finset.sum_nonneg fun _ _ => by positivity
  refine memLp_of_bound_compact hK ?_
    (M := 1 / 2 * ∑ p : Fin n × Fin 3,
      M * ‖(bv p : Pos n)‖ * (∑ _k : Idx n, 1 / ρ) * (L * ‖(bv p : Pos n)‖))
    (fun x hx => ?_) fun x hx => Set.indicator_of_notMem hx _
  · exact ((measurable_const.mul (Finset.measurable_sum _ fun p _ =>
      (measurable_fderiv_apply_const ℝ (eta C ρ) _).mul
        (measurable_fderiv_apply_const ℝ S _))).indicator hK.measurableSet).aestronglyMeasurable
  · rw [fac2, Set.indicator_of_mem hx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p _ => ?_)) (by norm_num)
    rw [abs_mul]
    exact mul_le_mul (abs_fderiv_eta_le_away C hρ hM0 hM x _) (hL x hx _) (abs_nonneg _)
      (by positivity)

/-- The third factor is in `L²`. -/
theorem memLp_fac3 (C : Fin n → E3) {V : Pos n → ℝ} (hVm : Measurable V) {c : ℝ}
    (hV : ∀ x, |V x| ≤ Qw C x + c) {ρ : ℝ} (hρ : 0 < ρ) {K : Set (Pos n)} (hK : IsCompact K)
    {S : Pos n → ℝ} (hSc : ContinuousOn S K) : MemLp (fac3 C ρ K V S) 2 volume := by
  obtain ⟨BS, hBS⟩ := hK.exists_bound_of_continuousOn hSc
  have hN0 : (0 : ℝ) ≤ ∑ _k : Idx n, 1 / ρ := Finset.sum_nonneg fun _ _ => by positivity
  refine memLp_of_bound_compact hK ?_ (M := ((∑ _k : Idx n, 1 / ρ) + |c|) * BS)
    (fun x hx => ?_) fun x hx => Set.indicator_of_notMem hx _
  · refine (aestronglyMeasurable_indicator_iff hK.measurableSet).2 ?_
    exact ((hVm.mul (contDiff_eta C ρ).continuous.measurable).aestronglyMeasurable).mul
      (hSc.aestronglyMeasurable hK.measurableSet)
  · rw [fac3, Set.indicator_of_mem hx, abs_mul]
    exact mul_le_mul (abs_V_eta_le C hV hρ x) (by simpa only [Real.norm_eq_abs] using hBS x hx)
      (abs_nonneg _) (by positivity)

/-! ## The weak inequality -/

/-- The inequality for a test function that is cut off away from the singular set. -/
theorem weak_cut (C : Fin n → E3) {V : Pos n → ℝ} (hVm : Measurable V) {c : ℝ}
    (hV : ∀ x, |V x| ≤ Qw C x + c) {Ω K : Set (Pos n)} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {S : Pos n → ℝ} (hSc : ContinuousOn S Ω)
    (hS2 : ∀ x ∈ Ω, x ∉ sing C → ContDiffAt ℝ 2 S x) {Z : Set (Pos n)} (hZ : MeasurableSet Z)
    (hsup : ∀ x ∈ Ω, x ∉ sing C → x ∉ Z → 0 ≤ -(1 / 2) * lapR S x + V x * S x)
    (w : H1Fun n) {f : Pos n → ℝ} (hf : ∀ x, w.ψ x = f x) (h0 : ∀ x, 0 ≤ f x)
    (hfZ : ∀ᵐ x, x ∈ Z → f x = 0) (hsupp : ∀ᶠ m in atTop, tsupport (mol m w) ⊆ K)
    {L : ℝ} (hL : ∀ x ∈ K, ∀ v : Pos n, |fderiv ℝ S x v| ≤ L * ‖v‖) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ (∑ p, ∫ x, gr w p x * fac1 C ρ K S p x)
      + ∫ x, f x * (fac2 C ρ K S x + fac3 C ρ K V S x) := by
  have haa : ∀ p, MemLp (fac1 C ρ K S p) 2 volume := memLp_fac1 C ρ hK hL
  have h2 : MemLp (fac2 C ρ K S) 2 volume := memLp_fac2 C hρ hK hL
  have h3 : MemLp (fac3 C ρ K V S) 2 volume := memLp_fac3 C hVm hV hρ hK (hSc.mono hKΩ)
  have hbb : MemLp (fun x => fac2 C ρ K S x + fac3 C ρ K V S x) 2 volume := h2.add h3
  have hN0 : (0 : ℝ) ≤ ∑ _k : Idx n, 1 / ρ := Finset.sum_nonneg fun _ _ => by positivity
  -- the bound of the residual away from the singular set
  have hAc : IsCompact (K ∩ {x | ∀ k, ρ ≤ ‖dv C k x‖}) := by
    refine hK.inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_dv C k).norm
  have hAΩ : K ∩ {x | ∀ k, ρ ≤ ‖dv C k x‖} ⊆ Ω ∩ (sing C)ᶜ :=
    fun x hx => ⟨hKΩ hx.1, not_sing_of_away C hρ hx.2⟩
  have hU : IsOpen (Ω ∩ (sing C)ᶜ) := hΩ.inter (isClosed_sing C).isOpen_compl
  have hSU : ∀ x ∈ Ω ∩ (sing C)ᶜ, ContDiffAt ℝ 2 S x := fun x hx => hS2 x hx.1 hx.2
  obtain ⟨Blap, hBlap⟩ := hAc.exists_bound_of_continuousOn ((continuousOn_lapR hSU).mono hAΩ)
  obtain ⟨BS, hBS⟩ := hK.exists_bound_of_continuousOn (hSc.mono hKΩ)
  obtain ⟨Mb, hMb0, hMb⟩ : ∃ Mb : ℝ, 0 ≤ Mb ∧
      ∀ x ∈ K ∩ {x | ∀ k, ρ ≤ ‖dv C k x‖}, -Mb ≤ -(1 / 2) * lapR S x + V x * S x := by
    refine ⟨1 / 2 * |Blap| + ((∑ _k : Idx n, 1 / ρ) + |c|) * |BS|, by positivity, fun x hx => ?_⟩
    have h1 : |lapR S x| ≤ |Blap| := by
      have := hBlap x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have h2 : |V x| ≤ (∑ _k : Idx n, 1 / ρ) + |c| := (hV x).trans
      (add_le_add (Qw_le_of_away C hρ hx.2) (le_abs_self c))
    have h3 : |S x| ≤ |BS| := by
      have := hBS x hx.1
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have h4 : |V x * S x| ≤ ((∑ _k : Idx n, 1 / ρ) + |c|) * |BS| := by
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have h5 := (abs_le.1 h4).1
    have h6 := (abs_le.1 h1).2
    linarith
  -- the limit of the mollified test functions
  set χ : Pos n → ℝ := (K ∩ Z).indicator fun _ => 1 with hχ
  have hχ2 : MemLp χ 2 volume := by
    refine memLp_of_bound_compact hK ?_ (M := 1) (fun x _ => ?_)
      fun x hx => Set.indicator_of_notMem (fun h : x ∈ K ∩ Z => hx h.1) _
    · exact (measurable_const.indicator (hK.measurableSet.inter hZ)).aestronglyMeasurable
    · by_cases h : x ∈ K ∩ Z
      · simp [hχ, Set.indicator_of_mem h]
      · simp [hχ, Set.indicator_of_notMem h]
  have hre : ∀ x, (w.ψ x).re = f x := fun x => by rw [hf, Complex.ofReal_re]
  have lim1 : Tendsto (fun m => (∑ p, ∫ x, fderiv ℝ (mol m w) x (bv p) * fac1 C ρ K S p x)
      + ∫ x, mol m w x * (fac2 C ρ K S x + fac3 C ρ K V S x)) atTop
      (𝓝 ((∑ p, ∫ x, gr w p x * fac1 C ρ K S p x)
        + ∫ x, f x * (fac2 C ρ K S x + fac3 C ρ K V S x))) := by
    have h := (tendsto_finsetSum Finset.univ fun p _ => tendsto_fderiv_mol w p (haa p)).add
      (tendsto_mol w hbb)
    simpa only [hre] using h
  have lim2 : Tendsto (fun m => -Mb * ∫ x, mol m w x * χ x) atTop (𝓝 0) := by
    have hz : ∫ x, (w.ψ x).re * χ x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hfZ] with x hx
      rw [Pi.zero_apply, hre]
      by_cases h : x ∈ K ∩ Z
      · rw [hx h.2, zero_mul]
      · simp [hχ, Set.indicator_of_notMem h]
    have h := (tendsto_mol w hχ2).const_mul (-Mb)
    rwa [hz, mul_zero] at h
  refine le_of_tendsto_of_tendsto lim2 lim1 ?_
  filter_upwards [hsupp] with m husupp
  have hus : ContDiff ℝ ∞ (mol m w) := contDiff_mol m w
  have hu0 : ∀ x, 0 ≤ mol m w x := mol_nonneg m w hf h0
  have huc : HasCompactSupport (mol m w) :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans husupp)
  have hu2 : MemLp (mol m w) 2 volume := (mollify_memLp m w.ψ_memLp).re
  have hdu2 : ∀ p, MemLp (fun x => fderiv ℝ (mol m w) x (bv p)) 2 volume := fun p => by
    simp only [fderiv_mol]
    exact (mollify_memLp m (w.grad_memLp p.1 p.2)).re
  have hgs : ContDiff ℝ ∞ (fun x => eta C ρ x * mol m w x) := (contDiff_eta C ρ).mul hus
  have hgc : HasCompactSupport (fun x => eta C ρ x * mol m w x) := huc.mul_left
  have hgA : tsupport (fun x => eta C ρ x * mol m w x) ⊆ K ∩ {x | ∀ k, ρ ≤ ‖dv C k x‖} :=
    fun x hx => ⟨husupp (tsupport_mul_subset_right hx),
      tsupport_eta_subset C hρ (tsupport_mul_subset_left hx)⟩
  obtain ⟨i1, e1⟩ := ibp hU hSU hgs hgc (hgA.trans hAΩ)
  have iG : ∀ p, Integrable fun x =>
      fderiv ℝ (fun x => eta C ρ x * mol m w x) x (bv p) * fderiv ℝ S x (bv p) := fun p =>
    (ibp_one hU hSU hgs hgc (hgA.trans hAΩ) (bv p)).1
  have i3 : ∀ p, Integrable fun x => fderiv ℝ (mol m w) x (bv p) * fac1 C ρ K S p x :=
    fun p => (hdu2 p).integrable_mul (haa p)
  have i4 : Integrable fun x => mol m w x * (fac2 C ρ K S x + fac3 C ρ K V S x) :=
    hu2.integrable_mul hbb
  -- the potential term
  have i5 : Integrable fun x => V x * (eta C ρ x * mol m w x) * S x := by
    have h : Integrable fun x => mol m w x * fac3 C ρ K V S x := hu2.integrable_mul h3
    refine h.congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [fac3, Set.indicator_of_mem hx]
      ring
    · have : mol m w x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (husupp h)
      simp [this]
  have hsum : ∀ x, ∑ p, fderiv ℝ (mol m w) x (bv p) * fac1 C ρ K S p x
        + mol m w x * (fac2 C ρ K S x + fac3 C ρ K V S x)
      = 1 / 2 * (∑ p, fderiv ℝ (fun x => eta C ρ x * mol m w x) x (bv p)
          * fderiv ℝ S x (bv p)) + V x * (eta C ρ x * mol m w x) * S x := by
    intro x
    have hdg : ∀ p : Fin n × Fin 3, fderiv ℝ (fun x => eta C ρ x * mol m w x) x (bv p)
        = eta C ρ x * fderiv ℝ (mol m w) x (bv p)
          + mol m w x * fderiv ℝ (eta C ρ) x (bv p) := fun p => by
      rw [fderiv_fun_mul ((contDiff_eta C ρ).differentiable (by simp) x)
        (hus.differentiable (by simp) x)]
      rfl
    by_cases hx : x ∈ K
    · have a1 : ∑ p, fderiv ℝ (mol m w) x (bv p) * (1 / 2 * (eta C ρ x * fderiv ℝ S x (bv p)))
          = 1 / 2 * (eta C ρ x * ∑ p, fderiv ℝ (mol m w) x (bv p) * fderiv ℝ S x (bv p)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      have a2 : ∑ p, (eta C ρ x * fderiv ℝ (mol m w) x (bv p)
              + mol m w x * fderiv ℝ (eta C ρ) x (bv p)) * fderiv ℝ S x (bv p)
          = eta C ρ x * (∑ p, fderiv ℝ (mol m w) x (bv p) * fderiv ℝ S x (bv p))
            + mol m w x * ∑ p, fderiv ℝ (eta C ρ) x (bv p) * fderiv ℝ S x (bv p) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      simp only [fac1, fac2, fac3, Set.indicator_of_mem hx, hdg]
      rw [a1, a2]
      ring
    · have h1 : mol m w x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (husupp h)
      have h2 : ∀ p : Fin n × Fin 3, fderiv ℝ (mol m w) x (bv p) = 0 := fun p => by
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (husupp h)), zero_apply]
      simp [h1, h2, hdg]
  have i1' : Integrable fun x => eta C ρ x * mol m w x * (-(1 / 2) * lapR S x) := by
    refine (i1.const_mul (-(1 / 2))).congr (.of_forall fun x => ?_)
    ring
  have hB : (∑ p, ∫ x, fderiv ℝ (mol m w) x (bv p) * fac1 C ρ K S p x)
        + ∫ x, mol m w x * (fac2 C ρ K S x + fac3 C ρ K V S x)
      = ∫ x, (eta C ρ x * mol m w x * (-(1 / 2) * lapR S x)
          + V x * (eta C ρ x * mol m w x) * S x) := by
    have iGs : Integrable fun x => ∑ p,
        fderiv ℝ (fun x => eta C ρ x * mol m w x) x (bv p) * fderiv ℝ S x (bv p) :=
      integrable_finsetSum _ fun p _ => iG p
    rw [← integral_finsetSum _ fun p _ => i3 p,
      ← integral_add (integrable_finsetSum _ fun p _ => i3 p) i4]
    simp only [hsum]
    rw [integral_add (iGs.const_mul _) i5, integral_add i1' i5, integral_const_mul,
      integral_finsetSum _ fun p _ => iG p, e1]
    have : ∫ x, eta C ρ x * mol m w x * (-(1 / 2) * lapR S x)
        = -(1 / 2) * ∫ x, eta C ρ x * mol m w x * lapR S x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by ring)
    rw [this]
    ring
  rw [hB, ← integral_const_mul]
  refine integral_mono ((hu2.integrable_mul hχ2).const_mul _) (i1'.add i5) fun x => ?_
  have eF : eta C ρ x * mol m w x * (-(1 / 2) * lapR S x)
        + V x * (eta C ρ x * mol m w x) * S x
      = eta C ρ x * mol m w x * (-(1 / 2) * lapR S x + V x * S x) := by ring
  change -Mb * (mol m w x * χ x) ≤ eta C ρ x * mol m w x * (-(1 / 2) * lapR S x)
    + V x * (eta C ρ x * mol m w x) * S x
  rw [eF]
  have hχ0 : 0 ≤ χ x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hlhs : -Mb * (mol m w x * χ x) ≤ 0 := by
    have := mul_nonneg hMb0 (mul_nonneg (hu0 x) hχ0)
    linarith
  by_cases hgx : eta C ρ x * mol m w x = 0
  · rw [hgx, zero_mul]
    exact hlhs
  have hxA : x ∈ K ∩ {x | ∀ k, ρ ≤ ‖dv C k x‖} :=
    hgA (subset_tsupport _ (Function.mem_support.2 hgx))
  have hg0 : 0 ≤ eta C ρ x * mol m w x := mul_nonneg (eta_nonneg C ρ x) (hu0 x)
  by_cases hxZ : x ∈ Z
  swap
  · exact hlhs.trans (mul_nonneg hg0 (hsup x (hAΩ hxA).1 (hAΩ hxA).2 hxZ))
  have hχ1 : χ x = 1 := Set.indicator_of_mem (show x ∈ K ∩ Z from ⟨hxA.1, hxZ⟩) _
  have hgu : eta C ρ x * mol m w x ≤ mol m w x :=
    mul_le_of_le_one_left (hu0 x) (eta_le_one C ρ x)
  rw [hχ1, mul_one]
  calc -Mb * mol m w x ≤ -Mb * (eta C ρ x * mol m w x) := by
        have := mul_le_mul_of_nonneg_left hgu hMb0
        linarith
    _ = eta C ρ x * mol m w x * (-Mb) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hMb x hxA) hg0

end Cmp
end Results.Exchange
