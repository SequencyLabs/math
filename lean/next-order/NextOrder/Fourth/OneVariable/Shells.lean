module

public import NextOrder.Fourth.OneVariable.ShellForm
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Momentum shells

The momentum `2πhζ'` orthogonal to the coordinate direction `i` is cut into the shells
`τj ≤ |2πhζ'|² < τ(j+1)`, `j < J`, and the exterior `|2πhζ'|² ≥ τJ`.

* `lower_orbital`: the lower bound for the kinetic energy of one orbital, summed over the shells.
* `sum_shell_le`, `le_sum_shell`: sums over shells and integrals over `ℝ^n`.
* `volume_kin_lt`, `integral_kin`: `|{|2πhζ|² < s}|` and `∫ (s-|2πhζ|²)_+ dζ`.
* `shells_energy_le`, `shells_energy_ge`, `shells_density`: the sums that occur in the bounds.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology FourierTransform NextOrder.Asm
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped InnerProductSpace ComplexConjugate Real ENNReal

namespace NextOrder.Fourth.OV

variable {n : ℕ} {h τ : ℝ}

/-- `|2πhζ|²`. -/
def kin (h : ℝ) (ζ : Pos n) : ℝ := ‖(2*π*h) • ζ‖^2

/-- The shell `τj ≤ |2πhζ|² < τ(j+1)`. -/
def shell (n : ℕ) (h τ : ℝ) (j : ℕ) : Set (Pos n) := {ζ | τ * j ≤ kin h ζ ∧ kin h ζ < τ * (j+1)}

/-- The exterior `|2πhζ|² ≥ t`. -/
def outer (n : ℕ) (h t : ℝ) : Set (Pos n) := {ζ | t ≤ kin h ζ}

theorem kin_nonneg (h : ℝ) (ζ : Pos n) : 0 ≤ kin h ζ := sq_nonneg _

theorem continuous_kin (h : ℝ) : Continuous (kin (n := n) h) := by unfold kin; fun_prop

theorem measurableSet_shell (n : ℕ) (h τ : ℝ) (j : ℕ) : MeasurableSet (shell n h τ j) :=
  (measurableSet_le measurable_const (continuous_kin h).measurable).inter
    (measurableSet_lt (continuous_kin h).measurable measurable_const)

theorem measurableSet_outer (n : ℕ) (h t : ℝ) : MeasurableSet (outer n h t) :=
  measurableSet_le measurable_const (continuous_kin h).measurable

theorem ind_of_mem {S : Set (Pos n)} {ζ : Pos n} (hζ : ζ ∈ S) : ind S ζ = 1 :=
  indicator_of_mem hζ _

theorem ind_of_notMem {S : Set (Pos n)} {ζ : Pos n} (hζ : ζ ∉ S) : ind S ζ = 0 :=
  indicator_of_notMem hζ _

theorem mem_shell {j : ℕ} {ζ : Pos n} :
    ζ ∈ shell n h τ j ↔ τ * j ≤ kin h ζ ∧ kin h ζ < τ * (j+1) := Iff.rfl

theorem mem_outer {t : ℝ} {ζ : Pos n} : ζ ∈ outer n h t ↔ t ≤ kin h ζ := Iff.rfl

theorem ind_outer_zero (h : ℝ) (ζ : Pos n) : ind (outer n h (τ * (0:ℕ))) ζ = 1 := by
  refine ind_of_mem (mem_outer.2 ?_)
  rw [Nat.cast_zero, mul_zero]; exact kin_nonneg h ζ

theorem ind_outer_succ (hτ : 0 < τ) (h : ℝ) (j : ℕ) (ζ : Pos n) :
    ind (outer n h (τ * j)) ζ = ind (shell n h τ j) ζ + ind (outer n h (τ * (j+1 : ℕ))) ζ := by
  have hlt : τ * j < τ * (j+1) := by nlinarith
  have e : τ * ((j+1 : ℕ) : ℝ) = τ * (j+1) := by push_cast; ring
  by_cases h1 : τ * j ≤ kin h ζ
  · rw [ind_of_mem (mem_outer.2 h1)]
    by_cases h2 : kin h ζ < τ * (j+1)
    · rw [ind_of_mem (mem_shell.2 ⟨h1, h2⟩),
        ind_of_notMem fun h3 => absurd (mem_outer.1 h3) (by rw [e]; exact not_le.2 h2), add_zero]
    · rw [ind_of_notMem fun h3 => h2 (mem_shell.1 h3).2,
        ind_of_mem (mem_outer.2 (by rw [e]; exact not_lt.1 h2)), zero_add]
  · rw [ind_of_notMem fun h3 => h1 (mem_outer.1 h3),
      ind_of_notMem fun h3 => h1 (mem_shell.1 h3).1, ind_of_notMem fun h3 => ?_, add_zero]
    have h4 := mem_outer.1 h3
    rw [e] at h4
    exact h1 (hlt.le.trans h4)

/-- Telescoping sums over the shells. -/
theorem sum_of_split {M : Type*} [AddCommMonoid M] (F G : ℕ → M) (h : ∀ j, F j = G j + F (j+1))
    (J : ℕ) : F 0 = (∑ j ∈ Finset.range J, G j) + F J := by
  induction J with
  | zero => simp
  | succ J ih => rw [ih, Finset.sum_range_succ, add_assoc, ← h J]

theorem sum_ind_shell (hτ : 0 < τ) (h : ℝ) (J : ℕ) (ζ : Pos n) :
    (∑ j ∈ Finset.range J, ind (shell n h τ j) ζ) + ind (outer n h (τ * J)) ζ = 1 := by
  rw [← sum_of_split (fun j : ℕ => ind (outer n h (τ * j)) ζ) _
    (fun j => ind_outer_succ hτ h j ζ) J]
  exact ind_outer_zero h ζ

/-! ## Splitting of the energies -/

section Split
variable {S T R : Set (Pos n)} (hS : MeasurableSet S) (hT : MeasurableSet T)
  (hR : ∀ ζ, ind R ζ = ind S ζ + ind T ζ)
include hS hT hR

theorem PiP_split (i : Fin (n+1)) (g : L2 (n+1)) : PiP i R g = PiP i S g + PiP i T g := by
  have h1 : PiP i R = PiP i S + PiP i T := by
    rw [PiP, PiP, PiP, ← Kinetic.fourierMul_add (memLp_top_indP i hS) (memLp_top_indP i hT)]
    congr 1; funext ζ
    rw [hR, ofReal_add]
  rw [h1]; rfl

omit hS hT in
theorem ind_mul_ind (ζ : Pos n) : ind S ζ * ind T ζ = 0 := by
  have h1 := hR ζ
  rcases ind_mem S ζ with h2 | h2 <;> rcases ind_mem T ζ with h3 | h3 <;>
    rcases ind_mem R ζ with h4 | h4 <;> rw [h2, h3, h4] at h1 <;> rw [h2, h3] <;>
    first | norm_num; done | norm_num at h1

theorem dirichlet_split (i : Fin (n+1)) (g : L2 (n+1)) :
    dirichlet (PiP i R g : Pos (n+1) → ℂ) =
      dirichlet (PiP i S g : Pos (n+1) → ℂ) + dirichlet (PiP i T g : Pos (n+1) → ℂ) := by
  have hRm : MemLp (fun ζ => (ind R (spl i ζ).2 : ℂ)) ∞ (volume : Measure (Pos (n+1))) := by
    simp only [hR, ofReal_add]
    exact (memLp_top_indP i hS).add (memLp_top_indP i hT)
  have hm : AEMeasurable (fun ζ : Pos (n+1) => ENNReal.ofReal ((2 * π * ‖ζ‖)^2) *
      ‖(𝓕 (PiP i T g) : L2 (n+1)) ζ‖ₑ^2) volume :=
    (by fun_prop : Measurable fun ζ : Pos (n+1) =>
      ENNReal.ofReal ((2 * π * ‖ζ‖)^2)).aemeasurable.mul (Kinetic.aemeasurable_enorm_sq _)
  rw [Kinetic.dirichlet_eq_fourier, Kinetic.dirichlet_eq_fourier, Kinetic.dirichlet_eq_fourier,
    ← lintegral_add_right' _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [Kinetic.fourier_fourierMul_ae hRm g,
    Kinetic.fourier_fourierMul_ae (memLp_top_indP i hS) g,
    Kinetic.fourier_fourierMul_ae (memLp_top_indP i hT) g] with ζ h1 h2 h3
  rw [PiP, PiP, PiP, h1, h2, h3, hR, ← mul_add]
  congr 1
  have h4 := ind_mul_ind hR (spl i ζ).2
  rcases ind_mem S (spl i ζ).2 with h5 | h5 <;> rcases ind_mem T (spl i ζ).2 with h6 | h6 <;>
    rw [h5, h6] at h4 ⊢ <;> simp at h4 ⊢

theorem form_split {W : L2 (n+1) →L[ℂ] L2 (n+1)} (i : Fin (n+1)) (hWS : Commute W (PiP i S))
    (hWT : Commute W (PiP i T)) (g : L2 (n+1)) : ⟪PiP i R g, W (PiP i R g)⟫_ℂ =
      ⟪PiP i S g, W (PiP i S g)⟫_ℂ + ⟪PiP i T g, W (PiP i T g)⟫_ℂ := by
  have h0 : PiP i S * PiP i T = 0 := by
    rw [PiP, PiP, ← Kinetic.fourierMul_mul (memLp_top_indP i hS) (memLp_top_indP i hT)]
    have : (fun ζ : Pos (n+1) => (ind S (spl i ζ).2 : ℂ) * (ind T (spl i ζ).2 : ℂ)) =
        fun _ => 0 := by
      funext ζ; rw [← ofReal_mul, ind_mul_ind hR, ofReal_zero]
    rw [this, Kinetic.fourierMul_zero]
  have h0' : PiP i T * PiP i S = 0 := by
    rw [← h0]; exact (Kinetic.fourierMul_commute _ _).eq
  have key {A B : Set (Pos n)} (hc : Commute W (PiP i B)) (h1 : PiP i A * PiP i B = 0) :
      ⟪PiP i A g, W (PiP i B g)⟫_ℂ = 0 := by
    have e1 : W (PiP i B g) = PiP i B (W g) :=
      congrArg (fun L : L2 (n+1) →L[ℂ] L2 (n+1) => L g) hc.eq
    have e2 : PiP i A (PiP i B (W g)) = 0 :=
      congrArg (fun L : L2 (n+1) →L[ℂ] L2 (n+1) => L (W g)) h1
    rw [e1, ← (isSelfAdjoint_PiP i A).adjoint_eq, ContinuousLinearMap.adjoint_inner_left, e2,
      inner_zero_right]
  rw [PiP_split hS hT hR i g, map_add, inner_add_left, inner_add_right, inner_add_right,
    key hWT h0, key hWS h0']
  ring

end Split

/-! ## The lower bound for one orbital -/

/-- **One orbital.**  If `τJ ≥ v₁ ≥ V`, then `∫ V|g|² ≤ h²∫|∇g|² + ∑_{j<J} ‖lowF_{τj}(A)AΠ_jg‖²`. -/
theorem lower_orbital {c v1 : ℝ} {V : ℝ → ℝ} (P : PotR V v1 c) (hv : v1 < c) (hh : 0 < h)
    (hτ : 0 < τ) {J : ℕ} (hJ : v1 ≤ τ * J) (i : Fin (n+1)) (g : L2 (n+1)) :
    ∫⁻ x, ENNReal.ofReal (V (x i)) * ‖g x‖ₑ^2 ≤
      ENNReal.ofReal (h^2) * dirichlet (g : Pos (n+1) → ℂ) + ∑ j ∈ Finset.range J,
        ‖fcal (lowF c (τ*j)) (AP i h c V) ((AP i h c V * PiP i (shell n h τ j)) g)‖ₑ^2 := by
  have mS := measurableSet_shell n h τ
  have mO := fun t => measurableSet_outer n h t
  have h1 : PiP i (outer n h (τ * (0:ℕ))) g = g := by
    have : PiP (n := n) i (outer n h (τ * (0:ℕ))) = 1 := by
      rw [PiP]
      simp only [ind_outer_zero, ofReal_one]
      exact Kinetic.fourierMul_one
    rw [this]; rfl
  -- the two energies
  have hD := sum_of_split (fun j : ℕ => dirichlet (PiP i (outer n h (τ * j)) g : Pos (n+1) → ℂ)) _
    (fun j => dirichlet_split (mS j) (mO _) (ind_outer_succ hτ h j) i g) J
  have hE := sum_of_split (fun j : ℕ => (⟪PiP i (outer n h (τ * j)) g,
      WP i V (PiP i (outer n h (τ * j)) g)⟫_ℂ).re)
    (fun j : ℕ => (⟪PiP i (shell n h τ j) g, WP i V (PiP i (shell n h τ j) g)⟫_ℂ).re)
    (fun j => by
      beta_reduce
      rw [form_split (mS j) (mO _) (ind_outer_succ hτ h j) i (commute_WP_PiP P i (mS j))
        (commute_WP_PiP P i (mO _)), add_re]) J
  beta_reduce at hD hE
  rw [h1] at hD hE
  rw [← ofReal_form_WP P i g, hE, ENNReal.ofReal_add
    (Finset.sum_nonneg fun j _ => form_WP_nonneg P i _) (form_WP_nonneg P i _),
    ENNReal.ofReal_sum_of_nonneg fun j _ => form_WP_nonneg P i _, hD, mul_add, Finset.mul_sum,
    add_right_comm, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · rw [ofReal_form_WP P]
    exact lower_shell P hh i (by positivity) (fun ζ hζ => (mem_shell.1 hζ).1) (mS j)
      (congrArg (fun L : L2 (n+1) →L[ℂ] L2 (n+1) => L g) (PiP_mul_self i (mS j)))
  · rw [ofReal_form_WP P]
    have h2 := lower_shell (t := τ * J) P hh i (by positivity) (fun ζ hζ => mem_outer.1 hζ)
      (mO (τ * J))
      (congrArg (fun L : L2 (n+1) →L[ℂ] L2 (n+1) => L g) (PiP_mul_self i (mO (τ * J))))
    have h3 : fcal (lowF c (τ*J)) (AP i h c V) = 0 := by
      have h4 : fcal (lowF c (τ*J)) (AP i h c V) = fcal (fun _ => 0) (AP i h c V) :=
        fcal_congr_on fun a ha => lowF_eq_zero (by linarith [ev_ge P i h hv a ha])
      rw [h4, fcal_const 0 (isSelfAdjoint_AP i h c V), ofReal_zero]
      exact zero_smul ℂ _
    rw [h3, zero_apply, eNorm_zero, zero_pow two_ne_zero, add_zero] at h2
    exact h2

/-! ## Sums over the shells and integrals -/

/-- `|{|2πhζ|² < 1}| = (2πh)^{-n}|B₁|`. -/
def bN (n : ℕ) (h : ℝ) : ℝ := volume.real (Metric.ball (0 : Pos n) 1) / (2*π*h)^n

theorem setOf_kin_lt (hh : 0 < h) (s : ℝ) :
    {ζ : Pos n | kin h ζ < s} = Metric.ball 0 (√s / (2*π*h)) := by
  ext ζ
  rw [mem_ofPred_eq, mem_ball_zero_iff, lt_div_iff₀ (by positivity), kin, norm_smul,
    Real.norm_of_nonneg (by positivity), ← Real.lt_sqrt (by positivity), mul_comm]

theorem volume_kin_lt_ne_top (hh : 0 < h) (s : ℝ) : volume {ζ : Pos n | kin h ζ < s} ≠ ⊤ := by
  have h1 : {ζ : Pos n | kin h ζ < s} ⊆ {ζ : Pos n | kin h ζ < max s 0} :=
    fun ζ (hζ : kin h ζ < s) => show kin h ζ < max s 0 from hζ.trans_le (le_max_left _ _)
  refine ((measure_mono h1).trans_lt ?_).ne
  rw [setOf_kin_lt hh]
  exact measure_ball_lt_top

theorem volume_shell_ne_top (hh : 0 < h) (n : ℕ) (τ : ℝ) (j : ℕ) : volume (shell n h τ j) ≠ ⊤ :=
  ((measure_mono (t := {ζ : Pos n | kin h ζ < τ * (j+1)}) fun _ hζ =>
    (mem_shell.1 hζ).2).trans_lt (volume_kin_lt_ne_top hh (τ * (j+1))).lt_top).ne

/-- `|{|2πhζ|² < s}| = (2πh)^{-n}|B₁| s_+^{n/2}`. -/
theorem volume_kin_lt (hn : 1 ≤ n) (hh : 0 < h) (s : ℝ) :
    volume.real {ζ : Pos n | kin h ζ < s} = bN n h * max s 0 ^ (n/2 : ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt s 0 with hs | hs
  · have : {ζ : Pos n | kin h ζ < s} = ∅ :=
      eq_empty_of_forall_notMem fun ζ hζ => absurd (hζ.trans_le hs) (not_lt.2 (kin_nonneg h ζ))
    rw [this, measureReal_empty, max_eq_right hs, Real.zero_rpow (by positivity), mul_zero]
  · rw [setOf_kin_lt hh, max_eq_left hs.le, Measure.real,
      Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), bN, div_pow]
    have : √s ^ n = s ^ (n/2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring
    rw [this, Measure.real]; ring

/-- `∫ (s-|2πhζ|²)_+ dζ = (2πh)^{-n}|B₁| s_+^{n/2+1}/(n/2+1)`. -/
theorem integral_kin (hn : 1 ≤ n) (hh : 0 < h) (s : ℝ) :
    ∫ ζ : Pos n, max (s - kin h ζ) 0 = bN n h / (n/2 + 1) * max s 0 ^ (n/2 + 1 : ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases le_or_gt s 0 with hs | hs
  · have : (fun ζ : Pos n => max (s - kin h ζ) 0) = fun _ => 0 := by
      funext ζ; exact max_eq_right (by linarith [kin_nonneg h ζ])
    rw [this, integral_zero, max_eq_right hs, Real.zero_rpow (by positivity), mul_zero]
  set q := 2*π*h with hq
  have hq0 : 0 < q := by positivity
  set R := √s / q with hR
  have hR0 : 0 < R := div_pos (Real.sqrt_pos.2 hs) hq0
  have hqR : q^2 * R^2 = s := by
    rw [hR, div_pow, Real.sq_sqrt hs.le]; field_simp
  have e1 : (fun ζ : Pos n => max (s - kin h ζ) 0) =
      fun ζ => (fun y : ℝ => max (s - q^2 * y^2) 0) ‖ζ‖ := by
    funext ζ
    beta_reduce
    rw [kin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e2 : ∫ y in Ioi (0:ℝ), y^(m+1-1) • max (s - q^2 * y^2) 0 =
      ∫ y in (0:ℝ)..R, (s * y^m - q^2 * y^(m+2)) := by
    have e3 : (fun y : ℝ => y^(m+1-1) • max (s - q^2 * y^2) 0) =
        fun y => y^m * max (s - q^2 * y^2) 0 := by
      funext y; rw [Nat.add_sub_cancel, smul_eq_mul]
    have hsp : Ioi (0:ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR0.le).symm
    have h0 : ∀ y ∈ Ioi R, y^m * max (s - q^2 * y^2) 0 = 0 := fun y hy => by
      have : R^2 ≤ y^2 := pow_le_pow_left₀ hR0.le (le_of_lt hy) 2
      rw [max_eq_right (by nlinarith), mul_zero]
    have h1 : ∀ y ∈ Ioc 0 R, y^m * max (s - q^2 * y^2) 0 = s * y^m - q^2 * y^(m+2) := fun y hy => by
      have : y^2 ≤ R^2 := pow_le_pow_left₀ hy.1.le hy.2 2
      rw [max_eq_left (by nlinarith)]; ring
    rw [e3, hsp, setIntegral_union
      (disjoint_left.2 fun y (hy : y ∈ Ioc 0 R) hy' => absurd hy.2 (not_le.2 hy'))
      measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi h0, integral_zero, add_zero,
      setIntegral_congr_fun measurableSet_Ioc h1, intervalIntegral.integral_of_le hR0.le]
    · exact ((by fun_prop : Continuous fun y : ℝ => y^m * max (s - q^2 * y^2) 0).integrableOn_Icc
        (a := 0) (b := R)).mono_set Ioc_subset_Icc_self
    · exact (integrableOn_congr_fun h0 measurableSet_Ioi).2 integrableOn_zero
  have e4 : ∫ y in (0:ℝ)..R, (s * y^m - q^2 * y^(m+2)) =
      s * (R^(m+1)/(m+1)) - q^2 * (R^(m+3)/(m+3)) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    · push_cast; rw [zero_pow (by omega), zero_pow (by omega)]; ring
    · exact (by fun_prop : Continuous fun y : ℝ => s * y^m).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun y : ℝ => q^2 * y^(m+2)).intervalIntegrable _ _
  have e5 : √s ^ (m+1) = s ^ (((m+1 : ℕ) : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring
  rw [e1, integral_fun_norm_addHaar volume fun y : ℝ => max (s - q^2 * y^2) 0,
    finrank_euclideanSpace_fin, e2, e4, max_eq_left hs.le, Real.rpow_add hs, Real.rpow_one, ← e5,
    bN, ← hq]
  have e6 : R^(m+3) = R^(m+1) * R^2 := by ring
  have e7 : q^2 * (R^(m+3)/(m+3)) = s * (R^(m+1)/(m+3)) := by rw [e6, ← hqR]; ring
  have e8 : R^(m+1) = √s^(m+1) / q^(m+1) := by rw [hR, div_pow]
  rw [e7, e8]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp
  ring

theorem integrable_kin (hh : 0 < h) (s : ℝ) : Integrable fun ζ : Pos n => max (s - kin h ζ) 0 := by
  have hc : Continuous fun ζ : Pos n => max (s - kin h ζ) 0 := by
    have := continuous_kin (n := n) h; fun_prop
  refine Continuous.integrable_of_hasCompactSupport hc ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Pos n) (√(max s 0) / (2*π*h))) fun ζ hζ => ?_
  have h1 : kin h ζ < max s 0 := by
    by_contra h2
    exact hζ (max_eq_right (by linarith [not_lt.1 h2, le_max_left s 0]))
  have h2 : ζ ∈ {ζ : Pos n | kin h ζ < max s 0} := h1
  rw [setOf_kin_lt hh] at h2
  exact Metric.ball_subset_closedBall h2

/-- The step function with the value `G j` on the shell `j`. -/
def stepSum (n : ℕ) (h τ : ℝ) (J : ℕ) (G : ℕ → ℝ) (ζ : Pos n) : ℝ :=
  ∑ j ∈ Finset.range J, ind (shell n h τ j) ζ * G j

theorem integrable_ind {S : Set (Pos n)} (hS : MeasurableSet S) (hSb : volume S ≠ ⊤) :
    Integrable (ind S) := by
  unfold ind
  exact (integrable_indicator_iff hS).2 (integrableOn_const hSb)

theorem integral_ind {S : Set (Pos n)} (hS : MeasurableSet S) :
    ∫ ζ, ind S ζ = volume.real S := integral_indicator_one hS

theorem integrable_stepSum (hh : 0 < h) (n : ℕ) (τ : ℝ) (J : ℕ) (G : ℕ → ℝ) :
    Integrable (stepSum n h τ J G) :=
  integrable_finsetSum _ fun j _ => (integrable_ind (measurableSet_shell n h τ j)
    (volume_shell_ne_top hh n τ j)).mul_const _

theorem integral_stepSum (hh : 0 < h) (n : ℕ) (τ : ℝ) (J : ℕ) (G : ℕ → ℝ) :
    ∫ ζ, stepSum n h τ J G ζ = ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * G j := by
  unfold stepSum
  rw [integral_finsetSum _ fun j _ => (integrable_ind (measurableSet_shell n h τ j)
    (volume_shell_ne_top hh n τ j)).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_ind (measurableSet_shell n h τ j)]

theorem stepSum_cases (hτ : 0 < τ) (h : ℝ) (J : ℕ) (G : ℕ → ℝ) (ζ : Pos n) :
    (τ * J ≤ kin h ζ ∧ stepSum n h τ J G ζ = 0) ∨ ∃ j < J, ζ ∈ shell n h τ j ∧
      kin h ζ < τ * J ∧ stepSum n h τ J G ζ = G j := by
  have hdis : ∀ {j k : ℕ}, ζ ∈ shell n h τ j → ζ ∈ shell n h τ k → j ≤ k := fun {j k} h1 h2 => by
    have h3 : τ * j < τ * (k+1) := h1.1.trans_lt h2.2
    have h4 : (j:ℝ) < k + 1 := lt_of_mul_lt_mul_left h3 hτ.le
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
  rcases le_or_gt (τ * J) (kin h ζ) with h1 | h1
  · refine .inl ⟨h1, Finset.sum_eq_zero fun j hj => ?_⟩
    have h2 : ζ ∉ shell n h τ j := fun h3 => by
      have h4 : τ * (j+1) ≤ τ * J := by
        have : (j:ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
        gcongr
      linarith [h3.2]
    rw [ind, indicator_of_notMem h2, zero_mul]
  · right
    set j := ⌊kin h ζ / τ⌋₊ with hj
    have h0 : 0 ≤ kin h ζ / τ := div_nonneg (kin_nonneg h ζ) hτ.le
    have h2 : ζ ∈ shell n h τ j :=
      ⟨by have := Nat.floor_le h0; rw [le_div_iff₀ hτ] at this; linarith,
        by have := Nat.lt_floor_add_one (kin h ζ / τ); rw [div_lt_iff₀ hτ] at this; linarith⟩
    have h3 : j < J := by
      have : τ * j < τ * J := h2.1.trans_lt h1
      exact_mod_cast lt_of_mul_lt_mul_left this hτ.le
    refine ⟨j, h3, h2, h1, ?_⟩
    rw [stepSum, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 h3) fun k _ hk => ?_]
    · rw [ind, indicator_of_mem h2, one_mul]
    · have h4 : ζ ∉ shell n h τ k := fun h5 => hk (le_antisymm (hdis h5 h2) (hdis h2 h5))
      rw [ind, indicator_of_notMem h4, zero_mul]

theorem sum_shell_le (hh : 0 < h) (hτ : 0 < τ) {J : ℕ} {G : ℕ → ℝ} {F : Pos n → ℝ}
    (hF : Integrable F) (h0 : ∀ ζ, τ * J ≤ kin h ζ → 0 ≤ F ζ)
    (h1 : ∀ j < J, ∀ ζ ∈ shell n h τ j, kin h ζ < τ * J → G j ≤ F ζ) :
    ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * G j ≤ ∫ ζ, F ζ := by
  rw [← integral_stepSum hh]
  refine integral_mono (integrable_stepSum hh n τ J G) hF fun ζ => ?_
  rcases stepSum_cases hτ h J G ζ with ⟨h2, h3⟩ | ⟨j, h2, h3, h4, h5⟩
  · rw [h3]; exact h0 ζ h2
  · rw [h5]; exact h1 j h2 ζ h3 h4

theorem le_sum_shell (hh : 0 < h) (hτ : 0 < τ) {J : ℕ} {G : ℕ → ℝ} {F : Pos n → ℝ}
    (hF : Integrable F) (h0 : ∀ ζ, τ * J ≤ kin h ζ → F ζ ≤ 0)
    (h1 : ∀ j < J, ∀ ζ ∈ shell n h τ j, kin h ζ < τ * J → F ζ ≤ G j) :
    ∫ ζ, F ζ ≤ ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * G j := by
  rw [← integral_stepSum hh]
  refine integral_mono hF (integrable_stepSum hh n τ J G) fun ζ => ?_
  rcases stepSum_cases hτ h J G ζ with ⟨h2, h3⟩ | ⟨j, h2, h3, h4, h5⟩
  · rw [h3]; exact h0 ζ h2
  · rw [h5]; exact h1 j h2 ζ h3 h4

/-! ## The three sums -/

section Sums
variable (hn : 1 ≤ n) (hh : 0 < h) (hτ : 0 < τ) (J : ℕ)
include hn hh hτ

/-- `∑_j |S_j|(s-τj)_+ ≤ ∫ (s-|2πhζ|²)_+ dζ + τ|{|2πhζ|² < τJ}|`. -/
theorem shells_energy_le (s : ℝ) :
    ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * max (s - τ*j) 0 ≤
      bN n h / (n/2 + 1) * max s 0 ^ (n/2 + 1 : ℝ) + τ * (bN n h * (τ*J) ^ (n/2 : ℝ)) := by
  have hJ : 0 ≤ τ * J := by positivity
  have mB : MeasurableSet {ζ : Pos n | kin h ζ < τ * J} :=
    measurableSet_lt (continuous_kin h).measurable measurable_const
  have i1 := integrable_ind mB (volume_kin_lt_ne_top hh _)
  have i2 := integrable_kin (n := n) hh s
  have e1 := volume_kin_lt hn hh (τ * J)
  rw [max_eq_left hJ] at e1
  rw [← integral_kin hn hh s, ← e1, ← integral_ind mB, ← integral_const_mul,
    ← integral_add i2 (i1.const_mul τ)]
  refine sum_shell_le hh hτ (i2.add (i1.const_mul τ)) (fun ζ _ => ?_) fun j _ ζ hζ hlt => ?_
  · exact add_nonneg (le_max_right _ _) (mul_nonneg hτ.le (ind_nonneg _ _))
  · have h1 : ind {ζ : Pos n | kin h ζ < τ * J} ζ = 1 := by rw [ind, indicator_of_mem]; exact hlt
    change _ ≤ max (s - kin h ζ) 0 + τ * ind {ζ : Pos n | kin h ζ < τ * J} ζ
    rw [h1, mul_one]
    refine max_le ?_ (add_nonneg (le_max_right _ _) hτ.le)
    have := hζ.2
    linarith [le_max_left (s - kin h ζ) 0]

/-- `∑_j |S_j|(s-τj)θ(s-τj) ≥ ∫ (s-|2πhζ|²)_+ dζ - η|{|2πhζ|² < τJ}|`. -/
theorem shells_energy_ge {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : s ≤ τ * J) :
    bN n h / (n/2 + 1) * max s 0 ^ (n/2 + 1 : ℝ) - η * (bN n h * (τ*J) ^ (n/2 : ℝ)) ≤
      ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * (stepF η (s - τ*j) * (s - τ*j)) := by
  have hJ : 0 ≤ τ * J := by positivity
  have mB : MeasurableSet {ζ : Pos n | kin h ζ < τ * J} :=
    measurableSet_lt (continuous_kin h).measurable measurable_const
  have i1 := integrable_ind mB (volume_kin_lt_ne_top hh _)
  have i2 := integrable_kin (n := n) hh s
  have e1 := volume_kin_lt hn hh (τ * J)
  rw [max_eq_left hJ] at e1
  rw [← integral_kin hn hh s, ← e1, ← integral_ind mB, ← integral_const_mul,
    ← integral_sub i2 (i1.const_mul η)]
  refine le_sum_shell hh hτ (i2.sub (i1.const_mul η)) (fun ζ hζ => ?_) fun j _ ζ hζ hlt => ?_
  · rw [max_eq_right (by linarith), zero_sub]
    exact neg_nonpos.2 (mul_nonneg hη.le (ind_nonneg _ _))
  · have h1 : ind {ζ : Pos n | kin h ζ < τ * J} ζ = 1 := by rw [ind, indicator_of_mem]; exact hlt
    rw [h1, mul_one]
    have h2 : max (s - kin h ζ) 0 ≤ max (s - τ*j) 0 := max_le_max (by linarith [hζ.1]) le_rfl
    refine (sub_le_sub_right h2 η).trans ?_
    rcases le_or_gt η (s - τ*j) with h3 | h3
    · rw [stepF_eq_one hη h3, one_mul, max_eq_left (hη.le.trans h3)]; linarith
    · have := stepF_mul_nonneg hη (s - τ*j)
      have : max (s - τ*j) 0 ≤ η := max_le h3.le hη.le
      linarith

/-- `|{|2πhζ|² < s-η}| ≤ ∑_j |S_j|θ(s-τj) ≤ |{|2πhζ|² < s+τ}|`. -/
theorem shells_density {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : s ≤ τ * J) :
    bN n h * max (s - η) 0 ^ (n/2 : ℝ) ≤
        ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * stepF η (s - τ*j) ∧
      ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * stepF η (s - τ*j) ≤
        bN n h * max (s + τ) 0 ^ (n/2 : ℝ) := by
  have mB (t : ℝ) : MeasurableSet {ζ : Pos n | kin h ζ < t} :=
    measurableSet_lt (continuous_kin h).measurable measurable_const
  have i1 (t : ℝ) := integrable_ind (mB t) (volume_kin_lt_ne_top hh _)
  rw [← volume_kin_lt hn hh, ← volume_kin_lt hn hh, ← integral_ind (mB _), ← integral_ind (mB _)]
  constructor
  · refine le_sum_shell hh hτ (i1 _) (fun ζ hζ => ?_) fun j _ ζ hζ _ => ?_
    · rw [ind, indicator_of_notMem fun h1 : kin h ζ < s - η => by linarith]
    · by_cases h1 : kin h ζ < s - η
      · rw [ind, indicator_of_mem (by exact h1), stepF_eq_one hη (by linarith [hζ.1])]
      · rw [ind, indicator_of_notMem (by exact h1)]; exact stepF_nonneg _ _
  · refine sum_shell_le hh hτ (i1 _) (fun ζ _ => ind_nonneg _ _) fun j _ ζ hζ _ => ?_
    by_cases h1 : kin h ζ < s + τ
    · rw [ind, indicator_of_mem (by exact h1)]; exact stepF_le_one _ _
    · rw [stepF_eq_zero hη (by linarith [hζ.2])]; exact ind_nonneg _ _

end Sums

end NextOrder.Fourth.OV
