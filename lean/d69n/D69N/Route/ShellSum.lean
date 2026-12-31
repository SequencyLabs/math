/-
D69N formalization, node K9 (`K9_ShellSum`): the potential of a cubical shell of unit dipoles.
Proved here; nothing is assumed.
-/
module

public import D69N.Route.LatticeSums
public import D69N.Route.GradientRep

/-!
# K9: the dipole shell

`|∑_{n ∈ shell K, |ξ - c_n| ≥ 2} ν_n·(ξ - c_n)/|ξ - c_n|³ + 4πK profile_K(ξ)| ≤ C (1 + log K)`.

* `profile_K` is Lipschitz with constant `1/K` and has compact support.  So by K7
  `4πK profile_K(ξ) = ∫ K ∇profile_K(y)·(ξ - y)/|ξ - y|³ dy` (`K9.representation`).
* Where `profile_K` is `0` (its minimum) or `1` (its maximum), its gradient vanishes.  Hence only
  the cells of `shell K` contribute to the integral (`K9.fderiv_eq_zero_of_notMem`).
* In a cell `n` of the shell without tie, `profile_K(y) = 2 - ν_n·y/K` (`K9.profile_eq`), and the
  integrand is `-ν_n·(ξ - y)/|ξ - y|³`.  A cell has volume `1`, so for `r = |ξ - c_n| ≥ 2` sum and
  integral differ on the cell by at most `8/r³` (`K9.kernel_sub_le`).
* On a tie cell both are at most `4/r²` in modulus.
* The cells with `|ξ - c_n| < 2` contribute at most `∫_{|y| < 3} |y|⁻² dy` each, and there is a
  bounded number of them.

The error terms are summed with K6.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Metric
open scoped Topology

namespace D69N
namespace K9

/-! ## The sup norm -/

/-- `|y|_∞`. -/
noncomputable def sup3 (y : E3) : ℝ := max |y 0| (max |y 1| |y 2|)

theorem abs_le_sup3 (y : E3) (a : Fin 3) : |y a| ≤ sup3 y := by
  fin_cases a <;> simp [sup3]

theorem sup3_le {y : E3} {t : ℝ} (h : ∀ a, |y a| ≤ t) : sup3 y ≤ t :=
  max_le (h 0) (max_le (h 1) (h 2))

theorem sup3_nonneg (y : E3) : 0 ≤ sup3 y := (abs_nonneg _).trans (abs_le_sup3 y 0)

theorem sup3_le_add (x y : E3) : sup3 x ≤ ‖x - y‖ + sup3 y := by
  refine sup3_le fun a => ?_
  have h1 := PiLp.norm_apply_le (x - y) a
  rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
  have h2 := abs_le_sup3 y a
  have h3 := abs_sub_abs_le_abs_sub (x a) (y a)
  linarith

theorem abs_sup3_sub_le (x y : E3) : |sup3 x - sup3 y| ≤ ‖x - y‖ := by
  rw [abs_sub_le_iff]
  have h1 := sup3_le_add x y
  have h2 := sup3_le_add y x
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- `|v| ≤ 2 |v|_∞` in `ℝ³`. -/
theorem norm_le_two_mul {v : E3} {t : ℝ} (h : ∀ a, |v a| ≤ t) : ‖v‖ ≤ 2 * t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans (h 0)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h1 : ∀ a, v a ^ 2 ≤ t ^ 2 := fun a => sq_le_sq' (abs_le.1 (h a)).1 (abs_le.1 (h a)).2
  nlinarith [h1 0, h1 1, h1 2]

/-! ## The profile -/

theorem profile_def (K : ℕ) (y : E3) : profile K y = min 1 (max 0 (2 - sup3 y / K)) := rfl

theorem profile_nonneg (K : ℕ) (y : E3) : 0 ≤ profile K y :=
  le_min zero_le_one (le_max_left _ _)

theorem profile_le_one (K : ℕ) (y : E3) : profile K y ≤ 1 := min_le_left _ _

/-- The profile is Lipschitz with constant `1/K` for the Euclidean norm. -/
theorem lipschitz_profile (K : ℕ) : LipschitzWith (1 / K : NNReal) (profile K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, profile_def, profile_def]
  have h1 := abs_min_sub_min_le_max 1 (max 0 (2 - sup3 x / K)) 1 (max 0 (2 - sup3 y / K))
  have h2 := abs_max_sub_max_le_max 0 (2 - sup3 x / K) 0 (2 - sup3 y / K)
  rw [sub_self, abs_zero, max_eq_right
    (abs_nonneg (max 0 (2 - sup3 x / K) - max 0 (2 - sup3 y / K)))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (2 - sup3 x / K - (2 - sup3 y / K)))] at h2
  refine (h1.trans h2).trans ?_
  rw [show 2 - sup3 x / K - (2 - sup3 y / K) = -((sup3 x - sup3 y) / K) by ring, abs_neg, abs_div,
    Nat.abs_cast]
  push_cast
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_sup3_sub_le x y) K.cast_nonneg

/-- The profile has compact support. -/
theorem hasCompactSupport_profile {K : ℕ} (hK : 1 ≤ K) : HasCompactSupport (profile K) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (2 * (2 * K))) fun x hx => ?_
  by_contra h
  refine hx ?_
  rw [mem_closedBall_zero_iff]
  refine norm_le_two_mul fun a => ?_
  by_contra! h'
  exact h (profile_eq_zero hK h'.le)

/-- The gradient of the profile vanishes where the profile is `0`. -/
theorem fderiv_eq_zero_of_eq_zero {K : ℕ} {y : E3} (h : profile K y = 0) :
    fderiv ℝ (profile K) y = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun z => h.symm ▸ profile_nonneg K z)

/-- The gradient of the profile vanishes where the profile is `1`. -/
theorem fderiv_eq_zero_of_eq_one {K : ℕ} {y : E3} (h : profile K y = 1) :
    fderiv ℝ (profile K) y = 0 :=
  IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun z => h.symm ▸ profile_le_one K z)

/-! ## Cells -/

/-- The half-open cell with corner `n`. -/
def cell (n : Fin 3 → ℤ) : Set E3 := {y | ∀ i, (n i : ℝ) ≤ y i ∧ y i < n i + 1}

/-- The open cell with corner `n`. -/
def ocell (n : Fin 3 → ℤ) : Set E3 := {y | ∀ i, (n i : ℝ) < y i ∧ y i < n i + 1}

theorem ocell_subset (n : Fin 3 → ℤ) : ocell n ⊆ cell n := fun _ hy i => ⟨(hy i).1.le, (hy i).2⟩

theorem cell_eq_preimage (n : Fin 3 → ℤ) :
    cell n = WithLp.ofLp ⁻¹' (univ.pi fun i => Ico (n i : ℝ) (n i + 1)) := by
  ext y
  simp [cell, Set.mem_pi]

theorem ocell_eq_preimage (n : Fin 3 → ℤ) :
    ocell n = WithLp.ofLp ⁻¹' (univ.pi fun i => Ioo (n i : ℝ) (n i + 1)) := by
  ext y
  simp [ocell, Set.mem_pi]

theorem isOpen_ocell (n : Fin 3 → ℤ) : IsOpen (ocell n) := by
  rw [ocell_eq_preimage]
  exact (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

theorem measurableSet_cell (n : Fin 3 → ℤ) : MeasurableSet (cell n) := by
  rw [cell_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

/-- A cell has volume `1`. -/
theorem volume_cell (n : Fin 3 → ℤ) : volume (cell n) = 1 := by
  rw [cell_eq_preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- The boundary of a cell has measure zero. -/
theorem ocell_ae_eq (n : Fin 3 → ℤ) : ocell n =ᵐ[volume] cell n := by
  rw [cell_eq_preimage, ocell_eq_preimage]
  refine (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.preimage_ae_eq ?_
  exact Measure.univ_pi_Ioo_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm

theorem ae_mem_ocell (n : Fin 3 → ℤ) : ∀ᵐ y ∂volume.restrict (cell n), y ∈ ocell n := by
  rw [← Measure.restrict_congr_set (ocell_ae_eq n)]
  exact ae_restrict_mem (isOpen_ocell n).measurableSet

theorem pairwise_disjoint_cell : Pairwise (Function.onFun Disjoint cell) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  refine hnm (funext fun i => ?_)
  rw [← Int.floor_eq_iff.2 (hy i), ← Int.floor_eq_iff.2 (hy' i)]

theorem abs_sub_ctr_le {n : Fin 3 → ℤ} {y : E3} (hy : y ∈ cell n) (a : Fin 3) :
    |(ctr n - y) a| ≤ 1 / 2 := by
  have h := hy a
  have h1 : (ctr n - y) a = (n a : ℝ) + 1 / 2 - y a := rfl
  rw [h1, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The points of a cell are at distance at most `1` from its centre. -/
theorem norm_ctr_sub_le {n : Fin 3 → ℤ} {y : E3} (hy : y ∈ cell n) : ‖ctr n - y‖ ≤ 1 := by
  have := norm_le_two_mul (abs_sub_ctr_le hy)
  linarith

/-- On a cell, `|y_a|` differs by at most `½` from `|n_a + ½|`. -/
theorem abs_abs_sub_le {n : Fin 3 → ℤ} {y : E3} (hy : y ∈ cell n) (a : Fin 3) :
    abs (((|2 * n a + 1| : ℤ) : ℝ) / 2 - |y a|) ≤ 1 / 2 := by
  have h1 := abs_sub_ctr_le hy a
  have h2 : (ctr n - y) a = (n a : ℝ) + 1 / 2 - y a := rfl
  rw [h2] at h1
  refine le_trans ?_ ((abs_abs_sub_abs_le_abs_sub ((n a : ℝ) + 1 / 2) (y a)).trans h1)
  have h3 : ((|2 * n a + 1| : ℤ) : ℝ) / 2 = |(n a : ℝ) + 1 / 2| := by
    rw [show (n a : ℝ) + 1 / 2 = ((2 * n a + 1 : ℤ) : ℝ) / 2 by push_cast; ring, abs_div,
      Int.cast_abs]
    norm_num
  rw [h3]

/-! ## The cells of the shell -/

theorem abs_le_amax (n : Fin 3 → ℤ) (a : Fin 3) : |2 * n a + 1| ≤ amax n := by
  fin_cases a <;> simp [amax]

theorem abs_face (n : Fin 3 → ℤ) : |2 * n (face n) + 1| = amax n := by
  unfold face
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · have h2 : amax n = max |2 * n 0 + 1| (max |2 * n 1 + 1| |2 * n 2 + 1|) := rfl
    have h3 := abs_le_amax n 0
    have h4 := abs_le_amax n 1
    have h5 : |2 * n 0 + 1| < amax n := lt_of_le_of_ne h3 h0
    have h6 : |2 * n 1 + 1| < amax n := lt_of_le_of_ne h4 h1
    rcases max_choice |2 * n 0 + 1| (max |2 * n 1 + 1| |2 * n 2 + 1|) with h | h
    · omega
    · rcases max_choice |2 * n 1 + 1| |2 * n 2 + 1| with h' | h' <;> omega

/-- A point outside the cells of the shell is one where the profile is `0` or `1`. -/
theorem fderiv_eq_zero_of_notMem {K : ℕ} (hK : 1 ≤ K) {y : E3} (h : y ∉ ⋃ n ∈ shell K, cell n) :
    fderiv ℝ (profile K) y = 0 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set n : Fin 3 → ℤ := fun i => ⌊y i⌋ with hn
  have hy : y ∈ cell n := fun i => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  by_cases hb : n ∈ box K
  · -- a cell of the cavity
    refine fderiv_eq_zero_of_eq_one ?_
    have h1 : ¬ 2 * (K : ℤ) < amax n := fun hc =>
      h (mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hb, hc⟩)) hy)
    have h2 : sup3 y ≤ K := sup3_le fun a => by
      have h3 := abs_le_amax n a
      have h4 : |2 * n a + 1| ≤ 2 * K - 1 := by
        rcases abs_cases (2 * n a + 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
      have h5 : ((|2 * n a + 1| : ℤ) : ℝ) ≤ 2 * K - 1 := by exact_mod_cast h4
      have h6 := (abs_le.1 (abs_abs_sub_le hy a)).1
      linarith
    have h3 : sup3 y / K ≤ 1 := (div_le_one hK').2 h2
    rw [profile_def, min_eq_left]
    exact le_max_of_le_right (by linarith)
  · -- outside the box
    refine fderiv_eq_zero_of_eq_zero ?_
    rw [K6.mem_box] at hb
    push Not at hb
    obtain ⟨a, ha⟩ := hb
    refine profile_eq_zero hK (a := a) ?_
    rcases lt_or_ge (n a) (-(2 * (K : ℤ))) with h1 | h1
    · have h2 : (n a : ℝ) + 1 ≤ -(2 * K) := by exact_mod_cast h1
      have h3 := neg_abs_le (y a)
      linarith [(hy a).2]
    · have h2 : (2 * K : ℝ) ≤ n a := by exact_mod_cast ha h1
      have h3 := le_abs_self (y a)
      linarith [(hy a).1]

theorem inner_nrm (n : Fin 3 → ℤ) (v : E3) :
    inner ℝ (nrm n) v = (if 0 < 2 * n (face n) + 1 then 1 else -1) * v (face n) := by
  rw [nrm, EuclideanSpace.inner_single_left]
  split_ifs <;> simp

theorem norm_nrm (n : Fin 3 → ℤ) : ‖nrm n‖ = 1 := by
  rw [nrm, PiLp.norm_single]
  split_ifs <;> simp

/-- In a cell of the shell without tie, `profile_K(y) = 2 - ν_n·y/K`. -/
theorem profile_eq {K : ℕ} (hK : 1 ≤ K) {n : Fin 3 → ℤ} (hn : n ∈ shell K) (ht : ¬ Tie n) {y : E3}
    (hy : y ∈ cell n) : profile K y = 2 - inner ℝ (nrm n) y / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨hb, hs⟩ := Finset.mem_filter.1 hn
  rw [K6.mem_box] at hb
  have hf := abs_face n
  have h0 := abs_abs_sub_le hy (face n)
  rw [hf] at h0
  have h1 : inner ℝ (nrm n) y = |y (face n)| := by
    rw [inner_nrm]
    split_ifs with h
    · have h2 : (0 : ℝ) ≤ n (face n) := by exact_mod_cast (by omega : 0 ≤ n (face n))
      rw [one_mul, abs_of_nonneg (h2.trans (hy _).1)]
    · have h2 : (n (face n) : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : n (face n) + 1 ≤ 0)
      rw [abs_of_nonpos ((hy _).2.le.trans h2)]
      ring
  have h2 : sup3 y = |y (face n)| := by
    refine le_antisymm (sup3_le fun a => ?_) (abs_le_sup3 y _)
    rcases eq_or_ne a (face n) with rfl | ha
    · exact le_rfl
    have h3 : |2 * n a + 1| ≠ amax n := fun h => ht ⟨a, face n, ha, h, hf⟩
    have h4 : |2 * n a + 1| < amax n := lt_of_le_of_ne (abs_le_amax n a) h3
    have h5 : |2 * n a + 1| + 2 ≤ amax n := by
      rw [← hf] at h4 ⊢
      rcases abs_cases (2 * n a + 1) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases abs_cases (2 * n (face n) + 1) with ⟨e', _⟩ | ⟨e', _⟩ <;> omega
    have h6 : ((|2 * n a + 1| : ℤ) : ℝ) + 2 ≤ amax n := by exact_mod_cast h5
    have h7 := (abs_le.1 (abs_abs_sub_le hy a)).1
    have h8 := (abs_le.1 h0).2
    linarith
  have h3 : (2 * K + 1 : ℝ) ≤ amax n := by exact_mod_cast hs
  have h4 : (amax n : ℝ) ≤ 4 * K - 1 := by
    have h5 := hb (face n)
    have h6 : amax n ≤ 4 * K - 1 := by
      rw [← hf]
      rcases abs_cases (2 * n (face n) + 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
    exact_mod_cast h6
  have h5 : 1 ≤ |y (face n)| / K := by
    rw [le_div_iff₀ hK']
    linarith [(abs_le.1 h0).2]
  have h6 : |y (face n)| / K ≤ 2 := by
    rw [div_le_iff₀ hK']
    linarith [(abs_le.1 h0).1]
  rw [profile_def, h2, h1, max_eq_right (by linarith), min_eq_right (by linarith)]

/-- In the interior of a cell of the shell without tie, `∇profile_K = -ν_n/K`. -/
theorem fderiv_profile {K : ℕ} (hK : 1 ≤ K) {n : Fin 3 → ℤ} (hn : n ∈ shell K) (ht : ¬ Tie n)
    {y : E3} (hy : y ∈ ocell n) (v : E3) :
    fderiv ℝ (profile K) y v = -(inner ℝ (nrm n) v / K) := by
  have h1 : profile K =ᶠ[𝓝 y] fun z => 2 - (K : ℝ)⁻¹ * innerSL ℝ (nrm n) z := by
    filter_upwards [(isOpen_ocell n).mem_nhds hy] with z hz
    rw [profile_eq hK hn ht (ocell_subset n hz), innerSL_apply_apply, div_eq_inv_mul]
  have h2 : HasFDerivAt (fun z => 2 - (K : ℝ)⁻¹ * innerSL ℝ (nrm n) z)
      (-((K : ℝ)⁻¹ • innerSL ℝ (nrm n))) y :=
    ((innerSL ℝ (nrm n)).hasFDerivAt.const_mul (K : ℝ)⁻¹).const_sub 2
  rw [h1.fderiv_eq, h2.fderiv]
  simp [div_eq_inv_mul]

/-! ## The kernel `v/|v|³` -/

/-- `|a/|a|³ - b/|b|³| ≤ 8/|a|³` if `|a| ≥ 2` and `|a - b| ≤ 1`. -/
theorem norm_kernel_sub_le {a b : E3} (ha : 2 ≤ ‖a‖) (h : ‖a - b‖ ≤ 1) :
    ‖(‖a‖ ^ 3)⁻¹ • a - (‖b‖ ^ 3)⁻¹ • b‖ ≤ 8 / ‖a‖ ^ 3 := by
  have h1 := abs_norm_sub_norm_le a b
  have h2 := h1.trans h
  have hr : 0 < ‖a‖ := by linarith
  have hsr : ‖a‖ ≤ 2 * ‖b‖ := by linarith [(abs_le.1 h2).2]
  have hs : 0 < ‖b‖ := by linarith
  have e : (‖a‖ ^ 3)⁻¹ • a - (‖b‖ ^ 3)⁻¹ • b
      = (‖a‖ ^ 3)⁻¹ • (a - b) + ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b := by
    rw [smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (‖a‖ ^ 3)⁻¹),
    Real.norm_eq_abs]
  have h3 : (‖a‖ ^ 3)⁻¹ * ‖a - b‖ ≤ 1 / ‖a‖ ^ 3 := by
    rw [one_div]
    exact mul_le_of_le_one_right (by positivity) h
  have h4 : |(‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹| * ‖b‖ ≤ 7 / ‖a‖ ^ 3 := by
    have e2 : ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) * ‖b‖
        = -(‖a‖ - ‖b‖) * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) / (‖b‖ ^ 2 * ‖a‖ ^ 3) := by
      field_simp
      ring
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, e2, abs_div, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2),
      abs_of_pos (by positivity : 0 < ‖b‖ ^ 2 * ‖a‖ ^ 3),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2 ≤ 7 * ‖b‖ ^ 2 := by nlinarith
    have h6 := mul_le_mul h2 h5 (by positivity) zero_le_one
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ ‖a‖ ^ 3)
    linarith
  calc _ ≤ 1 / ‖a‖ ^ 3 + 7 / ‖a‖ ^ 3 := add_le_add h3 h4
    _ = 8 / ‖a‖ ^ 3 := by ring

/-- The potential of a unit dipole `ν` at two points `a`, `b` with `|a| ≥ 2`, `|a - b| ≤ 1`. -/
theorem kernel_sub_le {ν a b : E3} (hν : ‖ν‖ = 1) (ha : 2 ≤ ‖a‖) (h : ‖a - b‖ ≤ 1) :
    |inner ℝ ν a / ‖a‖ ^ 3 - inner ℝ ν b / ‖b‖ ^ 3| ≤ 8 / ‖a‖ ^ 3 := by
  have e : inner ℝ ν a / ‖a‖ ^ 3 - inner ℝ ν b / ‖b‖ ^ 3
      = inner ℝ ν ((‖a‖ ^ 3)⁻¹ • a - (‖b‖ ^ 3)⁻¹ • b) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, div_eq_inv_mul,
      div_eq_inv_mul]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hν, one_mul]
  exact norm_kernel_sub_le ha h

/-- `|ν·v|/|v|³ ≤ 1/|v|²` for a unit vector `ν`. -/
theorem abs_kernel_le {ν : E3} (hν : ‖ν‖ = 1) (v : E3) :
    |inner ℝ ν v / ‖v‖ ^ 3| ≤ 1 / ‖v‖ ^ 2 := by
  have h := K7.abs_kernel_le (innerSL ℝ ν) v
  rwa [innerSL_apply_norm, hν, innerSL_apply_apply] at h

/-! ## The integrand -/

/-- `-K ∇profile_K(y)·(y - ξ)/|y - ξ|³`. -/
noncomputable def G (K : ℕ) (ξ y : E3) : ℝ :=
  -(K * (fderiv ℝ (profile K) y (y - ξ) / ‖y - ξ‖ ^ 3))

theorem integrable_G {K : ℕ} (hK : 1 ≤ K) (ξ : E3) : Integrable (G K ξ) :=
  ((K7_GradientRepresentation_holds.2 _ _ (lipschitz_profile K) (hasCompactSupport_profile hK)
    ξ).1.const_mul _).neg

/-- `4πK profile_K(ξ)` is the sum over the cells of the shell of the integrals of `G`. -/
theorem representation {K : ℕ} (hK : 1 ≤ K) (ξ : E3) :
    4 * Real.pi * K * profile K ξ = ∑ n ∈ shell K, ∫ y in cell n, G K ξ y := by
  have h1 := (K7_GradientRepresentation_holds.2 _ _ (lipschitz_profile K)
    (hasCompactSupport_profile hK) ξ).2
  have h2 : 4 * Real.pi * K * profile K ξ = ∫ y, G K ξ y := by
    simp only [G]
    rw [integral_neg, integral_const_mul]
    nth_rewrite 1 [h1]
    have := Real.pi_ne_zero
    field_simp
  rw [h2, ← integral_biUnion_finset _ (fun n _ => measurableSet_cell n)
    (fun n _ m _ h => pairwise_disjoint_cell h) fun n _ => (integrable_G hK ξ).integrableOn]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [G, fderiv_eq_zero_of_notMem hK hy]
  simp

/-- `|G(y)| ≤ 1/|y - ξ|²`. -/
theorem abs_G_le {K : ℕ} (hK : 1 ≤ K) (ξ y : E3) : |G K ξ y| ≤ 1 / ‖y - ξ‖ ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := K7.abs_kernel_le (fderiv ℝ (profile K) y) (y - ξ)
  have h2 : ‖fderiv ℝ (profile K) y‖ ≤ 1 / K := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitz_profile K) (x₀ := y)
  have h3 : ‖fderiv ℝ (profile K) y‖ / ‖y - ξ‖ ^ 2 ≤ 1 / K / ‖y - ξ‖ ^ 2 := by gcongr
  rw [G, abs_neg, abs_mul, abs_of_pos hK']
  refine (mul_le_mul_of_nonneg_left (h1.trans h3) hK'.le).trans (le_of_eq ?_)
  field_simp

/-- In the interior of a cell of the shell without tie, `G(y) = -ν_n·(ξ - y)/|ξ - y|³`. -/
theorem G_eq {K : ℕ} (hK : 1 ≤ K) {n : Fin 3 → ℤ} (hn : n ∈ shell K) (ht : ¬ Tie n)
    {y : E3} (hy : y ∈ ocell n) (ξ : E3) :
    G K ξ y = -(inner ℝ (nrm n) (ξ - y) / ‖ξ - y‖ ^ 3) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [G, fderiv_profile hK hn ht hy, norm_sub_rev y ξ, ← neg_sub ξ y, inner_neg_right]
  field_simp

/-! ## One cell -/

/-- The term of the cell `n` in the dipole sum. -/
noncomputable def T (ξ : E3) (n : Fin 3 → ℤ) : ℝ :=
  inner ℝ (nrm n) (ξ - ctr n) / ‖ξ - ctr n‖ ^ 3

theorem measureReal_cell (n : Fin 3 → ℤ) : volume.real (cell n) = 1 := by
  rw [measureReal_def, volume_cell, ENNReal.toReal_one]

theorem volume_cell_lt_top (n : Fin 3 → ℤ) : volume (cell n) < ⊤ := by
  rw [volume_cell]
  exact ENNReal.one_lt_top

/-- A cell without tie: sum and integral differ by at most `8/r³`. -/
theorem cell_of_not_tie {K : ℕ} (hK : 1 ≤ K) {n : Fin 3 → ℤ} (hn : n ∈ shell K) (ht : ¬ Tie n)
    {ξ : E3} (hr : 2 ≤ ‖ξ - ctr n‖) :
    |T ξ n + ∫ y in cell n, G K ξ y| ≤ 8 / ‖ξ - ctr n‖ ^ 3 := by
  have h1 : T ξ n + ∫ y in cell n, G K ξ y = ∫ y in cell n, (T ξ n + G K ξ y) := by
    rw [integral_add (integrableOn_const (volume_cell_lt_top n).ne)
      (integrable_G hK ξ).integrableOn, setIntegral_const, measureReal_cell, one_smul]
  rw [h1]
  have h2 := norm_setIntegral_le_of_norm_le_const_ae (f := fun y => T ξ n + G K ξ y)
    (C := 8 / ‖ξ - ctr n‖ ^ 3) (volume_cell_lt_top n) ?_
  · rwa [measureReal_cell, mul_one, Real.norm_eq_abs] at h2
  · filter_upwards [ae_mem_ocell n] with y hy
    rw [Real.norm_eq_abs, G_eq hK hn ht hy, T, ← sub_eq_add_neg]
    refine kernel_sub_le (norm_nrm n) hr ?_
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact norm_ctr_sub_le (ocell_subset n hy)

/-- Every cell with `r ≥ 2`: sum and integral together are at most `5/r²`. -/
theorem cell_of_two_le {K : ℕ} (hK : 1 ≤ K) (n : Fin 3 → ℤ) {ξ : E3} (hr : 2 ≤ ‖ξ - ctr n‖) :
    |T ξ n + ∫ y in cell n, G K ξ y| ≤ 5 / ‖ξ - ctr n‖ ^ 2 := by
  have h1 : |T ξ n| ≤ 1 / ‖ξ - ctr n‖ ^ 2 := abs_kernel_le (norm_nrm n) _
  have h2 := norm_setIntegral_le_of_norm_le_const (f := G K ξ)
    (C := 4 / ‖ξ - ctr n‖ ^ 2) (volume_cell_lt_top n) fun y hy => ?_
  · rw [measureReal_cell, mul_one, Real.norm_eq_abs] at h2
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  · rw [Real.norm_eq_abs]
    refine (abs_G_le hK ξ y).trans ?_
    have h3 := norm_ctr_sub_le hy
    have h4 : ‖ξ - ctr n‖ ≤ ‖y - ξ‖ + ‖ctr n - y‖ := by
      rw [← norm_neg (y - ξ), ← norm_neg (ctr n - y)]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1
      abel
    have h5 : ‖ξ - ctr n‖ / 2 ≤ ‖y - ξ‖ := by linarith
    have h6 : 0 < ‖ξ - ctr n‖ / 2 := by linarith
    refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h6.le h5 2)).trans
      (le_of_eq ?_)
    field_simp
    norm_num

/-- `∫_{|y| < 3} |y|⁻² dy`. -/
noncomputable def D : ℝ := ∫ y : E3, (ball (0 : E3) 3).indicator (fun y => 1 / ‖y - 0‖ ^ 2) y

theorem D_nonneg : 0 ≤ D :=
  integral_nonneg fun _ => indicator_nonneg (fun _ _ => by positivity) _

/-- A cell with `r < 2`: the integral is at most `D`. -/
theorem cell_near {K : ℕ} (hK : 1 ≤ K) (n : Fin 3 → ℤ) {ξ : E3} (hr : ‖ξ - ctr n‖ < 2) :
    |∫ y in cell n, G K ξ y| ≤ D := by
  have hD : D = ∫ y : E3, (ball ξ 3).indicator (fun y => 1 / ‖y - ξ‖ ^ 2) y := by
    rw [D, ← integral_sub_right_eq_self _ ξ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [indicator, mem_ball, dist_eq_norm, sub_zero]
  have h0 : ∀ y : E3, 0 ≤ (ball ξ 3).indicator (fun y => 1 / ‖y - ξ‖ ^ 2) y :=
    fun _ => indicator_nonneg (fun _ _ => by positivity) _
  have hi := K7.integrableOn_ball_inv_sq ξ 3
  rw [hD, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall h0))
  filter_upwards [ae_restrict_mem (measurableSet_cell n)] with y hy
  have h1 : y ∈ ball ξ 3 := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev, ← sub_add_sub_cancel ξ (ctr n) y]
    have h2 := norm_ctr_sub_le hy
    linarith [norm_add_le (ξ - ctr n) (ctr n - y)]
  rw [indicator_of_mem h1]
  exact abs_G_le hK ξ y

end K9

/-- **K9, dipole shell.**  In lattice units, with an absolute `C`, for all `K ≥ 1` and `ξ ∈ ℝ³`:
`|∑_{n ∈ shell K, |ξ - c_n| ≥ 2} ν_n·(ξ - c_n)/|ξ - c_n|³ + 4πK profile_K(ξ)| ≤ C (1 + log K)`,
with `ν_n` the outward normal of the cell `n`: the potential of a cubical shell of outward unit
dipoles is `-4πK` in the cavity and `0` outside, up to `C (1 + log K)`. -/
theorem K9_ShellSum_holds : K9_ShellSum := by
  obtain ⟨C, hC, h⟩ := K6_LatticeSums_holds
  have hD := K9.D_nonneg
  refine ⟨13 * C + K9.D * C, by positivity, fun K ξ hK => ?_⟩
  obtain ⟨h3, -, h2, h4, -, -⟩ := h K hK
  have hlog : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  rw [K9.representation hK ξ, Finset.sum_filter, ← Finset.sum_add_distrib]
  -- one bound for each of the three kinds of cells
  let A : (Fin 3 → ℤ) → ℝ := fun n => if ‖ξ - ctr n‖ < 4 then K9.D else 0
  let B : (Fin 3 → ℤ) → ℝ := fun n =>
    if 1 / 2 ≤ ‖ξ - ctr n‖ ∧ Tie n then 5 * (1 / ‖ξ - ctr n‖ ^ 2) else 0
  let E : (Fin 3 → ℤ) → ℝ := fun n =>
    if 1 / 2 ≤ ‖ξ - ctr n‖ then 8 * (1 / ‖ξ - ctr n‖ ^ 3) else 0
  have hA : ∀ n, 0 ≤ A n := fun n => by dsimp only [A]; split_ifs <;> positivity
  have hB : ∀ n, 0 ≤ B n := fun n => by dsimp only [B]; split_ifs <;> positivity
  have hE : ∀ n, 0 ≤ E n := fun n => by dsimp only [E]; split_ifs <;> positivity
  have hsum : ∑ n ∈ box K, (A n + B n + E n) ≤ K9.D * C + 5 * (C * (1 + Real.log K))
      + 8 * (C * (1 + Real.log K)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      mul_comm _ K9.D]
    have h5 := h4 ξ
    have h6 := h3 ξ
    have h7 := h2 ξ
    gcongr
  have hterm : ∀ n ∈ shell K, |(if 2 ≤ ‖ξ - ctr n‖ then
      inner ℝ (nrm n) (ξ - ctr n) / ‖ξ - ctr n‖ ^ 3 else 0) + ∫ y in K9.cell n, K9.G K ξ y|
      ≤ A n + B n + E n := by
    intro n hn
    split_ifs with hr
    · have hr' : 1 / 2 ≤ ‖ξ - ctr n‖ := by linarith
      by_cases ht : Tie n
      · have h5 : B n = 5 / ‖ξ - ctr n‖ ^ 2 := by
          dsimp only [B]
          rw [ite_eq_left ⟨hr', ht⟩, mul_one_div]
        have h6 := K9.cell_of_two_le hK n hr
        rw [K9.T] at h6
        linarith [hA n, hE n]
      · have h5 : E n = 8 / ‖ξ - ctr n‖ ^ 3 := by
          dsimp only [E]
          rw [ite_eq_left hr', mul_one_div]
        have h6 := K9.cell_of_not_tie hK hn ht hr
        rw [K9.T] at h6
        linarith [hA n, hB n]
    · have hr' : ‖ξ - ctr n‖ < 2 := not_le.1 hr
      have h5 : A n = K9.D := by
        dsimp only [A]
        rw [ite_eq_left (by linarith)]
      have h6 := K9.cell_near hK n hr'
      rw [zero_add]
      linarith [hB n, hE n]
  calc _ ≤ ∑ n ∈ shell K, (A n + B n + E n) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ∑ n ∈ box K, (A n + B n + E n) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
          add_nonneg (add_nonneg (hA n) (hB n)) (hE n)
    _ ≤ _ := hsum
    _ ≤ (13 * C + K9.D * C) * (1 + Real.log K) := by
        nlinarith [mul_nonneg (mul_nonneg hD hC.le) hlog]

end D69N
