module

public import NextOrder.Sphere.Certificate

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! real numbers -/

/-- `(T-B)/P` -/
noncomputable def ratio {d : ℕ} (ρ : Pos d → ℝ) : ℝ := ((kineticInf 1 ρ).toReal - (bulk 1 ρ).toReal) / (gradCost ρ).toReal

theorem isH1Density_mul (hd : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c) : IsH1Density fun x => c * rhoInf d x := by
  refine ⟨.of_forall fun x => mul_nonneg hc (rhoInf_pos x).le, fun j x => √c • (√(L0 d) • pd (br (1 + X 0 : Poly d)) j x), ?_⟩
  simp_rw [Real.sqrt_mul hc, sqrt_rho]
  exact ((weak_rho hd).const_smul (√(L0 d))).const_smul (√c)

theorem bulk_mul (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    (bulk 1 fun x => c * rhoInf d x).toReal = c ^ (1 + 2 / d : ℝ) * (d / (d + 1) * (2 / d.factorial)) := by
  rw [Kinetic.Consequences.bulk_const_mul 1 _ hc, bulk_rho hd, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]

theorem gradCost_mul (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    (gradCost fun x => c * rhoInf d x).toReal = c * (d ^ 3 / (2 * (d + 1).factorial)) := by
  rw [gradCost_const_mul hc.le, gradCost_rho hd, ← ENNReal.ofReal_mul hc.le, ENNReal.toReal_ofReal (by positivity)]

/-- from a bound for every `γ` to a bound for `T` -/
theorem le_kineticInf (hd : 2 ≤ d) {c L b : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (H : ∀ γ : OneBody d 1 →L[ℂ] OneBody d 1, Admissible γ (fun x => c * rhoInf d x) →
      ∫⁻ x, ENNReal.ofReal (L * om x ^ 2) * ENNReal.ofReal (c * rhoInf d x) ≤ kinetic γ + ENNReal.ofReal b) :
    L * c * ((d + 2) / (d + 1) * (2 / d.factorial)) - b ≤ (kineticInf 1 fun x => c * rhoInf d x).toReal := by
  have hT : kineticInf 1 (fun x => c * rhoInf d x) ≠ ⊤ := kineticInf_ne_top (by omega) le_rfl (isH1Density_mul hd hc.le)
  have e : ∫⁻ x, ENNReal.ofReal (L * om x ^ 2) * ENNReal.ofReal (c * rhoInf d x) = ENNReal.ofReal (L * c * ((d + 2) / (d + 1) * (2 / d.factorial))) := by
    rw [← integral_ww_rho hd, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((integrable_ww_rho hd).const_mul _)
      (.of_forall fun x => by have := rhoInf_pos x; have := om_pos x; positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by have := om_pos x; positivity)]; congr 1; ring
  have h : ENNReal.ofReal (L * c * ((d + 2) / (d + 1) * (2 / d.factorial))) ≤ kineticInf 1 (fun x => c * rhoInf d x) + ENNReal.ofReal b := by
    rw [kineticInf, ENNReal.iInf₂_add]
    exact le_iInf₂ fun γ hγ => e ▸ H γ hγ
  have h2 := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add hT (by finiteness), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hb] at h2
  linarith

theorem SS_nonneg (hd : 2 ≤ d) {L : ℝ} {m : ℕ} (h1 : lam d m ≤ L) : 0 ≤ SS d m L := by
  refine Finset.sum_nonneg fun k hk => mul_nonneg (sub_nonneg.2 ((lam_mono hd (by have := Finset.mem_range.1 hk; omega)).trans h1)) ?_
  cases k <;> simp only [dm, uu] <;> positivity

theorem rpow_dim (hd : 1 ≤ d) {n : ℝ} (hn : 0 < n) : (n ^ d) ^ (1 + 2 / d : ℝ) = n ^ (d + 2) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_natCast]; congr 1; push_cast; field_simp

/-- the bound along `1/h = n = m + (d-1)/2` -/
theorem ratio_ge (hd : 2 ≤ d) (m : ℕ) {n : ℝ} (hn : n = m + ((d : ℝ) - 1) / 2) :
    (d + 2) / (d + 1) * (4 / ((d + 2) * d.factorial) * n ^ (d + 2) - SS d m (n ^ 2)) / (n ^ d * (d ^ 3 / (2 * (d + 1).factorial))) ≤
      ratio fun x : Pos d => n ^ d * rhoInf d x := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hn0 : 0 < n := by rw [hn]; linarith
  have hc : 0 < n ^ d := by positivity
  have l1 : lam d m ≤ n ^ 2 := by rw [hn]; unfold lam nu; nlinarith
  have l2 : n ^ 2 ≤ lam d (m + 1 : ℕ) := by rw [hn]; unfold lam nu; push_cast; nlinarith
  have hS := SS_nonneg hd l1
  have h := le_kineticInf hd hc (sq_nonneg n) (b := (d + 2) / (d + 1) * SS d m (n ^ 2)) (by positivity)
    fun γ hγ => lower_basic hd (isH1Density_mul hd hc.le) hγ (sq_nonneg n) l1 l2
  rw [ratio, bulk_mul hd hc, gradCost_mul hd hc, rpow_dim (by omega) hn0]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (sub_le_sub_right h _)
  field_simp; ring

/-- **Theorem 2.1, `d = 3`, every `n`.** -/
theorem ratio_three {n : ℕ} (hn : 1 ≤ n) :
    5 / 27 * (1 - 3 / (2 * n) - 9 / (10 * (n : ℝ) ^ 2)) ≤ ratio fun x : Pos 3 => (n : ℝ) ^ 3 * rhoInf 3 x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine le_trans (le_of_eq ?_) (ratio_ge (d := 3) (by norm_num) m (n := ((m + 1 : ℕ) : ℝ)) (by push_cast; ring))
  have hu : uu 3 m = (m + 1) * (m + 2) / 2 := by
    have h1 : (m + 3 - 1).choose (3 - 1) = (m + 2).choose 2 := rfl
    rw [uu, h1, Nat.cast_choose_two]; push_cast; ring
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [SS_eq (by norm_num), hu]
  norm_num [Nat.factorial]
  field_simp; ring

/-! the limit for `d ≥ 3` -/

open Asymptotics Filter Topology

theorem prod_expand {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (fun t : ℝ => ∏ i ∈ s, (1 + a i * t) - (1 + (∑ i ∈ s, a i) * t + ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2 * t ^ 2)) =O[𝓝 0]
      fun t => t ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero _ _
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 : (fun t : ℝ => 1 + a j * t) =O[𝓝 0] fun _ => (1 : ℝ) :=
      (by fun_prop : Continuous fun t : ℝ => 1 + a j * t).continuousAt.isBigO_one ℝ
    have h2 := h1.mul ih
    simp only [one_mul] at h2
    have h3 : (fun t : ℝ => a j * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2 * t ^ 3) =O[𝓝 0] fun t => t ^ 3 := isBigO_const_mul_self _ _ _
    exact (h2.add h3).congr_left fun t => by ring

theorem sum_a (r : ℕ) (b : ℝ) : ∑ i ∈ Finset.range r, ((i : ℝ) + b) = r * (r - 1) / 2 + r * b := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_a_sq (r : ℕ) (b : ℝ) : ∑ i ∈ Finset.range r, ((i : ℝ) + b) ^ 2 = r * (r - 1) * (2 * r - 1) / 6 + b * (r * (r - 1)) + r * b ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `m + i + 1 = n (1 + a_i t)` -/
noncomputable def pp (d : ℕ) (t : ℝ) : ℝ := ∏ i ∈ Finset.range (d - 1), (1 + ((i : ℝ) + (3 - d) / 2) * t)

theorem uu_eq_pp (hd : 1 ≤ d) (m : ℕ) {n : ℝ} (hn : n = m + ((d : ℝ) - 1) / 2) (hn0 : 0 < n) :
    ((d - 1).factorial : ℝ) * uu d m = n ^ (d - 1) * pp d n⁻¹ := by
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose m (d - 1)
  have h2 := Nat.ascFactorial_eq_prod_range (m + 1) (d - 1)
  rw [uu, show m + d - 1 = m + (d - 1) by omega, ← Nat.cast_mul, ← h1, h2, pp]
  have h3 : n ^ (d - 1) = ∏ _i ∈ Finset.range (d - 1), n := by simp
  rw [h3, ← Finset.prod_mul_distrib, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp
  rw [hn]; push_cast; ring

theorem key_limit (hd : 2 ≤ d) : (fun t : ℝ => (4 - (2 + t) * (2 - d * t + 3 * d / 4 * t ^ 2) * pp d t) - d * (d ^ 2 - 4) / 6 * t ^ 2) =O[𝓝 0] fun t => t ^ 3 := by
  have h := prod_expand (Finset.range (d - 1)) fun i => (i : ℝ) + (3 - d) / 2
  rw [sum_a, sum_a_sq] at h
  have hd1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hd1] at h
  have h1 : (fun t : ℝ => -((2 + t) * (2 - d * t + 3 * d / 4 * t ^ 2))) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (by fun_prop : Continuous fun t : ℝ => -((2 + t) * (2 - d * t + 3 * d / 4 * t ^ 2))).continuousAt.isBigO_one ℝ
  have h2 := h1.mul h
  simp only [one_mul] at h2
  let s1 : ℝ := (d - 1) * (d - 1 - 1) / 2 + (d - 1) * ((3 - d) / 2)
  let e2 : ℝ := (((d : ℝ) - 1) * (d - 1 - 1) / 2 + (d - 1) * ((3 - d) / 2)) ^ 2 / 2 - ((d - 1) * (d - 1 - 1) * (2 * (d - 1) - 1) / 6 + (3 - d) / 2 * ((d - 1) * (d - 1 - 1)) + (d - 1) * ((3 - d) / 2) ^ 2) / 2
  have h3 : (fun t : ℝ => t ^ 3 * -((3 * d / 4) + (d / 2) * s1 + (2 - 2 * d) * e2 + ((3 * d / 4) * s1 + d / 2 * e2) * t + 3 * d / 4 * e2 * t ^ 2)) =O[𝓝 0] fun t => t ^ 3 * (1 : ℝ) :=
    (isBigO_refl _ _).mul ((by fun_prop : Continuous fun t : ℝ => -((3 * d / 4) + (d / 2) * s1 + (2 - 2 * d) * e2 + ((3 * d / 4) * s1 + d / 2 * e2) * t + 3 * d / 4 * e2 * t ^ 2)).continuousAt.isBigO_one ℝ)
  simp only [mul_one] at h3
  refine (h2.add h3).congr_left fun t => ?_
  simp only [pp, s1, e2]; ring

theorem bound_eq (hd : 2 ≤ d) (m : ℕ) {n : ℝ} (hn : n = m + ((d : ℝ) - 1) / 2) (hn0 : 0 < n) :
    (d + 2) / (d + 1) * (4 / ((d + 2) * d.factorial) * n ^ (d + 2) - SS d m (n ^ 2)) / (n ^ d * (d ^ 3 / (2 * (d + 1).factorial))) =
      2 / d ^ 3 * ((4 - (2 + n⁻¹) * (2 - d * n⁻¹ + 3 * d / 4 * n⁻¹ ^ 2) * pp d n⁻¹) / n⁻¹ ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  have hu := uu_eq_pp (by omega : 1 ≤ r + 1) m hn hn0
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel] at hu
  have hu' : uu (r + 1) m = n ^ r * pp (r + 1) n⁻¹ / r.factorial := by rw [← hu]; field_simp
  have hm : (m : ℝ) = n - (((r + 1 : ℕ) : ℝ) - 1) / 2 := by linarith
  rw [SS_eq (by omega), hu', hm, Nat.factorial_succ (r + 1), Nat.factorial_succ r]
  generalize pp (r + 1) n⁻¹ = p
  push_cast
  have h1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (r : ℝ) + 1 + 2 ≠ 0 := by positivity
  have h3 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem tendsto_bound (hd : 2 ≤ d) : Tendsto (fun t : ℝ => 2 / (d : ℝ) ^ 3 * ((4 - (2 + t) * (2 - d * t + 3 * d / 4 * t ^ 2) * pp d t) / t ^ 2)) (𝓝[>] 0)
    (𝓝 (((d : ℝ) ^ 2 - 4) / (3 * d ^ 2))) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h := (key_limit hd).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h2 : (fun t : ℝ => (4 - (2 + t) * (2 - d * t + 3 * d / 4 * t ^ 2) * pp d t) / t ^ 2 - d * (d ^ 2 - 4) / 6) =O[𝓝[>] 0] fun t => t := by
    have := h.mul (isBigO_refl (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] 0))
    refine (this.congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp
  have h3 : Tendsto (fun t : ℝ => (4 - (2 + t) * (2 - d * t + 3 * d / 4 * t ^ 2) * pp d t) / t ^ 2) (𝓝[>] 0) (𝓝 ((d : ℝ) * (d ^ 2 - 4) / 6)) := by
    have := (h2.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const (d * ((d : ℝ) ^ 2 - 4) / 6)
    simpa using this
  have h4 := h3.const_mul (2 / (d : ℝ) ^ 3)
  convert h4 using 2
  field_simp; ring

/-- **Theorem 2.1, `d ≥ 3`** (for `d = 2` the number is `0`). -/
theorem frequently_lt_ratio (hd : 2 ≤ d) {c : ℝ} (hc : c < ((d : ℝ) ^ 2 - 4) / (3 * d ^ 2)) :
    ∃ᶠ N : ℝ in atTop, c < ratio fun x : Pos d => N * rhoInf d x := by
  let n (m : ℕ) : ℝ := m + ((d : ℝ) - 1) / 2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 (m : ℕ) : 0 < n m := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
                                   simp only [n]; linarith
  have h1 : Tendsto n atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m => n m ^ d) atTop atTop := (tendsto_pow_atTop (by omega : d ≠ 0)).comp h1
  refine h2.frequently (Eventually.frequently ?_)
  have h3 := (tendsto_bound hd).comp (tendsto_inv_atTop_nhdsGT_zero.comp h1)
  filter_upwards [h3.eventually_const_lt hc] with m hm
  refine hm.trans_le (le_trans (le_of_eq ?_) (ratio_ge hd m rfl))
  exact (bound_eq hd m rfl (hn0 m)).symm

end NextOrder.Sphere
