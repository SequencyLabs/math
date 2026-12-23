module

public import NextOrder.Stub.O1
public import NextOrder.Stub.O2
public import NextOrder.Stub.O3
public import NextOrder.Stub.O4
public import NextOrder.Op.Energy

/-!
# Decay in the energy of integrals over the time

Let `H = m(hD) - W - hV`, let `(q_t,p_t)` be a trajectory of `m(p) - W(q)` with the energy `E`, and
let `u` be the packet `f(hD)pkt_zv` at `z = (q_0,p_0)` with both scales `√h`.  The theorem
`packet_time_decay` bounds `∫ w(t)⟨β(hD)δ_x, e^{itH/h}u⟩dt`, `w ∈ C_c^∞`, by

    A h^{-d/4} (1+|E|/√h)^{-n} (1+|p_0|)^{-l} ∫_{|t|≤M} (1+|x-q_{-t}|/√h)^{-k} dt.

The proof integrates by parts `n` times (`time_ibp`).  The vectors `(H-E)^ju` are in the balls at
`z` with the factor `√h^j` (`InW_energy`), the propagation bound moves them to the ball at the time
`-t` (`propagation`), and there `inner_pt_decay` evaluates them.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos fourierMul)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op

variable {d : ℕ}

/-! ## The packet at the time `0` -/

/-- `f(hD)pkt_zv` is in the balls at `z`, and decays in the momentum of `z`. -/
theorem InW_pkf (f v : 𝓢(Pos d, ℂ)) (k l : ℕ) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
    ∀ z : Phase d, (cen h z).InW k (A * ((1 + ‖z.2‖) ^ l)⁻¹) (pkf h z f v) := by
  choose β hβ0 hβ using fun i j => v.decay i j
  obtain ⟨A₁, hA₁, h₁⟩ := InW_pkt (d := d) (k + l) β
  obtain ⟨A₂, hA₂, h₂⟩ := InW_fourierMul_decay (d := d) l k f
  refine ⟨A₂ * A₁, by positivity, fun h hh hh1 z => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h3 := h₂ (cen h z) hs hs (Real.sqrt_le_one.2 hh1) A₁ _ hA₁ (h₁ v hβ (cen h z) hs hs)
  have e : (cen h z).a * (cen h z).b = h := Real.mul_self_sqrt hh.le
  rw [e] at h3
  exact h3

/-! ## One term -/

private theorem sqrt_rpow_neg_half {h : ℝ} (hh : 0 < h) :
    √h ^ (-(d / 2 : ℝ)) = h ^ (-(d / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring

/-- The scalar product of a point vector with `e^{itH/h}(H-E)^jf(hD)pkt_zv`. -/
theorem packet_term (B : ℕ → ℝ) (β f v : 𝓢(Pos d, ℂ)) (k l : ℕ) (M : ℝ) (j : ℕ) : ∃ A, 0 ≤ A ∧
    ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W → CbB 1 B V → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ h, 0 < h → h ≤ 1 → ∀ (x : Pos d) (t : ℝ), |t| ≤ M →
      ‖⟪pt h x β, Ug h m (fun x => W x + h * V x) t (((ham h m (fun x => W x + h * V x)
          - ((m (p 0) - W (q 0) : ℝ) : ℂ) • 1) ^ j) (pkf h (q 0, p 0) f v))⟫_ℂ‖ ≤
        A * (h ^ (-(d / 4 : ℝ)) * ((1 + ‖p 0‖) ^ l)⁻¹) * √h ^ j *
          ((1 + ‖x - q (-t)‖ / √h) ^ k)⁻¹ := by
  obtain ⟨A₁, hA₁, h₁⟩ := InW_pkf f v (d + k + 0 + j) l
  obtain ⟨A₂, hA₂, h₂⟩ := InW_energy (d := d) (d + k + 0) j (fun n => |B n|) fun n => abs_nonneg _
  obtain ⟨A₃, hA₃, h₃⟩ := propagation (d := d) B (d + k + 0) M
  obtain ⟨A₄, hA₄, h₄⟩ := inner_pt_decay (d := d) β k 0
  refine ⟨A₄ * (A₃ * (A₂ * 2 ^ j * A₁)), by positivity,
    fun m W V hm hW hV q p hT h hh hh1 x t ht => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have b₁ := h₁ h hh hh1 (q 0, p 0)
  have b₂ := h₂ (cen h (q 0, p 0)) hs hs1 hs hs1 m W V hm.abs hW.abs hV.abs _ _ (by positivity) b₁
  simp only [cen, hss] at b₂
  have b₃ := h₃ h 1 hh hh1 le_rfl m W V hm hW hV q p hT (-t) (by simpa using ht)
    (A₂ * (√h + √h) ^ j * (A₁ * ((1 + ‖p 0‖) ^ l)⁻¹)) _ (by positivity)
    (by rw [mul_one, div_one]; exact b₂)
  simp only [mul_one, div_one, neg_neg] at b₃
  have b₄ := h₄ _ hs hs hs1 x _ _ (by positivity) b₃
  simp only [hss, pow_zero, inv_one, mul_one] at b₄
  rw [sqrt_rpow_neg_half hh] at b₄
  refine b₄.trans (le_of_eq ?_)
  rw [← two_mul, mul_pow]
  ring

/-! ## Integrals over the time -/

/-- An integral with a weight that is supported in `[-M,M]`. -/
private theorem norm_integral_mul_le {η F : ℝ → ℂ} {Φ : ℝ → ℝ} {M D K : ℝ}
    (hη : ∀ t, ‖η t‖ ≤ D) (hM : ∀ t, M < |t| → η t = 0) (hΦ : Continuous Φ)
    (hF : ∀ t, |t| ≤ M → ‖F t‖ ≤ K * Φ t) :
    ‖∫ t, η t * F t‖ ≤ D * K * ∫ t in Icc (-M) M, Φ t := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hη 0)
  have h1 : ∫ t, η t * F t = ∫ t in Icc (-M) M, η t * F t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [hM t (not_le.1 fun h => ht (abs_le.1 h)), zero_mul]
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hΦ.integrableOn_Icc).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h2 := hF t (abs_le.2 ht)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hη t) h2 (norm_nonneg _) hD

/-- The derivatives of a function that vanishes for `|t| ≥ M` vanish for `|t| > M`. -/
private theorem iteratedDeriv_eq_zero_of_lt {w : ℝ → ℂ} {M : ℝ}
    (hM : ∀ t, M ≤ |t| → w t = 0) (i : ℕ) {t : ℝ} (ht : M < |t|) : iteratedDeriv i w t = 0 := by
  have h1 : w =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
    exact hM s (le_of_lt hs)
  rw [(h1.iteratedDeriv i).eq_of_nhds]
  simp

private theorem hasCompactSupport_of_abs {w : ℝ → ℂ} {M : ℝ} (hM : ∀ t, M ≤ |t| → w t = 0) :
    HasCompactSupport w :=
  HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M)) fun t ht =>
    hM t (not_le.1 fun h => ht (abs_le.1 h)).le

/-- The derivatives are bounded. -/
private theorem exists_iteratedDeriv_le {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {M : ℝ}
    (hM : ∀ t, M ≤ |t| → w t = 0) (i : ℕ) : ∃ D, 0 ≤ D ∧ ∀ t, ‖iteratedDeriv i w t‖ ≤ D := by
  have hc : HasCompactSupport (iteratedDeriv i w) :=
    HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M)) fun t ht =>
      iteratedDeriv_eq_zero_of_lt hM i (not_le.1 fun h => ht (abs_le.1 h))
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous
    (hw.continuous_iteratedDeriv i (by exact_mod_cast le_top))
  exact ⟨D, (norm_nonneg _).trans (hD 0), hD⟩

/-- Integration by parts in time for scalar products. -/
theorem inner_time_ibp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {h : ℝ} (hh : 0 < h) (E : ℝ) (n : ℕ) {η : ℝ → ℂ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (e u : H) :
    (E : ℂ) ^ n * ∫ t, η t * ⟪e, prop (((h⁻¹ : ℝ) : ℂ) • A) t u⟫_ℂ =
      ∑ j ∈ Finset.range (n + 1), (n.choose j * (I * h) ^ (n - j) * (-1) ^ j : ℂ) *
        ∫ t, iteratedDeriv (n - j) η t *
          ⟪e, prop (((h⁻¹ : ℝ) : ℂ) • A) t (((A - (E : ℂ) • 1) ^ j) u)⟫_ℂ := by
  have hs : ∀ i, HasCompactSupport (iteratedDeriv i η) := fun i => by
    induction i with
    | zero => rwa [iteratedDeriv_zero]
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hη' : ∀ i, Continuous (iteratedDeriv i η) := fun i =>
    hη.continuous_iteratedDeriv i (by exact_mod_cast le_top)
  have key : ∀ (θ : ℝ → ℂ), Continuous θ → HasCompactSupport θ → ∀ y : H,
      ⟪e, ∫ t, θ t • prop (((h⁻¹ : ℝ) : ℂ) • A) t y⟫_ℂ =
        ∫ t, θ t * ⟪e, prop (((h⁻¹ : ℝ) : ℂ) • A) t y⟫_ℂ := by
    intro θ h1 h2 y
    have h3 := (innerSL ℂ e).integral_comp_comm
      (integrable_smul_prop h1 h2 (((h⁻¹ : ℝ) : ℂ) • A) y)
    simp only [innerSL_apply_apply, inner_smul_right] at h3
    exact h3.symm
  have h1 := congrArg (fun y => ⟪e, y⟫_ℂ) (time_ibp A hh E n hη hc u)
  simp only [inner_smul_right, inner_sum] at h1
  rw [key η hη.continuous hc] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [key _ (hη' _) (hs _)]

/-! ## The theorem -/

/-- P26.  Decay in the energy by integration by parts in time; the packet starts at `(q 0, p 0)`. -/
theorem packet_time_decay (B : ℕ → ℝ) (β f v : 𝓢(Pos d, ℂ)) (k n l : ℕ) (M : ℝ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) (hM : ∀ t, M ≤ |t| → w t = 0) : ∃ A, 0 ≤ A ∧
    ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W → CbB 1 B V → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      ‖∫ t, w t * ⟪pt h x β, Ug h m (fun x => W x + h * V x) t (pkf h (q 0, p 0) f v)⟫_ℂ‖ ≤
        A * h ^ (-(d / 4 : ℝ)) * ((1 + |m (p 0) - W (q 0)| / √h) ^ n)⁻¹ * ((1 + ‖p 0‖) ^ l)⁻¹ *
          ∫ t in Icc (-M) M, ((1 + ‖x - q (-t)‖ / √h) ^ k)⁻¹ := by
  choose A hA0 hA using fun j => packet_term B β f v k l M j
  choose D hD0 hD using fun i => exists_iteratedDeriv_le hw hM i
  set S := ∑ j ∈ Finset.range (n + 1), n.choose j * (D (n - j) * A j) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by
    have := hD0 (n - j)
    have := hA0 j
    positivity
  have hDA : 0 ≤ D 0 * A 0 := mul_nonneg (hD0 0) (hA0 0)
  refine ⟨2 ^ (n - 1) * (D 0 * A 0 + S), by positivity,
    fun m W V hm hW hV q p hT h hh hh1 x => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  set U : Pos d → ℝ := fun x => W x + h * V x with hU
  set E := m (p 0) - W (q 0) with hE
  set Φ : ℝ → ℝ := fun t => ((1 + ‖x - q (-t)‖ / √h) ^ k)⁻¹ with hΦ
  have hq : Continuous q := continuous_iff_continuousAt.2 fun t => (hT.hq t).continuousAt
  have hpos : ∀ t, 0 < 1 + ‖x - q (-t)‖ / √h := fun t => by positivity
  have hΦc : Continuous Φ := by
    refine Continuous.inv₀ ?_ fun t => (pow_pos (hpos t) k).ne'
    fun_prop
  have hΦ0 : ∀ t, 0 ≤ Φ t := fun t => inv_nonneg.2 (pow_pos (hpos t) k).le
  set J := ∫ t in Icc (-M) M, Φ t with hJ
  have hJ0 : 0 ≤ J := integral_nonneg hΦ0
  set P := h ^ (-(d / 4 : ℝ)) * ((1 + ‖p 0‖) ^ l)⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  let F : ℕ → ℝ → ℂ := fun j t => ⟪pt h x β, Ug h m U t
    (((ham h m U - (E : ℂ) • 1) ^ j) (pkf h (q 0, p 0) f v))⟫_ℂ
  -- every term of the integration by parts
  have hterm : ∀ i j, ‖∫ t, iteratedDeriv i w t * F j t‖ ≤ D i * (A j * P * √h ^ j) * J :=
    fun i j => norm_integral_mul_le (hD i) (fun t ht => iteratedDeriv_eq_zero_of_lt hM i ht) hΦc
      fun t ht => hA j m W V hm hW hV q p hT h hh hh1 x t ht
  set X := ∫ t, w t * ⟪pt h x β, Ug h m U t (pkf h (q 0, p 0) f v)⟫_ℂ with hX
  have h0 : ‖X‖ ≤ D 0 * A 0 * (P * J) := by
    have h1 := hterm 0 0
    simp only [iteratedDeriv_zero, F, pow_zero, one_apply_eq_self, mul_one] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have h1 : |E| ^ n * ‖X‖ ≤ √h ^ n * (S * (P * J)) := by
    have h2 : (E : ℂ) ^ n * X = _ := inner_time_ibp (ham h m U) hh E n hw
      (hasCompactSupport_of_abs hM) (pt h x β) (pkf h (q 0, p 0) f v)
    have h3 : ‖(E : ℂ) ^ n * X‖ = |E| ^ n * ‖X‖ := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    rw [← h3, h2, hS, Finset.sum_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h4 : ‖(n.choose j * (I * h) ^ (n - j) * (-1) ^ j : ℂ)‖ = n.choose j * h ^ (n - j) := by
      simp [abs_of_pos hh]
    have h5 : h ^ (n - j) * √h ^ j ≤ √h ^ n := by
      calc h ^ (n - j) * √h ^ j = √h ^ (n - j) * √h ^ n := by
            nth_rw 1 [← Real.mul_self_sqrt hh.le]
            rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hj']
        _ ≤ 1 * √h ^ n := by gcongr; exact pow_le_one₀ hs.le hs1
        _ = _ := one_mul _
    have h6 := hterm (n - j) j
    have hDj := hD0 (n - j)
    have hAj := hA0 j
    rw [norm_mul, h4]
    calc _ ≤ n.choose j * h ^ (n - j) * (D (n - j) * (A j * P * √h ^ j) * J) := by
          gcongr; exact h6
      _ = h ^ (n - j) * √h ^ j * (n.choose j * (D (n - j) * A j) * (P * J)) := by ring
      _ ≤ _ := by gcongr
  set e := |E| / √h with he
  have he0 : 0 ≤ e := by positivity
  have h2 : e ^ n * ‖X‖ ≤ S * (P * J) := by
    rw [he, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (S * (P * J))]
    exact h1
  have h3 : (1 + e) ^ n * ‖X‖ ≤ 2 ^ (n - 1) * (D 0 * A 0 + S) * (P * J) := by
    calc (1 + e) ^ n * ‖X‖ ≤ 2 ^ (n - 1) * (1 ^ n + e ^ n) * ‖X‖ := by
          gcongr; exact add_pow_le zero_le_one he0 n
      _ = 2 ^ (n - 1) * (‖X‖ + e ^ n * ‖X‖) := by rw [one_pow]; ring
      _ ≤ 2 ^ (n - 1) * (D 0 * A 0 * (P * J) + S * (P * J)) := by gcongr
      _ = _ := by ring
  have h4 : ‖X‖ ≤ 2 ^ (n - 1) * (D 0 * A 0 + S) * (P * J) * ((1 + e) ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h3
  refine h4.trans (le_of_eq ?_)
  rw [hP]
  ring

end NextOrder.Op
