module

public import NextOrder.OneTheorem.DefsOrbit
public import NextOrder.Op.TimeDecay

/-!
# Decay of the contribution of one packet, with a window in time

Package C3, part 2.  `Fk_decay`: the proof of `Op.packet_time_decay`, where the weight `w(t)` is
supported in the closed set `J = {a ≤ |t| ≤ b}`.  All derivatives of `w` vanish outside `J`, so all
integrals of the integration by parts are integrals over `J`.  The powers of `h` are
`h^{-1/2+d/4} h^{-d/4} = h^{-1/2}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Complex Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace C3

/-- The window `J = {a ≤ |t| ≤ b}`. -/
abbrev Win (a b : ℝ) : Set ℝ := {t : ℝ | a ≤ |t| ∧ |t| ≤ b}

theorem isClosed_Win (a b : ℝ) : IsClosed (Win a b) :=
  (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)

theorem Win_subset (a b : ℝ) : Win a b ⊆ Icc (-b) b := fun _ ht => abs_le.1 ht.2

theorem isCompact_Win (a b : ℝ) : IsCompact (Win a b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_Win a b) (Win_subset a b)

/-- An integral with a weight that is supported in a compact set `J`. -/
theorem norm_integral_mul_le {η F : ℝ → ℂ} {Φ : ℝ → ℝ} {J : Set ℝ} {D K : ℝ} (hJ : IsCompact J)
    (hη : ∀ t, ‖η t‖ ≤ D) (hJ0 : ∀ t, t ∉ J → η t = 0) (hΦ : Continuous Φ)
    (hF : ∀ t ∈ J, ‖F t‖ ≤ K * Φ t) :
    ‖∫ t, η t * F t‖ ≤ D * K * ∫ t in J, Φ t := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hη 0)
  have h1 : ∫ t, η t * F t = ∫ t in J, η t * F t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [hJ0 t ht, zero_mul]
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hΦ.continuousOn.integrableOn_compact hJ).const_mul _) ?_
  filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hη t) (hF t ht) (norm_nonneg _) hD

/-- The derivatives of a function that vanishes outside a closed set vanish there. -/
theorem iteratedDeriv_eq_zero {w : ℝ → ℂ} {J : Set ℝ} (hJ : IsClosed J) (h0 : ∀ t, t ∉ J → w t = 0)
    (i : ℕ) {t : ℝ} (ht : t ∉ J) : iteratedDeriv i w t = 0 := by
  have h1 : w =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [hJ.isOpen_compl.mem_nhds ht] with s hs
    exact h0 s hs
  rw [(h1.iteratedDeriv i).eq_of_nhds]
  simp

/-- The derivatives are bounded. -/
theorem exists_iteratedDeriv_le {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {J : Set ℝ} (hJ : IsCompact J)
    (h0 : ∀ t, t ∉ J → w t = 0) (i : ℕ) : ∃ D, 0 ≤ D ∧ ∀ t, ‖iteratedDeriv i w t‖ ≤ D := by
  have hc : HasCompactSupport (iteratedDeriv i w) :=
    HasCompactSupport.intro hJ fun t ht => iteratedDeriv_eq_zero hJ.isClosed h0 i ht
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous
    (hw.continuous_iteratedDeriv i (by exact_mod_cast le_top))
  exact ⟨D, (norm_nonneg _).trans (hD 0), hD⟩

/-- `Op.packet_time_decay` with the time in the window `J = {a ≤ |t| ≤ b}`. -/
theorem packet_window_decay (B : ℕ → ℝ) (β f v : 𝓢(Pos d, ℂ)) (k n l : ℕ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) {a b : ℝ} (hwJ : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b) : ∃ A, 0 ≤ A ∧
    ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W → CbB 1 B V → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      ‖∫ t, w t * ⟪pt h x β, Ug h m (fun x => W x + h * V x) t (pkf h (q 0, p 0) f v)⟫_ℂ‖ ≤
        A * h ^ (-(d / 4 : ℝ)) * ((1 + |m (p 0) - W (q 0)| / √h) ^ n)⁻¹ * ((1 + ‖p 0‖) ^ l)⁻¹ *
          ∫ t in Win a b, ((1 + ‖x - q (-t)‖ / √h) ^ k)⁻¹ := by
  have hK := isCompact_Win a b
  have h0J : ∀ t, t ∉ Win a b → w t = 0 := fun t ht => by_contra fun h => ht (hwJ t h)
  choose A hA0 hA using fun j => Op.packet_term B β f v k l b j
  choose D hD0 hD using fun i => exists_iteratedDeriv_le hw hK h0J i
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
  set J := ∫ t in Win a b, Φ t with hJ
  have hJ0 : 0 ≤ J := integral_nonneg hΦ0
  set P := h ^ (-(d / 4 : ℝ)) * ((1 + ‖p 0‖) ^ l)⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  let F : ℕ → ℝ → ℂ := fun j t => ⟪pt h x β, Ug h m U t
    (((ham h m U - (E : ℂ) • 1) ^ j) (pkf h (q 0, p 0) f v))⟫_ℂ
  -- every term of the integration by parts
  have hterm : ∀ i j, ‖∫ t, iteratedDeriv i w t * F j t‖ ≤ D i * (A j * P * √h ^ j) * J :=
    fun i j => norm_integral_mul_le hK (hD i)
      (fun t ht => iteratedDeriv_eq_zero hK.isClosed h0J i ht) hΦc
      fun t ht => hA j m W V hm hW hV q p hT h hh hh1 x t ht.2
  set X := ∫ t, w t * ⟪pt h x β, Ug h m U t (pkf h (q 0, p 0) f v)⟫_ℂ with hX
  have h0 : ‖X‖ ≤ D 0 * A 0 * (P * J) := by
    have h1 := hterm 0 0
    simp only [iteratedDeriv_zero, F, pow_zero, one_apply_eq_self, mul_one] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have h1 : |E| ^ n * ‖X‖ ≤ √h ^ n * (S * (P * J)) := by
    have h2 : (E : ℂ) ^ n * X = _ := Op.inner_time_ibp (ham h m U) hh E n hw
      (HasCompactSupport.intro hK h0J) (pt h x β) (pkf h (q 0, p 0) f v)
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

end C3

open C3 in
/-- **Decay of the contribution of one packet**, in the energy and in the distance of the orbit
from `x` during the time `J`.  `(q,p)` is the trajectory of `m - W` through `(y,ξ)`. -/
theorem Fk_decay (B : ℕ → ℝ) (f₁ f₂ : 𝓢(Pos d, ℂ)) (n : ℕ) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hwJ : ∀ t, w t ≠ 0 → a ≤ |t| ∧ |t| ≤ b) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W → CbB 1 B V → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ h, 0 < h → h ≤ 1 → ∀ x : Pos d,
      ‖Fk h m (fun x => W x + h * V x) f₁ f₂ w x (q 0) (p 0)‖ ≤
        A * h ^ (-(1 / 2) : ℝ) * ((1 + |m (p 0) - W (q 0)| / √h) ^ n)⁻¹ *
          ((1 + ‖p 0‖) ^ n)⁻¹ * ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
            ((1 + ‖x - q (-t)‖ / √h) ^ n)⁻¹ := by
  obtain ⟨A, hA, key⟩ := packet_window_decay B f₁ f₂ (gau0 (d := d) 0) n n n hw hwJ
  refine ⟨A, hA, fun m W V hm hW hV q p hT h hh hh1 x => ?_⟩
  have h1 := key m W V hm hW hV q p hT h hh hh1 x
  have h2 : 0 ≤ h ^ (-(1 / 2 : ℝ) + d / 4) := Real.rpow_nonneg hh.le _
  have h3 : h ^ (-(1 / 2 : ℝ) + d / 4) * h ^ (-(d / 4 : ℝ)) = h ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  rw [Fk, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
  refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq ?_)
  rw [← h3]
  ring

end NextOrder.OneTheorem.Upper
