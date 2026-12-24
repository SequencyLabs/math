module

public import NextOrder.Fourth.Rods.PacketDecay

/-!
# T2': integrals over the time, decay in the energy

Let `(q_t,p_t)` be a trajectory of `m(p) - W(q)` with the energy `E`, `u = f(hD)U_zv` with
`z = (q_0,p_0)`, and let `w` be smooth and `0` outside the closed set `J ⊆ [-M,M]`.  Then

  `|∫ w(t) ⟨u, e^{-itH/h}u⟩ dt| ≤ A (1+|E|/√h)^{-n} (1+|p_0|)^{-l} ∫_J (1+|z_t-z_0|/√h)^{-k} dt`.

The proof is the one of `Op.packet_time_decay`: `n` integrations by parts (`Op.inner_time_ibp`), the
vectors `(H-E)^ju` are in the balls at `z` with the factor `√h^j` (`Op.InW_energy`), and the
propagation moves them to the balls at `z_t` (`Op.propagation`).  There `inner_pkf_InW` applies.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Filter Set Topology Complex
open Kinetic (Pos fourierMul mulFn dirichlet)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate Matrix

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R6

/-! ## One term -/

/-- The scalar product of the packet with `e^{-itH/h}(H-E)^j` of the packet. -/
theorem pkf_term (B : ℕ → ℝ) (f v : 𝓢(Pos d, ℂ)) (k l : ℕ) (M : ℝ) (j : ℕ) : ∃ A, 0 ≤ A ∧
    ∀ m W : Pos d → ℝ, CbB 1 B m → CbB 1 B W → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ h, 0 < h → h ≤ 1 → ∀ t : ℝ, |t| ≤ M →
      ‖⟪pkf h (q 0, p 0) f v, Ug h m W (-t) (((ham h m W
          - ((m (p 0) - W (q 0) : ℝ) : ℂ) • 1) ^ j) (pkf h (q 0, p 0) f v))⟫_ℂ‖ ≤
        A * ((1 + ‖p 0‖) ^ l)⁻¹ * √h ^ j *
          ((1 + (‖q t - q 0‖ + ‖p t - p 0‖) / √h) ^ k)⁻¹ := by
  obtain ⟨A₁, hA₁, h₁⟩ := pkf_mem_InW f v (k + j) 0
  obtain ⟨A₂, hA₂, h₂⟩ := Op.InW_energy (d := d) k j (fun n => |B n|) fun n => abs_nonneg _
  obtain ⟨A₃, hA₃, h₃⟩ := Op.propagation (d := d) B k M
  obtain ⟨A₄, hA₄, h₄⟩ := inner_pkf_InW f v k l
  refine ⟨A₄ * (A₃ * (A₂ * 2 ^ j * A₁)), by positivity,
    fun m W hm hW q p hT h hh hh1 t ht => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have hV : CbB 1 B fun _ : Pos d => (0 : ℝ) := by
    refine ⟨contDiff_const, fun n x => ?_⟩
    have h0 : 0 ≤ B n := (by positivity : (0 : ℝ) ≤ _).trans (hm.bound n 0)
    have h1 : iteratedFDeriv ℝ n (fun _ : Pos d => (0 : ℝ)) x = 0 := by
      rw [iteratedFDeriv_fun_zero]
    rw [h1, norm_zero, mul_zero]
    exact h0
  have b₁ := h₁ h hh hh1 (q 0, p 0)
  simp only [pow_zero, inv_one, mul_one] at b₁
  have b₂ := h₂ (cen h (q 0, p 0)) hs hs1 hs hs1 m W _ hm.abs hW.abs hV.abs _ _ hA₁ b₁
  simp only [cen, hss, mul_zero, add_zero] at b₂
  have b₃ := h₃ h 1 hh hh1 le_rfl m W _ hm hW hV q p hT t (by simpa using ht)
    (A₂ * (√h + √h) ^ j * A₁) _ (by positivity)
    (by rw [mul_one, div_one]; exact b₂)
  simp only [mul_one, div_one, mul_zero, add_zero] at b₃
  have b₄ := h₄ h hh hh1 (q 0, p 0) (q t, p t) _ _ (by positivity) b₃
  refine b₄.trans (le_of_eq ?_)
  rw [← two_mul, mul_pow]
  ring

/-! ## Integrals over the time -/

/-- An integral with a weight that is supported in a compact set. -/
theorem norm_integral_mul_le {η F : ℝ → ℂ} {Φ : ℝ → ℝ} {J : Set ℝ} (hJ : IsCompact J)
    {D K : ℝ} (hη : ∀ t, ‖η t‖ ≤ D) (hηJ : ∀ t ∉ J, η t = 0) (hΦ : Continuous Φ)
    (hF : ∀ t ∈ J, ‖F t‖ ≤ K * Φ t) : ‖∫ t, η t * F t‖ ≤ D * K * ∫ t in J, Φ t := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hη 0)
  have h1 : ∫ t, η t * F t = ∫ t in J, η t * F t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [hηJ t ht, zero_mul]).symm
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hΦ.continuousOn.integrableOn_compact hJ).const_mul _) ?_
  filter_upwards [ae_restrict_mem hJ.isClosed.measurableSet] with t ht
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hη t) (hF t ht) (norm_nonneg _) hD

/-- The derivatives of a function that vanishes outside a closed set vanish there too. -/
theorem iteratedDeriv_eq_zero {w : ℝ → ℂ} {J : Set ℝ} (hJ : IsClosed J) (hwJ : ∀ t ∉ J, w t = 0)
    (i : ℕ) : ∀ t ∉ J, iteratedDeriv i w t = 0 := fun t ht => by
  have h1 : w =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hJ.isOpen_compl.mem_nhds ht] with s hs
    exact hwJ s hs
  rw [(h1.iteratedDeriv i).eq_of_nhds]
  simp

/-- The derivatives are bounded. -/
theorem exists_iteratedDeriv_le {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {J : Set ℝ} (hJ : IsCompact J)
    (hwJ : ∀ t ∉ J, w t = 0) (i : ℕ) : ∃ D, 0 ≤ D ∧ ∀ t, ‖iteratedDeriv i w t‖ ≤ D := by
  have hc : HasCompactSupport (iteratedDeriv i w) :=
    HasCompactSupport.intro hJ fun t ht => iteratedDeriv_eq_zero hJ.isClosed hwJ i t ht
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous
    (hw.continuous_iteratedDeriv i (by exact_mod_cast le_top))
  exact ⟨D, (norm_nonneg _).trans (hD 0), hD⟩

/-- `n` integrations by parts turn the bounds `D_i A_j P √h^j Y` of the terms into the factor
`(1+|E|/√h)^{-n}`. -/
theorem decay_of_ibp {n : ℕ} {D A : ℕ → ℝ} (hD : ∀ i, 0 ≤ D i) (hA : ∀ j, 0 ≤ A j) {h E Y : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hY : 0 ≤ Y) {X : ℂ} {T : ℕ → ℕ → ℂ}
    (hT : ∀ i j, ‖T i j‖ ≤ D i * A j * √h ^ j * Y) (hX : X = T 0 0)
    (hE : (E : ℂ) ^ n * X = ∑ j ∈ Finset.range (n + 1),
      (n.choose j * (I * h) ^ (n - j) * (-1) ^ j : ℂ) * T (n - j) j) :
    ‖X‖ ≤ 2 ^ (n - 1) * (D 0 * A 0 + ∑ j ∈ Finset.range (n + 1), n.choose j * (D (n - j) * A j)) *
      ((1 + |E| / √h) ^ n)⁻¹ * Y := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  set S := ∑ j ∈ Finset.range (n + 1), n.choose j * (D (n - j) * A j) with hS
  have h0 : ‖X‖ ≤ D 0 * A 0 * Y := by
    have h1 := hT 0 0
    rwa [pow_zero, mul_one, ← hX] at h1
  have h1 : |E| ^ n * ‖X‖ ≤ √h ^ n * (S * Y) := by
    have h3 : ‖(E : ℂ) ^ n * X‖ = |E| ^ n * ‖X‖ := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    rw [← h3, hE, hS, Finset.sum_mul, Finset.mul_sum]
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
    have h6 := hT (n - j) j
    have hDj := hD (n - j)
    have hAj := hA j
    rw [norm_mul, h4]
    calc _ ≤ n.choose j * h ^ (n - j) * (D (n - j) * A j * √h ^ j * Y) := by gcongr
      _ = h ^ (n - j) * √h ^ j * (n.choose j * (D (n - j) * A j) * Y) := by ring
      _ ≤ _ := by gcongr
  set e := |E| / √h with he
  have he0 : 0 ≤ e := by positivity
  have h2 : e ^ n * ‖X‖ ≤ S * Y := by
    rw [he, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (S * Y)]
    exact h1
  have h3 : (1 + e) ^ n * ‖X‖ ≤ 2 ^ (n - 1) * (D 0 * A 0 + S) * Y := by
    calc (1 + e) ^ n * ‖X‖ ≤ 2 ^ (n - 1) * (1 ^ n + e ^ n) * ‖X‖ := by
          gcongr; exact add_pow_le zero_le_one he0 n
      _ = 2 ^ (n - 1) * (‖X‖ + e ^ n * ‖X‖) := by rw [one_pow]; ring
      _ ≤ 2 ^ (n - 1) * (D 0 * A 0 * Y + S * Y) := by gcongr
      _ = _ := by ring
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm ‖X‖]
  exact h3

/-- Integration by parts in the time, for `e^{-itA/h}`. -/
theorem inner_time_ibp_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {h : ℝ} (hh : 0 < h) (E : ℝ) (n : ℕ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (e u : H) :
    (E : ℂ) ^ n * ∫ t, w t * ⟪e, prop (((h⁻¹ : ℝ) : ℂ) • A) (-t) u⟫_ℂ =
      ∑ j ∈ Finset.range (n + 1), (n.choose j * (I * h) ^ (n - j) * (-1) ^ j : ℂ) *
        ((-1) ^ (n - j) * ∫ t, iteratedDeriv (n - j) w t *
          ⟪e, prop (((h⁻¹ : ℝ) : ℂ) • A) (-t) (((A - (E : ℂ) • 1) ^ j) u)⟫_ℂ) := by
  have hη : ContDiff ℝ ∞ fun t => w (-t) := hw.comp contDiff_neg
  have hηc : HasCompactSupport fun t => w (-t) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  have h1 := Op.inner_time_ibp A hh E n hη hηc e u
  have flip (θ G : ℝ → ℂ) : ∫ t, θ t * G (-t) = ∫ t, θ (-t) * G t := by
    rw [← integral_neg_eq_self fun t => θ (-t) * G t]
    simp only [neg_neg]
  rw [flip w fun t => ⟪e, prop (((h⁻¹ : ℝ) : ℂ) • A) t u⟫_ℂ, h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [flip (iteratedDeriv (n - j) w)
    fun t => ⟪e, prop (((h⁻¹ : ℝ) : ℂ) • A) t (((A - (E : ℂ) • 1) ^ j) u)⟫_ℂ,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  beta_reduce
  rw [iteratedDeriv_comp_neg, Complex.real_smul, ← mul_assoc]
  push_cast
  rfl

end R6

open R6

/-- T2'.  The same with an integral over the time: decay in the energy too.  `w = 0` outside the
closed set `J`. -/
theorem time_pkf_decay (B : ℕ → ℝ) (f v : 𝓢(Pos d, ℂ)) (M : ℝ) (k n l : ℕ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) {J : Set ℝ} (hJ : IsClosed J) (hJM : J ⊆ Icc (-M) M)
    (hwJ : ∀ t ∉ J, w t = 0) : ∃ A, 0 ≤ A ∧
    ∀ m W : Pos d → ℝ, CbB 1 B m → CbB 1 B W → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ h, 0 < h → h ≤ 1 →
      ‖∫ t, w t * ⟪pkf h (q 0, p 0) f v, Ug h m W (-t) (pkf h (q 0, p 0) f v)⟫_ℂ‖ ≤
        A * ((1 + |m (p 0) - W (q 0)| / √h) ^ n)⁻¹ * ((1 + ‖p 0‖) ^ l)⁻¹ *
          ∫ t in J, ((1 + (‖q t - q 0‖ + ‖p t - p 0‖) / √h) ^ k)⁻¹ := by
  have hJc : IsCompact J := isCompact_Icc.of_isClosed_subset hJ hJM
  choose A hA0 hA using fun j => pkf_term B f v k l M j
  choose D hD0 hD using fun i => exists_iteratedDeriv_le hw hJc hwJ i
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), n.choose j * (D (n - j) * A j) :=
    Finset.sum_nonneg fun j _ => by
      have := hD0 (n - j)
      have := hA0 j
      positivity
  have hDA : 0 ≤ D 0 * A 0 := mul_nonneg (hD0 0) (hA0 0)
  refine ⟨2 ^ (n - 1) *
    (D 0 * A 0 + ∑ j ∈ Finset.range (n + 1), n.choose j * (D (n - j) * A j)), by positivity,
    fun m W hm hW q p hT h hh hh1 => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  set E := m (p 0) - W (q 0) with hE
  set Φ : ℝ → ℝ := fun t => ((1 + (‖q t - q 0‖ + ‖p t - p 0‖) / √h) ^ k)⁻¹ with hΦ
  have hq : Continuous q := continuous_iff_continuousAt.2 fun t => (hT.hq t).continuousAt
  have hp : Continuous p := continuous_iff_continuousAt.2 fun t => (hT.hp t).continuousAt
  have hpos : ∀ t, 0 < 1 + (‖q t - q 0‖ + ‖p t - p 0‖) / √h := fun t => by positivity
  have hΦc : Continuous Φ := by
    refine Continuous.inv₀ ?_ fun t => (pow_pos (hpos t) k).ne'
    fun_prop
  set Y := ∫ t in J, Φ t with hY
  have hY0 : 0 ≤ Y := integral_nonneg fun t => inv_nonneg.2 (pow_pos (hpos t) k).le
  set P := ((1 + ‖p 0‖) ^ l)⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  let F : ℕ → ℝ → ℂ := fun j t => ⟪pkf h (q 0, p 0) f v, Ug h m W (-t)
    (((ham h m W - (E : ℂ) • 1) ^ j) (pkf h (q 0, p 0) f v))⟫_ℂ
  let T : ℕ → ℕ → ℂ := fun i j => (-1) ^ i * ∫ t, iteratedDeriv i w t * F j t
  have hterm : ∀ i j, ‖T i j‖ ≤ D i * A j * √h ^ j * (P * Y) := fun i j => by
    have h1 : ‖T i j‖ = ‖∫ t, iteratedDeriv i w t * F j t‖ := by
      simp only [T, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [h1]
    refine (norm_integral_mul_le hJc (hD i) (iteratedDeriv_eq_zero hJ hwJ i) hΦc
      fun t ht => hA j m W hm hW q p hT h hh hh1 t (abs_le.2 (hJM ht))).trans (le_of_eq ?_)
    ring
  have h1 := decay_of_ibp (n := n) (T := T) (E := E) hD0 hA0 hh hh1 (mul_nonneg hP0 hY0) hterm
    (X := ∫ t, w t * ⟪pkf h (q 0, p 0) f v, Ug h m W (-t) (pkf h (q 0, p 0) f v)⟫_ℂ)
    (by simp only [T, F, iteratedDeriv_zero, pow_zero, one_apply_eq_self, one_mul])
    (inner_time_ibp_neg (ham h m W) hh E n hw (HasCompactSupport.intro hJc hwJ) _ _)
  exact h1.trans_eq (by ring)

end NextOrder.Fourth.Rods
