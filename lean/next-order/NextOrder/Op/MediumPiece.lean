module

public import NextOrder.Op.NoReturn
public import NextOrder.Stub.O1
public import NextOrder.Stub.O2
public import NextOrder.Stub.O3
public import NextOrder.Stub.O4
public import NextOrder.Stub.O5

/-!
# Medium times: one dyadic scale

`medium_piece`: for `h ≤ T`, `4T ≤ t₁` and a smooth amplitude `η` on `1 ≤ |τ| ≤ 4`,
`|∫ η(τ) ⟨β₁(hD)δ_x, e^{iTτH/h} β₂(hD)δ_x⟩ dτ| ≤ A h^{-d} (h/T)^N`.

The vector `β₂(hD)δ_x` is resolved into packets with the scales `a = √(hT)` in position and
`b = √(h/T)` in momentum.  A packet at `(q,ξ)` gives a small contribution in each of three cases:

* `|m(ξ) - U(q)| ≥ c₀`: integration by parts in time (`energy_piece`);
* `|m(ξ) - U(q)| < c₀` and `|x - q| ≤ ½√v₀ T`: the packet moves away from `x`, because there is no
  return for short times (`decay_piece`);
* `|x - q| > ½√v₀ T`: the packet is far away from `x` at the time `0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos toTest)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.Op

variable {d : ℕ}

/-! ## Preparations -/

/-- The scales of the packets: `a = Tb`, `h = ab`, `b ≤ 1`, `T ≤ 1`. -/
structure Scales (h T a b : ℝ) : Prop where
  T_pos : 0 < T
  T_le : T ≤ 1
  b_pos : 0 < b
  b_le : b ≤ 1
  a_eq : a = T * b
  h_eq : h = a * b

namespace Scales

variable {h T a b : ℝ}

theorem a_pos (s : Scales h T a b) : 0 < a := by rw [s.a_eq]; exact mul_pos s.T_pos s.b_pos

theorem a_le (s : Scales h T a b) : a ≤ b := by
  rw [s.a_eq]; exact mul_le_of_le_one_left s.b_pos.le s.T_le

theorem a_le_one (s : Scales h T a b) : a ≤ 1 := s.a_le.trans s.b_le

theorem h_pos (s : Scales h T a b) : 0 < h := by rw [s.h_eq]; exact mul_pos s.a_pos s.b_pos

theorem h_le (s : Scales h T a b) : h ≤ a := by
  rw [s.h_eq]; exact mul_le_of_le_one_right s.a_pos.le s.b_le

theorem inv_mul (s : Scales h T a b) : h⁻¹ * T = (b * b)⁻¹ := by
  have h1 := s.T_pos.ne'
  have h2 := s.b_pos.ne'
  rw [s.h_eq, s.a_eq]; field_simp

theorem sq_b (s : Scales h T a b) : b ^ 2 = h / T := by
  have h1 := s.T_pos.ne'
  rw [s.h_eq, s.a_eq]; field_simp

theorem h_le_T (s : Scales h T a b) : h ≤ T := by
  exact s.h_le.trans (by rw [s.a_eq]; exact mul_le_of_le_one_right s.T_pos.le s.b_le)

theorem sqrt_mul (s : Scales h T a b) : √(h * T) = a := by
  rw [show h * T = a ^ 2 by rw [s.h_eq, s.a_eq]; ring, Real.sqrt_sq s.a_pos.le]

theorem sqrt_div (s : Scales h T a b) : √(h / T) = b := by rw [← s.sq_b, Real.sqrt_sq s.b_pos.le]

/-- A point at the distance `≥ κT` gives the factor `b^n`. -/
theorem gain (s : Scales h T a b) {κ r : ℝ} (hκ : 0 < κ) (hr : κ * T ≤ r) (n : ℕ) :
    ((1 + r / a) ^ n)⁻¹ ≤ (κ ^ n)⁻¹ * b ^ n := by
  have h1 : κ / b ≤ 1 + r / a := by
    have h2 : κ / b = κ * T / a := by
      have h3 := s.T_pos.ne'
      have h4 := s.b_pos.ne'
      rw [s.a_eq]; field_simp
    rw [h2]
    exact (div_le_div_of_nonneg_right hr s.a_pos.le).trans (by linarith)
  have hb := s.b_pos
  calc _ ≤ ((κ / b) ^ n)⁻¹ := by gcongr
    _ = _ := by rw [div_pow, inv_div, div_eq_inv_mul]

/-- The scales `√(hT)`, `√(h/T)`. -/
theorem of_le {h T : ℝ} (hh : 0 < h) (hT : h ≤ T) (hT1 : T ≤ 1) :
    Scales h T √(h * T) √(h / T) := by
  have T0 : 0 < T := hh.trans_le hT
  have e : √(h * T) = T * √(h / T) := by
    rw [show h * T = T ^ 2 * (h / T) by field_simp, Real.sqrt_mul (sq_nonneg T),
      Real.sqrt_sq T0.le]
  refine ⟨T0, hT1, Real.sqrt_pos.2 (div_pos hh T0), ?_, e, ?_⟩
  · exact Real.sqrt_le_one.2 ((div_le_one T0).2 hT)
  · rw [e, mul_assoc, Real.mul_self_sqrt (div_pos hh T0).le]; field_simp

/-- `h^{-d/2} a^{-d/2} a^d b^{2N+d} ≤ (h/T)^N`. -/
theorem rpow_le (s : Scales h T a b) (N : ℕ) :
    h ^ (-(d / 2 : ℝ)) * a ^ (-(d / 2 : ℝ)) * a ^ d * b ^ (2 * N + d) ≤ (h / T) ^ N := by
  have ha := s.a_pos
  have hb := s.b_pos
  have e1 : a ^ (-(d / 2 : ℝ)) * a ^ (-(d / 2 : ℝ)) * a ^ d = 1 := by
    rw [← Real.rpow_natCast a d, ← Real.rpow_add ha, ← Real.rpow_add ha,
      show -(d / 2 : ℝ) + -(d / 2) + d = 0 by ring, Real.rpow_zero]
  have e2 : b ^ (-(d / 2 : ℝ)) * b ^ d ≤ 1 := by
    rw [← Real.rpow_natCast b d, ← Real.rpow_add hb]
    exact Real.rpow_le_one hb.le s.b_le (by ring_nf; positivity)
  have e3 : b ^ (2 * N) = (h / T) ^ N := by rw [pow_mul, s.sq_b]
  rw [← e3, s.h_eq, Real.mul_rpow ha.le hb.le]
  calc _ = (a ^ (-(d / 2 : ℝ)) * a ^ (-(d / 2 : ℝ)) * a ^ d) *
        ((b ^ (-(d / 2 : ℝ)) * b ^ d) * b ^ (2 * N)) := by rw [pow_add]; ring
    _ ≤ 1 * (1 * b ^ (2 * N)) := by rw [e1]; gcongr
    _ = b ^ (2 * N) := by ring

end Scales

/-- There is a Schwartz function that is not zero. -/
theorem exists_schwartz_ne_zero (d : ℕ) :
    ∃ φ : 𝓢(Pos d, ℂ), 0 < ‖φ.toLp 2 (volume : Measure (Pos d))‖ := by
  let B : ContDiffBump (0 : Pos d) := ⟨1, 2, one_pos, by norm_num⟩
  refine ⟨toTest B, norm_pos_iff.2 fun h => ?_⟩
  have h1 : toTest (d := d) B = 0 := SchwartzMap.injective_toLp (μ := volume) two_ne_zero
    (by simpa only [sL_apply] using h.trans (map_zero (sL d)).symm)
  have h2 := Kinetic.toTest_apply B.contDiff B.hasCompactSupport 0
  rw [h1, B.one_of_mem_closedBall (by simp [B])] at h2
  simp at h2

/-- `‖f(hD)δ_x‖ ≤ A h^{-d/2}`. -/
theorem exists_norm_pt_le (f : 𝓢(Pos d, ℂ)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : ℝ) (x : Pos d), 0 < h →
    ‖pt h x f‖ ≤ A * h ^ (-(d / 2 : ℝ)) := by
  set M := ‖∫ p, conj (f p) * (1 : ℝ) * f p‖
  refine ⟨√(((2 * Real.pi) ^ d)⁻¹ * M), Real.sqrt_nonneg _, fun h x hh => ?_⟩
  have h1 := inner_pt_opP hh x f f (CbB.const (d := d) 1 1)
  have h2 : opP h (fun _ : Pos d => (1 : ℝ)) (pt h x f) = pt h x f := by
    rw [opP, Kinetic.fourierMul_const, ofReal_one, one_smul]; rfl
  rw [h2, inner_self_eq_norm_sq_to_K] at h1
  have h3 : (2 * Real.pi * h) ^ d * ‖pt h x f‖ ^ 2 = M := by
    refine Eq.trans ?_ (congrArg norm h1)
    simp [abs_of_pos Real.pi_pos, abs_of_pos hh]
  have h4 : ‖pt h x f‖ ^ 2 = ((2 * Real.pi) ^ d)⁻¹ * M * (h ^ (-(d / 2 : ℝ))) ^ 2 := by
    rw [← h3, ← Real.rpow_natCast (h ^ _) 2, ← Real.rpow_mul hh.le,
      show -(d / 2 : ℝ) * (2 : ℕ) = -(d : ℝ) by push_cast; ring, Real.rpow_neg hh.le,
      Real.rpow_natCast, mul_pow (2 * Real.pi) h d]
    field_simp
  rw [← Real.sqrt_sq (norm_nonneg (pt h x f)), h4, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- `|∫ f| ≤ 8C`, if `|f| ≤ C` and `f = 0` outside of `[-4,4]`. -/
theorem norm_integral_le_eight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {C : ℝ} (h0 : ∀ τ, 4 < |τ| → f τ = 0) (hC : ∀ τ, ‖f τ‖ ≤ C) : ‖∫ τ, f τ‖ ≤ 8 * C := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-4) 4) fun τ hτ =>
    h0 τ (by rw [mem_Icc, ← abs_le] at hτ; exact not_le.1 hτ)]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun τ _ => hC τ).trans ?_
  rw [Real.volume_real_Icc]
  norm_num
  linarith

/-- The weight `(1+|x-q|/a)^{-(d+1)} (1+|ξ|)^{-(d+1)}` in phase space has the integral `J a^d`. -/
theorem weight_integral (d : ℕ) : ∃ J : ℝ, 0 ≤ J ∧ ∀ (x : Pos d) (a : ℝ), 0 < a →
    Integrable (fun z : Phase d => ((1 + ‖x - z.1‖ / a) ^ (d + 1))⁻¹ * ((1 + ‖z.2‖) ^ (d + 1))⁻¹) ∧
    ∫ z : Phase d, ((1 + ‖x - z.1‖ / a) ^ (d + 1))⁻¹ * ((1 + ‖z.2‖) ^ (d + 1))⁻¹ = J * a ^ d := by
  set f : Pos d → ℝ := fun y => ((1 + ‖y‖) ^ (d + 1))⁻¹ with hf
  have h1 : Integrable f := by
    have := integrable_one_add_norm (E := Pos d) (μ := volume) (r := (d + 1 : ℕ))
      (by simp)
    refine this.congr (.of_forall fun y => ?_)
    simp only [hf]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ⟨(∫ y, f y) * ∫ y, f y, mul_self_nonneg _, fun x a ha => ?_⟩
  have e : (fun q : Pos d => ((1 + ‖x - q‖ / a) ^ (d + 1))⁻¹) = fun q => f (a⁻¹ • (x - q)) := by
    funext q
    simp only [hf]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha, inv_mul_eq_div]
  have h2 : Integrable fun q : Pos d => ((1 + ‖x - q‖ / a) ^ (d + 1))⁻¹ := by
    rw [e]
    exact (h1.comp_smul (inv_ne_zero ha.ne')).comp_sub_left x
  have h3 : ∫ q : Pos d, ((1 + ‖x - q‖ / a) ^ (d + 1))⁻¹ = a ^ d * ∫ y, f y := by
    rw [e, integral_sub_left_eq_self (fun q => f (a⁻¹ • q)) volume x,
      Measure.integral_comp_inv_smul_of_nonneg volume f ha.le]
    simp
  refine ⟨h2.mul_prod h1, ?_⟩
  have := integral_prod_mul (μ := volume) (ν := volume)
    (fun q : Pos d => ((1 + ‖x - q‖ / a) ^ (d + 1))⁻¹) f
  refine this.trans ?_
  rw [h3]; ring

/-- The packets of `φ` are in the classes, with a constant that does not depend on the centre. -/
theorem exists_InW_pkt (φ : 𝓢(Pos d, ℂ)) (k : ℕ) : ∃ A, 0 ≤ A ∧ ∀ c : Cen d, 0 < c.a → 0 < c.b →
    c.InW k A ((pkt c φ).toLp 2) := by
  choose β hβ using fun i j => φ.decay' i j
  obtain ⟨A, h0, h1⟩ := InW_pkt (d := d) k β
  exact ⟨A, h0, fun c ha hb => h1 φ (fun i j x => hβ i j x) c ha hb⟩

theorem hasCompactSupport_of_eight {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h0 : ∀ τ, 4 < |τ| → f τ = 0) : HasCompactSupport f :=
  .intro (isCompact_Icc (a := -4) (b := 4)) fun τ hτ =>
    h0 τ (by rw [mem_Icc, ← abs_le] at hτ; exact not_le.1 hτ)

/-- `w ↦ ∫ η(τ) ⟨v, e^{iTτH/h}w⟩ dτ` is the scalar product with a vector. -/
theorem exists_pairing (h T : ℝ) (m U : Pos d → ℝ) {η : ℝ → ℂ} (hη : Continuous η)
    (h0 : ∀ τ, 4 < |τ| → η τ = 0) (v : L2 d) :
    ∃ u : L2 d, ∀ w : L2 d, ⟪u, w⟫_ℂ = ∫ τ, η τ * ⟪v, Ug h m U (T * τ) w⟫_ℂ := by
  set f : ℝ → L2 d := fun τ => conj (η τ) • Ug h m U (-(T * τ)) v with hf
  have h1 : Continuous f := (continuous_conj.comp hη).smul
    ((continuous_Ug_apply h m U v).comp (by fun_prop))
  have h2 : Integrable f := h1.integrable_of_hasCompactSupport
    (hasCompactSupport_of_eight fun τ hτ => by simp [hf, h0 τ hτ])
  refine ⟨∫ τ, f τ, fun w => ?_⟩
  rw [← inner_conj_symm, ← integral_inner h2, ← integral_conj]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only [hf]
  rw [inner_conj_symm, inner_smul_left, conj_conj, inner_Ug_right]

/-- **Integration by parts in time** for a packet: `|E|^n |∫ η(τ) e^{iTτH/h} φ_z dτ| ≤ A b^n`,
`E = m(ξ) - U(q)`. -/
theorem energy_piece (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (φ : 𝓢(Pos d, ℂ)) (Bη : ℕ → ℝ) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m U : Pos d → ℝ, CbB 1 B m → CbB 1 B U → ∀ h T a b, Scales h T a b →
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → (∀ τ, 4 < |τ| → η τ = 0) →
      (∀ n τ, ‖iteratedDeriv n η τ‖ ≤ Bη n) → ∀ q ξ : Pos d,
      |m ξ - U q| ^ n * ‖∫ τ, η τ • Ug h m U (T * τ)
        ((pkt ⟨q, ξ, a, b⟩ φ).toLp 2 (volume : Measure (Pos d)))‖ ≤ A * b ^ n := by
  choose A hA0 hA using fun j => InW_energy (d := d) 0 j B hB
  obtain ⟨C, hC0, hC⟩ := exists_InW_pkt φ n
  refine ⟨∑ j ∈ Finset.range (n + 1), n.choose j * (8 * (|Bη (n - j)| * (A j * 2 ^ j * C))),
    Finset.sum_nonneg fun j _ => by have := hA0 j; positivity, ?_⟩
  intro m U hm hU h T a b s η hη h0 hb q ξ
  have hbp := s.b_pos
  set u : L2 d := (pkt ⟨q, ξ, a, b⟩ φ).toLp 2 volume with hu
  set E : ℝ := m ξ - U q with hE
  have hc : HasCompactSupport η := hasCompactSupport_of_eight h0
  have e1 : ∀ τ, Ug h m U (T * τ) = prop ((((b * b)⁻¹ : ℝ) : ℂ) • ham h m U) τ := fun τ => by
    rw [Ug_eq_prop, prop_smul, ← mul_assoc, s.inv_mul]
  have hz : CbB 1 B (fun _ : Pos d => (0 : ℝ)) := (CbB.const 1 0).mono fun k => by
    split <;> simp [hB k]
  have hR : ∀ j ≤ n, ‖((ham h m U - (E : ℂ) • 1) ^ j) u‖ ≤ A j * (a + b) ^ j * C := fun j hj => by
    have h1 := hA j ⟨q, ξ, a, b⟩ s.a_pos s.a_le_one hbp s.b_le m U (fun _ => 0) hm hU hz C u hC0
      ((hC ⟨q, ξ, a, b⟩ s.a_pos hbp).mono (by omega) le_rfl)
    simp only [mul_zero, add_zero, ← s.h_eq] at h1
    have := hA0 j
    have := s.a_pos
    exact h1.norm_le (by positivity)
  have h2 := time_ibp (ham h m U) (mul_pos hbp hbp) E n hη hc u
  have h3 : |E| ^ n * ‖∫ τ, η τ • Ug h m U (T * τ) u‖ =
      ‖(E : ℂ) ^ n • ∫ τ, η τ • prop ((((b * b)⁻¹ : ℝ) : ℂ) • ham h m U) τ u‖ := by
    simp only [e1]
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [h3.trans (congrArg norm h2), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h4 : ‖∫ t, iteratedDeriv (n - j) η t • prop ((((b * b)⁻¹ : ℝ) : ℂ) • ham h m U) t
      (((ham h m U - (E : ℂ) • 1) ^ j) u)‖ ≤ 8 * (|Bη (n - j)| * (A j * (a + b) ^ j * C)) := by
    refine norm_integral_le_eight (fun τ hτ => ?_) fun τ => ?_
    · have h5 : iteratedDeriv (n - j) η τ = 0 := by
        have h6 : η =ᶠ[𝓝 τ] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hτ] with y hy
          exact h0 y hy
        rw [h6.iteratedDeriv_eq]; simp
      rw [h5, zero_smul]
    · rw [norm_smul, norm_prop_apply (isSelfAdjoint_real_smul (isSelfAdjoint_ham h m U) _)]
      exact mul_le_mul ((hb _ τ).trans (le_abs_self _)) (hR j hj') (norm_nonneg _) (abs_nonneg _)
  have h7 : ‖((n.choose j : ℂ) * (I * ((b * b : ℝ) : ℂ)) ^ (n - j) * (-1) ^ j)‖ =
      n.choose j * (b * b) ^ (n - j) := by
    simp [abs_of_pos hbp]
  have hAj := hA0 j
  have hab : (a + b) ^ j ≤ (2 * b) ^ j := by
    have := s.a_pos
    have := s.a_le
    gcongr
    linarith
  have hbn : (b * b) ^ (n - j) * b ^ j ≤ b ^ n := by
    rw [← pow_two, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hbp.le s.b_le (by omega)
  rw [norm_smul, h7]
  calc _ ≤ n.choose j * (b * b) ^ (n - j) * (8 * (|Bη (n - j)| * (A j * (a + b) ^ j * C))) := by
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ n.choose j * (b * b) ^ (n - j) * (8 * (|Bη (n - j)| * (A j * (2 * b) ^ j * C))) := by
        gcongr
    _ = n.choose j * (8 * (|Bη (n - j)| * (A j * 2 ^ j * C))) * ((b * b) ^ (n - j) * b ^ j) := by
        rw [mul_pow 2 b j]; ring
    _ ≤ _ := by gcongr

/-- **No return.**  Packets near the energy surface that start near `x` are far away from `x` at the
times `t`, `T ≤ |t| ≤ 4T`. -/
theorem decay_piece {B : ℕ → ℝ} {K v₀ t₁ : ℝ} (hv : 0 < v₀) (hK : 0 < K) (ht₁' : t₁ ≤ 1)
    (h1 : B 1 * t₁ ≤ min (3 / (8 * K)) (√v₀ / 2)) {m : Pos d → ℝ} (hm : IsSymbol B K m)
    (hB : ∀ n, 0 ≤ B n) (β φ : 𝓢(Pos d, ℂ)) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ U, IsPot B K v₀ U →
    ∀ h T a b, Scales h T a b → 4 * T ≤ t₁ → ∀ x q ξ : Pos d,
      |m ξ - U q| ≤ min (v₀ / 4) (1 / 4) → ‖x - q‖ ≤ √v₀ / 2 * T → ∀ τ : ℝ, 1 ≤ |τ| → |τ| ≤ 4 →
      ‖⟪pt h x β, Ug h m U (T * τ) ((pkt ⟨q, ξ, a, b⟩ φ).toLp 2)⟫_ℂ‖ ≤
        A * h ^ (-(d / 2 : ℝ)) * b ^ n := by
  obtain ⟨A₁, hA₁, H₁⟩ := propagation (d := d) B (d + n + 0) 4
  obtain ⟨A₂, hA₂, H₂⟩ := inner_pt_decay β n 0
  obtain ⟨C, hC0, hC⟩ := exists_InW_pkt φ (d + n + 0)
  have hs : 0 < √v₀ := Real.sqrt_pos.2 hv
  refine ⟨A₂ * (A₁ * C) * ((√v₀ / 2) ^ n)⁻¹, by positivity, ?_⟩
  intro U hU h T a b s hT x q ξ hE hx τ hτ1 hτ4
  obtain ⟨Q, P, hQP, hQ0, hP0⟩ := exists_traj hm.cb hU.cb (q, ξ)
  have T0 := s.T_pos
  have ha := s.a_pos
  have hb := s.b_pos
  set t : ℝ := -(T * τ) with ht
  have t1 : |t| = T * |τ| := by rw [ht, abs_neg, abs_mul, abs_of_pos T0]
  have t2 : |t| ≤ 4 * T := by rw [t1]; nlinarith
  have hz : CbB 1 B (fun _ : Pos d => (0 : ℝ)) := (CbB.const 1 0).mono fun k => by
    split <;> simp [hB k]
  have h2 := H₁ h T s.h_pos s.h_le_T s.T_le m U (fun _ => 0) hm.cb hU.cb hz Q P hQP t t2 C
    ((pkt ⟨q, ξ, a, b⟩ φ).toLp 2) hC0 (by
      rw [s.sqrt_mul, s.sqrt_div, hQ0, hP0]; exact hC _ ha hb)
  rw [s.sqrt_mul, s.sqrt_div] at h2
  simp only [mul_zero, add_zero] at h2
  rw [ht, neg_neg, ← ht] at h2
  have h3 := H₂ ⟨Q t, P t, a, b⟩ ha hb s.b_le x (A₁ * C) _ (by positivity) h2
  simp only [← s.h_eq, pow_zero, inv_one, mul_one] at h3
  have h4 : √v₀ * |t| ≤ ‖Q t - q‖ := by
    have := no_return hv hK ht₁' h1 hm hU hQP (by rw [hQ0, hP0]; exact hE) (t2.trans hT)
    rwa [hQ0] at this
  have h5 : √v₀ / 2 * T ≤ ‖x - Q t‖ := by
    have h6 : ‖Q t - q‖ ≤ ‖x - Q t‖ + ‖x - q‖ := by
      rw [show Q t - q = (x - q) - (x - Q t) by abel, add_comm]; exact norm_sub_le _ _
    have h7 : √v₀ * T ≤ √v₀ * |t| := by
      rw [t1]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right T0.le hτ1) hs.le
    linarith
  have h6 : a ^ (-(d / 2 : ℝ)) ≤ h ^ (-(d / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos s.h_pos s.h_le (by have : (0 : ℝ) ≤ d := d.cast_nonneg; linarith)
  have h7 := s.gain (by positivity : 0 < √v₀ / 2) h5 n
  have := s.h_pos
  calc _ ≤ A₂ * (A₁ * C) * a ^ (-(d / 2 : ℝ)) * ((1 + ‖x - Q t‖ / a) ^ n)⁻¹ := h3
    _ ≤ A₂ * (A₁ * C) * h ^ (-(d / 2 : ℝ)) * (((√v₀ / 2) ^ n)⁻¹ * b ^ n) := by gcongr
    _ = _ := by ring

/-- The contribution of one packet: `|∫ η(τ) ⟨β(hD)δ_x, e^{iTτH/h} φ_z⟩ dτ| (1+|x-q|/a)^{-n}` is at
most `A h^{-d/2} b^n`. -/
theorem packet_piece {B : ℕ → ℝ} {K v₀ t₁ : ℝ} (hv : 0 < v₀) (hK : 0 < K) (ht₁' : t₁ ≤ 1)
    (h1 : B 1 * t₁ ≤ min (3 / (8 * K)) (√v₀ / 2)) {m : Pos d → ℝ} (hm : IsSymbol B K m)
    (hB : ∀ n, 0 ≤ B n) (β φ : 𝓢(Pos d, ℂ)) (Bη : ℕ → ℝ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ h T a b, Scales h T a b → 4 * T ≤ t₁ →
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → (∀ τ, η τ ≠ 0 → 1 ≤ |τ| ∧ |τ| ≤ 4) →
      (∀ n τ, ‖iteratedDeriv n η τ‖ ≤ Bη n) → ∀ x q ξ : Pos d,
      ‖∫ τ, η τ * ⟪pt h x β, Ug h m U (T * τ) ((pkt ⟨q, ξ, a, b⟩ φ).toLp 2)⟫_ℂ‖ *
        ((1 + ‖x - q‖ / a) ^ n)⁻¹ ≤ A * h ^ (-(d / 2 : ℝ)) * b ^ n := by
  obtain ⟨A₁, hA₁, H₁⟩ := energy_piece B hB φ Bη n
  obtain ⟨A₂, hA₂, H₂⟩ := decay_piece hv hK ht₁' h1 hm hB β φ n
  obtain ⟨A₃, hA₃, H₃⟩ := exists_norm_pt_le β
  obtain ⟨C, hC0, hC⟩ := exists_InW_pkt φ 0
  have hs : 0 < √v₀ := Real.sqrt_pos.2 hv
  set c₀ : ℝ := min (v₀ / 4) (1 / 4) with hc₀
  have hc : 0 < c₀ := lt_min (by positivity) (by norm_num)
  refine ⟨A₃ * (A₁ * (c₀ ^ n)⁻¹) + 8 * (|Bη 0| * A₂) +
    8 * (|Bη 0| * (A₃ * C)) * ((√v₀ / 2) ^ n)⁻¹, by positivity, ?_⟩
  intro U hU h T a b s hT η hη h0 hb x q ξ
  have hh := s.h_pos
  have ha := s.a_pos
  have hb0 := s.b_pos
  have h0' : ∀ τ, 4 < |τ| → η τ = 0 := fun τ hτ => by
    by_contra hc
    exact absurd (h0 τ hc).2 (not_le.2 hτ)
  have hη0 : ∀ τ, ‖η τ‖ ≤ |Bη 0| := fun τ => by simpa using (hb 0 τ).trans (le_abs_self _)
  set u : L2 d := (pkt ⟨q, ξ, a, b⟩ φ).toLp 2 volume with hu
  set r : ℝ := h ^ (-(d / 2 : ℝ))
  have hr : 0 ≤ r := by positivity
  have hw : ((1 + ‖x - q‖ / a) ^ n)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    have : 0 ≤ ‖x - q‖ / a := by positivity
    linarith
  have hw0 : 0 ≤ ((1 + ‖x - q‖ / a) ^ n)⁻¹ := by positivity
  -- the integral as a scalar product
  have hint : Integrable fun τ => η τ • Ug h m U (T * τ) u :=
    (hη.continuous.smul ((continuous_Ug_apply h m U u).comp (by fun_prop :
      Continuous fun τ : ℝ => T * τ))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eight fun τ hτ => by
        change η τ • Ug h m U (T * τ) u = 0; rw [h0' τ hτ, zero_smul])
  have h2 : ∫ τ, η τ * ⟪pt h x β, Ug h m U (T * τ) u⟫_ℂ =
      ⟪pt h x β, ∫ τ, η τ • Ug h m U (T * τ) u⟫_ℂ := by
    rw [← integral_inner hint]
    exact integral_congr_ae (.of_forall fun τ => (inner_smul_right _ _ _).symm)
  by_cases hE : c₀ ≤ |m ξ - U q|
  · -- away from the energy surface
    have h3 := H₁ m U hm.cb hU.cb h T a b s η hη h0' hb q ξ
    have h4 : ‖∫ τ, η τ • Ug h m U (T * τ) u‖ ≤ A₁ * (c₀ ^ n)⁻¹ * b ^ n := by
      have h5 : c₀ ^ n * ‖∫ τ, η τ • Ug h m U (T * τ) u‖ ≤ A₁ * b ^ n :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hE n) (norm_nonneg _)).trans h3
      rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h5
    have h6 : ‖∫ τ, η τ * ⟪pt h x β, Ug h m U (T * τ) u⟫_ℂ‖ ≤
        (A₃ * r) * (A₁ * (c₀ ^ n)⁻¹ * b ^ n) := by
      rw [h2]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (H₃ h x hh) h4 (norm_nonneg _) (by positivity))
    calc _ ≤ (A₃ * r) * (A₁ * (c₀ ^ n)⁻¹ * b ^ n) * 1 := by gcongr
      _ = A₃ * (A₁ * (c₀ ^ n)⁻¹) * r * b ^ n := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ 8 * (|Bη 0| * A₂) := by positivity
        have : 0 ≤ 8 * (|Bη 0| * (A₃ * C)) * ((√v₀ / 2) ^ n)⁻¹ := by positivity
        linarith
  by_cases hx : ‖x - q‖ ≤ √v₀ / 2 * T
  · -- no return
    have h3 : ‖∫ τ, η τ * ⟪pt h x β, Ug h m U (T * τ) u⟫_ℂ‖ ≤
        8 * (|Bη 0| * (A₂ * r * b ^ n)) := by
      refine norm_integral_le_eight (fun τ hτ => by rw [h0' τ hτ, zero_mul]) fun τ => ?_
      by_cases hτ : η τ = 0
      · rw [hτ, zero_mul, norm_zero]; positivity
      · rw [norm_mul]
        exact mul_le_mul (hη0 τ) (H₂ U hU h T a b s hT x q ξ (not_le.1 hE).le hx τ (h0 τ hτ).1
          (h0 τ hτ).2) (norm_nonneg _) (abs_nonneg _)
    calc _ ≤ 8 * (|Bη 0| * (A₂ * r * b ^ n)) * 1 := by gcongr
      _ = 8 * (|Bη 0| * A₂) * r * b ^ n := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ A₃ * (A₁ * (c₀ ^ n)⁻¹) := by positivity
        have : 0 ≤ 8 * (|Bη 0| * (A₃ * C)) * ((√v₀ / 2) ^ n)⁻¹ := by positivity
        linarith
  · -- far away from `x`
    have h3 : ‖∫ τ, η τ * ⟪pt h x β, Ug h m U (T * τ) u⟫_ℂ‖ ≤ 8 * (|Bη 0| * (A₃ * r * C)) := by
      refine norm_integral_le_eight (fun τ hτ => by rw [h0' τ hτ, zero_mul]) fun τ => ?_
      rw [norm_mul]
      refine mul_le_mul (hη0 τ) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (abs_nonneg _)
      rw [norm_Ug_apply]
      exact mul_le_mul (H₃ h x hh) ((hC _ ha hb0).norm_le hC0) (norm_nonneg _) (by positivity)
    have h4 := s.gain (by positivity : 0 < √v₀ / 2) (not_le.1 hx).le n
    calc _ ≤ 8 * (|Bη 0| * (A₃ * r * C)) * (((√v₀ / 2) ^ n)⁻¹ * b ^ n) := by gcongr
      _ = 8 * (|Bη 0| * (A₃ * C)) * ((√v₀ / 2) ^ n)⁻¹ * r * b ^ n := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ A₃ * (A₁ * (c₀ ^ n)⁻¹) := by positivity
        have : 0 ≤ 8 * (|Bη 0| * A₂) := by positivity
        linarith

set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
/-- P12.  Medium times, one dyadic scale. -/
theorem medium_piece {B : ℕ → ℝ} {K v₀ t₁ : ℝ} (hv : 0 < v₀) (hK : 0 < K) (ht₁ : 0 < t₁)
    (ht₁' : t₁ ≤ 1) (h1 : B 1 * t₁ ≤ min (3 / (8 * K)) (√v₀ / 2)) {m : Pos d → ℝ}
    (hm : IsSymbol B K m) (β₁ β₂ : 𝓢(Pos d, ℂ)) (Bη : ℕ → ℝ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ U, IsPot B K v₀ U → ∀ (x : Pos d) (h T : ℝ), 0 < h → h ≤ T → 4 * T ≤ t₁ →
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → (∀ τ, η τ ≠ 0 → 1 ≤ |τ| ∧ |τ| ≤ 4) →
      (∀ n τ, ‖iteratedDeriv n η τ‖ ≤ Bη n) →
      ‖∫ τ, η τ * ⟪pt h x β₁, Ug h m U (T * τ) (pt h x β₂)⟫_ℂ‖ ≤
        A * (h ^ d)⁻¹ * (h / T) ^ N := by
  have hB : ∀ n, 0 ≤ B n := hm.cb.nonneg zero_le_one
  obtain ⟨φ, hφ⟩ := exists_schwartz_ne_zero d
  set ν : ℝ := ‖φ.toLp 2 (volume : Measure (Pos d))‖ with hν
  set n : ℕ := 2 * N + d with hn
  obtain ⟨A₁, hA₁, H₁⟩ := packet_piece hv hK ht₁' h1 hm hB β₁ φ Bη n
  obtain ⟨A₂, hA₂, H₂⟩ := inner_pt_decay β₂ (n + (d + 1)) (d + 1)
  obtain ⟨C, hC0, hC⟩ := exists_InW_pkt φ (d + (n + (d + 1)) + (d + 1))
  obtain ⟨J, hJ, HJ⟩ := weight_integral d
  refine ⟨((2 * Real.pi) ^ d * ν ^ 2)⁻¹ * (A₁ * (A₂ * C) * J), by positivity, ?_⟩
  intro U hU x h T hh hhT hT η hη h0 hb
  have hT1 : T ≤ 1 := by have := hh.trans_le hhT; linarith
  have s := Scales.of_le hh hhT hT1
  set a := √(h * T)
  set b := √(h / T)
  have ha := s.a_pos
  have hb0 := s.b_pos
  obtain ⟨u, hu⟩ := exists_pairing h T m U hη.continuous (fun τ hτ => by
    by_contra hc
    exact absurd (h0 τ hc).2 (not_le.2 hτ)) (pt h x β₁)
  obtain ⟨-, hres⟩ := resolution ha hb0 φ u (pt h x β₂)
  rw [hu, ← s.h_eq] at hres
  set r : ℝ := h ^ (-(d / 2 : ℝ))
  set ra : ℝ := a ^ (-(d / 2 : ℝ))
  have hr : 0 ≤ r := by positivity
  have hra : 0 ≤ ra := by positivity
  obtain ⟨hJi, hJe⟩ := HJ x a ha
  -- the bound for one packet
  have key : ∀ z : Phase d, ‖⟪u, (pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2⟫_ℂ *
      ⟪(pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2, pt h x β₂⟫_ℂ‖ ≤ (A₁ * r * b ^ n) * (A₂ * C * ra) *
        (((1 + ‖x - z.1‖ / a) ^ (d + 1))⁻¹ * ((1 + ‖z.2‖) ^ (d + 1))⁻¹) := fun z => by
    have h2 := H₁ U hU h T a b s hT η hη h0 hb x z.1 z.2
    have h3 := H₂ ⟨z.1, z.2, a, b⟩ ha hb0 s.b_le x C _ hC0 (hC ⟨z.1, z.2, a, b⟩ ha hb0)
    simp only [← s.h_eq] at h3
    rw [norm_mul, hu, norm_inner_symm _ (pt h x β₂)]
    have hw : 0 ≤ ((1 + ‖x - z.1‖ / a) ^ (d + 1))⁻¹ * ((1 + ‖z.2‖) ^ (d + 1))⁻¹ := by positivity
    calc _ ≤ ‖∫ τ, η τ * ⟪pt h x β₁, Ug h m U (T * τ) ((pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2)⟫_ℂ‖ *
          (A₂ * C * ra * ((1 + ‖x - z.1‖ / a) ^ (n + (d + 1)))⁻¹ * ((1 + ‖z.2‖) ^ (d + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = (‖∫ τ, η τ * ⟪pt h x β₁, Ug h m U (T * τ) ((pkt ⟨z.1, z.2, a, b⟩ φ).toLp 2)⟫_ℂ‖ *
          ((1 + ‖x - z.1‖ / a) ^ n)⁻¹) * (A₂ * C * ra) *
          (((1 + ‖x - z.1‖ / a) ^ (d + 1))⁻¹ * ((1 + ‖z.2‖) ^ (d + 1))⁻¹) := by
          rw [pow_add, mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hw
  have h4 := norm_integral_le_of_norm_le (hJi.const_mul ((A₁ * r * b ^ n) * (A₂ * C * ra)))
    (.of_forall key)
  rw [hres, integral_const_mul, hJe, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow] at h4
  have h5 := s.rpow_le (d := d) N
  set X := ‖∫ τ, η τ * ⟪pt h x β₁, Ug h m U (T * τ) (pt h x β₂)⟫_ℂ‖
  have h6 : (2 * Real.pi) ^ d * h ^ d * ν ^ 2 * X ≤ A₁ * (A₂ * C) * J * (h / T) ^ N :=
    calc _ ≤ _ := h4
      _ = A₁ * (A₂ * C) * J * (r * ra * a ^ d * b ^ n) := by ring
      _ ≤ _ := by gcongr
  calc X = ((2 * Real.pi) ^ d * h ^ d * ν ^ 2)⁻¹ * ((2 * Real.pi) ^ d * h ^ d * ν ^ 2 * X) := by
        field_simp
    _ ≤ ((2 * Real.pi) ^ d * h ^ d * ν ^ 2)⁻¹ * (A₁ * (A₂ * C) * J * (h / T) ^ N) := by gcongr
    _ = _ := by rw [mul_inv, mul_inv, mul_inv]; ring

end NextOrder.Op
