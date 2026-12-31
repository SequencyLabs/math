import Results.Wall.SmoothStep.Expand
import Results.Wall.Resolvent

/-! The estimate for one basis polynomial: `‖v_β‖²` is small. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The last step: from the bound for `⟨Ξ, v⟩` to the bound for `‖v‖²`. -/
theorem end_bound {N P D K B S a b c : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : N ^ 2 ≤ P + D * N)
    (h2 : P ≤ N * (K * (a + b + c))) (h3 : D ^ 2 ≤ B * S ^ 2) (hS : 0 ≤ S) (h4 : S ≤ b + c) :
    N ^ 2 ≤ 3 * (K + Real.sqrt B) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hD : D ≤ Real.sqrt B * S := by
    refine le_trans (le_abs_self D) ?_
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hS, ← Real.sqrt_mul hB]
    exact Real.sqrt_le_sqrt h3
  have h5 : D ≤ Real.sqrt B * (a + b + c) :=
    hD.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
  have h6 : N ^ 2 ≤ N * ((K + Real.sqrt B) * (a + b + c)) := by
    have := mul_le_mul_of_nonneg_right h5 hN
    nlinarith
  have h7 : N ≤ (K + Real.sqrt B) * (a + b + c) := by
    rcases hN.lt_or_eq with h | h
    · rw [sq] at h6
      exact le_of_mul_le_mul_left h6 h
    · rw [← h]
      have := Real.sqrt_nonneg B
      positivity
  have h8 := pow_le_pow_left₀ hN h7 2
  have h9 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  rw [mul_pow] at h8
  have h10 := mul_le_mul_of_nonneg_left h9 (sq_nonneg (K + Real.sqrt B))
  nlinarith

/-- The powers of `h` in the sum of the bounds. -/
theorem pow_bound {P N T₀ T₁ T₂ Kw Kc C₁ h κ e M : ℝ} (hN0 : 0 ≤ N) (hT0 : 0 ≤ T₀)
    (hT1 : 0 ≤ T₁) (hT2 : 0 ≤ T₂) (hKw0 : 0 ≤ Kw) (hKc0 : 0 ≤ Kc) (hC : 0 ≤ C₁) (h0 : 0 < h)
    (hh1 : h ≤ 1) (hκ : 0 ≤ κ)
    (big : h⁻¹ * P ≤ N * (T₀ * |e|) + 3 * (N * ((h⁻¹ ^ 2 * T₂) * κ))
        + Kw * N * (Real.sqrt h⁻¹ * Real.sqrt M + |e|) + C₁ * (N * (T₀ * κ))
        + Kc * κ * N * (Real.sqrt (h ^ 3))⁻¹ + h⁻¹ * (N * (1 * κ)) + N * ((h⁻¹ * T₁) * κ)
        + 2 * T₀ * κ * N * h⁻¹ ^ 3) :
    P ≤ N * ((3 * T₂ + Kw + C₁ * T₀ + Kc + 1 + T₁ + 3 * T₀)
      * (κ * h⁻¹ ^ 2 + |e| + Real.sqrt h * Real.sqrt M)) := by
  set KK : ℝ := 3 * T₂ + Kw + C₁ * T₀ + Kc + 1 + T₁ + 3 * T₀ with hKK
  have h1 := mul_le_mul_of_nonneg_left big h0.le
  rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at h1
  refine h1.trans ?_
  have hi1 : 1 ≤ h⁻¹ := one_le_inv_iff₀.2 ⟨h0, hh1⟩
  set t := κ * h⁻¹ ^ 2 with ht
  set s := Real.sqrt h * Real.sqrt M with hs
  have t0 : 0 ≤ t := mul_nonneg hκ (sq_nonneg _)
  have s0 : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have κt : κ ≤ t := le_mul_of_one_le_right hκ (one_le_pow₀ hi1)
  have htκ : h * κ ≤ t := (mul_le_of_le_one_left hκ hh1).trans κt
  have hinv : h * h⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have κi : κ * h⁻¹ ≤ t := by
    rw [ht, sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (inv_nonneg.2 h0.le) hi1) hκ
  have e3 : h * (Real.sqrt h⁻¹ * Real.sqrt M) = s := by
    have : h * Real.sqrt h⁻¹ = Real.sqrt h := by
      have e2 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 h0).ne'
      rw [Real.sqrt_inv]
      field_simp
      rw [Real.sq_sqrt h0.le]
    rw [← mul_assoc, this]
  have e4 : h * (Real.sqrt (h ^ 3))⁻¹ * κ ≤ t := by
    have e1 : Real.sqrt (h ^ 3) = h * Real.sqrt h := by
      rw [pow_succ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le]
    have e2 : h * (Real.sqrt (h ^ 3))⁻¹ = (Real.sqrt h)⁻¹ := by
      rw [e1, mul_inv, ← mul_assoc, hinv, one_mul]
    have e5 : (Real.sqrt h)⁻¹ ≤ h⁻¹ := by
      refine (inv_le_inv₀ (Real.sqrt_pos.2 h0) h0).2 ?_
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    rw [e2, mul_comm]
    exact (mul_le_mul_of_nonneg_left e5 hκ).trans κi
  have B1 : h * (T₀ * |e|) ≤ T₀ * |e| :=
    mul_le_of_le_one_left (mul_nonneg hT0 (abs_nonneg _)) hh1
  have B2 : h * (3 * (h⁻¹ ^ 2 * T₂ * κ)) ≤ 3 * T₂ * t := by
    have e : h * (3 * (h⁻¹ ^ 2 * T₂ * κ)) = 3 * T₂ * (κ * h⁻¹) := by
      linear_combination (3 * T₂ * κ * h⁻¹) * hinv
    rw [e]
    exact mul_le_mul_of_nonneg_left κi (by positivity)
  have B3 : h * (Kw * (Real.sqrt h⁻¹ * Real.sqrt M + |e|)) ≤ Kw * (s + |e|) := by
    have e : h * (Kw * (Real.sqrt h⁻¹ * Real.sqrt M + |e|)) = Kw * (s + h * |e|) := by
      rw [← e3]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hh1)) hKw0
  have B4 : h * (C₁ * (T₀ * κ)) ≤ C₁ * T₀ * t := by
    have e : h * (C₁ * (T₀ * κ)) = C₁ * T₀ * (h * κ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left htκ (mul_nonneg hC hT0)
  have B5 : h * (Kc * κ * (Real.sqrt (h ^ 3))⁻¹) ≤ Kc * t := by
    have e : h * (Kc * κ * (Real.sqrt (h ^ 3))⁻¹)
        = Kc * (h * (Real.sqrt (h ^ 3))⁻¹ * κ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left e4 hKc0
  have B6 : h * (h⁻¹ * (1 * κ)) ≤ t := by
    rw [← mul_assoc, hinv, one_mul, one_mul]
    exact κt
  have B7 : h * (h⁻¹ * T₁ * κ) ≤ T₁ * t := by
    have e : h * (h⁻¹ * T₁ * κ) = T₁ * κ := by linear_combination (T₁ * κ) * hinv
    rw [e]
    exact mul_le_mul_of_nonneg_left κt hT1
  have B8 : h * (2 * T₀ * κ * h⁻¹ ^ 3) ≤ 2 * T₀ * t := by
    have e : h * (2 * T₀ * κ * h⁻¹ ^ 3) = 2 * T₀ * t := by
      rw [ht]
      linear_combination (2 * T₀ * κ * h⁻¹ ^ 2) * hinv
    exact e.le
  have sum : h * (T₀ * |e|) + h * (3 * (h⁻¹ ^ 2 * T₂ * κ))
      + h * (Kw * (Real.sqrt h⁻¹ * Real.sqrt M + |e|)) + h * (C₁ * (T₀ * κ))
      + h * (Kc * κ * (Real.sqrt (h ^ 3))⁻¹) + h * (h⁻¹ * (1 * κ)) + h * (h⁻¹ * T₁ * κ)
      + h * (2 * T₀ * κ * h⁻¹ ^ 3) ≤ KK * (t + |e| + s) := by
    have p1 : 0 ≤ (3 * T₂ + C₁ * T₀ + Kc + 1 + T₁ + 2 * T₀) * (|e| + s) :=
      mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) s0)
    have p2 : 0 ≤ (3 * T₀) * s := mul_nonneg (by positivity) s0
    have p3 : 0 ≤ (Kw + T₀) * t := mul_nonneg (by positivity) t0
    have p4 : 0 ≤ (2 * T₀) * |e| := mul_nonneg (by positivity) (abs_nonneg _)
    rw [hKK]
    nlinarith
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left sum hN0)

set_option maxHeartbeats 600000 in
/-- The amplitude tested against one basis function is small (Section 13.4). -/
theorem key (hρ : 0 < ρ) (hK : 0 < K₀) (hC : 0 ≤ C₁) (hR : 6 * ρ ≤ R) (I m : ℕ)
    {T₀ T₁ T₂ : ℝ} (hT0 : 0 ≤ T₀) (hT1 : 0 ≤ T₁) (hT2 : 0 ≤ T₂) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u),
      ∀ i < I, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ κ : ℝ, 0 ≤ κ →
      ∀ p : Lab r n → Pos (n + 2) → ℂ, (∀ l, Measurable (p l)) →
        (∀ l z, IsPoly (2 * m) fun x => p l (Function.update z 0 x)) →
        (∀ l, MemLp (p l) 2 (volume.restrict (quiet ρ h n))) →
        mass (fun l z => u l z - p l z) (quiet ρ h n) ≤ κ ^ 2 →
      ∀ a eb : E3 → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
        tsupport a ⊆ Metric.ball 0 h →
        (∀ F, IsPoly (2 * m) F → ∫ x, conj (a x) * F x = 0) →
        (∫ x, ‖a x‖ ^ 2) ≤ T₀ ^ 2 → MemLp (fun x => a x * (cou x : ℂ)) 2 volume →
        (∫ x, ‖a x * (cou x : ℂ)‖ ^ 2) ≤ (h⁻¹ * T₁) ^ 2 →
        (∀ b : Fin 3, (∫ x, ‖fderiv ℝ (fun y => fderiv ℝ a y (EuclideanSpace.single b 1)) x
          (EuclideanSpace.single b 1)‖ ^ 2) ≤ (h⁻¹ ^ 2 * T₂) ^ 2) →
        MemLp eb 2 volume → (∫ x, ‖eb x‖ ^ 2) = 1 → (∀ x, eb x ≠ 0 → ‖x‖ < h) →
        (∀ F, IsPoly (2 * m) F → ∫ x, conj (a x * (cou x : ℂ)) * F x
          = ((h⁻¹ : ℝ) : ℂ) * ∫ x, conj (eb x) * F x) →
        ∑ l, ∫ z, ‖ten (bb h) (fun x => conj (eb x)) (fun z => (zet ρ I i z : ℂ) * u l z) z‖ ^ 2
          ≤ C * (h * mass (fun l z => (zet ρ I (i + 1) z : ℂ) * u l z) {z | ‖z 0‖ < 2 * h}
            + κ ^ 2 * h⁻¹ ^ 4 + ε ^ 2) := by
  obtain ⟨CL, hl, hCL, hl0, hl1, hlρ, loc⟩ := local_energy (R := R) (C₁ := C₁) hρ hK hC I
  obtain ⟨Ce, hCe, pe⟩ := pair_even (R := R) (C₁ := C₁) hρ hK
  obtain ⟨L, hL, cl⟩ := cut_loc (R := R) (C₁ := C₁) hρ hK I
  obtain ⟨G, Lz, hG, hLz, hb⟩ := cut_bounds hρ flat_st (c₁ := (I : ℝ) + 2) (by positivity)
  set Kw : ℝ := Ce * (T₀ * Real.sqrt L * Real.sqrt CL) with hKw
  set Kc : ℝ := (Real.sqrt K₀ * Lz + 2 * (Real.sqrt K₀ * Real.sqrt G)) * T₀ with hKc
  set KK : ℝ := 3 * T₂ + Kw + C₁ * T₀ + Kc + 1 + T₁ + 3 * T₀ with hKK
  have hKw0 : 0 ≤ Kw := by positivity
  have hKc0 : 0 ≤ Kc := by positivity
  have hKK0 : 0 ≤ KK := by positivity
  refine ⟨3 * (KK + Real.sqrt CL) ^ 2, hl, by positivity, hl0, hl1, ?_⟩
  intro ε r n u A i hi h h0 hh κ hκ p pm ppoly pmem pmass a eb ha hac hsupp horth hn0 hcou hn1
    hn2 heb hebn hebs hbi
  have hh1 : h ≤ 1 := hh.trans hl1
  have hhρ : h ≤ ρ / 2 := hh.trans hlρ
  have has : ∀ x, a x ≠ 0 → ‖x‖ < h := fun x hx => by
    simpa using hsupp (subset_tsupport a hx)
  have hee := memLp_bb h
  have ma : MemLp a 2 volume := ha.continuous.memLp_of_hasCompactSupport hac
  have ma' := memLp_conj ma
  have meb' := memLp_conj heb
  set Z : Pos (n + 2) → ℝ := zet ρ I i with hZ
  set Z' : Pos (n + 2) → ℝ := zet ρ I (i + 1) with hZ'
  obtain ⟨sZ, bZ, pZ⟩ := zet_props hρ (le_of_lt hi) n
  obtain ⟨sZ', bZ', pZ'⟩ := zet_props hρ (Nat.succ_le_of_lt hi) n
  have mZ : Measurable Z := sZ.1.continuous.measurable
  have mZ' : Measurable Z' := sZ'.1.continuous.measurable
  have aZ : ∀ z, |Z z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have aZ' : ∀ z, |Z' z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ' z).1]
    exact (pZ' z).2.1
  have ZZ' : ∀ z, Z z ≠ 0 → Z' z = 1 := fun z hz => ((pZ z).2.2.2 hz).1
  have Zx : ∀ z x, Z (Function.update z 0 x) = Z z := fun z x => zet_update I i z x
  have Z'x : ∀ z x, Z' (Function.update z 0 x) = Z' z := fun z x => zet_update I (i + 1) z x
  have um : ∀ l, MemLp (u l) 2 volume := fun l => (uz A).w_memLp l
  set M := mass (fun l z => (Z' z : ℂ) * u l z) {z | ‖z 0‖ < 2 * h} with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun l _ => integral_nonneg fun z => sq_nonneg _
  obtain ⟨zu, zu1, zu2⟩ := ZState.exists_mul (uz A) (θ := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) sZ bZ.1
  simp only [one_mul] at zu1 zu2
  replace zu1 : ∀ l z, zu.w l z = (Z z : ℂ) * u l z := zu1
  replace zu2 : ∀ j b l z, zu.g j b l z
      = (Z z : ℂ) * (A.h2 l).d j.succ b z + (pd Z j.succ b z : ℂ) * u l z := zu2
  have zu1' : ∀ l, zu.w l = fun z => (Z z : ℂ) * u l z := fun l => funext (zu1 l)
  obtain ⟨wh, hwh, qwh⟩ := loc ε r n u A i hi h h0 hh
  rw [← hZ'] at qwh
  rw [← hM] at qwh
  -- `v` and the resolvent
  set v₀ := tenZ (bb h) (fun x => conj (eb x)) hee meb' zu with hv₀
  have v0w : ∀ l, v₀.w l = ten (bb h) (fun x => conj (eb x)) (zu.w l) := fun l => rfl
  have zu3 : ∀ l z, zu.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ := by
    intro l z hz
    rw [zu1] at hz
    have h2 : Z z ≠ 0 := fun e => hz (by rw [e]; simp)
    linarith [((pZ z).2.2.2 h2).2.1]
  have v3 : ∀ l z, v₀.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ := fun l z hz =>
    ten_supp_c (G := zu.w l) (zu3 l) z hz
  set v : ZL r n := v₀.toZL with hv
  have vs : ∀ l, ∀ᵐ z, 3 * ρ < ‖z 1‖ → v l z = 0 := by
    intro l
    filter_upwards [toZL_ae v₀ l] with z hz h3
    rw [hv, hz]
    by_contra hc
    exact absurd (v3 l z hc) (not_le.2 h3)
  have hh3 : (0 : ℝ) < h ^ 3 := by positivity
  obtain ⟨Ξ, Ξ3, Ξeq, Ξn, Ξq, Ξd, Ξf⟩ :=
    exists_resolvent hρ hK A hh3 v (tailAnti_toZL v₀) vs
  set N := ‖v‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have goalN : ∑ l, ∫ z, ‖ten (bb h) (fun x => conj (eb x))
      (fun z => (Z z : ℂ) * u l z) z‖ ^ 2 = N ^ 2 := by
    rw [hN, hv, toZL_sq]
    exact Finset.sum_congr rfl fun l _ => by rw [v0w, zu1']
  rw [goalN]
  -- factorisation of `Ξ`
  have bb1 : ∫ x, bb h x * bb h x = 1 := int_bb h0
  have Ξw : ∀ l, Ξ.w l =ᵐ[volume] ten (bb h) (bb h) (Ξ.w l) := by
    refine fun l => Ξf (bb h) (bb h) hee hee (fun l => ?_) l
    have h1 : (v l : Pos (n + 2) → ℂ) =ᵐ[volume] ten (bb h) (fun x => conj (eb x)) (zu.w l) :=
      toZL_ae v₀ l
    have h2 : ten (bb h) (bb h) (v l) =ᵐ[volume] ten (bb h) (fun x => conj (eb x)) (zu.w l) := by
      filter_upwards [ten_congr (χ := bb h) (θ := bb h) h1] with z hz
      rw [hz, ten_ten, bb1, one_mul]
    exact h1.trans h2.symm
  have Ξn2 : ∑ l, ∫ z, ‖Ξ.w l z‖ ^ 2 ≤ N ^ 2 := by
    rw [← toZL_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) Ξn 2
  have q0Ξ : A.q (fun _ => 0) Ξ ≤ N ^ 2 / h ^ 3 := by
    rw [le_div_iff₀ hh3, mul_comm]
    exact Ξq
  have nrmΞ : Ξ.nrm R ≤ (Real.sqrt K₀ * Real.sqrt (N ^ 2 / h ^ 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt (by positivity)]
    exact (q0_pos A hρ.le Ξ3).trans (mul_le_mul_of_nonneg_left q0Ξ hK.le)
  -- `‖v - Ξ‖`
  have v0wh : ∀ l, v₀.w l = ten (bb h) (fun x => conj (eb x)) (wh.w l) := by
    intro l
    rw [v0w]
    funext z
    rw [← ten_ix (h := h) (fun x hx => hebs x (by simpa using hx)) (zu.w l) z]
    refine congrArg (fun F => ten (bb h) (fun x => conj (eb x)) F z) (funext fun y => ?_)
    rw [hwh, zu1, Complex.ofReal_mul, mul_assoc]
  have wh3 : ∀ l z, wh.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ := by
    intro l z hz
    rw [hwh] at hz
    have h2 : Z z ≠ 0 := fun e => hz (by rw [← hZ, e]; simp)
    linarith [((pZ z).2.2.2 h2).2.1]
  have vdist : ‖v - Ξ.toZL‖ ^ 2 ≤ h ^ 3 * (CL * (h⁻¹ ^ 2 * M + ε ^ 2)) := by
    refine (Ξd v₀ v3 hv.symm).trans (mul_le_mul_of_nonneg_left ?_ hh3.le)
    exact (q_ten_le A hρ hK h0 heb hebn wh3 v0wh).trans qwh
  -- the test function `W`
  obtain ⟨r1m, r1n⟩ := rem_facts (I := I) (j := i) hρ (le_of_lt hi) um pm pmem pmass
  obtain ⟨r2m, r2n⟩ := rem_facts (I := I) (j := i + 1) hρ (Nat.succ_le_of_lt hi) um pm pmem pmass
  rw [← hZ] at r1m r1n
  rw [← hZ'] at r2m r2n
  set r1 : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((ix h (z 0) : ℝ) : ℂ) * ((Z z : ℂ) * (u l z - p l z)) with hr1
  set r2 : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((ix h (z 0) : ℝ) : ℂ) * ((Z' z : ℂ) * (u l z - p l z)) with hr2
  set W := tenZ (bb h) (fun x => conj (a x)) hee ma' zu with hW
  have Wr : ∀ l, W.w l =ᵐ[volume] ten (bb h) (fun x => conj (a x)) (r1 l) := by
    intro l
    show ten (bb h) (fun x => conj (a x)) (zu.w l) =ᵐ[volume] _
    rw [zu1']
    exact orth_rem ma has horth Zx mZ aZ (um l) (ppoly l) (r1m l)
  have Wn2 : ∑ l, ∫ z, ‖W.w l z‖ ^ 2 ≤ (T₀ * κ) ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => integral_congr_ae ?_))
      (ten_sum h0 ma hn0 r1m r1n)
    filter_upwards [Wr l] with z hz
    rw [hz]
  have Wn : ‖W.toZL‖ ≤ T₀ * κ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT0 hκ)).1 ?_
    rw [toZL_sq]
    exact Wn2
  have W3 : ∀ l z, W.w l z ≠ 0 → ‖z 1‖ ≤ 3 * ρ := fun l z hz =>
    ten_supp_c (G := zu.w l) (zu3 l) z hz
  have qfW : ‖A.qf Ξ W‖ ≤ 2 * T₀ * κ * N * h⁻¹ ^ 3 := by
    have e := Ξeq W W3
    have h1 : ((h ^ 3 : ℝ) : ℂ) * A.qf W Ξ = inner ℂ W.toZL v - inner ℂ W.toZL Ξ.toZL := by
      rw [e]
      ring
    have h2 : h ^ 3 * ‖A.qf W Ξ‖ ≤ T₀ * κ * N + T₀ * κ * N := by
      have h3 := congrArg (‖·‖) h1
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh3.le] at h3
      rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul Wn le_rfl hN0 (mul_nonneg hT0 hκ))
      · exact (norm_inner_le_norm _ _).trans
          (mul_le_mul Wn Ξn (norm_nonneg _) (mul_nonneg hT0 hκ))
    rw [qf_conj, RCLike.norm_conj, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hh3, mul_comm]
    linarith
  -- the terms
  have qfP : A.qf (tenZ a (bb h) ma hee Ξ) zu = A.qf Ξ W := by
    refine qf_adj A ma hee (w₀ := Ξ) (w₁ := tenZ a (bb h) ma hee Ξ) (w₂ := W) (w' := zu)
      (fun l => EventuallyEq.refl _ _) (fun j b l => EventuallyEq.refl _ _)
      (fun l => ?_) (fun j b l => ?_)
    · rw [conj_bb_fun]
      exact EventuallyEq.refl _ _
    · rw [conj_bb_fun]
      exact EventuallyEq.refl _ _
  have ex := expand A hρ (le_of_lt hi) (h := h) ma Ξ zu zu1 zu2
  have hee' : memLp_bb h = hee := rfl
  rw [hee', qfP, Finset.sum_congr rfl fun l _ =>
    eqn A hρ (le_of_lt hi) hhρ ma has hcou Ξ l] at ex
  have bF := bound_f A hρ (le_of_lt hi) h0 hhρ ma has hT0 hN0 hn0 Ξ Ξn2
  have bU := bound_u hρ (le_of_lt hi) h0 ma has horth hT0 hN0 hκ hn0 Ξ Ξn2 um ppoly r1m r1n
  have bL := bound_lap A hρ (le_of_lt hi) h0 ha hac hsupp horth hT2 hN0 hκ hn2 Ξ Ξn2 ppoly r1m r1n
  obtain ⟨E1, E2, eC, bE1, bE2⟩ := bound_cou hρ (le_of_lt hi) h0 has hcou hT1 hN0 hκ hn1
    heb hebn hebs hbi Ξ Ξn2 um ppoly r1m r1n
  have bW := bound_w A hρ hK hi h0 hh1 hhρ ma has hCe hCL hL hT0 hN0 hM0 hn0
    (pe ε r n u A h h0 (by linarith)) (cl ε r n u A (i + 1) · · (Nat.succ_le_of_lt hi))
    Ξ Ξ3 Ξw q0Ξ wh hwh qwh
  -- (Comm)
  have bM : ‖∑ l, ∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
        * ((∫ z, conj ((pd (pd Z j.succ b) j.succ b z : ℂ) * ten a (bb h) (Ξ.w l) z) * u l z)
          + 2 * ∫ z, conj ((pd Z j.succ b z : ℂ) * ten a (bb h) (Ξ.g j b l) z) * u l z)‖
      ≤ Kc * κ * N * (Real.sqrt (h ^ 3))⁻¹ := by
    set S2 : Lab r n → Fin 3 → Fin (n + 1) → ℂ := fun l b j =>
      ∫ z, conj ((pd (pd Z j.succ b) j.succ b z : ℂ) * ten a (bb h) (Ξ.w l) z) * u l z with hS2
    set S3 : Lab r n → Fin 3 → Fin (n + 1) → ℂ := fun l b j =>
      ∫ z, conj ((pd Z j.succ b z : ℂ) * ten a (bb h) (Ξ.g j b l) z) * u l z with hS3
    set Comm : ℂ := ∑ l, ∑ b, ∑ j : Fin (n + 1),
      ((wt j.succ : ℝ) : ℂ) * (S2 l b j + 2 * S3 l b j) with hComm
    show ‖Comm‖ ≤ _
    have pdm : ∀ (j : Fin (n + 2)) (b : Fin 3), Measurable (pd Z j b) ∧
        Measurable (pd (pd Z j b) j b) ∧ ∃ B, (∀ z, |pd Z j b z| ≤ B) ∧
          ∀ z, |pd (pd Z j b) j b z| ≤ B := by
      intro j b
      obtain ⟨B, c1, c2, c3⟩ := pd_bounds sZ
      exact ⟨(c2 j b).continuous.measurable,
        (((c2 j b).continuous_fderiv (by simp)).clm_apply continuous_const).measurable,
        B, c1 j b, c3 j b j b⟩
    set U : Lab r n → Pos (n + 2) → ℂ := fun l =>
      ten (bb h) (fun x => conj (a x)) (r2 l) with hU
    have mU : ∀ l, MemLp (U l) 2 volume := fun l => (ten_bound hee ma' (r2m l)).1
    have nU : ∑ l, ∫ z, ‖U l z‖ ^ 2 ≤ (T₀ * κ) ^ 2 := ten_sum h0 ma hn0 r2m r2n
    have eU : ∀ l, ten (bb h) (fun x => conj (a x)) (fun z => (Z' z : ℂ) * u l z)
        =ᵐ[volume] U l := fun l => orth_rem ma has horth Z'x mZ' aZ' (um l) (ppoly l) (r2m l)
    have m3 : ∀ (l : Lab r n) b (j : Fin (n + 1)), S3 l b j
        = ∫ z, conj (Ξ.g j b l z) * ((pd Z j.succ b z : ℂ) * U l z) := by
      intro l b j
      obtain ⟨c1, _, B, c2, _⟩ := pdm j.succ b
      exact move_cut ma c1 c2 (fun z x => pd_zet_update hρ I i z x j b)
        (fun z hz => ZZ' z fun e => hz (zet_zero_d hρ z e j b).1) (Ξ.g_memLp j b l) (um l) mZ' aZ'
        (eU l)
    have m2 : ∀ (l : Lab r n) b (j : Fin (n + 1)), S2 l b j
        = ∫ z, conj (Ξ.w l z) * ((pd (pd Z j.succ b) j.succ b z : ℂ) * U l z) := by
      intro l b j
      obtain ⟨_, c1, B, _, c2⟩ := pdm j.succ b
      refine move_cut ma c1 c2 (fun z x => ?_)
        (fun z hz => ZZ' z fun e => hz (zet_zero_d hρ z e j b).2) (Ξ.w_memLp l) (um l) mZ' aZ'
        (eU l)
      simp only [hZ, zet_eq, pd_pd_cut hρ flat_st, lam2_update,
        Function.update_of_ne (Fin.succ_ne_zero j)]
    have i2 : ∀ (l : Lab r n) b (j : Fin (n + 1)), Integrable fun z => ((wt j.succ : ℝ) : ℂ)
        * (conj (Ξ.w l z) * ((pd (pd Z j.succ b) j.succ b z : ℂ) * U l z)) := by
      intro l b j
      obtain ⟨_, c1, B, _, c2⟩ := pdm j.succ b
      exact (int_conj_mul (Ξ.w_memLp l) (memLp_rmul c1 c2 (mU l))).const_mul _
    have lapsum : ∀ l, ∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ) * S2 l b j
        = ∫ z, conj (Ξ.w l z) * ((lap Z z : ℂ) * U l z) := by
      intro l
      have e : ∀ z, conj (Ξ.w l z) * ((lap Z z : ℂ) * U l z)
          = ∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
            * (conj (Ξ.w l z) * ((pd (pd Z j.succ b) j.succ b z : ℂ) * U l z)) := by
        intro z
        rw [Finset.sum_comm]
        simp only [lap, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
      simp only [e]
      rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun j _ => i2 l b j]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun j _ => i2 l b j]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, m2]
    have eC : Comm = (∑ l, ∫ z, conj (Ξ.w l z) * ((lap Z z : ℂ) * U l z))
        + 2 * ∑ q : Lab r n × Fin 3 × Fin (n + 1), ((wt q.2.2.succ : ℝ) : ℂ)
          * ∫ z, conj (Ξ.g q.2.2 q.2.1 q.1 z) * ((pd Z q.2.2.succ q.2.1 z : ℂ) * U q.1 z) := by
      have split : ∀ f : Lab r n × Fin 3 × Fin (n + 1) → ℂ,
          ∑ q, f q = ∑ l, ∑ b, ∑ j, f (l, b, j) := fun f => by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun l _ => by rw [Fintype.sum_prod_type]
      rw [split, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← lapsum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [← m3]
      ring
    have hb' := fun z : Pos (n + 2) => hb n R ((i : ℝ) + 1) hR (by
      have : (i : ℝ) ≤ I := by exact_mod_cast le_of_lt hi
      linarith) z
    have h1 := comm_bound (R := R) (I := I) (i := i) hρ hR (le_of_lt hi) (G := G) (L := Lz)
      (N := Real.sqrt K₀ * Real.sqrt (N ^ 2 / h ^ 3)) (κ := κ) (T := T₀) hG hLz (by positivity)
      hκ hT0 (fun z => (hb' z).1) (fun z => (hb' z).2) Ξ nrmΞ mU nU
    rw [← hZ, ← eC] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hN0, hKc]
    ring
  -- assembly
  set SF := ∑ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * A.f l z with hSF
  set SL := ∑ l, ∑ b, ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd 0 b 0 b z with hSL
  set SC := ∑ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * ((cou (z 0) : ℂ) * u l z) with hSC
  set SW := ∑ l, ∫ z, ((wpot A.mol (z 0) (z 1) (spec z) - wpot A.mol 0 (z 1) (spec z) : ℝ) : ℂ)
    * (conj (Psi ρ I i h a Ξ l z) * u l z) with hSW
  set SU := ∑ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * u l z with hSU
  set SM := ∑ l, ∑ b, ∑ j : Fin (n + 1), ((wt j.succ : ℝ) : ℂ)
    * ((∫ z, conj ((pd (pd Z j.succ b) j.succ b z : ℂ) * ten a (bb h) (Ξ.w l) z) * u l z)
      + 2 * ∫ z, conj ((pd Z j.succ b z : ℂ) * ten a (bb h) (Ξ.g j b l) z) * u l z) with hSM
  have ex' : A.qf Ξ W = SF + SL - SC - SW + (C₁ : ℂ) * SU + SM := by
    rw [ex]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSF, hSL, hSC,
      hSW, hSU, hSM, hZ]
  have eC' : SC = ((h⁻¹ : ℝ) : ℂ) * inner ℂ Ξ.toZL v - ((h⁻¹ : ℝ) : ℂ) * E1 + E2 := by
    have e : (inner ℂ Ξ.toZL v : ℂ) = ∑ l, ∫ z, conj (Ξ.w l z)
        * ten (bb h) (fun x => conj (eb x)) (fun y => (zet ρ I i y : ℂ) * u l y) z := by
      rw [inner_toZL]
      refine Finset.sum_congr rfl fun l _ => integral_congr_ae ?_
      filter_upwards [toZL_ae v₀ l] with z hz
      rw [hv, hz, v0w, zu1', hZ]
    rw [e]
    exact eC
  have total : ((h⁻¹ : ℝ) : ℂ) * inner ℂ Ξ.toZL v
      = SF + SL - SW + (C₁ : ℂ) * SU + SM + ((h⁻¹ : ℝ) : ℂ) * E1 - E2 - A.qf Ξ W := by
    rw [ex', eC']
    ring
  have nC : ‖(C₁ : ℂ) * SU‖ ≤ C₁ * (N * (T₀ * κ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left bU hC
  have nE1 : ‖((h⁻¹ : ℝ) : ℂ) * E1‖ ≤ h⁻¹ * (N * (1 * κ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
    exact mul_le_mul_of_nonneg_left bE1 (inv_nonneg.2 h0.le)
  have big : h⁻¹ * ‖(inner ℂ Ξ.toZL v : ℂ)‖
      ≤ N * (T₀ * |ε|) + 3 * (N * ((h⁻¹ ^ 2 * T₂) * κ))
        + Kw * N * (Real.sqrt h⁻¹ * Real.sqrt M + |ε|) + C₁ * (N * (T₀ * κ))
        + Kc * κ * N * (Real.sqrt (h ^ 3))⁻¹ + h⁻¹ * (N * (1 * κ)) + N * ((h⁻¹ * T₁) * κ)
        + 2 * T₀ * κ * N * h⁻¹ ^ 3 := by
    have e : h⁻¹ * ‖(inner ℂ Ξ.toZL v : ℂ)‖ = ‖((h⁻¹ : ℝ) : ℂ) * inner ℂ Ξ.toZL v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
    rw [e, total]
    refine (norm_sub_le _ _).trans (add_le_add ?_ qfW)
    refine (norm_sub_le _ _).trans (add_le_add ?_ bE2)
    refine (norm_add_le _ _).trans (add_le_add ?_ nE1)
    refine (norm_add_le _ _).trans (add_le_add ?_ bM)
    refine (norm_add_le _ _).trans (add_le_add ?_ nC)
    refine (norm_sub_le _ _).trans (add_le_add ?_ bW)
    exact (norm_add_le _ _).trans (add_le_add bF bL)
  have Pb : ‖(inner ℂ Ξ.toZL v : ℂ)‖
      ≤ N * (KK * (κ * h⁻¹ ^ 2 + |ε| + Real.sqrt h * Real.sqrt M)) :=
    pow_bound hN0 hT0 hT1 hT2 hKw0 hKc0 hC h0 hh1 hκ big
  have norm2 : N ^ 2 ≤ ‖(inner ℂ Ξ.toZL v : ℂ)‖ + ‖v - Ξ.toZL‖ * N := by
    have h1 : (inner ℂ v v : ℂ) = inner ℂ Ξ.toZL v + inner ℂ (v - Ξ.toZL) v := by
      rw [inner_sub_left]
      ring
    have h2 : ‖(inner ℂ v v : ℂ)‖ = N ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, hN]
      simp
    rw [← h2, h1]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))
  have dist : ‖v - Ξ.toZL‖ ^ 2 ≤ CL * (Real.sqrt h * Real.sqrt M + |ε|) ^ 2 := by
    refine vdist.trans ?_
    have h1 : h ^ 3 * (h⁻¹ ^ 2 * M + ε ^ 2) ≤ h * M + ε ^ 2 := by
      have e : h ^ 3 * (h⁻¹ ^ 2 * M + ε ^ 2) = h * M + h ^ 3 * ε ^ 2 := by
        field_simp
      rw [e]
      exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0.le hh1))
    have h2 : h * M + ε ^ 2 ≤ (Real.sqrt h * Real.sqrt M + |ε|) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt hM0, sq_abs]
      have := mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg h)
        (Real.sqrt_nonneg M))) (abs_nonneg ε)
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hCL
    refine le_trans (le_of_eq (by ring)) h3
  have fin := end_bound (a := κ * h⁻¹ ^ 2) (b := |ε|) (c := Real.sqrt h * Real.sqrt M)
    (S := Real.sqrt h * Real.sqrt M + |ε|) hN0 hKK0 hCL (mul_nonneg hκ (sq_nonneg _))
    (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) norm2 Pb dist
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _))
    (add_comm _ _).le
  refine fin.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt hM0, sq_abs]
  ring

end Results.Wall.SS
