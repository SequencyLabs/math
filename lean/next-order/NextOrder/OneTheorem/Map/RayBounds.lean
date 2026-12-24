module

public import NextOrder.OneTheorem.Results.CellTools
public import Kinetic.Core.Difference

/-!
# Integrals along rays for Lemma 15

Let `f`, `j` be as in Lemma 1 (`TorusD`) and `be = 1-1/d-δ`.

* `ray_outer`: the mass of `M^be j^{-d}` on the ray beyond `t₁x`.  The bound for `M` along rays is
  integrated; the factor `log ℓ` of `PROOF.md` is replaced by a small power of `ℓ`.
* `inner_ray`: the mass on the rays inside `B_R` of a function `G` is bounded in `L²` by `G`.
* `decay_pow`, `tail_pow`, `Mt_edge`: bounds for the weights.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.E1

variable {d : ℕ}

/-! ## Integrals in `[0,∞]` -/

/-- `∫ F ≤ ∫⁻ F` for `F ≥ 0`, integrable or not. -/
theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
    (hF : 0 ≤ᵐ[μ] F) : ENNReal.ofReal (∫ x, F x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂μ := by
  by_cases h : Integrable F μ
  · exact (ofReal_integral_eq_lintegral_ofReal h hF).le
  · rw [integral_undef h]; simp

/-- `∫⁻ G(tx) dx = t^{-d} ∫⁻ G`. -/
theorem lintegral_smul {G : Pos d → ℝ≥0∞} (hG : Measurable G) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : Pos d, G (t • x) = ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ x, G x := by
  have h1 := lintegral_map (μ := (volume : Measure (Pos d))) hG (measurable_const_smul t)
  rw [← h1, Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure, smul_eq_mul]
  congr 2
  rw [abs_of_nonneg (by positivity)]
  simp

/-- **The mass on the rays inside a ball**, in `L²`. -/
theorem inner_ray (hd : 1 ≤ d) {G : Pos d → ℝ≥0∞} (hG : Measurable G) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ x : Pos d, (∫⁻ t in Icc 1 R, ENNReal.ofReal (t ^ (d - 1)) * G (t • x)) ^ 2 ≤
      ENNReal.ofReal ((R ^ d) ^ 2) * ∫⁻ x, G x ^ 2 := by
  set k : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (d - 1)) with hk
  have hkm : Measurable k := by fun_prop
  set K : ℝ≥0∞ := ∫⁻ t in Icc 1 R, k t with hK
  have hK1 : K ≤ ENNReal.ofReal (R ^ d) := by
    calc K ≤ ∫⁻ _t in Icc 1 R, ENNReal.ofReal (R ^ (d - 1)) := by
          refine setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal ?_
          exact pow_le_pow_left₀ (by linarith [ht.1]) ht.2 _
      _ = ENNReal.ofReal (R ^ (d - 1)) * ENNReal.ofReal (R - 1) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ]; congr 1; omega
          rw [this]
          have : 0 ≤ R ^ (d - 1) := by positivity
          nlinarith
  have hm : Measurable fun p : Pos d × ℝ => k p.2 * G (p.2 • p.1) ^ 2 := by
    have : Measurable fun p : Pos d × ℝ => p.2 • p.1 := by fun_prop
    exact (hkm.comp measurable_snd).mul ((hG.comp this).pow_const 2)
  calc _ ≤ ∫⁻ x : Pos d, K * ∫⁻ t in Icc 1 R, k t * G (t • x) ^ 2 := by
        refine lintegral_mono fun x => Kinetic.sq_lintegral_mul_le hkm.aemeasurable ?_
        exact (hG.comp (by fun_prop : Measurable fun t : ℝ => t • x)).aemeasurable
    _ = K * ∫⁻ t in Icc 1 R, ∫⁻ x : Pos d, k t * G (t • x) ^ 2 := by
        rw [lintegral_const_mul _ (by exact hm.lintegral_prod_right'),
          lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ K * ∫⁻ t in Icc 1 R, k t * ∫⁻ x, G x ^ 2 := by
        gcongr K * ?_
        refine setLIntegral_mono (hkm.mul_const _) fun t ht => ?_
        have ht0 : 0 < t := by linarith [ht.1]
        have hGt : Measurable fun x : Pos d => G (t • x) ^ 2 :=
          (hG.comp (measurable_const_smul t)).pow_const 2
        rw [lintegral_const_mul _ hGt, lintegral_smul (hG.pow_const 2) ht0]
        gcongr
        refine mul_le_of_le_one_left' ?_
        rw [ENNReal.ofReal_le_one]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ ht.1)
    _ = K ^ 2 * ∫⁻ x, G x ^ 2 := by
        rw [lintegral_mul_const _ hkm, ← hK]; ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_pow (by positivity)]
        gcongr

/-! ## The torus -/

theorem smul_mem_cell {ℓ : ℝ} {x : Pos d} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (h : t • x ∈ centredCell d ℓ) : s • x ∈ centredCell d ℓ := fun i => by
  have h1 := h i
  have ht : 0 < t := by linarith
  simp only [PiLp.smul_apply, smul_eq_mul, mem_Ico] at h1 ⊢
  have hℓ : 0 < ℓ := by linarith [h1.1, h1.2]
  have e : s * x i = s / t * (t * x i) := by field_simp
  have h2 : 0 < s / t := by positivity
  have h3 : s / t ≤ 1 := (div_le_one ht).2 hst
  rw [e]
  constructor <;> nlinarith [h1.1, h1.2]

variable {ρ : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ} {f j : Pos d → ℝ}

/-- An upper bound of `A 0` that is at least `1`. -/
def aa (A : ℕ → ℝ) : ℝ := |A 0| + 1

theorem one_le_aa : 1 ≤ aa A := by rw [aa]; linarith [abs_nonneg (A 0)]

theorem le_aa : A 0 ≤ aa A := by rw [aa]; linarith [le_abs_self (A 0)]

theorem aa_pos : 0 < aa A := zero_lt_one.trans_le one_le_aa

theorem M0_pos (hh : 0 < h) : 0 < M0 d h := Real.rpow_pos_of_pos hh _

theorem M0_le (hd : 1 ≤ d) (hh : 0 < h) (hh1 : h ≤ 1) : M0 d h ≤ h := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  calc M0 d h ≤ h ^ (1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = h := Real.rpow_one h

/-- `|x|^{-d-σ}` and `(1+|x|)^{-d-σ}`. -/
theorem norm_pow_one {σ : ℝ} (hσ : 0 < σ) {x : Pos d} (hx : 1 ≤ ‖x‖) :
    ‖x‖ ^ (-σ) * (‖x‖ ^ d)⁻¹ ≤ 2 ^ (d + σ : ℝ) * (1 + ‖x‖) ^ (-(d + σ) : ℝ) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have e : ‖x‖ ^ (-σ) * (‖x‖ ^ d)⁻¹ = ‖x‖ ^ (-(d + σ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; congr 1; ring
  have e2 : 2 ^ (d + σ : ℝ) * (1 + ‖x‖) ^ (-(d + σ) : ℝ) = ((1 + ‖x‖) / 2) ^ (-(d + σ) : ℝ) := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  rw [e, e2]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by
    have : (0 : ℝ) ≤ d := by positivity
    linarith)

section Torus

variable (T : TorusD ρ ε r₀ δ A h ℓ f j)
include T

theorem Mt_pos (x : Pos d) : 0 < Mt f j x := mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1

theorem Mt_le (x : Pos d) : Mt f j x ≤ aa A := (T.upper x).trans le_aa

theorem cont_Mt : Continuous (Mt f j) :=
  (T.j_smooth.continuous.pow d).mul T.f_smooth.continuous

theorem norm_le_j {x : Pos d} (hx : x ∈ centredCell d ℓ) : (1 + ‖x‖) / 2 ≤ aa A * j x :=
  (half_le_jb x).trans ((T.j_comp x hx).1.trans
    (mul_le_mul_of_nonneg_right le_aa (T.pos x).2.le))

theorem jinv_le {x : Pos d} (hx : x ∈ centredCell d ℓ) :
    (j x ^ d)⁻¹ ≤ (2 * aa A) ^ d * ((1 + ‖x‖) ^ d)⁻¹ := by
  have h1 := norm_le_j T hx
  have h2 := (T.pos x).2
  have h3 := aa_pos (A := A)
  rw [← div_eq_mul_inv, ← div_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  rw [inv_eq_one_div, div_le_div_iff₀ h2 (by positivity)]
  linarith

theorem cell_norm_le (hh : 0 < h) (hh1 : h ≤ 1) {x : Pos d} (hx : x ∈ centredCell d ℓ) :
    1 + ‖x‖ ≤ (1 + d) * h ^ (-aa A) := by
  have hℓ := T.side
  have h12 : ‖x‖ ≤ d * ℓ := by
    calc ‖x‖ ≤ ∑ i, |x i| := norm_le_sum x
      _ ≤ ∑ _i : Fin d, ℓ := Finset.sum_le_sum fun i _ => by
          have := hx i
          rw [abs_le]
          constructor <;> linarith [this.1, this.2]
      _ = _ := by simp
  have h13 : ℓ ≤ h ^ (-aa A) := T.side_le.trans
    (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [le_aa (A := A)]))
  calc 1 + ‖x‖ ≤ ℓ + d * ℓ := by linarith
    _ = (1 + d) * ℓ := by ring
    _ ≤ _ := by gcongr

/-- `M` along a ray. -/
theorem Mt_ray (hh : 0 < h) {x : Pos d} {t : ℝ} (hx : r₀ ≤ ‖x‖) (ht : 1 ≤ t)
    (hc : t • x ∈ centredCell d ℓ) :
    Mt f j (t • x) ≤ aa A * (t ^ (-ε) * Mt f j x + M0 d h) := by
  refine (T.ray x t hx ht hc).trans (mul_le_mul_of_nonneg_right le_aa ?_)
  have := Mt_pos T x
  have := M0_pos (d := d) hh
  positivity

/-- `M^q ≤ C (|x|^{-εq}+M₀^q)`. -/
theorem decay_pow (hr : 1 ≤ r₀) (hh : 0 < h) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {x : Pos d}
    (hx : r₀ ≤ ‖x‖) (hc : x ∈ centredCell d ℓ) :
    Mt f j x ^ q ≤ (aa A ^ 2) ^ q * r₀ ^ (ε * q) * ‖x‖ ^ (-(ε * q)) + aa A ^ q * M0 d h ^ q := by
  have hr0 : 0 < r₀ := by linarith
  have hx0 : 0 < ‖x‖ := by linarith
  have ha := aa_pos (A := A)
  have hM0 := M0_pos (d := d) hh
  have h1 : Mt f j x ≤ aa A ^ 2 * (‖x‖ / r₀) ^ (-ε) + aa A * M0 d h := by
    have h2 := Mt_ray T hh (x := (r₀ / ‖x‖) • x) (t := ‖x‖ / r₀)
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp; exact le_rfl)
      ((one_le_div hr0).2 hx) (by rw [smul_smul]; field_simp; rwa [one_smul])
    have e0 : (‖x‖ / r₀) • (r₀ / ‖x‖) • x = x := by
      rw [smul_smul]; field_simp; rw [one_smul]
    rw [e0] at h2
    calc Mt f j x ≤ _ := h2
      _ ≤ aa A * ((‖x‖ / r₀) ^ (-ε) * aa A + M0 d h) := by
          gcongr
          exact Mt_le T _
      _ = _ := by ring
  calc Mt f j x ^ q ≤ (aa A ^ 2 * (‖x‖ / r₀) ^ (-ε) + aa A * M0 d h) ^ q :=
        Real.rpow_le_rpow (Mt_pos T x).le h1 hq.le
    _ ≤ (aa A ^ 2 * (‖x‖ / r₀) ^ (-ε)) ^ q + (aa A * M0 d h) ^ q :=
        Real.rpow_add_le_add_rpow (by positivity) (by positivity) hq.le hq1
    _ = _ := by
        have e1 : ((‖x‖ / r₀) ^ (-ε)) ^ q = r₀ ^ (ε * q) * ‖x‖ ^ (-(ε * q)) := by
          rw [← Real.rpow_mul (by positivity), Real.div_rpow hx0.le hr0.le, neg_mul,
            Real.rpow_neg hr0.le, div_inv_eq_mul, mul_comm]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha.le hM0.le, e1]
        ring

/-- **The mass of `M^be j^{-d}` on the ray beyond `t₁x`.** -/
theorem ray_outer (hd : 1 ≤ d) (hε : 0 < ε) (hh : 0 < h) (hh1 : h ≤ 1) {be σ : ℝ} (hb : 0 < be)
    (hb1 : be ≤ 1) (hσ : 0 < σ) {x : Pos d} (hx : 1 ≤ ‖x‖) {t₁ : ℝ} (ht₁ : 1 ≤ t₁)
    (hr : r₀ ≤ ‖t₁ • x‖) :
    ENNReal.ofReal (‖x‖ ^ d) * ∫⁻ t in {t : ℝ | t₁ ≤ t ∧ t • x ∈ centredCell d ℓ},
        ENNReal.ofReal (Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹ * t ^ (d - 1)) ≤
      ENNReal.ofReal ((2 * aa A) ^ d * aa A ^ be * (Mt f j (t₁ • x) ^ be / (ε * be) +
        M0 d h ^ be * ((1 + d) * h ^ (-aa A)) ^ σ / σ)) := by
  have ha := aa_pos (A := A)
  have hM0 := M0_pos (d := d) hh
  have hx0 : 0 < ‖x‖ := by linarith
  have ht₁0 : 0 < t₁ := by linarith
  set N : ℝ := Mt f j (t₁ • x) with hN
  have hN0 : 0 < N := Mt_pos T _
  set H : ℝ := (1 + d) * h ^ (-aa A) with hH
  have hH0 : 0 < H := by positivity
  set s : ℝ := ε * be with hs
  have hs0 : 0 < s := by positivity
  set B : ℝ := (2 * aa A) ^ d * aa A ^ be with hB
  have hB0 : 0 < B := by positivity
  set g : ℝ → ℝ := fun t => B * (N ^ be * t₁ ^ s * t ^ (-s - 1) + M0 d h ^ be * H ^ σ *
    t ^ (-σ - 1)) with hg
  have i1 : IntegrableOn (fun t : ℝ => t ^ (-s - 1)) (Ioi t₁) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ht₁0
  have i2 : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi t₁) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ht₁0
  have hgi : IntegrableOn g (Ioi t₁) := ((i1.const_mul _).add (i2.const_mul _)).const_mul _
  have hg0 : ∀ t, 0 < t → 0 ≤ g t := fun t ht => by positivity
  -- pointwise
  have key : ∀ t, t₁ ≤ t → t • x ∈ centredCell d ℓ →
      ‖x‖ ^ d * (Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹ * t ^ (d - 1)) ≤ g t := by
    intro t ht hc
    have ht0 : 0 < t := by linarith
    have hj := (T.pos (t • x)).2
    have h1 : (j (t • x) ^ d)⁻¹ ≤ (2 * aa A) ^ d * ((t * ‖x‖) ^ d)⁻¹ := by
      refine (jinv_le T hc).trans ?_
      gcongr
      rw [norm_smul, Real.norm_of_nonneg ht0.le]; linarith
    have h2 : Mt f j (t • x) ^ be ≤ aa A ^ be * ((t / t₁) ^ (-s) * N ^ be + M0 d h ^ be) := by
      have h3 := Mt_ray T hh hr ((one_le_div ht₁0).2 ht)
        (by rw [smul_smul, div_mul_cancel₀ _ ht₁0.ne']; exact hc)
      rw [smul_smul, div_mul_cancel₀ _ ht₁0.ne', ← hN] at h3
      calc Mt f j (t • x) ^ be ≤ (aa A * ((t / t₁) ^ (-ε) * N + M0 d h)) ^ be :=
            Real.rpow_le_rpow (Mt_pos T _).le h3 hb.le
        _ = aa A ^ be * ((t / t₁) ^ (-ε) * N + M0 d h) ^ be :=
            Real.mul_rpow ha.le (by positivity)
        _ ≤ aa A ^ be * (((t / t₁) ^ (-ε) * N) ^ be + M0 d h ^ be) := by
            gcongr
            exact Real.rpow_add_le_add_rpow (by positivity) hM0.le hb.le hb1
        _ = _ := by
            rw [Real.mul_rpow (by positivity) hN0.le, ← Real.rpow_mul (by positivity), hs]
            congr 5; ring
    have h4 : t ≤ H := by
      have h5 := cell_norm_le T hh hh1 hc
      rw [norm_smul, Real.norm_of_nonneg ht0.le] at h5
      nlinarith
    have e1 : ‖x‖ ^ d * (((t * ‖x‖) ^ d)⁻¹ * t ^ (d - 1)) = t⁻¹ := by
      have : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ]; congr 1; omega
      rw [mul_pow, this]; field_simp
    have e2 : (t / t₁) ^ (-s) * t⁻¹ = t₁ ^ s * t ^ (-s - 1) := by
      rw [Real.div_rpow ht0.le ht₁0.le, Real.rpow_neg ht₁0.le, div_inv_eq_mul,
        Real.rpow_sub_one ht0.ne']
      ring
    have h6 : t⁻¹ ≤ H ^ σ * t ^ (-σ - 1) := by
      have h7 : t ^ σ ≤ H ^ σ := Real.rpow_le_rpow ht0.le h4 hσ.le
      calc t⁻¹ = t ^ σ * t ^ (-σ - 1) := by
            rw [← Real.rpow_add ht0, ← Real.rpow_neg_one]; congr 1; ring
        _ ≤ _ := by gcongr
    calc _ ≤ ‖x‖ ^ d * (aa A ^ be * ((t / t₁) ^ (-s) * N ^ be + M0 d h ^ be) *
          ((2 * aa A) ^ d * ((t * ‖x‖) ^ d)⁻¹) * t ^ (d - 1)) := by
          gcongr
      _ = B * ((t / t₁) ^ (-s) * N ^ be + M0 d h ^ be) *
          (‖x‖ ^ d * (((t * ‖x‖) ^ d)⁻¹ * t ^ (d - 1))) := by rw [hB]; ring
      _ = B * (N ^ be * ((t / t₁) ^ (-s) * t⁻¹) + M0 d h ^ be * t⁻¹) := by rw [e1]; ring
      _ ≤ B * (N ^ be * (t₁ ^ s * t ^ (-s - 1)) + M0 d h ^ be * (H ^ σ * t ^ (-σ - 1))) := by
          rw [e2]; gcongr
      _ = _ := by rw [hg]; ring
  have hmS : MeasurableSet {t : ℝ | t₁ ≤ t ∧ t • x ∈ centredCell d ℓ} := by
    have h1 : MeasurableSet (centredCell d ℓ) :=
      (isTiling_centredCell (d := d) (by linarith [T.side] : 0 < ℓ)).measurableSet
    exact measurableSet_Ici.inter (h1.preimage (by fun_prop : Measurable fun t : ℝ => t • x))
  calc _ = ∫⁻ t in {t : ℝ | t₁ ≤ t ∧ t • x ∈ centredCell d ℓ}, ENNReal.ofReal (‖x‖ ^ d) *
        ENNReal.ofReal (Mt f j (t • x) ^ be * (j (t • x) ^ d)⁻¹ * t ^ (d - 1)) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t in {t : ℝ | t₁ ≤ t ∧ t • x ∈ centredCell d ℓ}, ENNReal.ofReal (g t) := by
        refine setLIntegral_mono' hmS fun t ht => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (key t ht.1 ht.2)
    _ ≤ ∫⁻ t in Ici t₁, ENNReal.ofReal (g t) := lintegral_mono_set fun t ht => ht.1
    _ = ∫⁻ t in Ioi t₁, ENNReal.ofReal (g t) := by rw [restrict_Ioi_eq_restrict_Ici]
    _ = ENNReal.ofReal (∫ t in Ioi t₁, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hgi ((ae_restrict_iff' measurableSet_Ioi).2
          (.of_forall fun t ht => hg0 t (ht₁0.trans ht)))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hg, integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _),
          integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht₁0,
          integral_Ioi_rpow_of_lt (by linarith) ht₁0]
        have e3 : -s - 1 + 1 = -s := by ring
        have e4 : -σ - 1 + 1 = -σ := by ring
        rw [e3, e4, neg_div_neg_eq, neg_div_neg_eq]
        have h8 : t₁ ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht₁ (by linarith)
        have e5 : N ^ be * t₁ ^ s * (t₁ ^ (-s) / s) = N ^ be / s := by
          rw [Real.rpow_neg ht₁0.le]; field_simp
        have e6 : M0 d h ^ be * H ^ σ * (t₁ ^ (-σ) / σ) ≤ M0 d h ^ be * H ^ σ / σ := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) h8) hσ.le
        rw [e5]
        gcongr

/-! ## The weights -/

/-- `M` at the point `t₁x` of the ray where the ball `B_R` ends. -/
theorem Mt_edge (hε : 0 < ε) (hh : 0 < h) {R : ℝ} (hΩ : ∀ x ∈ BR d R, M0 d h ≤ Mr ρ x) {x : Pos d}
    (hx : r₀ ≤ ‖x‖) (hr : 1 ≤ r₀) (hc : max 1 (R / ‖x‖) • x ∈ centredCell d ℓ) :
    Mt f j (max 1 (R / ‖x‖) • x) ≤ 2 * aa A * Mt f j x := by
  have hM := Mt_pos T x
  have ha := one_le_aa (A := A)
  have hx0 : 0 < ‖x‖ := by linarith
  rcases le_total (R / ‖x‖) 1 with h1 | h1
  · rw [max_eq_left h1, one_smul]; nlinarith
  rcases h1.eq_or_lt with h2 | h2
  · rw [← h2, max_self, one_smul]; nlinarith
  have hxR : ‖x‖ < R := (one_lt_div hx0).1 h2
  have h3 : M0 d h ≤ Mt f j x := by
    have h4 := hΩ x (by simpa [BR] using hxR)
    obtain ⟨h5, h6⟩ := T.eq x h4
    rwa [Mt, h5, h6]
  refine (Mt_ray T hh hx (le_max_left _ _) hc).trans ?_
  have h7 : (max 1 (R / ‖x‖)) ^ (-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by linarith)
  calc _ ≤ aa A * (1 * Mt f j x + Mt f j x) := by gcongr
    _ = _ := by ring

/-- `M(y)^q` beyond `B_R`. -/
theorem tail_pow (hd : 1 ≤ d) (hr : 1 ≤ r₀) (hh : 0 < h) (hh1 : h ≤ 1) {q σ R : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hσ : 0 < σ) (hσq : 2 * σ ≤ ε * q) (hR : r₀ ≤ R) {x y : Pos d}
    (hx : r₀ ≤ ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) (hy : R ≤ ‖y‖) (hc : y ∈ centredCell d ℓ) :
    Mt f j y ^ q ≤ (aa A ^ 2) ^ q * r₀ ^ (ε * q) * (R ^ (-σ) * ‖x‖ ^ (-σ)) +
      aa A ^ q * h ^ q := by
  have ha := aa_pos (A := A)
  have hM0 := M0_pos (d := d) hh
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  refine (decay_pow T hr hh hq hq1 (hR.trans hy) hc).trans ?_
  have h1 : ‖y‖ ^ (-(ε * q)) ≤ R ^ (-σ) * ‖x‖ ^ (-σ) := by
    calc ‖y‖ ^ (-(ε * q)) ≤ ‖y‖ ^ (-σ + -σ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = ‖y‖ ^ (-σ) * ‖y‖ ^ (-σ) := Real.rpow_add hy0 _ _
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) hy (by linarith))
          (Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)) (by positivity)
          (Real.rpow_nonneg (by linarith) _)
  have h2 : M0 d h ^ q ≤ h ^ q := Real.rpow_le_rpow hM0.le (M0_le hd hh hh1) hq.le
  gcongr

/-- `|x|^{-d}` on the cell: a small power of `ℓ` is lost. -/
theorem norm_pow_two {σ : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hh1 : h ≤ 1) {x : Pos d} (hx : 1 ≤ ‖x‖)
    (hc : x ∈ centredCell d ℓ) :
    (‖x‖ ^ d)⁻¹ ≤ ((1 + d) * h ^ (-aa A)) ^ σ *
      (2 ^ (d + σ : ℝ) * (1 + ‖x‖) ^ (-(d + σ) : ℝ)) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have h1 := cell_norm_le T hh hh1 hc
  calc (‖x‖ ^ d)⁻¹ = ‖x‖ ^ σ * (‖x‖ ^ (-σ) * (‖x‖ ^ d)⁻¹) := by
        rw [← mul_assoc, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := by
        refine mul_le_mul (Real.rpow_le_rpow hx0.le (by linarith) hσ.le) (norm_pow_one hσ hx)
          (by positivity) (by positivity)

end Torus

end NextOrder.OneTheorem.Upper.E1
