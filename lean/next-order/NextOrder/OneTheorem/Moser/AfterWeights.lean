module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Stub.B5
public import NextOrder.OneTheorem.Moser.EnergyTerms

/-!
# The weights of Lemma 17 on the torus of Lemma 1

Package F6; `notes/onetheorem/PROOF.md`, Section 10.

`Wts` collects what Lemma 17 uses about `f`, the local length `s = j M^δ`, the potential
`W = (f/L₀)^{2/d}`, the local Planck constant `κ = h M^{-1/d-δ}` and the weight `om` of the norm
`|.|₂`.  All constants depend on `d, δ, A` only.  `exists_pot`: for small `h` the test potential is
absorbed, `h|V| ≤ h^{1/2} W` and `h|∇V| ≤ W/s`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper.F6

variable {d : ℕ}

/-- The local length `s = j M^δ`. -/
noncomputable def sc (δ : ℝ) (f j : Pos d → ℝ) (x : Pos d) : ℝ := j x * Mt f j x ^ δ

/-- The potential `W = (f/L₀)^{2/d}`. -/
noncomputable def Wp (f : Pos d → ℝ) (x : Pos d) : ℝ := (f x / L0 d) ^ (2 / d : ℝ)

/-- `κ = h M^{-1/d-δ}`, the local Planck constant up to a factor. -/
noncomputable def kap (δ h : ℝ) (f j : Pos d → ℝ) (x : Pos d) : ℝ :=
  h * Mt f j x ^ (-(1 / d) - δ : ℝ)

/-- The weight of the norm `|.|₂`. -/
noncomputable def omg (δ : ℝ) (f j : Pos d → ℝ) (x : Pos d) : ℝ :=
  Mt f j x ^ (2 - (7 / 4 - 2 / d) + 2 * δ : ℝ) * (j x ^ d)⁻¹

/-- Two positive numbers that differ at most by a factor `2`. -/
def Two (a b : ℝ) : Prop := b ≤ 2 * a ∧ a ≤ 2 * b

/-- What Lemma 17 uses about the weights. -/
structure Wts (δ K c₁ h ℓ : ℝ) (f j : Pos d → ℝ) : Prop where
  s_pos : ∀ x, 0 < sc δ f j x
  W_pos : ∀ x, 0 < Wp f x
  s_cont : Continuous (sc δ f j)
  W_smooth : ContDiff ℝ ∞ (Wp f)
  kap_cont : Continuous (kap δ h f j)
  omg_cont : Continuous (omg δ f j)
  s_per : Geom.Invariant (sc δ f j) (.periodic ℓ)
  omg_per : Geom.Invariant (omg δ f j) (.periodic ℓ)
  f1 : ∀ x, ‖fderiv ℝ f x‖ ≤ K * f x / sc δ f j x
  f2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ K * f x / sc δ f j x ^ 2
  W1 : ∀ x, ‖fderiv ℝ (Wp f) x‖ ≤ K * Wp f x / sc δ f j x
  two : ∀ x y, ‖y - x‖ ≤ c₁ * sc δ f j x → Two (sc δ f j x) (sc δ f j y) ∧ Two (f x) (f y) ∧
    Two (Wp f x) (Wp f y) ∧ Two (omg δ f j x) (omg δ f j y)
  kap_le : ∀ x, kap δ h f j x ≤ K * h ^ (1 / 5 : ℝ)
  s_big : ∀ x, h ^ 2 * (sc δ f j x)⁻¹ ^ 2 ≤ Wp f x
  fW_le : ∀ x, f x * Wp f x ≤ K * omg δ f j x
  Wf_le : ∀ x, Wp f x / f x ≤ K * (Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d)
  int1 : ∫ x in tcell d ℓ, f x * Wp f x * kap δ h f j x ^ 2 ≤ K * h ^ 2
  int2 : ∫ x in tcell d ℓ, f x / Wp f x * (sc δ f j x)⁻¹ ^ 4 ≤ K * h ^ (-(1 / 4) : ℝ)

theorem L0_pos (d : ℕ) : 0 < L0 d := by
  have : 0 < volume.real (Metric.ball (0 : Pos d) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  unfold L0; positivity

/-- A point has a representative in the centred cell. -/
theorem exists_shift {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Pos d) :
    ∃ k : Fin d → ℤ, x + latticeVec ℓ k ∈ centredCell d ℓ :=
  ((isTiling_centredCell (d := d) hℓ).existsUnique x).exists

section Algebra

variable {f j : Pos d → ℝ} {x : Pos d}

theorem f_eq (hj : 0 < j x) : f x = Mt f j x * (j x ^ d)⁻¹ := by
  rw [Mt]; field_simp

/-- `W = L₀^{-2/d} M^{2/d} j^{-2}`. -/
theorem W_eq (hd : 1 ≤ d) (hf : 0 < f x) (hj : 0 < j x) :
    Wp f x = L0 d ^ (-(2 / d) : ℝ) * Mt f j x ^ (2 / d : ℝ) * (j x ^ 2)⁻¹ := by
  have hL := L0_pos d
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (j x ^ d) ^ (2 / d : ℝ) = j x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le, mul_div_cancel₀ _ hd0, Real.rpow_two]
  rw [Wp, Mt, Real.mul_rpow (by positivity) hf.le, h1, Real.div_rpow hf.le hL.le,
    Real.rpow_neg hL.le]
  field_simp

theorem nz_mul_W (hd : 1 ≤ d) (hf : 0 < f x) : nz d f x * Wp f x = d / 2 * f x := by
  have hL := L0_pos d
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hW : 0 < Wp f x := by unfold Wp; positivity
  have h1 : Wp f x ^ (d / 2 - 1 : ℝ) * Wp f x = f x / L0 d := by
    rw [← Real.rpow_add_one hW.ne', sub_add_cancel, Wp, ← Real.rpow_mul (by positivity),
      show (2 / d * (d / 2) : ℝ) = 1 by field_simp, Real.rpow_one]
  calc nz d f x * Wp f x = d / 2 * L0 d * (Wp f x ^ (d / 2 - 1 : ℝ) * Wp f x) := by
        rw [nz, Wp]; ring
    _ = _ := by rw [h1]; field_simp

end Algebra

/-- `∫ (1+|x|)^{-(d+2)} dx`. -/
noncomputable def J2 (d : ℕ) : ℝ := ∫ x : Pos d, (1 + ‖x‖) ^ (-(d + 2) : ℝ)

theorem J2_nonneg (d : ℕ) : 0 ≤ J2 d := integral_nonneg fun x => by positivity

theorem integral_le_J2 {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Pos d → ℝ} (hF : Continuous F)
    (hp : Geom.Invariant F (.periodic ℓ)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ centredCell d ℓ, F x ≤ c * (1 + ‖x‖) ^ (-(d + 2) : ℝ)) :
    ∫ x in tcell d ℓ, F x ≤ c * J2 d := by
  have hi : Integrable fun x : Pos d => (1 + ‖x‖) ^ (-(d + 2) : ℝ) :=
    integrable_one_add_norm (by simp)
  rw [integral_two_cells hℓ hF hp, J2, ← integral_const_mul]
  refine (setIntegral_mono_on (intCell hF) (hi.const_mul c).integrableOn
    (isTiling_centredCell (d := d) hℓ).measurableSet h).trans ?_
  exact setIntegral_le_integral (hi.const_mul c) (.of_forall fun x => by
    simp only [Pi.zero_apply]; positivity)

/-- `x^p ≤ a` for `0 < x ≤ a`, `1 ≤ a`, `0 ≤ p ≤ 1`. -/
theorem rpow_le_base {x a p : ℝ} (hx : 0 < x) (hxa : x ≤ a) (ha : 1 ≤ a) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : x ^ p ≤ a :=
  (Real.rpow_le_rpow hx.le hxa hp).trans ((Real.rpow_le_rpow_of_exponent_le ha hp1).trans_eq
    (Real.rpow_one a))

theorem exists_wts (hd : 2 ≤ d) (ρ : Pos d → ℝ) (ε r₀ : ℝ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ K c₁ : ℝ, 1 ≤ K ∧ 0 < c₁ ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (ℓ : ℝ) (f j : Pos d → ℝ), TorusD ρ ε r₀ δ A h ℓ f j →
      Wts δ K c₁ h ℓ f j := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdi : (2 : ℝ) / d ≤ 1 := (div_le_one (by linarith)).2 hd2
  have hdi0 : (0 : ℝ) < 2 / d := by positivity
  obtain ⟨δs, h0, Hs⟩ := TorusD.scales hd ρ ε r₀
  refine ⟨min δs (1 / 48), by positivity, fun δ hδ hle A => ?_⟩
  have hδ1 : δ ≤ 1 / 48 := hle.trans (min_le_right _ _)
  obtain ⟨Cs, -, Hs⟩ := Hs δ hδ (hle.trans (min_le_left _ _)) A
  obtain ⟨C, HC⟩ := TorusD.sv' hd1 ρ ε r₀ hδ A
  set p : ℝ := 2 - (7 / 4 - 2 / d) + 2 * δ with hp
  obtain ⟨Co, HCo⟩ := TorusD.sv hd1 ρ ε r₀ hδ A p (d * p - d)
  obtain ⟨c1, hc1, H1⟩ := SV.exists_ball (d := d) C C
  obtain ⟨c2, hc2, H2⟩ := SV.exists_ball (d := d) C Co
  set a : ℝ := |A 0| + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [abs_nonneg (A 0)]
  have haA : A 0 ≤ a := by rw [ha]; linarith [le_abs_self (A 0)]
  have ha0 : 0 < a := by linarith
  have hL := L0_pos d
  set Λ : ℝ := L0 d ^ (-(2 / d) : ℝ) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set B : ℝ := (2 * a) ^ (d + 2 : ℝ) with hB
  have hB0 : 0 < B := by positivity
  have hJ := J2_nonneg d
  set K : ℝ := 1 + |C 1| + |C 2| + L0 d ^ (-(1 / d) : ℝ) + Λ * a ^ 3 + Λ * a * B * J2 d +
    Λ⁻¹ * a ^ 2 * B * J2 d with hK
  have p1 : 0 ≤ |C 1| := abs_nonneg _
  have p2 : 0 ≤ |C 2| := abs_nonneg _
  have p3 : 0 ≤ L0 d ^ (-(1 / d) : ℝ) := by positivity
  have p4 : 0 ≤ Λ * a ^ 3 := by positivity
  have p5 : 0 ≤ Λ * a * B * J2 d := by positivity
  have p6 : 0 ≤ Λ⁻¹ * a ^ 2 * B * J2 d := by positivity
  refine ⟨K, min c1 c2, by linarith, by positivity, ?_⟩
  filter_upwards [Hs 1 one_pos, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h Hs (hh : 0 < h) hh1 ℓ f j T
  obtain ⟨sv1, sv2, -, -, sv5, -⟩ := HC h ℓ f j T
  have svo := HCo h ℓ f j T
  have hℓ : 0 < ℓ := one_pos.trans_le T.side
  have fx : ∀ x, 0 < f x := fun x => (T.pos x).1
  have jx : ∀ x, 0 < j x := fun x => (T.pos x).2
  have Mx : ∀ x, 0 < Mt f j x := fun x => mul_pos (pow_pos (jx x) d) (fx x)
  have Ma : ∀ x, Mt f j x ≤ a := fun x => (T.upper x).trans haA
  have sx : ∀ x, 0 < sc δ f j x := fun x => mul_pos (jx x) (Real.rpow_pos_of_pos (Mx x) _)
  have Wx : ∀ x, 0 < Wp f x := fun x => by have := fx x; unfold Wp; positivity
  -- the distance function is bounded from below
  have ja : ∀ x, 1 ≤ a * j x := fun x => by
    obtain ⟨k, hk⟩ := exists_shift hℓ x
    have h1 := (T.j_comp _ hk).1
    rw [T.j_per k x] at h1
    have h2 : 1 ≤ jb (x + latticeVec ℓ k) :=
      Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖x + latticeVec ℓ k‖])
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right haA (jx x).le))
  have jin : ∀ x, (j x ^ 2)⁻¹ ≤ a ^ 2 := fun x => by
    rw [inv_le_comm₀ (pow_pos (jx x) 2) (by positivity), inv_le_iff_one_le_mul₀ (by positivity),
      ← mul_pow, mul_comm]
    exact one_le_pow₀ (ja x)
  have jcell : ∀ x ∈ centredCell d ℓ,
      (j x ^ d)⁻¹ * (j x ^ 2)⁻¹ ≤ B * (1 + ‖x‖) ^ (-(d + 2) : ℝ) := fun x hx => by
    have h1 : (1 + ‖x‖) / (2 * a) ≤ j x := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := (T.j_comp x hx).1.trans (mul_le_mul_of_nonneg_right haA (jx x).le)
      linarith [half_le_jb x]
    have h3 : (0 : ℝ) < 1 + ‖x‖ := by positivity
    have h4 : B * (1 + ‖x‖) ^ (-(d + 2) : ℝ) = (((1 + ‖x‖) / (2 * a)) ^ (d + 2 : ℝ))⁻¹ := by
      rw [hB, Real.div_rpow h3.le (by positivity), Real.rpow_neg h3.le, inv_div, div_eq_mul_inv]
    have h5 : (j x ^ d)⁻¹ * (j x ^ 2)⁻¹ = (j x ^ (d + 2 : ℝ))⁻¹ := by
      rw [← mul_inv, ← pow_add]
      congr 1
      exact_mod_cast (Real.rpow_natCast (j x) (d + 2)).symm
    rw [h4, h5]
    gcongr
  -- the algebra of the exponents
  have eW : ∀ x, Wp f x = Λ * Mt f j x ^ (2 / d : ℝ) * (j x ^ 2)⁻¹ := fun x =>
    W_eq hd1 (fx x) (jx x)
  have ef : ∀ x, f x = Mt f j x * (j x ^ d)⁻¹ := fun x => f_eq (jx x)
  have cf := T.f_smooth.continuous
  have cj := T.j_smooth.continuous
  have cM : Continuous (Mt f j) := (cj.pow d).mul cf
  have cMp : ∀ q : ℝ, Continuous fun x => Mt f j x ^ q := fun q =>
    cM.rpow_const fun x => .inl (Mx x).ne'
  have cs : Continuous (sc δ f j) := cj.mul (cMp _)
  have cs1 : Continuous fun x => (sc δ f j x)⁻¹ := cs.inv₀ fun x => (sx x).ne'
  have sW : ContDiff ℝ ∞ (Wp f) := sv5.smooth
  have ck : Continuous (kap δ h f j) := continuous_const.mul (cMp _)
  have pM : Geom.Invariant (Mt f j) (.periodic ℓ) := fun k x => by
    simp only [Mt, T.j_per k x, T.f_per k x]
  have ps : Geom.Invariant (sc δ f j) (.periodic ℓ) := fun k x => by
    simp only [sc, T.j_per k x, pM k x]
  have pW : Geom.Invariant (Wp f) (.periodic ℓ) := fun k x => by simp only [Wp, T.f_per k x]
  have pk : Geom.Invariant (kap δ h f j) (.periodic ℓ) := fun k x => by simp only [kap, pM k x]
  have eo : omg δ f j = fun x => f x ^ p * j x ^ (d * p - d) := by
    funext x
    rw [omg, ← hp, Mt, Real.mul_rpow (pow_pos (jx x) d).le (fx x).le, Real.rpow_sub (jx x),
      ← Real.rpow_natCast (j x) d, ← Real.rpow_mul (jx x).le]
    ring
  -- the local Planck constant
  have scal : ∀ x, h ≤ √(Wp f x) * sc δ f j x ∧
      kap δ h f j x ≤ L0 d ^ (-(1 / d) : ℝ) * h ^ (1 / 5 : ℝ) := fun x => by
    obtain ⟨-, -, -, -, -, h1⟩ := Hs ℓ f j T x
    have h2 : len 1 δ f j x = sc δ f j x := by rw [len, sc, one_mul]
    rw [h2] at h1
    change h / (√(Wp f x) * sc δ f j x) ≤ _ at h1
    have h3 : 0 < √(Wp f x) * sc δ f j x := mul_pos (Real.sqrt_pos.2 (Wx x)) (sx x)
    constructor
    · have h4 := h1.trans (Real.rpow_le_one hh.le hh1.le (by norm_num))
      rwa [div_le_one h3] at h4
    · have h5 : √(Wp f x) = L0 d ^ (-(1 / d) : ℝ) * Mt f j x ^ (1 / d : ℝ) * (j x)⁻¹ := by
        have := Mx x
        have := jx x
        rw [eW, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        have e1 : L0 d ^ (-(1 / d) : ℝ) * L0 d ^ (-(1 / d) : ℝ) = Λ := by
          rw [← Real.rpow_add hL, hΛ]; congr 1; ring
        have e2 : Mt f j x ^ (1 / d : ℝ) * Mt f j x ^ (1 / d : ℝ) = Mt f j x ^ (2 / d : ℝ) := by
          rw [← Real.rpow_add (Mx x)]; congr 1; ring
        rw [← e1, ← e2, sq, mul_inv]; ring
      have h6 : kap δ h f j x = L0 d ^ (-(1 / d) : ℝ) * (h / (√(Wp f x) * sc δ f j x)) := by
        have := Mx x
        have := jx x
        have e3 : Mt f j x ^ (1 / d : ℝ) * Mt f j x ^ δ * Mt f j x ^ (-(1 / d) - δ : ℝ) = 1 := by
          rw [← Real.rpow_add (Mx x), ← Real.rpow_add (Mx x)]
          rw [show (1 / d + δ + (-(1 / d) - δ) : ℝ) = 0 by ring, Real.rpow_zero]
        rw [h5, kap, sc]
        have e4 : L0 d ^ (-(1 / d) : ℝ) * Mt f j x ^ (1 / d : ℝ) * (j x)⁻¹ *
            (j x * Mt f j x ^ δ) =
            L0 d ^ (-(1 / d) : ℝ) * (Mt f j x ^ (1 / d : ℝ) * Mt f j x ^ δ) := by
          field_simp
        rw [e4, mul_div_assoc', eq_div_iff (by positivity)]
        linear_combination h * L0 d ^ (-(1 / d) : ℝ) * e3
      rw [h6]
      gcongr
  have hr0 : 0 ≤ 3 / 4 - 2 * δ := by linarith
  have hY : ∀ x, Mt f j x ^ (3 / 4 - 2 * δ : ℝ) * (j x ^ 2)⁻¹ ≤ a * a ^ 2 := fun x =>
    mul_le_mul (rpow_le_base (Mx x) (Ma x) ha1 hr0 (by linarith)) (jin x)
      (inv_nonneg.2 (sq_nonneg _)) ha0.le
  have rA : ∀ x (q r : ℝ), Mt f j x ^ q * Mt f j x ^ r = Mt f j x ^ (q + r) := fun x q r =>
    (Real.rpow_add (Mx x) q r).symm
  have two : ∀ {c' : ℕ → ℝ} {g : Pos d → ℝ} {c₂ : ℝ}, min c1 c2 ≤ c₂ →
      (∀ x y, ‖y - x‖ ≤ c₂ * sc δ f j x → g y ≤ 2 * g x ∧ g x ≤ 2 * g y) →
      ∀ x y, ‖y - x‖ ≤ min c1 c2 * sc δ f j x → Two (g x) (g y) := fun h1 h2 x y h3 =>
    h2 x y (h3.trans (mul_le_mul_of_nonneg_right h1 (sx x).le))
  have kle : ∀ {b c σ g : ℝ}, b ≤ c → c ≤ K → 0 < σ → 0 < g → b * σ⁻¹ * g ≤ K * g / σ := by
    intro b c σ g h1 h2 hσ hg
    calc b * σ⁻¹ * g ≤ K * σ⁻¹ * g := by gcongr; exact h1.trans h2
      _ = _ := by ring
  refine
    { s_pos := sx
      W_pos := Wx
      s_cont := cs
      W_smooth := sW
      kap_cont := ck
      omg_cont := (cMp _).mul ((cj.pow d).inv₀ fun x => (pow_pos (jx x) d).ne')
      s_per := ps
      omg_per := fun k x => by simp only [omg, pM k x, T.j_per k x]
      f1 := fun x => ?_
      f2 := fun x => ?_
      W1 := fun x => ?_
      two := fun x y hxy => ?_
      kap_le := fun x => ?_
      s_big := fun x => ?_
      fW_le := fun x => ?_
      Wf_le := fun x => ?_
      int1 := ?_
      int2 := ?_ }
  · have h1 : ‖iteratedFDeriv ℝ 1 f x‖ ≤ C 1 * (sc δ f j x)⁻¹ ^ 1 * f x := sv2.deriv 1 x
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    exact h1.trans (kle (le_abs_self (C 1)) (by linarith) (sx x) (fx x))
  · have h1 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C 2 * (sc δ f j x)⁻¹ ^ 2 * f x := sv2.deriv 2 x
    rw [inv_pow] at h1
    exact h1.trans (kle (le_abs_self (C 2)) (by linarith) (pow_pos (sx x) 2) (fx x))
  · have h1 : ‖iteratedFDeriv ℝ 1 (Wp f) x‖ ≤ C 1 * (sc δ f j x)⁻¹ ^ 1 * Wp f x := sv5.deriv 1 x
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    exact h1.trans (kle (le_abs_self (C 1)) (by linarith) (sx x) (Wx x))
  · refine ⟨two (c' := C) (min_le_left _ _) (H1 _ _ sv1 sv1) x y hxy,
      two (c' := C) (min_le_left _ _) (H1 _ _ sv1 sv2) x y hxy,
      two (c' := C) (min_le_left _ _) (H1 _ _ sv1 sv5) x y hxy, ?_⟩
    rw [eo]
    exact two (c' := C) (min_le_right _ _) (H2 _ _ sv1 svo) x y hxy
  · refine (scal x).2.trans ?_
    gcongr
    linarith
  · have h1 := (scal x).1
    have h2 : h ^ 2 ≤ Wp f x * sc δ f j x ^ 2 := by
      calc h ^ 2 ≤ (√(Wp f x) * sc δ f j x) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt (Wx x).le]
    have := sx x
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h2
  · have e1 : f x * Wp f x = Λ * (Mt f j x ^ (3 / 4 - 2 * δ : ℝ) * (j x ^ 2)⁻¹) *
        omg δ f j x := by
      have h1 := rA x (3 / 4 - 2 * δ) p
      rw [show (3 / 4 - 2 * δ + p : ℝ) = 2 / d + 1 by rw [hp]; ring,
        Real.rpow_add_one (Mx x).ne'] at h1
      rw [omg, ← hp, eW]
      conv_lhs => rw [ef x]
      linear_combination -(Λ * (j x ^ 2)⁻¹ * (j x ^ d)⁻¹) * h1
    have := (show 0 < omg δ f j x by have := Mx x; have := jx x; unfold omg; positivity)
    rw [e1]
    gcongr
    calc _ ≤ Λ * (a * a ^ 2) := mul_le_mul_of_nonneg_left (hY x) hΛ0.le
      _ = Λ * a ^ 3 := by ring
      _ ≤ K := by linarith
  · set q : ℝ := -(7 / 4 - 2 / d) + 2 * δ with hq
    have e1 : Wp f x / f x = Λ * (Mt f j x ^ (3 / 4 - 2 * δ : ℝ) * (j x ^ 2)⁻¹) *
        (Mt f j x ^ q * j x ^ d) := by
      have h1 := rA x (3 / 4 - 2 * δ) q
      rw [show (3 / 4 - 2 * δ + q : ℝ) = 2 / d - 1 by rw [hq]; ring,
        Real.rpow_sub_one (Mx x).ne'] at h1
      have h2 : (f x)⁻¹ = (Mt f j x)⁻¹ * j x ^ d := by
        conv_lhs => rw [ef x]
        rw [mul_inv, inv_inv]
      rw [div_eq_mul_inv (Wp f x), h2, eW]
      rw [div_eq_mul_inv (Mt f j x ^ (2 / d : ℝ))] at h1
      linear_combination -(Λ * (j x ^ 2)⁻¹ * j x ^ d) * h1
    have := Mx x
    have := jx x
    rw [e1]
    gcongr
    calc _ ≤ Λ * (a * a ^ 2) := mul_le_mul_of_nonneg_left (hY x) hΛ0.le
      _ = Λ * a ^ 3 := by ring
      _ ≤ K := by linarith
  · refine (integral_le_J2 (F := fun x => f x * Wp f x * kap δ h f j x ^ 2) hℓ
      ((cf.mul sW.continuous).mul (ck.pow 2)) (fun k x => by
      simp only [T.f_per k x, pW k x, pk k x]) (c := Λ * a * B * h ^ 2) (by positivity)
      fun x hx => ?_).trans ?_
    · have h1 : Mt f j x * Mt f j x ^ (2 / d : ℝ) * (Mt f j x ^ (-(1 / d) - δ : ℝ)) ^ 2 =
          Mt f j x ^ (1 - 2 * δ) := by
        rw [sq, rA, mul_assoc, rA, mul_comm, ← Real.rpow_add_one (Mx x).ne']
        congr 1; ring
      have h2 : Mt f j x ^ (1 - 2 * δ) ≤ a :=
        rpow_le_base (Mx x) (Ma x) ha1 (by linarith) (by linarith)
      have := jx x
      calc f x * Wp f x * kap δ h f j x ^ 2 =
            Λ * h ^ 2 * Mt f j x ^ (1 - 2 * δ) * ((j x ^ d)⁻¹ * (j x ^ 2)⁻¹) := by
            rw [← h1, eW, kap]
            conv_lhs => rw [ef x]
            ring
        _ ≤ Λ * h ^ 2 * a * (B * (1 + ‖x‖) ^ (-(d + 2) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) (jcell x hx)
              (by positivity) (by positivity)
        _ = _ := by ring
    · calc Λ * a * B * h ^ 2 * J2 d = Λ * a * B * J2 d * h ^ 2 := by ring
        _ ≤ _ := by gcongr; linarith
  · refine (integral_le_J2 (F := fun x => f x / Wp f x * (sc δ f j x)⁻¹ ^ 4) hℓ
      ((cf.div sW.continuous fun x => (Wx x).ne').mul (cs1.pow 4))
      (fun k x => by simp only [T.f_per k x, pW k x, ps k x])
      (c := Λ⁻¹ * a ^ 2 * B * h ^ (-(1 / 4) : ℝ)) (by positivity) fun x hx => ?_).trans ?_
    · have h2 : Mt f j x ^ (1 - 2 / d : ℝ) ≤ a :=
        rpow_le_base (Mx x) (Ma x) ha1 (by linarith) (by linarith)
      have h3 : ((Mt f j x ^ δ)⁻¹) ^ 4 ≤ a * h ^ (-(1 / 4) : ℝ) := by
        have q1 : h ^ (1 / (16 * δ) : ℝ) ≤ a * Mt f j x := by
          have q2 := (T.lower x).trans (mul_le_mul_of_nonneg_right haA (Mx x).le)
          rw [M0, ← Real.rpow_add hh] at q2
          refine le_trans (Real.rpow_le_rpow_of_exponent_ge hh hh1.le ?_) q2
          have q3 : (2 * d / (d + 1) : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have q4 : (3 : ℝ) ≤ 1 / (16 * δ) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        have q5 : h ^ (1 / 4 : ℝ) ≤ a * (Mt f j x ^ δ) ^ 4 := by
          have q6 := Real.rpow_le_rpow (by positivity) q1 (by positivity : 0 ≤ 4 * δ)
          have q8 : (1 / (16 * δ) * (4 * δ) : ℝ) = 1 / 4 := by field_simp; norm_num
          rw [← Real.rpow_mul hh.le, q8, Real.mul_rpow ha0.le (Mx x).le] at q6
          refine q6.trans ?_
          have q7 : (Mt f j x ^ δ) ^ 4 = Mt f j x ^ (4 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Mx x).le]; congr 1; push_cast; ring
          rw [q7]
          have := Mx x
          gcongr
          exact rpow_le_base ha0 le_rfl ha1 (by positivity) (by linarith)
        have := Real.rpow_pos_of_pos (Mx x) δ
        rw [Real.rpow_neg hh.le, inv_pow, ← div_eq_mul_inv, inv_le_comm₀ (by positivity)
          (by positivity), inv_div, div_le_iff₀ ha0, mul_comm]
        exact q5
      have h4 : Mt f j x * (Mt f j x ^ (2 / d : ℝ))⁻¹ = Mt f j x ^ (1 - 2 / d : ℝ) := by
        rw [Real.rpow_sub (Mx x), Real.rpow_one]
        exact (div_eq_mul_inv _ _).symm
      have := jx x
      have := Mx x
      calc f x / Wp f x * (sc δ f j x)⁻¹ ^ 4 = Λ⁻¹ * Mt f j x ^ (1 - 2 / d : ℝ) *
            ((Mt f j x ^ δ)⁻¹) ^ 4 * ((j x ^ d)⁻¹ * (j x ^ 2)⁻¹) := by
            rw [← h4, eW, sc]
            conv_lhs => rw [ef x]
            field_simp
        _ ≤ Λ⁻¹ * a * (a * h ^ (-(1 / 4) : ℝ)) * (B * (1 + ‖x‖) ^ (-(d + 2) : ℝ)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
              (by positivity) (by positivity)) (jcell x hx) (by positivity) (by positivity)
        _ = _ := by ring
    · calc Λ⁻¹ * a ^ 2 * B * h ^ (-(1 / 4) : ℝ) * J2 d =
            Λ⁻¹ * a ^ 2 * B * J2 d * h ^ (-(1 / 4) : ℝ) := by ring
        _ ≤ _ := by gcongr; linarith

/-! ## The test potential is absorbed -/

theorem exists_pos_le {F : Pos d → ℝ} (hF : Continuous F) (h0 : ∀ x, 0 < F x) (R : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Metric.closedBall (0 : Pos d) R, m ≤ F x := by
  rcases (Metric.closedBall (0 : Pos d) R).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMinOn hne hF.continuousOn
  exact ⟨F x₀, h0 x₀, fun x hx => hx₀ hx⟩

/-- Two smooth functions that agree on the centred cell have the same derivative there. -/
theorem fderiv_eq_of_cell {ℓ : ℝ} (hℓ : 0 < ℓ) {V P : Pos d → ℝ} (hV : ContDiff ℝ 1 V)
    (hP : ContDiff ℝ 1 P) (h : ∀ x ∈ centredCell d ℓ, V x = P x) {x : Pos d}
    (hx : x ∈ centredCell d ℓ) : fderiv ℝ V x = fderiv ℝ P x := by
  have h1 : ∀ t ∈ Ico (0 : ℝ) 1, fderiv ℝ V (t • x) = fderiv ℝ P (t • x) := fun t ht => by
    have ho : IsOpen {y : Pos d | ∀ i, -ℓ / 2 < y i ∧ y i < ℓ / 2} := by
      have : {y : Pos d | ∀ i, -ℓ / 2 < y i ∧ y i < ℓ / 2} =
          ⋂ i, {y : Pos d | -ℓ / 2 < y i ∧ y i < ℓ / 2} := by ext y; simp
      rw [this]
      have hi : ∀ i, Continuous fun y : Pos d => y i := fun i => by fun_prop
      exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (hi i)).inter
        (isOpen_lt (hi i) continuous_const)
    have hm : t • x ∈ {y : Pos d | ∀ i, -ℓ / 2 < y i ∧ y i < ℓ / 2} := fun i => by
      have h2 := hx i
      have h3 : (t • x) i = t * x i := by simp
      rw [h3]
      constructor <;> nlinarith [h2.1, h2.2, ht.1, ht.2]
    refine Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (ho.mem_nhds hm) fun y hy => ?_)
    exact h y fun i => ⟨(hy i).1.le, (hy i).2⟩
  have h2 : ∀ {G : Pos d → ℝ}, ContDiff ℝ 1 G →
      Tendsto (fun t : ℝ => fderiv ℝ G (t • x)) (𝓝[<] 1) (𝓝 (fderiv ℝ G x)) := fun {G} hG => by
    have h3 : Continuous fun t : ℝ => fderiv ℝ G (t • x) :=
      (hG.continuous_fderiv (by simp)).comp (by fun_prop)
    have h4 := h3.tendsto 1
    rw [one_smul] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h2 hV) ((h2 hP).congr' ?_)
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using (h1 t ht).symm

/-- **For small `h` the test potential is absorbed**: `h|V| ≤ h^{1/2} W` and `h|∇V| ≤ W/s`. -/
theorem exists_pot (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (δ R : ℝ) {m : ℕ}
    (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ) (hψ : Test R ψ) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ (ε r₀ : ℝ) (A : ℕ → ℝ) (ℓ : ℝ) (f j : Pos d → ℝ) (F : Pos d → Pos d),
    Torus ρ ε r₀ δ A h ℓ f j F → ∀ (c : Fin m → ℝ) (V' : Pos d → ℝ), (∀ i, |c i| ≤ A₁) →
    ContDiff ℝ ∞ V' → Geom.Invariant V' (.periodic ℓ) →
    (∀ x ∈ centredCell d ℓ, V' x = ∑ i, c i * ψ i x) → ∀ x,
      h * |V' x| ≤ h ^ (1 / 2 : ℝ) * Wp f x ∧ h * ‖fderiv ℝ V' x‖ ≤ Wp f x / sc δ f j x := by
  have hL := L0_pos d
  have hcs : ∀ i, HasCompactSupport (ψ i) := fun i =>
    (isCompact_closedBall (0 : Pos d) R).of_isClosed_subset (isClosed_tsupport _)
      ((hψ.2 i).trans Metric.ball_subset_closedBall)
  choose b hb using fun i => (hcs i).exists_bound_of_continuous (hψ.1 i).continuous
  choose b' hb' using fun i => ((hcs i).fderiv ℝ).exists_bound_of_continuous
    ((hψ.1 i).continuous_fderiv (by simp))
  set B : ℝ := |A₁| * ∑ i, (|b i| + |b' i|) with hB
  have hB0 : 0 ≤ B := by positivity
  -- lower bounds on the ball
  have cM : Continuous (Mr ρ) := cont_Mr hρ.smooth.continuous
  have pM : ∀ x, 0 < Mr ρ x := fun x => mul_pos (pow_pos (jb_pos _) _) (hρ.pos _)
  have cj : Continuous (jb (d := d)) := by unfold jb; fun_prop
  have cW : Continuous fun x => (ρ x / L0 d) ^ (2 / d : ℝ) :=
    (hρ.smooth.continuous.div_const _).rpow_const fun x => .inr (by positivity)
  have pW : ∀ x, 0 < (ρ x / L0 d) ^ (2 / d : ℝ) := fun x => by have := hρ.pos x; positivity
  have ps : ∀ x, 0 < jb x * Mr ρ x ^ δ := fun x =>
    mul_pos (jb_pos x) (Real.rpow_pos_of_pos (pM x) _)
  obtain ⟨m₁, p₁, H1⟩ := exists_pos_le cW pW R
  obtain ⟨m₂, p₂, H2⟩ := exists_pos_le (F := fun x => (ρ x / L0 d) ^ (2 / d : ℝ) /
    (jb x * Mr ρ x ^ δ)) (cW.div (cj.mul (cM.rpow_const fun x => .inl (pM x).ne'))
      fun x => (ps x).ne') (fun x => div_pos (pW x) (ps x)) R
  -- small `h`
  have l1 : Tendsto (fun h : ℝ => h ^ (1 / 2 : ℝ) * B) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (.inr (by norm_num))).tendsto).mul_const B
    rw [Real.zero_rpow (by norm_num), zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun h : ℝ => h * B) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ => h * B := by fun_prop
    have := hc.tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ball_in_Omega (by omega) hρ R, l1.eventually (gt_mem_nhds p₁),
    l2.eventually (gt_mem_nhds p₂), self_mem_nhdsWithin]
    with h hΩ s1 s2 (hh : 0 < h) ε r₀ A ℓ f j F T c V' hc hV hVp hVe
  have hℓ : 0 < ℓ := one_pos.trans_le T.side
  have Mx : ∀ x, 0 < Mt f j x := fun x => mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1
  have Wx : ∀ x, 0 < Wp f x := fun x => by have := (T.pos x).1; unfold Wp; positivity
  have sx : ∀ x, 0 < sc δ f j x := fun x => mul_pos (T.pos x).2 (Real.rpow_pos_of_pos (Mx x) _)
  have hP : ContDiff ℝ 1 fun x => ∑ i, c i * ψ i x :=
    (ContDiff.sum fun i _ => contDiff_const.mul (hψ.1 i)).of_le (by simp)
  -- the bounds on the cell
  have key : ∀ x ∈ centredCell d ℓ,
      h * |V' x| ≤ h ^ (1 / 2 : ℝ) * Wp f x ∧ h * ‖fderiv ℝ V' x‖ ≤ Wp f x / sc δ f j x := by
    intro x hx
    have e1 := fderiv_eq_of_cell hℓ (hV.of_le (by simp)) hP hVe hx
    have e2 : fderiv ℝ (fun x => ∑ i, c i * ψ i x) x = ∑ i, c i • fderiv ℝ (ψ i) x := by
      rw [fderiv_fun_sum fun i _ => (((hψ.1 i).differentiable (by simp)) x).const_mul _]
      exact Finset.sum_congr rfl fun i _ =>
        fderiv_const_mul (((hψ.1 i).differentiable (by simp)) x) _
    rw [hVe x hx, e1, e2]
    by_cases hxR : x ∈ BR d R
    · have hc' : ∀ i, |c i| ≤ |A₁| := fun i => (hc i).trans (le_abs_self _)
      have v1 : |∑ i, c i * ψ i x| ≤ B := by
        rw [hB, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        have := (hb i x).trans (le_abs_self _)
        rw [Real.norm_eq_abs] at this
        exact mul_le_mul (hc' i) (by linarith [abs_nonneg (b' i)]) (abs_nonneg _) (abs_nonneg _)
      have v2 : ‖∑ i, c i • fderiv ℝ (ψ i) x‖ ≤ B := by
        rw [hB, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have := (hb' i x).trans (le_abs_self _)
        exact mul_le_mul (hc' i) (by linarith [abs_nonneg (b i)]) (norm_nonneg _) (abs_nonneg _)
      obtain ⟨g1, g2⟩ := T.eq x (hΩ x hxR)
      have g3 : Mt f j x = Mr ρ x := by rw [Mt, Mr, g1, g2]
      have w1 : m₁ ≤ Wp f x := by
        rw [Wp, g1]; exact H1 x (Metric.ball_subset_closedBall hxR)
      have w2 : m₂ ≤ Wp f x / sc δ f j x := by
        rw [Wp, sc, g3, g1, g2]; exact H2 x (Metric.ball_subset_closedBall hxR)
      constructor
      · calc h * |∑ i, c i * ψ i x| ≤ h * B := by gcongr
          _ = h ^ (1 / 2 : ℝ) * (h ^ (1 / 2 : ℝ) * B) := by
              have hq : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
                rw [← Real.rpow_add hh]; norm_num
              linear_combination -B * hq
          _ ≤ _ := by gcongr; exact s1.le.trans w1
      · calc h * ‖∑ i, c i • fderiv ℝ (ψ i) x‖ ≤ h * B := by gcongr
          _ ≤ _ := s2.le.trans w2
    · have hn : ∀ i, x ∉ tsupport (ψ i) := fun i hi => hxR (hψ.2 i hi)
      have z1 : ∀ i, ψ i x = 0 := fun i => image_eq_zero_of_notMem_tsupport (hn i)
      have z2 : ∀ i, fderiv ℝ (ψ i) x = 0 := fun i => by
        by_contra hne
        exact hn i (support_fderiv_subset ℝ hne)
      have := Wx x
      have := sx x
      simp only [z1, z2, mul_zero, Finset.sum_const_zero, abs_zero]
      constructor
      · positivity
      · simp only [smul_zero, Finset.sum_const_zero, norm_zero, mul_zero]
        positivity
  intro x
  obtain ⟨k, hk⟩ := exists_shift hℓ x
  have h1 := key _ hk
  have pM : Mt f j (x + latticeVec ℓ k) = Mt f j x := by
    simp only [Mt, T.j_per k x, T.f_per k x]
  rw [hVp k x, per_fderiv hVp k x] at h1
  simpa only [Wp, sc, T.f_per k x, T.j_per k x, pM] using h1

end NextOrder.OneTheorem.Upper.F6
