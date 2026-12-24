module

public import NextOrder.OneTheorem.Map.DistanceFunction
public import NextOrder.OneTheorem.Stub.E1
public import NextOrder.OneTheorem.Stub.E2
public import NextOrder.Returns.Frame

/-!
# The density on the torus: Lemma 1.1 to 1.4

`ftor ρ h ℓ` is the sum of the translates of `f1 ρ h ℓ`.  In the centred cell a translate by `ℓa`,
`a ≠ 0`, is evaluated at a point `y` with `|y| ≥ ℓ/2`; there `M_ρ(y) < M₀`, and `⟨y⟩` is at least
`ℓ/2 ≥ c j(x)`.  So all bounds follow from the bounds of `f1` outside `Ω`.  At the points with
`M_ρ = M₀` the bounds of the derivatives follow by continuity along the ray.

* `E6.integral_eq_of_rayInt`: two functions with the same integral over every ray have the same
  integral;
* `E6.Data`: what is used of `f1` and of the distance function, for one `h`;
* `exists_torusD`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace E6

/-! ## 1. Integrals over rays -/

theorem integral_eq_sph (hd : 1 ≤ d) {w : Pos d → ℝ} (hw : Integrable w) :
    ((∫ x, w x : ℝ) : ℂ) = ∫ ζ : Sph d, ((rayInt w (ζ : Pos d) : ℝ) : ℂ) ∂sphMeas d := by
  rw [← integral_complex_ofReal]
  refine (Ret.polar hd (F := fun x => ((w x : ℝ) : ℂ)) hw.ofReal).trans ?_
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  rw [rayInt, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  push_cast
  ring

/-- Two integrable functions with the same integral over every ray have the same integral. -/
theorem integral_eq_of_rayInt (hd : 1 ≤ d) {u v : Pos d → ℝ} (hu : Integrable u)
    (hv : Integrable v) (h : ∀ x, x ≠ 0 → rayInt u x = rayInt v x) : ∫ x, u x = ∫ x, v x := by
  have h1 : ((∫ x, u x : ℝ) : ℂ) = ((∫ x, v x : ℝ) : ℂ) := by
    rw [integral_eq_sph hd hu, integral_eq_sph hd hv]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    have h2 : (ζ : Pos d) ≠ 0 := fun h0 => by
      have := norm_eq_of_mem_sphere ζ
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    dsimp only
    rw [h _ h2]
  exact_mod_cast h1

theorem integrable_classD {ρ : Pos d → ℝ} (hρ : ClassD ρ) : Integrable ρ := by
  obtain ⟨ε, C, hε, -, hu⟩ := hρ.upper
  have hi : Integrable fun x : Pos d => (1 + ‖x‖) ^ (-(d + ε) : ℝ) :=
    integrable_one_add_norm (by simpa using hε)
  exact (hi.const_mul C).mono' hρ.smooth.continuous.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hρ.pos x).le]; exact hu x)

theorem norm_le_jb (x : Pos d) : ‖x‖ ≤ jb x := Real.le_sqrt_of_sq_le (by linarith)

theorem abs_le_norm (x : Pos d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-! ## 2. The bounds for one `h` -/

/-- What is used of the function `u = f1` and of the distance function `j`. -/
structure Data (ρ : Pos d → ℝ) (ε r₀ δ h ℓ : ℝ) (u j : Pos d → ℝ) (c Cm : ℝ) (B D C : ℕ → ℝ) :
    Prop where
  hℓ : 1 ≤ ℓ
  M0pos : 0 < M0 d h
  M0le : M0 d h ≤ 1
  δpos : 0 < δ
  δle : δ ≤ 1
  εpos : 0 < ε
  ρs : ContDiff ℝ ∞ ρ
  ρpos : ∀ x, 0 < ρ x
  us : ContDiff ℝ ∞ u
  u0 : ∀ x, 0 ≤ u x
  usupp : ∀ x, u x ≠ 0 → ∀ i, |x i| < 5 / 8 * ℓ
  uin : ∀ x, M0 d h ≤ Mr ρ x → u x = ρ x
  inside : ∀ x, M0 d h / 4 ≤ Mr ρ x → ‖x‖ ≤ ℓ / 8
  out0 : ∀ x, Mr ρ x < M0 d h → jb x ^ d * u x ≤ C 0 * M0 d h
  outn : ∀ x, Mr ρ x < M0 d h → ∀ n : ℕ,
    jb x ^ (d + n) * ‖iteratedFDeriv ℝ n u x‖ ≤ C n * M0 d h ^ (1 - δ / 2)
  outl : ∀ x ∈ centredCell d ℓ, Mr ρ x < M0 d h →
    M0 d h ^ (1 + δ / 2) ≤ C 0 * (jb x ^ d * u x)
  C0 : 0 < C 0
  Mle : ∀ x, Mr ρ x ≤ Cm
  ρder : ∀ n : ℕ, n ≠ 0 → ∀ x,
    jb x ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ D n * Mr ρ x ^ (-(δ * n)) * ρ x
  small : ∀ x, ‖x‖ ≤ r₀ → M0 d h < Mr ρ x
  rayM : ∀ (x : Pos d) (t : ℝ), r₀ ≤ ‖x‖ → 1 ≤ t → Mr ρ (t • x) ≤ t ^ (-ε) * Mr ρ x
  js : ContDiff ℝ ∞ j
  jp : Geom.Invariant j (.periodic ℓ)
  j0 : ∀ x, 0 < j x
  jin : ∀ x, ‖x‖ ≤ ℓ / 8 → j x = jb x
  jcell : ∀ x ∈ centredCell d ℓ, jb x ≤ 2 * j x ∧ j x ≤ jb x
  c1 : 1 ≤ c
  jle : ∀ x, j x ≤ c * ℓ
  jder : ∀ n x, ‖iteratedFDeriv ℝ n j x‖ ≤ B n * j x * (j x)⁻¹ ^ n

namespace Data

variable {ρ : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {u j : Pos d → ℝ} {c Cm : ℝ} {B D C : ℕ → ℝ}

theorem ℓpos (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) : 0 < ℓ := by linarith [H.hℓ]

/-- On `Ω`: `f = ρ`, `j = ⟨x⟩`. -/
theorem eq (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {x : Pos d} (hx : M0 d h ≤ Mr ρ x) :
    pz ℓ u x = ρ x ∧ j x = jb x := by
  have h1 := H.inside x (by linarith [H.M0pos])
  refine ⟨?_, H.jin x h1⟩
  rw [pz_eq_self H.ℓpos H.usupp fun i => ?_, H.uin x hx]
  linarith [abs_le_norm x i, H.ℓpos]

theorem Mt_eq (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {x : Pos d} (hx : M0 d h ≤ Mr ρ x) :
    Mt (pz ℓ u) j x = Mr ρ x := by
  obtain ⟨h1, h2⟩ := H.eq hx
  rw [Mt, Mr, h1, h2]

/-- The points at which the translates are evaluated. -/
theorem trans (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {x : Pos d} (hx : x ∈ centredCell d ℓ)
    (hM : Mr ρ x < M0 d h) (a : Fin d → ℤ) :
    Mr ρ (x + latticeVec ℓ a) < M0 d h ∧ j x ≤ 2 * c * jb (x + latticeVec ℓ a) := by
  have hc := H.c1
  by_cases ha : a = 0
  · rw [ha, lv_zero, add_zero]
    refine ⟨hM, (H.jcell x hx).2.trans ?_⟩
    nlinarith [jb_pos x]
  · obtain ⟨i, hi⟩ := far H.ℓpos (abs_le_of_mem hx) ha
    have h1 := hi.trans (abs_le_norm _ i)
    constructor
    · by_contra h2
      have h3 : M0 d h / 4 ≤ Mr ρ (x + latticeVec ℓ a) := by linarith [H.M0pos, not_lt.1 h2]
      have := H.inside _ h3
      linarith [H.ℓpos]
    · have h2 := norm_le_jb (x + latticeVec ℓ a)
      have h3 := H.jle x
      nlinarith

theorem lt_cell (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {x : Pos d} (hx : x ∈ centredCell d ℓ)
    (i : Fin d) : |x i| < ℓ := (abs_le_of_mem hx i).trans_lt (half_lt_self H.ℓpos)

theorem hs (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) : 5 / 8 * ℓ ≤ ℓ := by linarith [H.ℓpos]

/-- Item 2: `M ≤ C M₀` outside `Ω`. -/
theorem outside (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {x : Pos d} (hx : x ∈ centredCell d ℓ)
    (hM : Mr ρ x < M0 d h) : Mt (pz ℓ u) j x ≤ 3 ^ d * (2 * c) ^ d * C 0 * M0 d h := by
  have hc := H.c1
  rw [Mt, pz_eq H.ℓpos H.hs H.usupp (H.lt_cell hx), Finset.mul_sum]
  calc ∑ a ∈ box d, j x ^ d * u (x + latticeVec ℓ a)
      ≤ ∑ _a ∈ box d, (2 * c) ^ d * (C 0 * M0 d h) := Finset.sum_le_sum fun a _ => by
        obtain ⟨h1, h2⟩ := H.trans hx hM a
        calc j x ^ d * u (x + latticeVec ℓ a)
            ≤ (2 * c * jb (x + latticeVec ℓ a)) ^ d * u (x + latticeVec ℓ a) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H.j0 x).le h2 d) (H.u0 _)
          _ = (2 * c) ^ d * (jb (x + latticeVec ℓ a) ^ d * u (x + latticeVec ℓ a)) := by
              rw [mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (H.out0 _ h1) (by positivity)
    _ = _ := by rw [Finset.sum_const, card_box, nsmul_eq_mul]; push_cast; ring

theorem f_ge (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {x : Pos d} (hx : x ∈ centredCell d ℓ) :
    u x ≤ pz ℓ u x := by
  rw [pz_eq H.ℓpos H.hs H.usupp (H.lt_cell hx)]
  have h1 := Finset.single_le_sum (f := fun a => u (x + latticeVec ℓ a)) (s := box d)
    (fun a _ => H.u0 _) (a := 0) (by simp [box])
  simpa only [lv_zero, add_zero] using h1

theorem Mt_per (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) (a : Fin d → ℤ) (x : Pos d) :
    Mt (pz ℓ u) j (x + latticeVec ℓ a) = Mt (pz ℓ u) j x := by
  rw [Mt, Mt, H.jp a x, pz_per ℓ u a x]

/-- Item 2: the lower bound. -/
theorem lower (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) (x : Pos d) :
    M0 d h ^ (1 + δ / 2) ≤ (2 ^ d * C 0 + 1) * Mt (pz ℓ u) j x := by
  have hC := H.C0
  revert x
  refine forall_of_cell H.ℓpos (fun a x h1 => by rwa [H.Mt_per a x] at h1) fun x hx => ?_
  rcases lt_or_ge (Mr ρ x) (M0 d h) with hM | hM
  · have h1 := H.outl x hx hM
    have h2 : jb x ^ d * u x ≤ 2 ^ d * Mt (pz ℓ u) j x := by
      rw [Mt, ← mul_assoc, ← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (jb_pos x).le (H.jcell x hx).1 d) (H.f_ge hx) (H.u0 x)
        (by have := H.j0 x; positivity)
    have h3 : 0 ≤ Mt (pz ℓ u) j x :=
      mul_nonneg (pow_nonneg (H.j0 x).le d) (tsum_nonneg fun a => H.u0 _)
    nlinarith
  · rw [H.Mt_eq hM]
    have h1 : M0 d h ^ (1 + δ / 2) ≤ M0 d h := by
      conv_rhs => rw [← Real.rpow_one (M0 d h)]
      exact Real.rpow_le_rpow_of_exponent_ge H.M0pos H.M0le (by linarith [H.δpos])
    have h2 : 0 < Mr ρ x := H.M0pos.trans_le hM
    have h3 : 0 ≤ 2 ^ d * C 0 * Mr ρ x := by positivity
    linarith

theorem Mt_pos (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) (x : Pos d) : 0 < Mt (pz ℓ u) j x := by
  have h1 := H.lower x
  have h2 := H.C0
  have h3 : 0 < M0 d h ^ (1 + δ / 2) := Real.rpow_pos_of_pos H.M0pos _
  exact pos_of_mul_pos_right (h3.trans_le h1) (by positivity)

theorem f_pos (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) (x : Pos d) : 0 < pz ℓ u x :=
  pos_of_mul_pos_right (H.Mt_pos x) (pow_nonneg (H.j0 x).le d)

theorem f_smooth (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) : ContDiff ℝ ∞ (pz ℓ u) :=
  pz_contDiff H.ℓpos H.hs H.usupp H.us

/-- The constant of Item 3. -/
noncomputable def K (d : ℕ) (c : ℝ) (C D : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + |D n| + 3 ^ d * (2 * c) ^ (d + n) * |C n| * ((2 ^ d * C 0 + 1) *
    (3 ^ d * (2 * c) ^ d * C 0 + 1) ^ n)

theorem K_nonneg (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) (n : ℕ) :
    0 ≤ 3 ^ d * (2 * c) ^ (d + n) * |C n| * ((2 ^ d * C 0 + 1) *
      (3 ^ d * (2 * c) ^ d * C 0 + 1) ^ n) := by
  have h1 := H.C0
  have h2 := H.c1
  positivity

/-- (5.4) outside `Ω`. -/
theorem deriv_out (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {n : ℕ} (hn : n ≠ 0) {x : Pos d}
    (hx : x ∈ centredCell d ℓ) (hM : Mr ρ x < M0 d h) : ‖iteratedFDeriv ℝ n (pz ℓ u) x‖ ≤
      K d c C D n * (j x * Mt (pz ℓ u) j x ^ δ)⁻¹ ^ n * pz ℓ u x := by
  have hc := H.c1
  have hC := H.C0
  have hj := H.j0 x
  have hm := H.M0pos
  have hMt := H.Mt_pos x
  set M := Mt (pz ℓ u) j x with hMdef
  set K₁ : ℝ := 2 ^ d * C 0 + 1 with hK₁
  set K₂ : ℝ := 3 ^ d * (2 * c) ^ d * C 0 + 1 with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂1 : 1 ≤ K₂ := by
    have : 0 ≤ 3 ^ d * (2 * c) ^ d * C 0 := by positivity
    linarith
  -- the sum of the derivatives of the translates
  have h1 : j x ^ (d + n) * ‖iteratedFDeriv ℝ n (pz ℓ u) x‖ ≤
      3 ^ d * (2 * c) ^ (d + n) * |C n| * M0 d h ^ (1 - δ / 2) := by
    rw [iteratedFDeriv_pz H.ℓpos H.hs H.usupp H.us n (H.lt_cell hx)]
    calc _ ≤ j x ^ (d + n) * ∑ a ∈ box d, ‖iteratedFDeriv ℝ n u (x + latticeVec ℓ a)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ = ∑ a ∈ box d, j x ^ (d + n) * ‖iteratedFDeriv ℝ n u (x + latticeVec ℓ a)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _a ∈ box d, (2 * c) ^ (d + n) * (|C n| * M0 d h ^ (1 - δ / 2)) :=
          Finset.sum_le_sum fun a _ => by
            obtain ⟨h1, h2⟩ := H.trans hx hM a
            calc _ ≤ (2 * c * jb (x + latticeVec ℓ a)) ^ (d + n) *
                  ‖iteratedFDeriv ℝ n u (x + latticeVec ℓ a)‖ := by gcongr
              _ = (2 * c) ^ (d + n) * (jb (x + latticeVec ℓ a) ^ (d + n) *
                  ‖iteratedFDeriv ℝ n u (x + latticeVec ℓ a)‖) := by rw [mul_pow]; ring
              _ ≤ _ := by
                  refine mul_le_mul_of_nonneg_left ((H.outn _ h1 n).trans ?_) (by positivity)
                  gcongr
                  exact le_abs_self _
      _ = _ := by rw [Finset.sum_const, card_box, nsmul_eq_mul]; push_cast; ring
  -- the powers of `M` and of `M₀`
  have h2 : (M ^ δ) ^ n ≤ K₂ ^ n * M0 d h ^ δ := by
    have e1 : M ^ δ ≤ K₂ * M0 d h ^ δ := by
      calc M ^ δ ≤ (K₂ * M0 d h) ^ δ := by
            refine Real.rpow_le_rpow hMt.le ((H.outside hx hM).trans ?_) H.δpos.le
            gcongr
            rw [hK₂]; linarith
        _ = K₂ ^ δ * M0 d h ^ δ := Real.mul_rpow (by linarith) hm.le
        _ ≤ _ := by
            gcongr
            conv_rhs => rw [← Real.rpow_one K₂]
            exact Real.rpow_le_rpow_of_exponent_le hK₂1 H.δle
    have e2 : M0 d h ^ δ ≤ 1 := Real.rpow_le_one hm.le H.M0le H.δpos.le
    calc (M ^ δ) ^ n ≤ (K₂ * M0 d h ^ δ) ^ n := pow_le_pow_left₀ (by positivity) e1 n
      _ = K₂ ^ n * (M0 d h ^ δ) ^ n := mul_pow _ _ _
      _ ≤ _ := by
          gcongr
          exact pow_le_of_le_one (by positivity) e2 hn
  have h3 : M0 d h ^ (1 - δ / 2) * (M ^ δ) ^ n ≤ K₁ * K₂ ^ n * M := by
    calc _ ≤ M0 d h ^ (1 - δ / 2) * (K₂ ^ n * M0 d h ^ δ) := by gcongr
      _ = K₂ ^ n * M0 d h ^ (1 + δ / 2) := by
          have : (1 + δ / 2 : ℝ) = (1 - δ / 2) + δ := by ring
          rw [this, Real.rpow_add hm]; ring
      _ ≤ K₂ ^ n * (K₁ * M) := by
          gcongr
          exact H.lower x
      _ = _ := by ring
  have hMd : 0 < M ^ δ := Real.rpow_pos_of_pos hMt _
  have hf : pz ℓ u x = M * (j x ^ d)⁻¹ := by
    rw [hMdef, Mt]; field_simp
  have e3 : 3 ^ d * (2 * c) ^ (d + n) * |C n| * (K₁ * K₂ ^ n) ≤ K d c C D n := by
    rw [K]; linarith [abs_nonneg (D n)]
  have hKn := H.K_nonneg n
  rw [hf]
  calc ‖iteratedFDeriv ℝ n (pz ℓ u) x‖
      = j x ^ (d + n) * ‖iteratedFDeriv ℝ n (pz ℓ u) x‖ * (j x ^ (d + n))⁻¹ := by field_simp
    _ ≤ 3 ^ d * (2 * c) ^ (d + n) * |C n| * M0 d h ^ (1 - δ / 2) * (j x ^ (d + n))⁻¹ := by gcongr
    _ = 3 ^ d * (2 * c) ^ (d + n) * |C n| * (M0 d h ^ (1 - δ / 2) * (M ^ δ) ^ n) *
          ((M ^ δ) ^ n)⁻¹ * (j x ^ (d + n))⁻¹ := by field_simp
    _ ≤ 3 ^ d * (2 * c) ^ (d + n) * |C n| * (K₁ * K₂ ^ n * M) *
          ((M ^ δ) ^ n)⁻¹ * (j x ^ (d + n))⁻¹ := by gcongr
    _ = 3 ^ d * (2 * c) ^ (d + n) * |C n| * (K₁ * K₂ ^ n) *
          ((j x * M ^ δ)⁻¹ ^ n * (M * (j x ^ d)⁻¹)) := by
        have e4 : (j x * M ^ δ)⁻¹ ^ n = (j x ^ n)⁻¹ * ((M ^ δ) ^ n)⁻¹ := by
          rw [inv_pow, mul_pow, mul_inv]
        have e5 : (j x ^ (d + n))⁻¹ = (j x ^ d)⁻¹ * (j x ^ n)⁻¹ := by rw [pow_add, mul_inv]
        rw [e4, e5]; ring
    _ ≤ K d c C D n * ((j x * M ^ δ)⁻¹ ^ n * (M * (j x ^ d)⁻¹)) := by gcongr
    _ = _ := by ring

/-- (5.4) in the interior of `Ω`. -/
theorem deriv_in (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {n : ℕ} (hn : n ≠ 0) {x : Pos d}
    (hM : M0 d h < Mr ρ x) : ‖iteratedFDeriv ℝ n (pz ℓ u) x‖ ≤
      K d c C D n * (j x * Mt (pz ℓ u) j x ^ δ)⁻¹ ^ n * pz ℓ u x := by
  have h1 : pz ℓ u =ᶠ[𝓝 x] ρ := by
    filter_upwards [(isOpen_lt continuous_const (cont_Mr H.ρs.continuous)).mem_nhds hM] with y hy
    exact (H.eq (le_of_lt hy)).1
  obtain ⟨h2, h3⟩ := H.eq hM.le
  have hMr : 0 < Mr ρ x := H.M0pos.trans hM
  have hjb := jb_pos x
  have hr := H.ρpos x
  rw [iteratedFDeriv_congr' h1, h2, H.Mt_eq hM.le, h3]
  have h4 := H.ρder n hn x
  have h5 : Mr ρ x ^ (-(δ * n)) = ((Mr ρ x ^ δ) ^ n)⁻¹ := by
    rw [Real.rpow_neg hMr.le, Real.rpow_mul hMr.le, Real.rpow_natCast]
  rw [h5] at h4
  have hp : 0 < Mr ρ x ^ δ := Real.rpow_pos_of_pos hMr _
  have h6 : D n ≤ K d c C D n := by
    rw [K]; linarith [H.K_nonneg n, le_abs_self (D n)]
  calc ‖iteratedFDeriv ℝ n ρ x‖
      = (jb x ^ n)⁻¹ * (jb x ^ n * ‖iteratedFDeriv ℝ n ρ x‖) := by field_simp
    _ ≤ (jb x ^ n)⁻¹ * (D n * ((Mr ρ x ^ δ) ^ n)⁻¹ * ρ x) := by gcongr
    _ ≤ (jb x ^ n)⁻¹ * (K d c C D n * ((Mr ρ x ^ δ) ^ n)⁻¹ * ρ x) := by gcongr
    _ = _ := by rw [inv_pow, mul_pow, mul_inv]; ring

/-- (5.4).  Points with `M_ρ(x) = M₀` are limits of points on the ray through `x` with
`M_ρ < M₀`. -/
theorem deriv (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) (n : ℕ) (x : Pos d) :
    ‖iteratedFDeriv ℝ n (pz ℓ u) x‖ ≤
      K d c C D n * (j x * Mt (pz ℓ u) j x ^ δ)⁻¹ ^ n * pz ℓ u x := by
  have hℓ := H.ℓpos
  by_cases hn : n = 0
  · subst hn
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (H.f_pos x).le, pow_zero, mul_one]
    have h1 : 1 ≤ K d c C D 0 := by
      rw [K]; linarith [H.K_nonneg 0, abs_nonneg (D 0)]
    exact le_mul_of_one_le_left (H.f_pos x).le h1
  revert x
  refine forall_of_cell hℓ (fun a x h1 => ?_) fun x hx => ?_
  · rwa [(pz_per ℓ u).iteratedFDeriv n a x, H.Mt_per a x, H.jp a x, pz_per ℓ u a x] at h1
  rcases lt_trichotomy (Mr ρ x) (M0 d h) with hM | hM | hM
  · exact H.deriv_out hn hx hM
  · have hfc := H.f_smooth.continuous
    have hjc := H.js.continuous
    have hdc : Continuous fun y => ‖iteratedFDeriv ℝ n (pz ℓ u) y‖ :=
      (H.f_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have hMc : Continuous (Mt (pz ℓ u) j) := (hjc.pow d).mul hfc
    have hrc : Continuous fun y =>
        K d c C D n * (j y * Mt (pz ℓ u) j y ^ δ)⁻¹ ^ n * pz ℓ u y :=
      (continuous_const.mul (((hjc.mul (hMc.rpow_const fun y => .inl (H.Mt_pos y).ne')).inv₀
        fun y => (mul_pos (H.j0 y) (Real.rpow_pos_of_pos (H.Mt_pos y) _)).ne').pow n)).mul hfc
    have hcl := isClosed_le hdc hrc
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      have h1 : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hx1 : r₀ ≤ ‖x‖ := by
      by_contra h1
      have := H.small x (not_le.1 h1).le
      linarith
    have hx2 := H.inside x (by linarith [H.M0pos])
    refine hcl.mem_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with t ⟨ht1, ht2⟩
    refine H.deriv_out hn (fun i => ?_) ?_
    · have h1 := (abs_le_norm x i).trans hx2
      rw [PiLp.smul_apply, smul_eq_mul]
      rw [abs_le] at h1
      constructor <;> nlinarith [h1.1, h1.2]
    · refine (H.rayM x t hx1 ht1.le).trans_lt ?_
      rw [hM]
      have : t ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht1 (by linarith [H.εpos])
      nlinarith [H.M0pos]
  · exact H.deriv_in hn hM

theorem upper (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) (x : Pos d) :
    Mt (pz ℓ u) j x ≤ Cm + 3 ^ d * (2 * c) ^ d * C 0 := by
  have hc := H.c1
  have hC := H.C0
  have h0 : 0 ≤ 3 ^ d * (2 * c) ^ d * C 0 := by positivity
  have hCm : 0 ≤ Cm := (mul_pos (pow_pos (jb_pos x) d) (H.ρpos x)).le.trans (H.Mle x)
  revert x
  refine forall_of_cell H.ℓpos (fun a x h1 => by rwa [H.Mt_per a x] at h1) fun x hx => ?_
  rcases lt_or_ge (Mr ρ x) (M0 d h) with hM | hM
  · have := H.outside hx hM
    have := H.M0le
    nlinarith
  · rw [H.Mt_eq hM]
    linarith [H.Mle x]

/-- Item 4. -/
theorem ray (H : Data ρ ε r₀ δ h ℓ u j c Cm B D C) {x : Pos d} {t : ℝ} (hx : r₀ ≤ ‖x‖)
    (ht : 1 ≤ t) (htx : t • x ∈ centredCell d ℓ) : Mt (pz ℓ u) j (t • x) ≤
      t ^ (-ε) * Mt (pz ℓ u) j x + 3 ^ d * (2 * c) ^ d * C 0 * M0 d h := by
  have hc := H.c1
  have hC := H.C0
  have hm := H.M0pos
  have ht0 : 0 < t := by linarith
  rcases lt_or_ge (Mr ρ (t • x)) (M0 d h) with hM | hM
  · have h1 := H.outside htx hM
    have h2 := H.Mt_pos x
    have : 0 ≤ t ^ (-ε) * Mt (pz ℓ u) j x := by positivity
    linarith
  · have h1 := H.rayM x t hx ht
    have h0 : 0 < Mr ρ x := mul_pos (pow_pos (jb_pos x) d) (H.ρpos x)
    have h2 : t ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith [H.εpos])
    have h3 : M0 d h ≤ Mr ρ x := by nlinarith
    rw [H.Mt_eq hM, H.Mt_eq h3]
    have : 0 ≤ 3 ^ d * (2 * c) ^ d * C 0 * M0 d h := by positivity
    linarith

end Data

end E6

variable {ρ : Pos d → ℝ}

/-- **Lemma 1.1 to 1.4.**  `ftor ρ h ℓ` with a suitable distance function `j` satisfies `TorusD`. -/
theorem exists_torusD (hd : 2 ≤ d) (hρ : ClassD ρ) {ε r₀ : ℝ} (hε : 0 < ε) (hr : 1 ≤ r₀)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₃ : ℝ, C₀ ≤ C₃ →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → ∃ A : ℕ → ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ j : Pos d → ℝ,
      TorusD ρ ε r₀ δ A h (h ^ (-C₃)) (ftor ρ h (h ^ (-C₃))) j := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨a₁, ha₁, F⟩ := f1_facts hd1 hρ
  obtain ⟨a₂, ha₂, G⟩ := f1_bounds hd1 hρ
  obtain ⟨Cm, hCm, hMb⟩ := Mr_bounds hρ hε hr h
  obtain ⟨c, B, hc1, hB0, hj⟩ := E6.exists_dist d
  refine ⟨max a₁ a₂, lt_max_of_lt_left ha₁, fun C₃ hC₃ δ hδ hδ1 => ?_⟩
  have hC₃0 : 0 < C₃ := ha₁.trans_le ((le_max_left _ _).trans hC₃)
  obtain ⟨C, hC0, G⟩ := G C₃ ((le_max_right _ _).trans hC₃) (δ / 2) (by positivity)
  have hder : ∀ n : ℕ, ∃ D : ℝ, n ≠ 0 → ∀ x,
      jb x ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ D * Mr ρ x ^ (-(δ * n)) * ρ x := fun n => by
    by_cases hn : n = 0
    · exact ⟨0, fun h1 => absurd hn h1⟩
    · have h1 : 0 < δ * n := mul_pos hδ (by exact_mod_cast Nat.pos_of_ne_zero hn)
      obtain ⟨D, -, hD⟩ := Mr_deriv hρ n h1
      exact ⟨D, fun _ x => (hD x).1⟩
  choose D hD using hder
  set K₁ : ℝ := 2 ^ d * C 0 + 1 with hK₁
  set K₂ : ℝ := 3 ^ d * (2 * c) ^ d * C 0 with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  let A : ℕ → ℝ := fun n => C₃ + 2 + K₁ + K₂ + Cm + B n + |E6.Data.K d c C D n|
  have hAK : ∀ n, 0 ≤ |E6.Data.K d c C D n| := fun n => abs_nonneg _
  -- for small `h` the ball of radius `r₀` lies in the interior of `Ω`
  have hball : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : Pos d, ‖x‖ ≤ r₀ → M0 d h < Mr ρ x := by
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : Pos d) r₀).exists_isMinOn
      ⟨0, by simp; linarith⟩ (cont_Mr hρ.smooth.continuous).continuousOn
    filter_upwards [(M0_tendsto hd1).eventually (gt_mem_nhds (hMb x₀).1)] with h h2 x hx
    exact h2.trans_le (hx₀ (mem_closedBall_zero_iff.2 hx))
  refine ⟨A, ?_⟩
  filter_upwards [F C₃ ((le_max_left _ _).trans hC₃), G, hball, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h ⟨f1s, f1n, f1p, f1in, hin, f1r⟩ hout hsm (hh : 0 < h) hh1
  set ℓ : ℝ := h ^ (-C₃) with hℓ
  have hℓ1 : 1 ≤ ℓ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by linarith)
  obtain ⟨j, js, jp, j0, jin, jcell, jle, jder⟩ := hj ℓ hℓ1
  have hm0 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  have hm1 : M0 d h ≤ 1 := Real.rpow_le_one hh.le hh1.le (by positivity)
  have hz : ∀ x ∈ centredCell d ℓ, zetC ℓ x = 1 := fun x hx => by
    refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ?_
    have h1 := E6.abs_le_of_mem hx i
    have h2 : 16 * |x i| / ℓ ≤ 9 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have H : E6.Data ρ ε r₀ δ h ℓ (f1 ρ h ℓ) j c Cm B D C :=
    { hℓ := hℓ1
      M0pos := hm0
      M0le := hm1
      δpos := hδ
      δle := by linarith
      εpos := hε
      ρs := hρ.smooth
      ρpos := hρ.pos
      us := f1s
      u0 := f1n
      usupp := fun x hx => (f1p x).1 (lt_of_le_of_ne (f1n x) (Ne.symm hx))
      uin := f1in
      inside := hin
      out0 := fun x hx => (hout x hx).1
      outn := fun x hx => (hout x hx).2.1
      outl := fun x hx hM => (hout x hM).2.2 (hz x hx)
      C0 := hC0
      Mle := fun x => (hMb x).2.1
      ρder := hD
      small := hsm
      rayM := fun x t hx ht => Mr_ray hρ hε hr ‹_› hx ht
      js := js
      jp := jp
      j0 := j0
      jin := jin
      jcell := jcell
      c1 := hc1
      jle := jle
      jder := jder }
  have hf : ftor ρ h ℓ = E6.pz ℓ (f1 ρ h ℓ) := rfl
  have hB := hB0 0
  have hK := hAK 0
  have hA0 : A 0 = C₃ + 2 + K₁ + K₂ + Cm + B 0 + |E6.Data.K d c C D 0| := rfl
  refine ⟨j, ?_⟩
  rw [hf]
  exact
    { side := hℓ1
      side_le := by
        rw [hℓ]
        exact Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
      f_smooth := H.f_smooth
      j_smooth := js
      f_per := E6.pz_per _ _
      j_per := jp
      pos := fun x => ⟨H.f_pos x, j0 x⟩
      inside := hin
      eq := fun x hx => H.eq hx
      mass := by
        rw [integral_two_cells H.ℓpos H.f_smooth.continuous (E6.pz_per _ _),
          E6.integral_pz H.ℓpos H.hs H.usupp f1s.continuous f1n]
        refine E6.integral_eq_of_rayInt hd1 ?_ (E6.integrable_classD hρ) f1r
        refine f1s.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (d * ℓ))
            fun x hx => ?_)
        rw [mem_closedBall_zero_iff]
        refine (norm_le_sum x).trans ((Finset.sum_le_sum (g := fun _ => ℓ) fun i _ => ?_).trans
          (by simp))
        exact (H.usupp x hx i).le.trans H.hs
      j_comp := fun x hx => by
        have h1 := j0 x
        have h2 := jb_pos x
        obtain ⟨h3, h4⟩ := jcell x hx
        constructor <;> nlinarith
      j_deriv := fun n x => by
        refine (jder n x).trans ?_
        have h1 := j0 x
        have h2 := hAK n
        gcongr
        change B n ≤ C₃ + 2 + K₁ + K₂ + Cm + B n + |E6.Data.K d c C D n|
        linarith
      lower := fun x => by
        have h1 := H.lower x
        have h2 := H.Mt_pos x
        have h3 : h ^ δ ≤ M0 d h ^ (δ / 2) := by
          rw [M0, ← Real.rpow_mul hh.le]
          refine Real.rpow_le_rpow_of_exponent_ge hh hh1.le ?_
          have h4 : (2 * d / (d + 1) : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          nlinarith
        calc h ^ δ * M0 d h ≤ M0 d h ^ (δ / 2) * M0 d h := by gcongr
          _ = M0 d h ^ (1 + δ / 2) := by rw [Real.rpow_add hm0, Real.rpow_one, mul_comm]
          _ ≤ K₁ * Mt (E6.pz ℓ (f1 ρ h ℓ)) j x := h1
          _ ≤ _ := by gcongr; linarith
      upper := fun x => (H.upper x).trans (by linarith)
      outside := fun x hx hM => (H.outside hx hM).trans (by gcongr; linarith)
      deriv := fun n x => by
        refine (H.deriv n x).trans ?_
        have h1 := j0 x
        have h2 := H.f_pos x
        have h3 := H.Mt_pos x
        have h4 := hB0 n
        gcongr
        change _ ≤ C₃ + 2 + K₁ + K₂ + Cm + B n + |E6.Data.K d c C D n|
        linarith [le_abs_self (E6.Data.K d c C D n)]
      ray := fun x t hx ht htx => by
        refine (H.ray hx ht htx).trans ?_
        have h1 := H.Mt_pos x
        have h2 : 0 < t ^ (-ε) := Real.rpow_pos_of_pos (by linarith) _
        rw [mul_add]
        refine add_le_add ?_ (by gcongr; linarith)
        exact le_mul_of_one_le_left (by positivity) (by linarith) }

end NextOrder.OneTheorem.Upper
