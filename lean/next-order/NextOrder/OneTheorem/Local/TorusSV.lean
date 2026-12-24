module

public import NextOrder.OneTheorem.Local.SlowlyVarying
public import NextOrder.Locality.Link
public import NextOrder.Sphere.Constants

/-!
# The functions of Section 5 on the torus

Package B5; `notes/onetheorem/PROOF.md`, (5.2) and Lemma 1.2, 1.3.  `M = j^d f`, `s = j M^δ`,
`W = (f/L₀)^{2/d}`, `l = c₀ s`, `k = h/(√W l)`.

* `TorusD.sv`: all monomials `f^r j^p` vary slowly on the scale `s`.  For `f` this is (5.4), for `j`
  it follows from `s ≤ A₀^δ j`.
* `TorusD.sv'`: the monomials `s, f, j, M, W, a` with the same constants.
* `TorusD.scales`: with `a = |A₀| + 1`, `α = δ + 2d/(d+1)`:
  `h^α/a ≤ M ≤ a`, `1/a ≤ j ≤ a(1+d) ℓ`, and `√W l = c₀ L₀^{-1/d} M^{1/d+δ}`.  So
  `k ≤ C h^{1-α(1/d+δ)}`; for `δ ≤ 1/100` the exponent is `> 1/5` for all `d ≥ 2` (for `d = 2` and
  `δ = 1/100` it is `.3149`; in general it is `(d-1)/(d+1) - O(δ)`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace B5

variable {ρ f j : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ}

theorem L0_pos (d : ℕ) : 0 < L0 d := Sphere.L0_pos d

theorem Mt_pos (T : TorusD ρ ε r₀ δ A h ℓ f j) (x : Pos d) : 0 < Mt f j x :=
  mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1

theorem s_pos (T : TorusD ρ ε r₀ δ A h ℓ f j) (x : Pos d) : 0 < j x * Mt f j x ^ δ :=
  mul_pos (T.pos x).2 (Real.rpow_pos_of_pos (Mt_pos T x) δ)

/-- `M ≤ a`, `a = |A₀| + 1`. -/
theorem Mt_le (T : TorusD ρ ε r₀ δ A h ℓ f j) (x : Pos d) : Mt f j x ≤ |A 0| + 1 :=
  (T.upper x).trans ((le_abs_self _).trans (by linarith))

theorem Mt_rpow (T : TorusD ρ ε r₀ δ A h ℓ f j) (x : Pos d) (r : ℝ) :
    Mt f j x ^ r = f x ^ r * j x ^ (d * r : ℝ) := by
  have h1 := T.pos x
  rw [Mt, Real.mul_rpow (pow_nonneg h1.2.le _) h1.1.le, Real.rpow_mul h1.2.le, Real.rpow_natCast,
    mul_comm]

/-- `f` varies slowly on the scale `s`. -/
theorem sv_f (T : TorusD ρ ε r₀ δ A h ℓ f j) : SV (fun x => j x * Mt f j x ^ δ) A f :=
  ⟨T.f_smooth, fun x => (T.pos x).1, T.deriv⟩

/-- `j` varies slowly on the scale `s`, because `s ≤ a^δ j`. -/
theorem sv_j (hδ : 0 < δ) (T : TorusD ρ ε r₀ δ A h ℓ f j) :
    SV (fun x => j x * Mt f j x ^ δ) (fun n => ((|A 0| + 1) ^ δ) ^ n * |A n|) j := by
  have h0 : SV j A j := ⟨T.j_smooth, fun x => (T.pos x).2, fun n x => by
    rw [mul_right_comm]; exact T.j_deriv n x⟩
  refine h0.mono_scale (Real.rpow_pos_of_pos (by positivity) δ) (fun x => ⟨s_pos T x, ?_⟩)
    fun x => (T.pos x).2
  have h1 := (T.pos x).2
  rw [mul_comm]
  gcongr
  exacts [(Mt_pos T x).le, Mt_le T x]

end B5

/-- **All monomials `f^r j^p` vary slowly on the scale `s = j M^δ`**, with constants that depend on
`d, δ, A, r, p` only. -/
theorem TorusD.sv (hd : 1 ≤ d) (ρ : Pos d → ℝ) (ε r₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (A : ℕ → ℝ)
    (r p : ℝ) : ∃ C : ℕ → ℝ, ∀ (h ℓ : ℝ) (f j : Pos d → ℝ), TorusD ρ ε r₀ δ A h ℓ f j →
      SV (fun x => j x * Mt f j x ^ δ) C fun x => f x ^ r * j x ^ p := by
  have _ := hd
  obtain ⟨C₁, h₁⟩ := SV.rpow (d := d) A r
  obtain ⟨C₂, h₂⟩ := SV.rpow (d := d) (fun n => ((|A 0| + 1) ^ δ) ^ n * |A n|) p
  obtain ⟨C, hC⟩ := SV.mul (d := d) C₁ C₂
  exact ⟨C, fun h ℓ f j T => hC _ _ _ (B5.s_pos T) (h₁ _ _ (B5.s_pos T) (B5.sv_f T))
    (h₂ _ _ (B5.s_pos T) (B5.sv_j hδ T))⟩

/-- The scale itself, `M` and `W` vary slowly. -/
theorem TorusD.sv' (hd : 1 ≤ d) (ρ : Pos d → ℝ) (ε r₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (A : ℕ → ℝ) :
    ∃ C : ℕ → ℝ, ∀ (h ℓ : ℝ) (f j : Pos d → ℝ), TorusD ρ ε r₀ δ A h ℓ f j →
      SV (fun x => j x * Mt f j x ^ δ) C (fun x => j x * Mt f j x ^ δ) ∧
      SV (fun x => j x * Mt f j x ^ δ) C f ∧ SV (fun x => j x * Mt f j x ^ δ) C j ∧
      SV (fun x => j x * Mt f j x ^ δ) C (Mt f j) ∧
      SV (fun x => j x * Mt f j x ^ δ) C (fun x => (f x / L0 d) ^ (2 / d : ℝ)) ∧
      SV (fun x => j x * Mt f j x ^ δ) C (aC d f j) := by
  obtain ⟨C₁, h₁⟩ := TorusD.sv hd ρ ε r₀ hδ A δ (1 + d * δ)
  obtain ⟨C₂, h₂⟩ := TorusD.sv hd ρ ε r₀ hδ A 1 0
  obtain ⟨C₃, h₃⟩ := TorusD.sv hd ρ ε r₀ hδ A 0 1
  obtain ⟨C₄, h₄⟩ := TorusD.sv hd ρ ε r₀ hδ A 1 d
  obtain ⟨C₅, h₅⟩ := TorusD.sv hd ρ ε r₀ hδ A (2 / d) 0
  obtain ⟨C₆, h₆⟩ := TorusD.sv hd ρ ε r₀ hδ A (2 - 2 / d + -(1 / 4)) (d + d * -(1 / 4))
  refine ⟨fun n => |C₁ n| + |C₂ n| + |C₃ n| + |C₄ n| + |C₅ n| + |C₆ n|, fun h ℓ f j T => ?_⟩
  have hs := B5.s_pos T
  have e₁ : (fun x => j x * Mt f j x ^ δ) = fun x => f x ^ δ * j x ^ (1 + d * δ : ℝ) := by
    funext x
    rw [B5.Mt_rpow T, Real.rpow_add (T.pos x).2, Real.rpow_one]; ring
  have e₂ : f = fun x => f x ^ (1 : ℝ) * j x ^ (0 : ℝ) := by
    funext x; simp
  have e₃ : j = fun x => f x ^ (0 : ℝ) * j x ^ (1 : ℝ) := by
    funext x; simp
  have e₄ : Mt f j = fun x => f x ^ (1 : ℝ) * j x ^ (d : ℝ) := by
    funext x; rw [Mt, Real.rpow_one, Real.rpow_natCast, mul_comm]
  have e₅ : (fun x => (f x / L0 d) ^ (2 / d : ℝ)) =
      fun x => (L0 d ^ (2 / d : ℝ))⁻¹ * (f x ^ (2 / d : ℝ) * j x ^ (0 : ℝ)) := by
    funext x
    rw [Real.div_rpow (T.pos x).1.le (B5.L0_pos d).le, Real.rpow_zero, mul_one, div_eq_inv_mul]
  have e₆ : aC d f j = fun x => f x ^ (2 - 2 / d + -(1 / 4) : ℝ) *
      j x ^ (d + d * -(1 / 4) : ℝ) := by
    funext x
    rw [aC, B5.Mt_rpow T, Real.rpow_add (T.pos x).1, Real.rpow_add (T.pos x).2, Real.rpow_natCast]
    ring
  have b (n : ℕ) := abs_nonneg (C₁ n)
  have b₂ (n : ℕ) := abs_nonneg (C₂ n)
  have b₃ (n : ℕ) := abs_nonneg (C₃ n)
  have b₄ (n : ℕ) := abs_nonneg (C₄ n)
  have b₅ (n : ℕ) := abs_nonneg (C₅ n)
  have b₆ (n : ℕ) := abs_nonneg (C₆ n)
  have key {C : ℕ → ℝ} {g : Pos d → ℝ} (hg : SV (fun x => j x * Mt f j x ^ δ) C g)
      (hC : ∀ n, |C n| ≤ |C₁ n| + |C₂ n| + |C₃ n| + |C₄ n| + |C₅ n| + |C₆ n|) :=
    B5.mono_const hg hs fun n => (le_abs_self _).trans (hC n)
  have k₁ := key (h₁ h ℓ f j T) fun n => by linarith [b₂ n, b₃ n, b₄ n, b₅ n, b₆ n]
  have k₂ := key (h₂ h ℓ f j T) fun n => by linarith [b n, b₃ n, b₄ n, b₅ n, b₆ n]
  have k₃ := key (h₃ h ℓ f j T) fun n => by linarith [b n, b₂ n, b₄ n, b₅ n, b₆ n]
  have k₄ := key (h₄ h ℓ f j T) fun n => by linarith [b n, b₂ n, b₃ n, b₅ n, b₆ n]
  have k₅ := key ((h₅ h ℓ f j T).const_mul
    (inv_pos.2 (Real.rpow_pos_of_pos (B5.L0_pos d) (2 / d : ℝ)))) fun n => by
      linarith [b n, b₂ n, b₃ n, b₄ n, b₆ n]
  have k₆ := key (h₆ h ℓ f j T) fun n => by linarith [b n, b₂ n, b₃ n, b₄ n, b₅ n]
  rw [← e₁] at k₁
  rw [← e₂] at k₂
  rw [← e₃] at k₃
  rw [← e₄] at k₄
  rw [← e₅] at k₅
  rw [← e₆] at k₆
  exact ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩

namespace B5

variable {ρ f j : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ}

/-- `h^E ≤ c h^e` for small `h`, if `e < E` and `c > 0`. -/
theorem eventually_rpow_le {e E c : ℝ} (he : e < E) (hc : 0 < c) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ E ≤ c * h ^ e := by
  have h1 : Tendsto (fun h : ℝ => h ^ (E - e)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (E - e) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with h h2 h3
  have h4 : (0 : ℝ) < h := h3
  calc h ^ E = h ^ (E - e) * h ^ e := by rw [← Real.rpow_add h4]; congr 1; ring
    _ ≤ c * h ^ e := by gcongr

/-- `|x| ≤ d ℓ` in the centred cell. -/
theorem norm_le_of_mem (hℓ : 0 ≤ ℓ) {x : Pos d} (hx : x ∈ centredCell d ℓ) : ‖x‖ ≤ d * ℓ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ i, ‖x i‖ ^ 2 ≤ ℓ ^ 2 := fun i => by
    have := hx i
    rw [Real.norm_eq_abs, sq_abs]
    exact sq_le_sq' (by linarith [this.1]) (by linarith [this.2])
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, ℓ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = d * ℓ ^ 2 := by simp
    _ ≤ (d * ℓ) ^ 2 := by
      have h2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
      rw [mul_pow]; gcongr

theorem one_le_jb (x : Pos d) : 1 ≤ jb x := by
  rw [jb, Real.one_le_sqrt]; nlinarith [sq_nonneg ‖x‖]

theorem jb_le (x : Pos d) : jb x ≤ 1 + ‖x‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg x]

/-- `1/a ≤ j ≤ a(1+d) ℓ` everywhere on the torus. -/
theorem j_bounds (T : TorusD ρ ε r₀ δ A h ℓ f j) (x : Pos d) :
    1 ≤ (|A 0| + 1) * j x ∧ j x ≤ (|A 0| + 1) * (1 + d) * ℓ := by
  have hℓ := T.side
  obtain ⟨k, hk⟩ := ((isTiling_centredCell (d := d) (by linarith : 0 < ℓ)).existsUnique x).exists
  replace hk : x + latticeVec ℓ k ∈ centredCell d ℓ := hk
  have hj : j (x + latticeVec ℓ k) = j x := T.j_per k x
  have h1 := T.j_comp _ hk
  have h2 := norm_le_of_mem (by linarith) hk
  have h3 := one_le_jb (x + latticeVec ℓ k)
  have h4 := jb_le (x + latticeVec ℓ k)
  rw [hj] at h1
  have h5 := (T.pos x).2
  have h6 : A 0 ≤ |A 0| + 1 := (le_abs_self _).trans (by linarith)
  constructor
  · calc 1 ≤ A 0 * j x := h3.trans h1.1
      _ ≤ _ := by gcongr
  · calc j x ≤ A 0 * jb (x + latticeVec ℓ k) := h1.2
      _ ≤ (|A 0| + 1) * ((1 + d) * ℓ) := by
        gcongr
        nlinarith
      _ = _ := by ring

/-- `h^α ≤ a M`, `α = δ + 2d/(d+1)`. -/
theorem Mt_ge (hh : 0 < h) (T : TorusD ρ ε r₀ δ A h ℓ f j) (x : Pos d) :
    h ^ (δ + 2 * d / (d + 1) : ℝ) ≤ (|A 0| + 1) * Mt f j x := by
  rw [Real.rpow_add hh]
  refine (T.lower x).trans ?_
  have := Mt_pos T x
  gcongr
  exact (le_abs_self _).trans (by linarith)

/-- `√W · l = c₀ L₀^{-1/d} M^{1/d+δ}`. -/
theorem sqrt_mul_len (hd : 1 ≤ d) (T : TorusD ρ ε r₀ δ A h ℓ f j) (c₀ : ℝ) (x : Pos d) :
    √((f x / L0 d) ^ (2 / d : ℝ)) * len c₀ δ f j x =
      c₀ * (L0 d ^ (1 / d : ℝ))⁻¹ * Mt f j x ^ (1 / d + δ : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hf := (T.pos x).1
  have hj := (T.pos x).2
  have h1 : √((f x / L0 d) ^ (2 / d : ℝ)) = (f x / L0 d) ^ (1 / d : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hf (L0_pos d)).le]
    congr 1; ring
  rw [h1, len, Real.rpow_add (Mt_pos T x), Mt_rpow T x (1 / d), mul_one_div_cancel hd0,
    Real.rpow_one, Real.div_rpow hf.le (L0_pos d).le]
  ring

/-- The exponent of `h` in the bound of `k`: `1/5 + α(1/d+δ) < 1` for `d ≥ 2`, `δ ≤ 1/100`. -/
theorem exponent_lt (hd : 2 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    1 / 5 + (δ + 2 * d / (d + 1)) * (1 / d + δ) < 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 / d : ℝ) ≤ 1 / 2 := by gcongr
  have h2 : (2 * d / (d + 1) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : (2 * d / (d + 1) * (1 / d) : ℝ) ≤ 2 / 3 := by
    have : (2 * d / (d + 1) * (1 / d) : ℝ) = 2 / (d + 1) := by field_simp
    rw [this]; gcongr; linarith
  have h4 : (2 * d / (d + 1) : ℝ) * δ ≤ 2 * δ := by gcongr
  have h5 : δ * (1 / d) ≤ δ * (1 / 2) := by gcongr
  nlinarith

end B5

/-- **The local length and the local Planck constant (Lemma 1.2).** The number `C` comes before
`c₀`. For small `h`, everywhere on the torus: `h^C ≤ l ≤ C c₀ j`, `j ≤ C ℓ`, `h^C ≤ W ≤ C`, and `k
= h/(√W l) ≤ h^{1/5}`. -/
theorem TorusD.scales (hd : 2 ≤ d) (ρ : Pos d → ℝ) (ε r₀ : ℝ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∀ c₀ : ℝ, 0 < c₀ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (ℓ : ℝ) (f j : Pos d → ℝ), TorusD ρ ε r₀ δ A h ℓ f j → ∀ x,
      h ^ C ≤ len c₀ δ f j x ∧ len c₀ δ f j x ≤ C * c₀ * j x ∧ j x ≤ C * ℓ ∧
      h ^ C ≤ (f x / L0 d) ^ (2 / d : ℝ) ∧ (f x / L0 d) ^ (2 / d : ℝ) ≤ C ∧
      h / (√((f x / L0 d) ^ (2 / d : ℝ)) * len c₀ δ f j x) ≤ h ^ (1 / 5 : ℝ) := by
  refine ⟨1 / 100, by norm_num, fun δ hδ hδ1 A => ?_⟩
  have hL := B5.L0_pos d
  set a : ℝ := |A 0| + 1 with ha
  have ha0 : 0 < a := by positivity
  set α : ℝ := δ + 2 * d / (d + 1) with hα
  have hα0 : 0 < α := by positivity
  -- exponents and constants
  set e₂ : ℝ := (α + a * d) * (2 / d) with he₂
  have he₂0 : 0 ≤ e₂ := by positivity
  set b : ℝ := a * (a * (1 + d)) ^ d * L0 d with hb
  have hb0 : 0 < b := by positivity
  set w : ℝ := (a ^ (d + 1) / L0 d) ^ (2 / d : ℝ) with hw
  have hw0 : 0 < w := by positivity
  set C : ℝ := 1 + a ^ δ + a * (1 + d) + w + α * δ + e₂ with hC
  have haδ : 0 < a ^ δ := Real.rpow_pos_of_pos ha0 δ
  have had : 0 < a * (1 + d) := by positivity
  have hαδ : 0 < α * δ := by positivity
  refine ⟨C, by positivity, fun c₀ hc₀ => ?_⟩
  have hk0 : 0 < c₀ * (L0 d ^ (1 / d : ℝ))⁻¹ * a⁻¹ ^ (1 / d + δ : ℝ) := by positivity
  filter_upwards [B5.eventually_rpow_le (e := α * δ) (E := C) (c := c₀ * a⁻¹ * a⁻¹ ^ δ)
      (by linarith) (by positivity),
    B5.eventually_rpow_le (e := e₂) (E := C) (c := b⁻¹ ^ (2 / d : ℝ)) (by linarith)
      (by positivity),
    B5.eventually_rpow_le (B5.exponent_lt hd hδ hδ1) hk0, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with h H₁ H₂ H₃ hh hh1 ℓ f j T x
  replace hh : 0 < h := hh
  replace hh1 : h < 1 := hh1
  have hf := (T.pos x).1
  have hj := (T.pos x).2
  have hM := B5.Mt_pos T x
  have hMa : Mt f j x ≤ a := B5.Mt_le T x
  have hMh : a⁻¹ * h ^ α ≤ Mt f j x := by
    rw [inv_mul_le_iff₀ ha0]; exact B5.Mt_ge hh T x
  obtain ⟨hj1, hj2⟩ := B5.j_bounds T x
  have hj1' : a⁻¹ ≤ j x := (inv_le_iff_one_le_mul₀' ha0).2 hj1
  have hℓ := T.side
  have hpow : 0 < h ^ α := Real.rpow_pos_of_pos hh α
  -- bounds of a power of `M`
  have hMr (r : ℝ) (hr : 0 ≤ r) : a⁻¹ ^ r * h ^ (α * r) ≤ Mt f j x ^ r := by
    rw [Real.rpow_mul hh.le, ← Real.mul_rpow (by positivity) hpow.le]
    exact Real.rpow_le_rpow (by positivity) hMh hr
  have hfM : f x = Mt f j x / j x ^ d := by rw [Mt]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine H₁.trans ?_
    calc c₀ * a⁻¹ * a⁻¹ ^ δ * h ^ (α * δ) = c₀ * a⁻¹ * (a⁻¹ ^ δ * h ^ (α * δ)) := by ring
      _ ≤ c₀ * j x * Mt f j x ^ δ := by gcongr; exact hMr δ hδ.le
  · calc c₀ * j x * Mt f j x ^ δ ≤ c₀ * j x * a ^ δ := by gcongr
      _ = a ^ δ * c₀ * j x := by ring
      _ ≤ C * c₀ * j x := by gcongr; linarith
  · exact hj2.trans (by gcongr; linarith)
  · refine H₂.trans ?_
    rw [he₂, Real.rpow_mul hh.le, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hℓ2 : ℓ ≤ h ^ (-a) := T.side_le.trans
      (Real.rpow_le_rpow_of_exponent_ge hh hh1.le
        (by linarith [le_abs_self (A 0)]))
    have h1 : h ^ (α + a * d) = h ^ α * ((h ^ (-a)) ^ d)⁻¹ := by
      rw [Real.rpow_add hh, Real.rpow_mul hh.le, Real.rpow_natCast, Real.rpow_neg hh.le, inv_pow,
        inv_inv]
    calc b⁻¹ * h ^ (α + a * d) = a⁻¹ * h ^ α / (a * (1 + d) * h ^ (-a)) ^ d / L0 d := by
          rw [h1, hb, mul_pow (a * (1 + d))]
          have : 0 < h ^ (-a) := Real.rpow_pos_of_pos hh _
          field_simp
      _ ≤ Mt f j x / j x ^ d / L0 d := by
          gcongr
          exact hj2.trans (by gcongr)
      _ = f x / L0 d := by rw [← hfM]
  · refine (Real.rpow_le_rpow (z := (2 / d : ℝ)) (div_pos hf hL).le (?_ : _ ≤
      a ^ (d + 1) / L0 d) (by positivity)).trans (by linarith)
    gcongr
    calc f x = Mt f j x * (j x)⁻¹ ^ d := by rw [hfM, inv_pow, div_eq_mul_inv]
      _ ≤ a * a ^ d := by
          gcongr
          exact (inv_le_comm₀ hj ha0).2 hj1'
      _ = a ^ (d + 1) := by ring
  · rw [B5.sqrt_mul_len (by omega) T c₀ x, div_le_iff₀ (by positivity)]
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ c₀ * (L0 d ^ (1 / d : ℝ))⁻¹ * a⁻¹ ^ (1 / d + δ : ℝ) *
            h ^ (1 / 5 + α * (1 / d + δ) : ℝ) := H₃
      _ = h ^ (1 / 5 : ℝ) * (c₀ * (L0 d ^ (1 / d : ℝ))⁻¹ *
            (a⁻¹ ^ (1 / d + δ : ℝ) * h ^ (α * (1 / d + δ)))) := by
          rw [Real.rpow_add hh]; ring
      _ ≤ _ := by gcongr; exact hMr _ (by positivity)

end NextOrder.OneTheorem.Upper
