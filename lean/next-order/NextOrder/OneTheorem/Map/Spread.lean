module

public import NextOrder.OneTheorem.Map.RayIntegral
public import NextOrder.OneTheorem.Stub.E1

/-!
# The functions `τ`, `ζ`, `ϖ` (package E2, second part)

* `Sym S w f`: a family of functions `f_h`, with `⟨x⟩^n|D^n f_h(x)| ≤ C M₀^{-δ} w(h,x)` for all
  `(h,x) ∈ S`, all `n` and all `δ > 0`.  The constants do not depend on `(h,x)`.  These families are
  closed under products, sums, and composition with smooth functions of one variable.
* `Dat`: the hypotheses on `ρ`; `Small`: what is needed of a small `h`.  All estimates of this
  package hold for every `h` with `Small ρ r₀ C₃ h`, for all orders of the derivative at once.
* `g₁ = (1-τ)ρ` and `g₂ = (1-τ)ζ⟨x⟩^{-d}`, the two functions whose ray integrals define `ϖ`, with
  all derivatives (`decay₁`, `decay₂`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper.E2

variable {d : ℕ} {ρ : Pos d → ℝ}

/-! ## 1. Pointwise bounds for products and compositions -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_open_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {f : E → F} {x : E} (hf : ContDiffAt ℝ n f x) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ n f u := by
  obtain ⟨u, h1, h2, h3⟩ := ContDiffWithinAt.contDiffOn' (m := n) le_rfl
    (fun h => absurd h (by simp)) (contDiffWithinAt_univ.2 hf)
  exact ⟨u, h1, h2, by simpa using h3⟩

/-- Leibniz' rule with a length `j`. -/
theorem leibniz_at {n : ℕ} {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) {j A B : ℝ} (hj : 0 ≤ j)
    (hA : ∀ i ≤ n, j ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hB : ∀ i ≤ n, j ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    j ^ n * ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2 ^ n * (A * B) := by
  obtain ⟨u, u1, u2, u3⟩ := exists_open_contDiffOn hf
  obtain ⟨v, v1, v2, v3⟩ := exists_open_contDiffOn hg
  have ho := u1.inter v1
  have hx : x ∈ u ∩ v := ⟨u2, v2⟩
  have h1 := norm_iteratedFDerivWithin_mul_le (u3.mono inter_subset_left)
    (v3.mono inter_subset_right) ho.uniqueDiffOn hx (n := n) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at h1
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0 n.zero_le)
  calc _ ≤ j ^ n * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖ := by gcongr
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((j ^ i * ‖iteratedFDeriv ℝ i f x‖) *
        (j ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) g x‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have : j ^ n = j ^ i * j ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
        rw [this]; ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i hi') (hB _ (Nat.sub_le _ _))
          (by positivity) hA0) (by positivity)
    _ = 2 ^ n * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

/-- The chain rule for a function of one variable. -/
theorem comp_at {n : ℕ} {φ : ℝ → ℝ} {f : E → ℝ} {x : E} (hφ : ContDiffAt ℝ n φ (f x))
    (hf : ContDiffAt ℝ n f x) {B D : ℝ} (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i φ (f x)‖ ≤ B)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => φ (f y)) x‖ ≤ n.factorial * B * D ^ n := by
  obtain ⟨u, u1, u2, u3⟩ := exists_open_contDiffOn hf
  obtain ⟨v, v1, v2, v3⟩ := exists_open_contDiffOn hφ
  have ho : IsOpen (u ∩ f ⁻¹' v) := u3.continuousOn.isOpen_inter_preimage u1 v1
  have hx : x ∈ u ∩ f ⁻¹' v := ⟨u2, v2⟩
  have h1 := norm_iteratedFDerivWithin_comp_le v3 (u3.mono inter_subset_left) (n := n) le_rfl
    v1.uniqueDiffOn ho.uniqueDiffOn (fun y hy => hy.2) hx (C := B) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen _ v1 v2]; exact hB i hi)
    (fun i hi hi' => by rw [iteratedFDerivWithin_of_isOpen _ ho hx]; exact hD i hi hi')
  rw [iteratedFDerivWithin_of_isOpen _ ho hx] at h1
  exact h1

end Pointwise

/-! ## 2. The bracket, the cut `M₀` -/

theorem one_le_jb (x : Pos d) : 1 ≤ jb x := by
  rw [jb, Real.one_le_sqrt]; nlinarith [sq_nonneg ‖x‖]

theorem norm_le_jb (x : Pos d) : ‖x‖ ≤ jb x := Real.le_sqrt_of_sq_le (by linarith)

theorem jb_le_two (x : Pos d) (hx : 1 ≤ ‖x‖) : jb x ≤ 2 * ‖x‖ := by
  rw [jb, Real.sqrt_le_left (by positivity)]; nlinarith

theorem M0_pos {h : ℝ} (hh : 0 < h) : 0 < M0 d h := Real.rpow_pos_of_pos hh _

theorem M0_le_one {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : M0 d h ≤ 1 :=
  Real.rpow_le_one hh.le h1 (by positivity)

theorem one_le_M0 {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 ≤ M0 d h ^ (-δ) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (M0_pos hh) (M0_le_one hh h1) (by linarith)

theorem M0_mono {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    M0 d h ^ b ≤ M0 d h ^ a :=
  Real.rpow_le_rpow_of_exponent_ge (M0_pos hh) (M0_le_one hh h1) hab

/-! ## 3. Families of functions with bounds of all derivatives -/

/-- `⟨x⟩^n|D^n f_h(x)| ≤ C_{n,δ} M₀^{-δ} w(h,x)` for `(h,x) ∈ S`, all `n`, all `δ > 0`. -/
structure Sym (S : Set (ℝ × Pos d)) (w : ℝ → Pos d → ℝ) (f : ℝ → Pos d → ℝ) : Prop where
  small : ∀ h x, (h, x) ∈ S → 0 < h ∧ h ≤ 1
  nonneg : ∀ h x, (h, x) ∈ S → 0 ≤ w h x
  smooth : ∀ h x, (h, x) ∈ S → ContDiffAt ℝ ∞ (f h) x
  bd : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ h x, (h, x) ∈ S →
    jb x ^ n * ‖iteratedFDeriv ℝ n (f h) x‖ ≤ C * (M0 d h ^ (-δ) * w h x)

namespace Sym

variable {S : Set (ℝ × Pos d)} {w w₁ w₂ : ℝ → Pos d → ℝ} {f g : ℝ → Pos d → ℝ}

/-- The bounds for all orders `i ≤ n` with one constant. -/
theorem bdd (hf : Sym S w f) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i ≤ n, ∀ h x, (h, x) ∈ S →
      jb x ^ i * ‖iteratedFDeriv ℝ i (f h) x‖ ≤ C * (M0 d h ^ (-δ) * w h x) := by
  choose C C0 hC using fun i => hf.bd i δ hδ
  refine ⟨∑ i ∈ Finset.range (n + 1), C i, Finset.sum_nonneg fun i _ => C0 i,
    fun i hi h x hx => (hC i h x hx).trans ?_⟩
  have h1 := hf.nonneg h x hx
  have h2 := (M0_pos (d := d) (hf.small h x hx).1).le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Finset.single_le_sum (f := C) (fun i _ => C0 i)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

theorem mul (hf : Sym S w₁ f) (hg : Sym S w₂ g) :
    Sym S (fun h x => w₁ h x * w₂ h x) fun h y => f h y * g h y where
  small := hf.small
  nonneg := fun h x hx => mul_nonneg (hf.nonneg h x hx) (hg.nonneg h x hx)
  smooth := fun h x hx => (hf.smooth h x hx).mul (hg.smooth h x hx)
  bd := fun n δ hδ => by
    obtain ⟨A, A0, hA⟩ := hf.bdd n (half_pos hδ)
    obtain ⟨B, B0, hB⟩ := hg.bdd n (half_pos hδ)
    refine ⟨2 ^ n * (A * B), by positivity, fun h x hx => ?_⟩
    refine (leibniz_at ((hf.smooth h x hx).of_le (by exact_mod_cast le_top))
      ((hg.smooth h x hx).of_le (by exact_mod_cast le_top)) (jb_pos x).le
      (fun i hi => hA i hi h x hx) (fun i hi => hB i hi h x hx)).trans (le_of_eq ?_)
    have h1 : M0 d h ^ (-δ) = M0 d h ^ (-(δ / 2)) * M0 d h ^ (-(δ / 2)) := by
      rw [← Real.rpow_add (M0_pos (hf.small h x hx).1)]; ring_nf
    rw [h1]; ring

theorem add (hf : Sym S w f) (hg : Sym S w g) : Sym S w fun h y => f h y + g h y where
  small := hf.small
  nonneg := hf.nonneg
  smooth := fun h x hx => (hf.smooth h x hx).add (hg.smooth h x hx)
  bd := fun n δ hδ => by
    obtain ⟨A, A0, hA⟩ := hf.bd n δ hδ
    obtain ⟨B, B0, hB⟩ := hg.bd n δ hδ
    refine ⟨A + B, by positivity, fun h x hx => ?_⟩
    have e1 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := x) (f := f h) (g := g h)
      ((hf.smooth h x hx).of_le (by exact_mod_cast le_top))
      ((hg.smooth h x hx).of_le (by exact_mod_cast le_top))
    have e2 : (fun y => f h y + g h y) = f h + g h := rfl
    rw [e2, e1]
    calc _ ≤ jb x ^ n * (‖iteratedFDeriv ℝ n (f h) x‖ + ‖iteratedFDeriv ℝ n (g h) x‖) := by
          have := jb_pos x
          gcongr
          exact norm_add_le _ _
      _ ≤ _ := by linarith [hA h x hx, hB h x hx]

theorem mono (hf : Sym S w₁ f) (h0 : ∀ h x, (h, x) ∈ S → 0 ≤ w₂ h x) {K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ h x, (h, x) ∈ S → w₁ h x ≤ K * w₂ h x) : Sym S w₂ f where
  small := hf.small
  nonneg := h0
  smooth := hf.smooth
  bd := fun n δ hδ => by
    obtain ⟨A, A0, hA⟩ := hf.bd n δ hδ
    refine ⟨A * K, by positivity, fun h x hx => (hA h x hx).trans ?_⟩
    have h2 := (M0_pos (d := d) (hf.small h x hx).1).le
    calc _ ≤ A * (M0 d h ^ (-δ) * (K * w₂ h x)) := by
          gcongr
          exact h1 h x hx
      _ = _ := by ring

/-- It is enough to have the bounds for small `δ`. -/
theorem of_small (h1 : ∀ h x, (h, x) ∈ S → 0 < h ∧ h ≤ 1) (h2 : ∀ h x, (h, x) ∈ S → 0 ≤ w h x)
    (h3 : ∀ h x, (h, x) ∈ S → ContDiffAt ℝ ∞ (f h) x) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (h4 : ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₁ → ∃ C : ℝ, 0 ≤ C ∧ ∀ h x, (h, x) ∈ S →
      jb x ^ n * ‖iteratedFDeriv ℝ n (f h) x‖ ≤ C * (M0 d h ^ (-δ) * w h x)) : Sym S w f where
  small := h1
  nonneg := h2
  smooth := h3
  bd := fun n δ hδ => by
    obtain ⟨C, C0, hC⟩ := h4 n (min δ δ₁) (lt_min hδ hδ₁) (min_le_right _ _)
    refine ⟨C, C0, fun h x hx => (hC h x hx).trans ?_⟩
    have h5 := h2 h x hx
    have h6 := M0_mono (d := d) (h1 h x hx).1 (h1 h x hx).2 (neg_le_neg (min_le_left δ δ₁))
    gcongr

/-- **Composition with a function of one variable.** -/
theorem comp {u : ℝ → Pos d → ℝ} (hu : Sym S (fun _ _ => 1) u) {φ : ℝ → ℝ}
    (hφ : ∀ h x, (h, x) ∈ S → ContDiffAt ℝ ∞ φ (u h x))
    (hB : ∀ i : ℕ, ∃ B : ℝ, ∀ h x, (h, x) ∈ S → ‖iteratedFDeriv ℝ i φ (u h x)‖ ≤ B) :
    Sym S (fun _ _ => 1) fun h y => φ (u h y) where
  small := hu.small
  nonneg := hu.nonneg
  smooth := fun h x hx => (hφ h x hx).comp x (hu.smooth h x hx)
  bd := fun n δ hδ => by
    have hδ' : 0 < δ / (n + 1) := by positivity
    obtain ⟨A, A0, hA⟩ := hu.bdd n hδ'
    choose B hB using hB
    set K : ℝ := ∑ i ∈ Finset.range (n + 1), |B i| with hK
    have K0 : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
    refine ⟨n.factorial * K * (1 + A) ^ n, by positivity, fun h x hx => ?_⟩
    obtain ⟨hh, hh1⟩ := hu.small h x hx
    have hj := jb_pos x
    set m : ℝ := M0 d h ^ (-(δ / (n + 1))) with hm
    have hm1 : 1 ≤ m := one_le_M0 hh hh1 hδ'.le
    have h1 := comp_at (n := n) (B := K) (D := (1 + A) * m / jb x)
      ((hφ h x hx).of_le (by exact_mod_cast le_top))
      ((hu.smooth h x hx).of_le (by exact_mod_cast le_top))
      (fun i hi => ((hB i h x hx).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))) (fun i hi hi' => by
        have h2 := hA i hi' h x hx
        rw [mul_one] at h2
        rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
        refine h2.trans ?_
        have h3 : 1 ≤ (1 + A) * m := by nlinarith
        calc A * m ≤ (1 + A) * m := by nlinarith
          _ ≤ ((1 + A) * m) ^ i := le_self_pow₀ h3 (by omega))
    have h4 : m ^ n ≤ M0 d h ^ (-δ) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul (M0_pos hh).le]
      refine M0_mono hh hh1 ?_
      have : δ / (n + 1) * n ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    calc jb x ^ n * ‖iteratedFDeriv ℝ n (fun y => φ (u h y)) x‖
        ≤ jb x ^ n * (n.factorial * K * ((1 + A) * m / jb x) ^ n) := by gcongr
      _ = n.factorial * K * (1 + A) ^ n * m ^ n := by
          rw [div_pow, mul_pow]; field_simp
      _ ≤ n.factorial * K * (1 + A) ^ n * M0 d h ^ (-δ) := by gcongr
      _ = _ := by ring

/-- Restriction to a smaller set. -/
theorem subset (hf : Sym S w f) {S' : Set (ℝ × Pos d)} (h : S' ⊆ S) : Sym S' w f where
  small := fun a x hx => hf.small a x (h hx)
  nonneg := fun a x hx => hf.nonneg a x (h hx)
  smooth := fun a x hx => hf.smooth a x (h hx)
  bd := fun n δ hδ => by
    obtain ⟨C, C0, hC⟩ := hf.bd n δ hδ
    exact ⟨C, C0, fun a x hx => hC a x (h hx)⟩

/-- Smooth functions of one variable on a compact set of values. -/
theorem comp_smooth {u : ℝ → Pos d → ℝ} (hu : Sym S (fun _ _ => 1) u) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {a b : ℝ} (hab : ∀ h x, (h, x) ∈ S → u h x ∈ Icc a b) :
    Sym S (fun _ _ => 1) fun h y => φ (u h y) := by
  refine hu.comp (fun h x _ => hφ.contDiffAt) fun i => ?_
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hφ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  exact ⟨B, fun h x hx => hB _ (hab h x hx)⟩

/-- The inverse of a family that is bounded from below. -/
theorem inv {u : ℝ → Pos d → ℝ} (hu : Sym S (fun _ _ => 1) u) {c : ℝ} (hc : 0 < c)
    (h : ∀ a x, (a, x) ∈ S → c ≤ u a x) : Sym S (fun _ _ => 1) fun a y => (u a y)⁻¹ := by
  refine hu.comp (φ := Inv.inv) (fun a x hx => contDiffAt_inv ℝ (hc.trans_le (h a x hx)).ne')
    fun i => ⟨i.factorial * c⁻¹ ^ (i + 1), fun a x hx => ?_⟩
  have h1 := hc.trans_le (h a x hx)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
  have h2 : u a x ^ (-1 - i : ℤ) = (u a x)⁻¹ ^ (i + 1) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
  rw [h2, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  exact h a x hx

end Sym

/-! ## 4. The hypotheses; small `h` -/

/-- The hypotheses on the density: `ρ ∈ 𝒟`, with the constants of (R2). -/
structure Dat (ρ : Pos d → ℝ) (ε r₀ : ℝ) : Prop where
  hd : 1 ≤ d
  cls : ClassD ρ
  heps : 0 < ε
  hr : 1 ≤ r₀
  decay : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x

/-- What is used of a small `h`: the ball `|x| ≤ r₀` lies in the interior of `Ω`, and `{M_ρ ≥
M₀/4}` lies in the ball of radius `ℓ/8`, `ℓ = h^{-C₃}`. -/
structure Small (ρ : Pos d → ℝ) (r₀ C₃ h : ℝ) : Prop where
  C₃_pos : 0 < C₃
  pos : 0 < h
  le_one : h ≤ 1
  ball : ∀ x, ‖x‖ ≤ r₀ → M0 d h < Mr ρ x
  far : ∀ x, M0 d h / 4 ≤ Mr ρ x → ‖x‖ ≤ h ^ (-C₃) / 8

variable {ε r₀ C₃ h : ℝ}

theorem exists_dat (hd : 1 ≤ d) (hρ : ClassD ρ) : ∃ ε r₀, Dat ρ ε r₀ := by
  obtain ⟨ε, r₀, h1, -, h2, h3⟩ := hρ.decay
  exact ⟨ε, r₀, hd, hρ, h1, h2, h3⟩

theorem Dat.bounds (D : Dat ρ ε r₀) : ∃ C : ℝ, 0 < C ∧ ∀ x, 0 < Mr ρ x ∧
    Mr ρ x ≤ C * jb x ^ (-ε) := by
  obtain ⟨C, h1, h2⟩ := Mr_bounds D.cls D.heps D.hr D.decay
  exact ⟨C, h1, fun x => ⟨(h2 x).1, (h2 x).2.2.1⟩⟩

theorem Dat.Mr_pos (D : Dat ρ ε r₀) (x : Pos d) : 0 < Mr ρ x :=
  mul_pos (pow_pos (jb_pos x) _) (D.cls.pos x)

/-- **All small `h` are good**, for every exponent `C₃ ≥ C₀`. -/
theorem Dat.eventually_small (D : Dat ρ ε r₀) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₃, C₀ ≤ C₃ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, Small ρ r₀ C₃ h := by
  obtain ⟨C, C0, hC⟩ := D.bounds
  have hε := D.heps
  set a : ℝ := 2 * d / (d + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  set K : ℝ := (4 * C) ^ (1 / ε) with hK
  have K0 : 0 < K := by positivity
  refine ⟨a / ε + 1, by positivity, fun C₃ hC₃ => ?_⟩
  have e1 : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, ‖x‖ ≤ r₀ → M0 d h < Mr ρ x := by
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : Pos d) r₀).exists_isMinOn
      ⟨0, by simpa using zero_le_one.trans D.hr⟩ (cont_Mr D.cls.smooth.continuous).continuousOn
    filter_upwards [(M0_tendsto D.hd).eventually (gt_mem_nhds (D.Mr_pos x₀))] with h hh x hx
    exact hh.trans_le (hx₀ (by simpa using hx))
  have e2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min 1 (8 * K)⁻¹ :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with h h1 h2 h3
  have h3 : 0 < h := h3
  have hh1 : h ≤ 1 := (h2.trans_le (min_le_left _ _)).le
  refine ⟨lt_of_lt_of_le (by positivity) hC₃, h3, hh1, h1, fun x hx => ?_⟩
  have h4 : jb x ^ ε ≤ 4 * C * h ^ (-a) := by
    have h5 := hx.trans (hC x).2
    have h6 : 0 < jb x ^ ε := Real.rpow_pos_of_pos (jb_pos x) _
    rw [Real.rpow_neg (jb_pos x).le, ← div_eq_mul_inv, le_div_iff₀ h6] at h5
    rw [Real.rpow_neg h3.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h3 _)]
    have : M0 d h = h ^ a := rfl
    rw [← this]; linarith
  have h7 : jb x ≤ K * h ^ (-(a / ε)) := by
    have h8 := Real.rpow_le_rpow (by have := jb_pos x; positivity) h4 (one_div_pos.2 hε).le
    rw [← Real.rpow_mul (jb_pos x).le, mul_one_div_cancel hε.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h3.le] at h8
    convert h8 using 3
    ring
  have h9 : K ≤ h⁻¹ / 8 := by
    have h10 := (h2.trans_le (min_le_right _ _)).le
    rw [le_inv_comm₀ h3 (by positivity)] at h10
    linarith
  calc ‖x‖ ≤ jb x := norm_le_jb x
    _ ≤ K * h ^ (-(a / ε)) := h7
    _ ≤ h⁻¹ / 8 * h ^ (-(a / ε)) := by gcongr
    _ = h ^ (-(a / ε + 1)) / 8 := by
        rw [neg_add, Real.rpow_add h3, Real.rpow_neg_one]; ring
    _ ≤ h ^ (-C₃) / 8 := by
        have := Real.rpow_le_rpow_of_exponent_ge h3 hh1 (neg_le_neg hC₃)
        gcongr

namespace Small

theorem M0_pos (s : Small ρ r₀ C₃ h) : 0 < M0 d h := E2.M0_pos s.pos

theorem M0_le_one (s : Small ρ r₀ C₃ h) : M0 d h ≤ 1 := E2.M0_le_one s.pos s.le_one

theorem side_pos (s : Small ρ r₀ C₃ h) : 0 < h ^ (-C₃) := Real.rpow_pos_of_pos s.pos _

theorem one_le_side (s : Small ρ r₀ C₃ h) : 1 ≤ h ^ (-C₃) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos s.pos s.le_one (by linarith [s.C₃_pos])

/-- Outside the interior of `Ω` we have `|x| > r₀`. -/
theorem norm_gt (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : Mr ρ x ≤ M0 d h) : r₀ < ‖x‖ := by
  by_contra h1
  exact absurd (s.ball x (not_lt.1 h1)) (not_lt.2 hx)

/-- Beyond `ℓ/8` we have `M_ρ < M₀/4`. -/
theorem lt_of_far (s : Small ρ r₀ C₃ h) {x : Pos d} (hx : h ^ (-C₃) / 8 < ‖x‖) :
    Mr ρ x < M0 d h / 4 := by
  by_contra h1
  exact absurd (s.far x (not_lt.1 h1)) (not_le.2 hx)

/-- `ℓ^η = M₀^{-δ}` for a suitable `η > 0`. -/
theorem side_rpow (s : Small ρ r₀ C₃ h) (δ : ℝ) :
    (h ^ (-C₃)) ^ (2 * d / (d + 1) * δ / C₃) = M0 d h ^ (-δ) := by
  rw [← Real.rpow_mul s.pos.le, M0, ← Real.rpow_mul s.pos.le]
  congr 1
  have := s.C₃_pos
  field_simp

end Small

/-! ## 5. The functions `τ` and `ζ` -/

theorem contDiff_Mr (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (Mr ρ) := by
  have h1 := (jb_deriv d (d : ℝ)).1
  simp only [Real.rpow_natCast] at h1
  exact h1.mul hρ

theorem contDiff_tauC (hρ : ContDiff ℝ ∞ ρ) (h : ℝ) : ContDiff ℝ ∞ (tauC ρ h) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_Mr hρ).div_const _)).sub contDiff_const)

theorem tauC_nonneg (ρ : Pos d → ℝ) (h : ℝ) (x : Pos d) : 0 ≤ tauC ρ h x :=
  Real.smoothTransition.nonneg _

theorem tauC_le_one (ρ : Pos d → ℝ) (h : ℝ) (x : Pos d) : tauC ρ h x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem tauC_eq_one (h0 : 0 < M0 d h) {x : Pos d} (hx : M0 d h ≤ Mr ρ x) : tauC ρ h x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := (one_le_div h0).2 hx
  linarith

theorem tauC_eq_zero (h0 : 0 < M0 d h) {x : Pos d} (hx : Mr ρ x ≤ M0 d h / 2) :
    tauC ρ h x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : Mr ρ x / M0 d h ≤ 1 / 2 := by rw [div_le_iff₀ h0]; linarith
  linarith

/-- The cut-off function of one variable. -/
theorem contDiff_cut : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (10 - 16 * |t|) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 : (fun t : ℝ => Real.smoothTransition (10 - 16 * |t|)) =ᶠ[𝓝 0] fun _ => 1 := by
      have : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 2 :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
      filter_upwards [this] with t ht
      exact Real.smoothTransition.one_of_one_le (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · exact Real.smoothTransition.contDiffAt.comp t
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_abs ht)))

theorem zetC_scale {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Pos d) : zetC ℓ x = zetC 1 (ℓ⁻¹ • x) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hℓ]
  congr 2
  field_simp

theorem contDiff_zetC_one : ContDiff ℝ ∞ (zetC (d := d) 1) := by
  unfold zetC
  simp only [div_one]
  refine contDiff_prod fun i _ => contDiff_cut.comp ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_zetC {ℓ : ℝ} (hℓ : 0 < ℓ) : ContDiff ℝ ∞ (zetC (d := d) ℓ) := by
  have : zetC (d := d) ℓ = fun x => zetC 1 (ℓ⁻¹ • x) := funext fun x => zetC_scale hℓ x
  rw [this]
  exact contDiff_zetC_one.comp (contDiff_const_smul _)

theorem zetC_nonneg (ℓ : ℝ) (x : Pos d) : 0 ≤ zetC ℓ x :=
  Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

theorem zetC_le_one (ℓ : ℝ) (x : Pos d) : zetC ℓ x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    fun _ _ => Real.smoothTransition.le_one _

theorem zetC_pos_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Pos d) : 0 < zetC ℓ x ↔ ∀ i, |x i| < 5 / 8 * ℓ := by
  have h1 : ∀ i, 0 < 10 - 16 * |x i| / ℓ ↔ |x i| < 5 / 8 * ℓ := fun i => by
    rw [sub_pos, div_lt_iff₀ hℓ]; constructor <;> intro h <;> linarith
  constructor
  · intro h i
    by_contra h2
    rw [← h1, not_lt] at h2
    exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos h2))
  · exact fun h => Finset.prod_pos fun i _ => Real.smoothTransition.pos_of_pos ((h1 i).2 (h i))

theorem zetC_eq_one {ℓ : ℝ} (hℓ : 0 < ℓ) {x : Pos d} (h : ∀ i, |x i| ≤ 9 / 16 * ℓ) :
    zetC ℓ x = 1 := by
  refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ?_
  have : 16 * |x i| / ℓ ≤ 9 := by rw [div_le_iff₀ hℓ]; linarith [h i]
  linarith

theorem abs_apply_le (x : Pos d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- `ζ = 0` for `|x| ≥ dℓ`. -/
theorem zetC_eq_zero {ℓ : ℝ} (hd : 1 ≤ d) (hℓ : 0 < ℓ) {x : Pos d} (h : d * ℓ ≤ ‖x‖) :
    zetC ℓ x = 0 := by
  by_contra h1
  have h2 := (zetC_pos_iff hℓ x).1 (lt_of_le_of_ne (zetC_nonneg ℓ x) (Ne.symm h1))
  have h3 : ‖x‖ ≤ ∑ _i : Fin d, 5 / 8 * ℓ :=
    (norm_le_sum x).trans (Finset.sum_le_sum fun i _ => (h2 i).le)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- `|x|^n|D^nζ(x)| ≤ C_n`, uniformly in the side `ℓ`. -/
theorem zetC_deriv (hd : 1 ≤ d) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℝ, 0 < ℓ → ∀ x : Pos d,
    ‖x‖ ^ n * ‖iteratedFDeriv ℝ n (zetC ℓ) x‖ ≤ C := by
  have h1 : HasCompactSupport (zetC (d := d) 1) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (d : ℝ)) ?_
    intro x hx
    by_contra h2
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h2
    exact hx (zetC_eq_zero hd one_pos (by rw [mul_one]; exact h2.le))
  have hs : ContDiff ℝ n (zetC (d := d) 1) := contDiff_zetC_one.of_le (by exact_mod_cast le_top)
  have hc : Continuous (iteratedFDeriv ℝ n (zetC (d := d) 1)) :=
    hs.continuous_iteratedFDeriv le_rfl
  obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support
    (f := fun y : Pos d => ‖y‖ ^ n * ‖iteratedFDeriv ℝ n (zetC 1) y‖)
    ((continuous_norm.pow n).mul hc.norm) ((h1.iteratedFDeriv n).norm.mul_left)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun ℓ hℓ x => ?_⟩
  have h2 : zetC (d := d) ℓ = fun x => zetC 1 (ℓ⁻¹ • x) := funext fun x => zetC_scale hℓ x
  have h4 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) ℓ⁻¹ hs) x
  have h3 := (le_abs_self _).trans (hC (ℓ⁻¹ • x))
  rw [h2, h4]
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_pos.2 hℓ).le] at h3
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (inv_pos.2 hℓ).le]
  linarith

theorem jbd_eq : (fun x : Pos d => (jb x ^ d)⁻¹) = fun x => jb x ^ (-d : ℝ) :=
  funext fun x => by rw [Real.rpow_neg (jb_pos x).le, Real.rpow_natCast]

theorem contDiff_jbd : ContDiff ℝ ∞ fun x : Pos d => (jb x ^ d)⁻¹ := by
  rw [jbd_eq]
  exact (jb_deriv d (-d : ℝ)).1

/-! ## 6. The factors as families on the region `M_ρ ≤ M₀` -/

/-- The pairs `(h,x)` with `h` small and `M_ρ(x) ≤ M₀`. -/
def outS (ρ : Pos d → ℝ) (r₀ C₃ : ℝ) : Set (ℝ × Pos d) :=
  {p | Small ρ r₀ C₃ p.1 ∧ Mr ρ p.2 ≤ M0 d p.1}

theorem outS_small {h : ℝ} {x : Pos d} (hx : (h, x) ∈ outS ρ r₀ C₃) : 0 < h ∧ h ≤ 1 :=
  ⟨hx.1.pos, hx.1.le_one⟩

theorem rho_eq (ρ : Pos d → ℝ) (x : Pos d) : ρ x = Mr ρ x * (jb x ^ d)⁻¹ := by
  have := pow_pos (jb_pos x) d
  rw [Mr]; field_simp

theorem Dat.rho_deriv (D : Dat ρ ε r₀) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    jb x ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ C * (Mr ρ x ^ (1 - δ) * (jb x ^ d)⁻¹) := by
  obtain ⟨C, C0, hC⟩ := Mr_deriv D.cls n hδ
  refine ⟨C, C0, fun x => ((hC x).1).trans (le_of_eq ?_)⟩
  rw [sub_eq_neg_add, Real.rpow_add (D.Mr_pos x), Real.rpow_one, mul_assoc, mul_assoc]
  congr 2
  exact rho_eq ρ x

variable (C₃) in
theorem Dat.sym_rho (D : Dat ρ ε r₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    Sym (outS ρ r₀ C₃) (fun _ x => Mr ρ x ^ (1 - δ₀) * (jb x ^ d)⁻¹) fun _ => ρ where
  small := fun _ _ => outS_small
  nonneg := fun _ x _ => by
    have := D.Mr_pos x
    have := jb_pos x
    positivity
  smooth := fun _ _ _ => D.cls.smooth.contDiffAt
  bd := fun n δ hδ => by
    obtain ⟨C, C0, hC⟩ := D.rho_deriv n hδ₀
    refine ⟨C, C0, fun h x hx => (hC x).trans ?_⟩
    have h1 := D.Mr_pos x
    have h2 := jb_pos x
    have h3 := one_le_M0 (d := d) hx.1.pos hx.1.le_one hδ.le
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h3) C0

variable (C₃) in
theorem Dat.sym_rho' (D : Dat ρ ε r₀) :
    Sym (outS ρ r₀ C₃) (fun h x => M0 d h * (jb x ^ d)⁻¹) fun _ => ρ := by
  refine .of_small (fun _ _ => outS_small) (fun h x hx => ?_)
    (fun _ _ _ => D.cls.smooth.contDiffAt) one_pos fun n δ hδ hδ1 => ?_
  · have := jb_pos x
    have := hx.1.M0_pos
    positivity
  · obtain ⟨C, C0, hC⟩ := D.rho_deriv n hδ
    refine ⟨C, C0, fun h x hx => (hC x).trans ?_⟩
    have h1 := D.Mr_pos x
    have h2 := jb_pos x
    have h3 := hx.1.M0_pos
    rw [← mul_assoc (M0 d h ^ (-δ)), ← Real.rpow_add_one h3.ne', neg_add_eq_sub]
    have := Real.rpow_le_rpow h1.le hx.2 (sub_nonneg.2 hδ1)
    gcongr

variable (C₃) in
theorem Dat.sym_ratio (D : Dat ρ ε r₀) :
    Sym (outS ρ r₀ C₃) (fun _ _ => 1) fun h x => Mr ρ x / M0 d h := by
  refine .of_small (fun _ _ => outS_small) (fun h x hx => zero_le_one)
    (fun _ _ _ => ((contDiff_Mr D.cls.smooth).div_const _).contDiffAt) one_pos fun n δ hδ hδ1 => ?_
  obtain ⟨C, C0, hC⟩ := Mr_deriv D.cls n hδ
  refine ⟨C, C0, fun h x hx => ?_⟩
  have h1 := D.Mr_pos x
  have h2 := jb_pos x
  have h3 := hx.1.M0_pos
  have h4 : ContDiffAt ℝ n (Mr ρ) x :=
    (contDiff_Mr D.cls.smooth).contDiffAt.of_le (by exact_mod_cast le_top)
  have h5 := iteratedFDeriv_const_smul_apply' (a := (M0 d h)⁻¹) h4
  have h6 : (fun x => Mr ρ x / M0 d h) = fun x => (M0 d h)⁻¹ • Mr ρ x := by
    funext y; rw [smul_eq_mul, div_eq_inv_mul]
  rw [h6, h5, norm_smul, Real.norm_of_nonneg (by positivity), mul_one, mul_left_comm]
  calc (M0 d h)⁻¹ * (jb x ^ n * ‖iteratedFDeriv ℝ n (Mr ρ) x‖)
      ≤ (M0 d h)⁻¹ * (C * M0 d h ^ (1 - δ)) := by
        have := Real.rpow_le_rpow h1.le hx.2 (sub_nonneg.2 hδ1)
        exact mul_le_mul_of_nonneg_left ((hC x).2.trans (mul_le_mul_of_nonneg_left this C0))
          (by positivity)
    _ = _ := by
        rw [sub_eq_neg_add, Real.rpow_add h3, Real.rpow_one]; field_simp

theorem Dat.ratio_mem (D : Dat ρ ε r₀) (h : ℝ) (x : Pos d) (hx : (h, x) ∈ outS ρ r₀ C₃) :
    Mr ρ x / M0 d h ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (D.Mr_pos x).le hx.1.M0_pos.le, (div_le_one hx.1.M0_pos).2 hx.2⟩

variable (C₃) in
theorem Dat.sym_tau (D : Dat ρ ε r₀) : Sym (outS ρ r₀ C₃) (fun _ _ => 1) (tauC ρ) :=
  (D.sym_ratio C₃).comp_smooth (φ := fun t => Real.smoothTransition (2 * t - 1))
    (Real.smoothTransition.contDiff.comp (by fun_prop)) D.ratio_mem

variable (C₃) in
theorem Dat.sym_tau' (D : Dat ρ ε r₀) :
    Sym (outS ρ r₀ C₃) (fun _ _ => 1) fun h y => 1 - tauC ρ h y :=
  (D.sym_ratio C₃).comp_smooth (φ := fun t => 1 - Real.smoothTransition (2 * t - 1))
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))) D.ratio_mem

theorem Dat.one_lt (D : Dat ρ ε r₀) {h : ℝ} (s : Small ρ r₀ C₃ h) {x : Pos d}
    (hx : Mr ρ x ≤ M0 d h) : 1 < ‖x‖ := D.hr.trans_lt (s.norm_gt hx)

variable (C₃) in
theorem Dat.sym_zet (D : Dat ρ ε r₀) :
    Sym (outS ρ r₀ C₃) (fun _ _ => 1) fun h => zetC (h ^ (-C₃)) where
  small := fun _ _ => outS_small
  nonneg := fun _ _ _ => zero_le_one
  smooth := fun _ _ hx => (contDiff_zetC hx.1.side_pos).contDiffAt
  bd := fun n δ hδ => by
    obtain ⟨C, C0, hC⟩ := zetC_deriv (d := d) D.hd n
    refine ⟨2 ^ n * C, by positivity, fun h x hx => ?_⟩
    have h1 := jb_le_two x (D.one_lt hx.1 hx.2).le
    have h2 := jb_pos x
    calc _ ≤ (2 * ‖x‖) ^ n * ‖iteratedFDeriv ℝ n (zetC (h ^ (-C₃))) x‖ := by gcongr
      _ = 2 ^ n * (‖x‖ ^ n * ‖iteratedFDeriv ℝ n (zetC (h ^ (-C₃))) x‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ 2 ^ n * (C * 1) := by
          rw [mul_one]
          gcongr
          exact hC _ hx.1.side_pos x
      _ ≤ 2 ^ n * (C * M0 d h ^ (-δ)) := by
          have := one_le_M0 (d := d) hx.1.pos hx.1.le_one hδ.le
          gcongr
      _ = _ := by ring

variable (ρ r₀ C₃) in
theorem sym_jbd : Sym (outS ρ r₀ C₃) (fun _ x => (jb x ^ d)⁻¹) fun _ x => (jb x ^ d)⁻¹ where
  small := fun _ _ => outS_small
  nonneg := fun _ x _ => by have := jb_pos x; positivity
  smooth := fun _ _ _ => contDiff_jbd.contDiffAt
  bd := fun n δ hδ => by
    obtain ⟨C, C0, hC⟩ := (jb_deriv d (-d : ℝ)).2 n
    refine ⟨C, C0, fun h x hx => ?_⟩
    have h2 := jb_pos x
    have h3 := one_le_M0 (d := d) hx.1.pos hx.1.le_one hδ.le
    rw [jbd_eq]
    have h4 : (jb x ^ d)⁻¹ = jb x ^ (-d : ℝ) := congrFun jbd_eq x
    calc _ ≤ jb x ^ n * (C * jb x ^ (-d - n : ℝ)) := by gcongr; exact hC x
      _ = C * jb x ^ (-d : ℝ) := by
          rw [Real.rpow_sub h2, Real.rpow_natCast]; field_simp
      _ ≤ _ := by
          rw [h4]
          gcongr
          exact le_mul_of_one_le_left (by positivity) h3

/-! ## 7. The two functions under the ray integrals of `ϖ` -/

/-- `(1-τ)ρ`. -/
noncomputable def g₁ (ρ : Pos d → ℝ) (h : ℝ) (y : Pos d) : ℝ := (1 - tauC ρ h y) * ρ y

/-- `(1-τ)ζ⟨x⟩^{-d}`. -/
noncomputable def g₂ (ρ : Pos d → ℝ) (h ℓ : ℝ) (y : Pos d) : ℝ :=
  (1 - tauC ρ h y) * zetC ℓ y * (jb y ^ d)⁻¹

theorem vpi_eq (ρ : Pos d → ℝ) (h ℓ : ℝ) (x : Pos d) :
    vpi ρ h ℓ x = rayInt (g₁ ρ h) x / rayInt (g₂ ρ h ℓ) x := rfl

theorem contDiff_g₁ (hρ : ContDiff ℝ ∞ ρ) (h : ℝ) : ContDiff ℝ ∞ (g₁ ρ h) :=
  (contDiff_const.sub (contDiff_tauC hρ h)).mul hρ

theorem contDiff_g₂ (hρ : ContDiff ℝ ∞ ρ) (h : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (g₂ ρ h ℓ) :=
  ((contDiff_const.sub (contDiff_tauC hρ h)).mul (contDiff_zetC hℓ)).mul contDiff_jbd

theorem g₁_eq_zero (h0 : 0 < M0 d h) {x : Pos d} (hx : M0 d h ≤ Mr ρ x) : g₁ ρ h x = 0 := by
  rw [g₁, tauC_eq_one h0 hx, sub_self, zero_mul]

theorem g₂_eq_zero (h0 : 0 < M0 d h) (ℓ : ℝ) {x : Pos d} (hx : M0 d h ≤ Mr ρ x) :
    g₂ ρ h ℓ x = 0 := by
  rw [g₂, tauC_eq_one h0 hx, sub_self, zero_mul, zero_mul]

theorem iteratedFDeriv_eq_zero_of_eventually {g : Pos d → ℝ} {x : Pos d}
    (h : ∀ᶠ y in 𝓝 x, g y = 0) (n : ℕ) : iteratedFDeriv ℝ n g x = 0 := by
  have h1 : g =ᶠ[𝓝 x] fun _ => 0 := h
  rw [(h1.iteratedFDeriv ℝ n).eq_of_nhds]
  exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (n := n)) x

theorem Dat.eventually_gt (D : Dat ρ ε r₀) {x : Pos d} (hx : M0 d h < Mr ρ x) :
    ∀ᶠ y in 𝓝 x, M0 d h ≤ Mr ρ y :=
  ((contDiff_Mr D.cls.smooth).continuous.continuousAt.eventually_const_lt hx).mono
    fun _ hy => le_of_lt hy

/-- **All derivatives of `(1-τ)ρ`**: `|y|^{d+n}|D^n((1-τ)ρ)(y)| ≤ C M₀^{1-δ}|y|^{-η}`. -/
theorem Dat.decay₁ (D : Dat ρ ε r₀) (C₃ : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C η : ℝ,
    0 ≤ C ∧ 0 < η ∧ ∀ h, Small ρ r₀ C₃ h → ∀ y, 1 ≤ ‖y‖ →
      ‖y‖ ^ (d + n) * ‖iteratedFDeriv ℝ n (g₁ ρ h) y‖ ≤ C * M0 d h ^ (1 - δ) * ‖y‖ ^ (-η) := by
  set a : ℝ := min δ 1 / 4 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : 3 * a ≤ δ := by have := min_le_left δ 1; linarith
  have ha2 : 2 * a ≤ 1 := by have := min_le_right δ 1; linarith
  obtain ⟨C, C0, hC⟩ := ((D.sym_tau' C₃).mul (D.sym_rho C₃ ha0)).bd n a ha0
  obtain ⟨B, B0, hB⟩ := D.bounds
  refine ⟨C * B ^ a, ε * a, by positivity, mul_pos D.heps ha0, fun h s y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := by linarith
  have h0 := s.M0_pos
  rcases lt_or_ge (M0 d h) (Mr ρ y) with h1 | h1
  · rw [iteratedFDeriv_eq_zero_of_eventually
      ((D.eventually_gt h1).mono fun z hz => g₁_eq_zero h0 hz), norm_zero, mul_zero]
    positivity
  have hM := D.Mr_pos y
  have hj := jb_pos y
  have h2 : Mr ρ y ^ (1 - a) ≤ M0 d h ^ (1 - 2 * a) * (B ^ a * ‖y‖ ^ (-(ε * a))) := by
    have e1 : 1 - a = (1 - 2 * a) + a := by ring
    rw [e1, Real.rpow_add hM]
    refine mul_le_mul (Real.rpow_le_rpow hM.le h1 (by linarith)) ?_ (by positivity) (by positivity)
    calc Mr ρ y ^ a ≤ (B * jb y ^ (-ε)) ^ a := Real.rpow_le_rpow hM.le (hB y).2 ha0.le
      _ ≤ (B * ‖y‖ ^ (-ε)) ^ a := by
          have := Real.rpow_le_rpow_of_nonpos hy0 (norm_le_jb y) (neg_nonpos.2 D.heps.le)
          gcongr
      _ = _ := by
          rw [Real.mul_rpow B0.le (by positivity), ← Real.rpow_mul hy0.le]; ring_nf
  have h3 := hC h y ⟨s, h1⟩
  have h4 : ‖y‖ ^ (d + n) ≤ jb y ^ d * jb y ^ n := by
    rw [← pow_add]; exact pow_le_pow_left₀ hy0.le (norm_le_jb y) _
  calc ‖y‖ ^ (d + n) * ‖iteratedFDeriv ℝ n (g₁ ρ h) y‖
      ≤ jb y ^ d * (jb y ^ n * ‖iteratedFDeriv ℝ n (g₁ ρ h) y‖) := by
        rw [← mul_assoc]; gcongr
    _ ≤ jb y ^ d * (C * (M0 d h ^ (-a) * (1 * (Mr ρ y ^ (1 - a) * (jb y ^ d)⁻¹)))) := by
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * (M0 d h ^ (-a) * Mr ρ y ^ (1 - a)) := by field_simp
    _ ≤ C * (M0 d h ^ (-a) * (M0 d h ^ (1 - 2 * a) * (B ^ a * ‖y‖ ^ (-(ε * a))))) := by gcongr
    _ = C * B ^ a * M0 d h ^ (1 - 3 * a) * ‖y‖ ^ (-(ε * a)) := by
        have : 1 - 3 * a = -a + (1 - 2 * a) := by ring
        rw [this, Real.rpow_add h0]; ring
    _ ≤ _ := by
        have := M0_mono (d := d) s.pos s.le_one (show 1 - δ ≤ 1 - 3 * a by linarith)
        gcongr

/-- **All derivatives of `(1-τ)ζ⟨x⟩^{-d}`**: `|y|^{d+n}|D^n g₂(y)| ≤ C M₀^{-δ}|y|^{-η}`.  The
constants depend on `C₃`. -/
theorem Dat.decay₂ (D : Dat ρ ε r₀) (hC₃ : 0 < C₃) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C η : ℝ,
    0 ≤ C ∧ 0 < η ∧ ∀ h, Small ρ r₀ C₃ h → ∀ y, 1 ≤ ‖y‖ →
      ‖y‖ ^ (d + n) * ‖iteratedFDeriv ℝ n (g₂ ρ h (h ^ (-C₃))) y‖ ≤
        C * M0 d h ^ (-δ) * ‖y‖ ^ (-η) := by
  obtain ⟨C, C0, hC⟩ :=
    (((D.sym_tau' C₃).mul (D.sym_zet C₃)).mul (sym_jbd ρ r₀ C₃)).bd n _ (half_pos hδ)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast D.hd
  set η : ℝ := 2 * d / (d + 1) * (δ / 2) / C₃ with hη
  have η0 : 0 < η := by positivity
  refine ⟨C * (d : ℝ) ^ η, η, by positivity, η0, fun h s y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := by linarith
  have h0 := s.M0_pos
  have hℓ := s.side_pos
  rcases lt_or_ge (M0 d h) (Mr ρ y) with h1 | h1
  · rw [iteratedFDeriv_eq_zero_of_eventually
      ((D.eventually_gt h1).mono fun z hz => g₂_eq_zero h0 _ hz), norm_zero, mul_zero]
    positivity
  rcases lt_or_ge (d * h ^ (-C₃)) ‖y‖ with h2 | h2
  · rw [iteratedFDeriv_eq_zero_of_eventually, norm_zero, mul_zero]
    · positivity
    · filter_upwards [continuous_norm.continuousAt.eventually_const_lt h2] with z hz
      rw [g₂, zetC_eq_zero D.hd hℓ hz.le, mul_zero, zero_mul]
  have hj := jb_pos y
  have h4 : ‖y‖ ^ (d + n) ≤ jb y ^ d * jb y ^ n := by
    rw [← pow_add]; exact pow_le_pow_left₀ hy0.le (norm_le_jb y) _
  have h5 : 1 ≤ (d : ℝ) ^ η * M0 d h ^ (-(δ / 2)) * ‖y‖ ^ (-η) := by
    rw [← s.side_rpow (δ / 2), ← hη, ← Real.mul_rpow (by positivity) hℓ.le, Real.rpow_neg hy0.le,
      ← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hy0.le h2 η0.le
  calc ‖y‖ ^ (d + n) * ‖iteratedFDeriv ℝ n (g₂ ρ h (h ^ (-C₃))) y‖
      ≤ jb y ^ d * (jb y ^ n * ‖iteratedFDeriv ℝ n (g₂ ρ h (h ^ (-C₃))) y‖) := by
        rw [← mul_assoc]; gcongr
    _ ≤ jb y ^ d * (C * (M0 d h ^ (-(δ / 2)) * (1 * 1 * (jb y ^ d)⁻¹))) := by
        exact mul_le_mul_of_nonneg_left (hC h y ⟨s, h1⟩) (by positivity)
    _ = C * M0 d h ^ (-(δ / 2)) * 1 := by field_simp
    _ ≤ C * M0 d h ^ (-(δ / 2)) * ((d : ℝ) ^ η * M0 d h ^ (-(δ / 2)) * ‖y‖ ^ (-η)) := by gcongr
    _ = _ := by
        have : -δ = -(δ / 2) + -(δ / 2) := by ring
        rw [this, Real.rpow_add h0]; ring

theorem Dat.ball_zero (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) {y : Pos d} (hy : ‖y‖ < 1) :
    M0 d h ≤ Mr ρ y := (s.ball y (hy.le.trans D.hr)).le

theorem Dat.good₁ (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) : RayGood (d - 1) (g₁ ρ h) where
  smooth := contDiff_g₁ D.cls.smooth h
  zero := fun _ hy => g₁_eq_zero s.M0_pos (D.ball_zero s hy)
  decay := fun n => by
    obtain ⟨C, η, -, h1, h2⟩ := D.decay₁ C₃ n one_pos
    refine ⟨C * M0 d h ^ (1 - 1 : ℝ), η, h1, fun y hy => ?_⟩
    rw [Nat.sub_add_cancel D.hd]
    exact h2 h s y hy

theorem Dat.good₂ (D : Dat ρ ε r₀) (s : Small ρ r₀ C₃ h) :
    RayGood (d - 1) (g₂ ρ h (h ^ (-C₃))) where
  smooth := contDiff_g₂ D.cls.smooth h s.side_pos
  zero := fun _ hy => g₂_eq_zero s.M0_pos _ (D.ball_zero s hy)
  decay := fun n => by
    obtain ⟨C, η, -, h1, h2⟩ := D.decay₂ s.C₃_pos n one_pos
    refine ⟨C * M0 d h ^ (-1 : ℝ), η, h1, fun y hy => ?_⟩
    rw [Nat.sub_add_cancel D.hd]
    exact h2 h s y hy

end NextOrder.OneTheorem.Upper.E2
