module

public import NextOrder.Short.FreePosition

/-!
# The ansatz for short times

Fix a point `x`, and let `H = m(hD) - U(y)`, `H₀ = m(hD) - U(x)`, `E_s = e^{isH₀}`.  The function
`ψ(s) = E_s f(s)(hD)δ_x` with `f = χ + h v₁ + h² v₂` solves `ψ' = iHψ` up to an error of the
relative order `h³`, if `v₁`, `v₂` solve the transport equations

    v₁' = -i Σ_j g_j Y_j χ,      v₂' = -i [Σ_j g_j Y_j v₁ + ½ Σ_{jl} G_{jl} Y_j Y_l χ],

where `g = ∇U(x)`, `G = D²U(x)`, and `Y_j(s) = i∂_j - s ∂_jm` is the position `(y_j - x_j)/h` in the
moving frame (`rel_free`).

* `Free.hasDerivAt_v1`, `Free.hasDerivAt_v2`, `Free.hasDerivAt_wAns`: the transport equations, under
  every linear map of the space of Schwartz functions, for example the evaluation at a point;
* `Free.Grow`: families of Schwartz functions with polynomial growth in the time;
* `ansatz_hasDerivAt`, `ansatz_error`: the main results.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Op

namespace Free

/-! ## The transport equations -/

/-- The transport equations as an identity in a complex vector space `S` with linear maps `D j`,
`M j` (`D j = ∂_j`, `M j` = multiplication by `∂_j m`). -/
theorem transport_aux {ι S : Type*} [Fintype ι] [AddCommGroup S] [Module ℂ S]
    (D M : ι → S →ₗ[ℂ] S) (g : ι → ℂ) (G : ι → ι → ℂ) (χ : S) (s : ℂ) :
    (-I) • (∑ j, g j • (I • D j (∑ l, g l • (s • D l χ + (I * s ^ 2 / 2) • M l χ))
        - s • M j (∑ l, g l • (s • D l χ + (I * s ^ 2 / 2) • M l χ)))
      + (1 / 2 : ℂ) • ∑ j, ∑ l, G j l •
          (I • D j (I • D l χ - s • M l χ) - s • M j (I • D l χ - s • M l χ))) =
    ∑ j, ∑ l, (g j * g l) • (s • D j (D l χ) + (I * s ^ 2 / 2) • D j (M l χ) +
        (I * s ^ 2) • M j (D l χ) - (s ^ 3 / 2) • M j (M l χ))
    + ∑ j, ∑ l, (G j l / 2) • (I • D j (D l χ) - s • (D j (M l χ) + M j (D l χ)) -
        (I * s ^ 2) • M j (M l χ)) := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  simp only [map_sum, map_smul, map_add, map_sub, Finset.smul_sum, smul_add, smul_sub, smul_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  match_scalars <;> ring_nf <;> simp only [I_sq, h3] <;> ring_nf

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : 𝓢(Pos d, ℂ) →ₗ[ℂ] F)
  (m : Pos d → ℝ) (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ) (χ : 𝓢(Pos d, ℂ)) (s : ℝ)

/-- The derivative of a monomial. -/
theorem hasDerivAt_mono (a : ℂ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => a * (s : ℂ) ^ n) (a * (n * (s : ℂ) ^ (n - 1))) s := by
  have h1 := (hasDerivAt_pow n (s : ℂ)).comp_ofReal
  exact h1.const_mul a

/-- The equation for `v₁`. -/
theorem hasDerivAt_v1 : HasDerivAt (fun s => L (v1 m g χ s))
    (L ((-I) • ∑ j, (g j : ℂ) • Yj m s j χ)) s := by
  have e : (fun s => L (v1 m g χ s)) = fun s : ℝ => ∑ j, (g j : ℂ) •
      ((1 * (s : ℂ) ^ 1) • L (Dj j χ) + (I / 2 * (s : ℂ) ^ 2) • L (Mj m j χ)) := by
    funext s
    simp only [v1, map_sum, map_smul, map_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 3 <;> ring
  rw [e]
  refine (HasDerivAt.fun_sum fun j _ => (((hasDerivAt_mono 1 1 s).smul_const (L (Dj j χ))).add
    ((hasDerivAt_mono (I / 2) 2 s).smul_const (L (Mj m j χ)))).const_smul (g j : ℂ)).congr_deriv ?_
  simp only [Yj, map_sum, map_smul, map_sub, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  match_scalars <;> push_cast <;> ring_nf
  simp

/-- The equation for `v₂`. -/
theorem hasDerivAt_v2 : HasDerivAt (fun s => L (v2 m g G χ s))
    (L ((-I) • (∑ j, (g j : ℂ) • Yj m s j (v1 m g χ s) +
      (1 / 2 : ℂ) • ∑ j, ∑ l, (G j l : ℂ) • Yj m s j (Yj m s l χ)))) s := by
  have e0 := transport_aux (fun j => (Dj j : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ)).toLinearMap)
    (fun j => (Mj m j).toLinearMap) (fun j => (g j : ℂ)) (fun j l => (G j l : ℂ)) χ (s : ℂ)
  have e1 : (-I) • (∑ j, (g j : ℂ) • Yj m s j (v1 m g χ s) +
      (1 / 2 : ℂ) • ∑ j, ∑ l, (G j l : ℂ) • Yj m s j (Yj m s l χ)) = _ := e0
  rw [e1]
  have e : (fun s => L (v2 m g G χ s)) = fun s : ℝ =>
      ∑ j, ∑ l, ((g j : ℂ) * g l) • ((1 / 2 * (s : ℂ) ^ 2) • L (Dj j (Dj l χ)) +
        (I / 6 * (s : ℂ) ^ 3) • L (Dj j (Mj m l χ)) + (I / 3 * (s : ℂ) ^ 3) • L (Mj m j (Dj l χ)) -
        (1 / 8 * (s : ℂ) ^ 4) • L (Mj m j (Mj m l χ))) +
      ∑ j, ∑ l, ((G j l : ℂ) / 2) • ((I * (s : ℂ) ^ 1) • L (Dj j (Dj l χ)) -
        (1 / 2 * (s : ℂ) ^ 2) • (L (Dj j (Mj m l χ)) + L (Mj m j (Dj l χ))) -
        (I / 3 * (s : ℂ) ^ 3) • L (Mj m j (Mj m l χ))) := by
    funext s
    simp only [v2, map_sum, map_smul, map_add, map_sub, ofReal_mul, ofReal_div, ofReal_ofNat]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    · congr 1
      match_scalars <;> ring
    · congr 1
      match_scalars <;> ring
  rw [e]
  refine ((HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ =>
    ((((((hasDerivAt_mono (1 / 2) 2 s).smul_const (L (Dj j (Dj l χ)))).add
      ((hasDerivAt_mono (I / 6) 3 s).smul_const (L (Dj j (Mj m l χ))))).add
      ((hasDerivAt_mono (I / 3) 3 s).smul_const (L (Mj m j (Dj l χ))))).sub
      ((hasDerivAt_mono (1 / 8) 4 s).smul_const (L (Mj m j (Mj m l χ))))).const_smul
        ((g j : ℂ) * g l))).add
    (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ =>
      ((((hasDerivAt_mono I 1 s).smul_const (L (Dj j (Dj l χ)))).sub
      ((hasDerivAt_mono (1 / 2) 2 s).smul_const
        (L (Dj j (Mj m l χ)) + L (Mj m j (Dj l χ))))).sub
      ((hasDerivAt_mono (I / 3) 3 s).smul_const (L (Mj m j (Mj m l χ))))).const_smul
        ((G j l : ℂ) / 2))).congr_deriv ?_
  simp only [map_sum, map_smul, map_add, map_sub, ContinuousLinearMap.coe_coe]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  · congr 1
    match_scalars <;> push_cast <;> ring
  · congr 1
    match_scalars <;> push_cast <;> ring

theorem v1_zero : v1 m g χ 0 = 0 := by simp [v1]

theorem v2_zero : v2 m g G χ 0 = 0 := by simp [v2]

end Transport

theorem wAns_zero (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) :
    wAns m χ U h x 0 = χ := by simp [wAns, v1_zero, v2_zero]

theorem psiAns_zero (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) :
    psiAns m χ U h x 0 = pt h x χ := by
  rw [psiAns, wAns_zero, prop_zero]; rfl

/-! ## Polynomial growth in the time -/

/-- `F_i(s)` grows at most like `(1+|s|)^n`, uniformly in the parameter `i`, in the norm of `L²` and
after every fixed linear map.  Polynomials in `s` with fixed Schwartz functions as coefficients have
this property. -/
def Grow {ι : Type*} (n : ℕ) (F : ι → ℝ → 𝓢(Pos d, ℂ)) : Prop :=
  ∀ T : 𝓢(Pos d, ℂ) →ₗ[ℂ] 𝓢(Pos d, ℂ), ∃ A : ℝ, 0 ≤ A ∧
    ∀ i s, ‖(T (F i s)).toLp 2 (volume : Measure (Pos d))‖ ≤ A * (1 + |s|) ^ n

section Grow

variable {ι : Type*} {n k : ℕ} {F G : ι → ℝ → 𝓢(Pos d, ℂ)}

theorem Grow.const (f : 𝓢(Pos d, ℂ)) : Grow 0 fun (_ : ι) _ => f := fun T =>
  ⟨_, norm_nonneg ((T f).toLp 2 (volume : Measure (Pos d))), fun _ _ => by simp⟩

theorem Grow.map (hF : Grow n F) (T : 𝓢(Pos d, ℂ) →ₗ[ℂ] 𝓢(Pos d, ℂ)) :
    Grow n fun i s => T (F i s) := fun T' => hF (T' ∘ₗ T)

theorem Grow.mono (hF : Grow n F) (h : n ≤ k) : Grow k F := fun T => by
  obtain ⟨A, hA, h1⟩ := hF T
  exact ⟨A, hA, fun i s => (h1 i s).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) h) hA)⟩

theorem Grow.add (hF : Grow n F) (hG : Grow n G) : Grow n fun i s => F i s + G i s := fun T => by
  obtain ⟨A, hA, h1⟩ := hF T
  obtain ⟨A', hA', h2⟩ := hG T
  refine ⟨A + A', add_nonneg hA hA', fun i s => ?_⟩
  rw [map_add, toLp_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 i s) (h2 i s))

theorem Grow.smul {c : ι → ℝ → ℂ} {C : ℝ} (hc : ∀ i s, ‖c i s‖ ≤ C * (1 + |s|) ^ k)
    (hF : Grow n F) : Grow (k + n) fun i s => c i s • F i s := fun T => by
  obtain ⟨A, hA, h1⟩ := hF T
  refine ⟨|C| * A, by positivity, fun i s => ?_⟩
  rw [map_smul, toLp_smul, norm_smul, pow_add]
  have h2 : ‖c i s‖ ≤ |C| * (1 + |s|) ^ k :=
    (hc i s).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc _ ≤ (|C| * (1 + |s|) ^ k) * (A * (1 + |s|) ^ n) :=
        mul_le_mul h2 (h1 i s) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem Grow.neg (hF : Grow n F) : Grow n fun i s => -F i s := fun T => by
  obtain ⟨A, hA, h1⟩ := hF T
  exact ⟨A, hA, fun i s => by rw [map_neg, toLp_neg, norm_neg]; exact h1 i s⟩

theorem Grow.sub (hF : Grow n F) (hG : Grow n G) : Grow n fun i s => F i s - G i s := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem Grow.sum {κ : Type*} (S : Finset κ) {F : κ → ι → ℝ → 𝓢(Pos d, ℂ)}
    (hF : ∀ j, Grow n (F j)) : Grow n fun i s => ∑ j ∈ S, F j i s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Grow.const 0).mono (Nat.zero_le _)
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a).add ih

/-- A real coefficient that is bounded in the parameter. -/
theorem Grow.bdd {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) (hF : Grow n F) :
    Grow n fun i s => (c i : ℂ) • F i s := by
  have h := hF.smul (k := 0) (c := fun i _ => (c i : ℂ)) (C := C) fun i s => by simpa using hc i
  rwa [zero_add] at h

/-- A monomial `a s^l` as a coefficient. -/
theorem Grow.mono_smul (a : ℂ) (l : ℕ) {c : ℝ → ℂ} (hc : ∀ s : ℝ, c s = a * (s : ℂ) ^ l)
    (hF : Grow n F) (hk : l + n ≤ k) : Grow k fun i s => c s • F i s := by
  refine (hF.smul (k := l) (c := fun _ => c) (C := ‖a‖) fun i s => ?_).mono hk
  rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) (by simp) l) (norm_nonneg a)

variable {m : Pos d → ℝ}

theorem Grow.dj (hF : Grow n F) (j : Fin d) : Grow n fun i s => Dj j (F i s) :=
  hF.map (Dj j).toLinearMap

theorem Grow.mj (hF : Grow n F) (j : Fin d) : Grow n fun i s => Mj m j (F i s) :=
  hF.map (Mj m j).toLinearMap

/-- `Y_j(s)` adds one power. -/
theorem Grow.yj (hF : Grow n F) (j : Fin d) : Grow (n + 1) fun i s => Yj m s j (F i s) :=
  ((hF.dj j).mono_smul I 0 (c := fun _ => I) (fun s => by simp) (by omega)).sub
    ((hF.mj j).mono_smul 1 1 (c := fun s => (s : ℂ)) (fun s => by simp) (by omega))

theorem grow_v1 (χ : 𝓢(Pos d, ℂ)) {g : ι → Fin d → ℝ} {C : ℝ} (hg : ∀ i j, |g i j| ≤ C) :
    Grow 2 fun i s => v1 m (g i) χ s :=
  Grow.sum _ fun j => (Grow.add
    ((Grow.const (Dj j χ)).mono_smul 1 1 (fun s => by ring) (by norm_num))
    ((Grow.const (Mj m j χ)).mono_smul (I / 2) 2 (fun s => by ring) (by norm_num))).bdd
      fun i => hg i j

theorem grow_v2 (χ : 𝓢(Pos d, ℂ)) {g : ι → Fin d → ℝ} {G : ι → Fin d → Fin d → ℝ} {C C' : ℝ}
    (hg : ∀ i j, |g i j| ≤ C) (hG : ∀ i j l, |G i j l| ≤ C') :
    Grow 4 fun i s => v2 m (g i) (G i) χ s := by
  refine Grow.add (Grow.sum _ fun j => Grow.sum _ fun l => ?_)
    (Grow.sum _ fun j => Grow.sum _ fun l => ?_)
  · refine Grow.bdd (C := C * C) (fun i => ?_) (Grow.sub (Grow.add (Grow.add
      ((Grow.const _).mono_smul (1 / 2) 2 (fun s => by ring) (by norm_num))
      ((Grow.const _).mono_smul (I / 6) 3 (fun s => by ring) (by norm_num)))
      ((Grow.const _).mono_smul (I / 3) 3 (fun s => by ring) (by norm_num)))
      ((Grow.const _).mono_smul (1 / 8) 4 (fun s => by ring) (by norm_num)))
    rw [abs_mul]
    exact mul_le_mul (hg i j) (hg i l) (abs_nonneg _) ((abs_nonneg _).trans (hg i j))
  · refine Grow.bdd (C := C' / 2) (fun i => ?_) (Grow.sub (Grow.sub
      ((Grow.const _).mono_smul I 1 (fun s => by ring) (by norm_num))
      ((Grow.const _).mono_smul (1 / 2) 2 (fun s => by ring) (by norm_num)))
      ((Grow.const _).mono_smul (I / 3) 3 (fun s => by ring) (by norm_num)))
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hG i j l) two_pos.le

end Grow

theorem remainder_algebra {S : Type*} [AddCommGroup S] [Module ℂ S] (a b c s₁ s₂ s₃ : S) (h : ℂ) :
    I • (a + h • b + h ^ 2 • c) + (h • (-I) • s₁ + h ^ 2 • (-I) • (s₂ + (1 / 2 : ℂ) • s₃)) =
      I • ((a - h • s₁ - (h ^ 2 / 2) • s₃) + h • (b - h • s₂) + h ^ 2 • c) := by
  match_scalars <;> ring

/-! ## The error of the ansatz -/

/-- The derivative of `f(s) = χ + h v₁(s) + h² v₂(s)`. -/
def wAns' (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (s : ℝ) :
    𝓢(Pos d, ℂ) :=
  (h : ℂ) • ((-I) • ∑ j, (pd j U x : ℂ) • Yj m s j χ) +
    (h ^ 2 : ℂ) • ((-I) • (∑ j, (pd j U x : ℂ) • Yj m s j (v1 m (fun j => pd j U x) χ s) +
      (1 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) • Yj m s j (Yj m s l χ)))

theorem hasDerivAt_wAns {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : 𝓢(Pos d, ℂ) →ₗ[ℂ] F) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d)
    (s : ℝ) : HasDerivAt (fun s => L (wAns m χ U h x s)) (L (wAns' m χ U h x s)) s := by
  simp only [wAns, wAns', map_add, map_smul L (h : ℂ), map_smul L (h ^ 2 : ℂ)]
  exact (((hasDerivAt_v1 L m (fun j => pd j U x) χ s).const_smul (h : ℂ)).const_add _).add
    ((hasDerivAt_v2 L m (fun j => pd j U x) (fun j l => pd j (pd l U) x) χ s).const_smul
      (h ^ 2 : ℂ))

/-- The remainder `r = ψ' - iHψ`. -/
def rAns (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (s : ℝ) : L2 d :=
  I • opX (fun y => U y - U x) (psiAns m χ U h x s) +
    prop (ham h m fun _ => U x) s (pt h x (wAns' m χ U h x s))

theorem hasDerivAt_psiAns {B : ℕ → ℝ} {m U : Pos d → ℝ} (hU : CbB 1 B U) (χ : 𝓢(Pos d, ℂ)) (h : ℝ)
    (x : Pos d) (s : ℝ) : HasDerivAt (psiAns m χ U h x)
      (I • ham h m U (psiAns m χ U h x s) + rAns m χ U h x s) s := by
  have h1 := Kinetic.hasDerivAt_clm_apply (hasDerivAt_prop (ham h m fun _ => U x) s)
    (hasDerivAt_wAns (ptLin h x) m χ U h x s)
  refine h1.congr_deriv ?_
  have h2 : ham h m (fun _ => U x) (psiAns m χ U h x s) =
      ham h m U (psiAns m χ U h x s) + opX (fun y => U y - U x) (psiAns m χ U h x s) := by
    rw [opX_sub_const hU, ham, ham, opX_const, ← add_apply]
    congr 1
    abel
  rw [rAns, ← add_assoc, ← smul_add, ← h2]
  rfl

/-- The remainder is small. -/
theorem norm_rAns_le {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) :
    ∃ A, 0 ≤ A ∧ ∀ U : Pos d → ℝ, CbB 1 B U → ∀ (x : Pos d) (h s : ℝ), 0 < h →
      ‖rAns m χ U h x s‖ ≤ A * h ^ 3 * (1 + |s|) ^ 5 * h ^ (-(d / 2 : ℝ)) := by
  let ι := {q : (Pos d → ℝ) × Pos d // CbB 1 B q.1}
  let g : ι → Fin d → ℝ := fun i j => pd j i.1.1 i.1.2
  let G : ι → Fin d → Fin d → ℝ := fun i j l => pd j (pd l i.1.1) i.1.2
  have hg : ∀ i j, |g i j| ≤ B 1 := fun i j => (i.2.pd_one j).abs_le _
  have hG : ∀ i j l, |G i j l| ≤ B 2 := fun i j l => (i.2.pd_pd j l).abs_le _
  choose A₃ hA₃ h₃ using fun j l : Fin d =>
    (((Grow.const (ι := ι) χ).yj (m := m) l).yj (m := m) l).yj (m := m) j LinearMap.id
  choose A₂ hA₂ h₂ using fun j : Fin d =>
    ((grow_v1 (m := m) χ hg).yj (m := m) j).yj (m := m) j LinearMap.id
  choose A₁ hA₁ h₁ using fun j : Fin d => (grow_v2 (m := m) χ hg hG).yj (m := m) j LinearMap.id
  have hB := hm.nonneg zero_le_one
  have b₁ := hB 1
  have b₂ := hB 2
  have b₃ := hB 3
  have s₃ : 0 ≤ ∑ j, ∑ l, A₃ j l :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hA₃ j l
  have s₂ : 0 ≤ ∑ j, A₂ j := Finset.sum_nonneg fun j _ => hA₂ j
  have s₁ : 0 ≤ ∑ j, A₁ j := Finset.sum_nonneg fun j _ => hA₁ j
  refine ⟨B 3 * ∑ j, ∑ l, A₃ j l + B 2 * ∑ j, A₂ j + B 1 * ∑ j, A₁ j, by positivity,
    fun U hU x h s hh => ?_⟩
  set Γ : ℝ := h ^ (-(d / 2 : ℝ))
  have hΓ : 0 ≤ Γ := by positivity
  set q : ℝ := 1 + |s|
  have hq : 1 ≤ q := by simp [q]
  have hpt : ∀ (f : 𝓢(Pos d, ℂ)) (A : ℝ) (n : ℕ), 0 ≤ A → n ≤ 5 →
      ‖f.toLp 2 (volume : Measure (Pos d))‖ ≤ A * q ^ n → ‖pt h x f‖ ≤ Γ * (A * q ^ 5) := by
    intro f A n hA hn hf
    refine (norm_pt_le hh x f).trans (mul_le_mul_of_nonneg_left (hf.trans ?_) hΓ)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hn) hA
  set E := prop (ham h m fun _ => U x) s with hE
  let i : ι := ⟨(U, x), hU⟩
  -- the remainder as the sum of three terms
  have e : rAns m χ U h x s = I • ((opX (fun y => U y - U x) (E (pt h x χ)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j χ)) -
      (h ^ 2 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l χ)))) +
      (h : ℂ) • (opX (fun y => U y - U x) (E (pt h x (v1 m (g i) χ s))) -
        (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j (v1 m (g i) χ s)))) +
      (h ^ 2 : ℂ) • opX (fun y => U y - U x) (E (pt h x (v2 m (g i) (G i) χ s)))) := by
    rw [← remainder_algebra]
    simp only [rAns, psiAns, wAns, wAns', ← ptLin_apply, map_add, map_smul, map_sum]
    rfl
  rw [e, norm_smul, norm_I, one_mul]
  have t₃ := free_three hh hm hU s x χ
  have t₂ := free_two hh hm hU s x (v1 m (g i) χ s)
  have t₁ := free_one hh hm hU s x (v2 m (g i) (G i) χ s)
  have u₃ : ∑ j, ∑ l, ‖pt h x (Yj m s j (Yj m s l (Yj m s l χ)))‖ ≤
      Γ * ((∑ j, ∑ l, A₃ j l) * q ^ 5) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
      hpt _ _ 3 (hA₃ j l) (by norm_num) (h₃ j l i s)
  have u₂ : ∑ j, ‖pt h x (Yj m s j (Yj m s j (v1 m (g i) χ s)))‖ ≤
      Γ * ((∑ j, A₂ j) * q ^ 5) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hpt _ _ 4 (hA₂ j) (by norm_num) (h₂ j i s)
  have u₁ : ∑ j, ‖pt h x (Yj m s j (v2 m (g i) (G i) χ s))‖ ≤ Γ * ((∑ j, A₁ j) * q ^ 5) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hpt _ _ 5 (hA₁ j) (by norm_num) (h₁ j i s)
  have n₁ : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_pow, n₁]
  calc _ ≤ B 3 * h ^ 3 * (Γ * ((∑ j, ∑ l, A₃ j l) * q ^ 5)) +
        h * (B 2 * h ^ 2 * (Γ * ((∑ j, A₂ j) * q ^ 5))) +
        h ^ 2 * (B 1 * h * (Γ * ((∑ j, A₁ j) * q ^ 5))) := by
        gcongr
        · exact t₃.trans (by gcongr)
        · exact t₂.trans (by gcongr)
        · exact t₁.trans (by gcongr)
    _ = _ := by ring

end Free

open Free

/-- P17, before the last step: `ψ(s) = psiAns` solves `ψ' = iHψ + r` with a small remainder. -/
theorem ansatz_hasDerivAt {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) :
    ∃ A, 0 ≤ A ∧ ∀ U : Pos d → ℝ, CbB 1 B U → ∀ (x : Pos d) (h : ℝ), 0 < h → h ≤ 1 →
      ∃ r : ℝ → L2 d, (∀ s, HasDerivAt (psiAns m χ U h x)
        (I • ham h m U (psiAns m χ U h x s) + r s) s) ∧
        ∀ s, ‖r s‖ ≤ A * h ^ 3 * (1 + |s|) ^ 5 * h ^ (-(d / 2 : ℝ)) := by
  obtain ⟨A, hA, h1⟩ := norm_rAns_le hm χ
  exact ⟨A, hA, fun U hU x h hh _ => ⟨rAns m χ U h x, hasDerivAt_psiAns hU χ h x,
    fun s => h1 U hU x h s hh⟩⟩

/-- **The error of the ansatz** (P17): `ψ(s) = e^{isH₀} f(s)(hD)δ_x` with
`f(s) = χ + h v₁(s) + h² v₂(s)` is `e^{isH} χ(hD)δ_x` up to the relative order `h³`. -/
theorem ansatz_error {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) :
    ∃ A, 0 ≤ A ∧ ∀ U : Pos d → ℝ, CbB 1 B U → ∀ (x : Pos d) (h s : ℝ), 0 < h → h ≤ 1 →
      ‖prop (ham h m U) s (pt h x χ) - psiAns m χ U h x s‖ ≤
        A * h ^ 3 * |s| * (1 + |s|) ^ 5 * h ^ (-(d / 2 : ℝ)) := by
  obtain ⟨A, hA, h1⟩ := ansatz_hasDerivAt hm χ
  refine ⟨A, hA, fun U hU x h s hh hh1 => ?_⟩
  obtain ⟨r, h2, h3⟩ := h1 U hU x h hh hh1
  have h4 := duhamel_error (isSelfAdjoint_ham h m U) h2 (s := s)
    (M := A * h ^ 3 * (1 + |s|) ^ 5 * h ^ (-(d / 2 : ℝ)))
    fun σ hσ => (h3 σ).trans (by gcongr)
  rw [psiAns_zero] at h4
  exact h4.trans (le_of_eq (by ring))

end Op

end NextOrder
