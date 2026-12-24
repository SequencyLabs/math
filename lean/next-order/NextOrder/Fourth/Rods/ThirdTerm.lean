module

public import NextOrder.Short.Ansatz

/-!
# The third term of the ansatz for short times

In the moving frame the equation for the ansatz is `f' = -i(U(x+hY(s)) - U(x))f`, with
`Y_j(s) = i∂_j - s∂_jm`.  The term of the order `h³` solves `v₃' = F`, `v₃(0) = 0`, where

    F = -i [Σ_j ∂_jU Y_j v₂ + ½ Σ_{jl} ∂_j∂_lU Y_jY_l v₁ + ⅙ Σ_{jlk} ∂_j∂_l∂_kU Y_jY_lY_k χ].

`F` is a polynomial in `s` of the degree 5 with Schwartz functions as coefficients (`polyS`).  For
such a polynomial Boole's rule

    ∫_0^s F = (s/90) (7F(0) + 32F(s/4) + 12F(s/2) + 32F(3s/4) + 7F(s))

is exact, and the right side is taken as the definition of `v₃` (`v3`).  Then

* `hasDerivAt_v3`: the equation, under every linear map of the space of Schwartz functions;
* `v3_neg`: `v₃` is odd in `p` if `m` and `χ` are even, for every function `U`;
* `grow_v3`: `v₃` grows at most like `(1+|s|)⁶`, uniformly in the class of the potentials.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap LineDeriv

namespace NextOrder.Fourth.Rods.R2

open NextOrder.Op NextOrder.Op.Free

variable {d : ℕ}

/-! ## Polynomials in the time -/

/-- Polynomials in `s` of the degree at most `n`, with Schwartz functions as coefficients. -/
def polyS (d n : ℕ) : Submodule ℂ (ℝ → 𝓢(Pos d, ℂ)) where
  carrier := {F | ∃ c : ℕ → 𝓢(Pos d, ℂ), ∀ s, F s = ∑ k ∈ Finset.range (n + 1), (s : ℂ) ^ k • c k}
  add_mem' := by
    rintro F G ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨fun k => c k + c' k, fun s => by
      simp only [Pi.add_apply, hc, hc', smul_add, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, fun s => by simp⟩
  smul_mem' := by
    rintro a F ⟨c, hc⟩
    exact ⟨fun k => a • c k, fun s => by
      simp only [Pi.smul_apply, hc, Finset.smul_sum, smul_comm a]⟩

section Poly

variable {n k : ℕ} {F G : ℝ → 𝓢(Pos d, ℂ)}

/-- A monomial. -/
theorem polyS_mono (f : 𝓢(Pos d, ℂ)) (a : ℂ) (l : ℕ) (hl : l ≤ n) {c : ℝ → ℂ}
    (hc : ∀ s : ℝ, c s = a * (s : ℂ) ^ l) : (fun s => c s • f) ∈ polyS d n := by
  refine ⟨fun k => if k = l then a • f else 0, fun s => ?_⟩
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (by omega), hc, smul_smul, mul_comm]

theorem polyS_le (hF : F ∈ polyS d n) (h : n ≤ k) : F ∈ polyS d k := by
  obtain ⟨c, hc⟩ := hF
  have e : F = ∑ i ∈ Finset.range (n + 1), fun s : ℝ => (s : ℂ) ^ i • c i := by
    funext s; rw [hc, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun i hi => polyS_mono (c i) 1 i ?_ fun s => (one_mul _).symm
  have := Finset.mem_range.1 hi
  omega

/-- `Y_j(s)` adds one power of `s`. -/
theorem polyS_yj (m : Pos d → ℝ) (j : Fin d) (hF : F ∈ polyS d n) :
    (fun s => Yj m s j (F s)) ∈ polyS d (n + 1) := by
  obtain ⟨c, hc⟩ := hF
  have e : (fun s => Yj m s j (F s)) = ∑ i ∈ Finset.range (n + 1), ((fun s : ℝ =>
      ((I * (s : ℂ) ^ i) • Dj j (c i))) - fun s : ℝ => ((s : ℂ) ^ (i + 1)) • Mj m j (c i)) := by
    funext s
    simp only [Yj, hc, map_sum, map_smul, Finset.sum_apply, Pi.sub_apply, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, pow_succ']
  rw [e]
  refine Submodule.sum_mem _ fun i hi => ?_
  have := Finset.mem_range.1 hi
  exact Submodule.sub_mem _ (polyS_mono _ I i (by omega) fun s => rfl)
    (polyS_mono _ 1 (i + 1) (by omega) fun s => (one_mul _).symm)

theorem polyS_sum {ι : Type*} [Fintype ι] {F : ι → ℝ → 𝓢(Pos d, ℂ)} (hF : ∀ i, F i ∈ polyS d n) :
    (fun s => ∑ i, F i s) ∈ polyS d n := by
  have e : (fun s => ∑ i, F i s) = ∑ i, F i := by funext s; rw [Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => hF i

theorem polyS_add (hF : F ∈ polyS d n) (hG : G ∈ polyS d n) : (fun s => F s + G s) ∈ polyS d n :=
  Submodule.add_mem _ hF hG

theorem polyS_sub (hF : F ∈ polyS d n) (hG : G ∈ polyS d n) : (fun s => F s - G s) ∈ polyS d n :=
  Submodule.sub_mem _ hF hG

theorem polyS_smul (a : ℂ) (hF : F ∈ polyS d n) : (fun s => a • F s) ∈ polyS d n :=
  Submodule.smul_mem _ a hF

theorem polyS_v1 (m : Pos d → ℝ) (g : Fin d → ℝ) (χ : 𝓢(Pos d, ℂ)) :
    (fun s => v1 m g χ s) ∈ polyS d 2 :=
  polyS_sum fun j => polyS_smul _ (polyS_add
    (polyS_mono _ 1 1 (by norm_num) fun s => by ring)
    (polyS_mono _ (I / 2) 2 (by norm_num) fun s => by ring))

theorem polyS_v2 (m : Pos d → ℝ) (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ) (χ : 𝓢(Pos d, ℂ)) :
    (fun s => v2 m g G χ s) ∈ polyS d 4 := by
  refine polyS_add (polyS_sum fun j => polyS_sum fun l => polyS_smul _ ?_)
    (polyS_sum fun j => polyS_sum fun l => polyS_smul _ ?_)
  · exact polyS_sub (polyS_add (polyS_add
      (polyS_mono _ (1 / 2) 2 (by norm_num) fun s => by ring)
      (polyS_mono _ (I / 6) 3 (by norm_num) fun s => by ring))
      (polyS_mono _ (I / 3) 3 (by norm_num) fun s => by ring))
      (polyS_mono _ (1 / 8) 4 (by norm_num) fun s => by ring)
  · exact polyS_sub (polyS_sub
      (polyS_mono _ I 1 (by norm_num) fun s => by ring)
      (polyS_mono _ (1 / 2) 2 (by norm_num) fun s => by ring))
      (polyS_mono _ (I / 3) 3 (by norm_num) fun s => by ring)

/-- Boole's rule for `∫_0^s F`. -/
def boole (F : ℝ → 𝓢(Pos d, ℂ)) (s : ℝ) : 𝓢(Pos d, ℂ) :=
  (s / 90 : ℂ) • ((7 : ℂ) • F 0 + (32 : ℂ) • F (1 / 4 * s) + (12 : ℂ) • F (1 / 2 * s) +
    (32 : ℂ) • F (3 / 4 * s) + (7 : ℂ) • F s)

/-- Boole's rule is exact for polynomials of the degree 5. -/
theorem hasDerivAt_boole {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : 𝓢(Pos d, ℂ) →ₗ[ℂ] E) (hF : F ∈ polyS d 5) (s : ℝ) :
    HasDerivAt (fun s => L (boole F s)) (L (F s)) s := by
  obtain ⟨c, hc⟩ := hF
  have e : (fun s => L (boole F s)) = fun s : ℝ => ∑ k ∈ Finset.range 6,
      ((((k : ℂ) + 1)⁻¹ * (s : ℂ) ^ (k + 1)) • L (c k)) := by
    funext s
    simp only [boole, hc, Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_smul,
      zero_add]
    match_scalars <;> push_cast <;> ring
  rw [e]
  refine (HasDerivAt.fun_sum fun (k : ℕ) _ =>
    (hasDerivAt_mono (((k : ℂ) + 1)⁻¹) (k + 1) s).smul_const (L (c k))).congr_deriv ?_
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  congr 1
  have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  push_cast
  field_simp

end Poly

/-! ## The third term -/

/-- The right side of the equation for `v₃`; `g = ∇U(x)`, `G = D²U(x)`, `T = D³U(x)`. -/
def bracket (m : Pos d → ℝ) (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (χ : 𝓢(Pos d, ℂ)) (s : ℝ) : 𝓢(Pos d, ℂ) :=
  (-I) • (∑ j, (g j : ℂ) • Yj m s j (v2 m g G χ s) +
    (1 / 2 : ℂ) • ∑ j, ∑ l, (G j l : ℂ) • Yj m s j (Yj m s l (v1 m g χ s)) +
    (1 / 6 : ℂ) • ∑ j, ∑ l, ∑ k, (T j l k : ℂ) • Yj m s j (Yj m s l (Yj m s k χ)))

/-- **The term of order `h³`**: the antiderivative of `bracket` that vanishes for `s = 0`. -/
def v3 (m : Pos d → ℝ) (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (χ : 𝓢(Pos d, ℂ)) : ℝ → 𝓢(Pos d, ℂ) :=
  boole (bracket m g G T χ)

section

variable (m : Pos d → ℝ) (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ)
  (T : Fin d → Fin d → Fin d → ℝ) (χ : 𝓢(Pos d, ℂ))

theorem v3_zero : v3 m g G T χ 0 = 0 := by simp [v3, boole]

theorem polyS_bracket : bracket m g G T χ ∈ polyS d 5 := by
  have h0 : (fun _ : ℝ => χ) ∈ polyS d 0 := by
    have := polyS_mono (n := 0) χ 1 0 le_rfl (c := fun _ => 1) (fun s => by simp)
    simpa only [one_smul] using this
  refine polyS_smul _ (polyS_add (polyS_add ?_ ?_) ?_)
  · exact polyS_sum fun j => polyS_smul _ (polyS_yj m j (polyS_v2 m g G χ))
  · exact polyS_smul _ (polyS_sum fun j => polyS_sum fun l => polyS_smul _
      (polyS_le (polyS_yj m j (polyS_yj m l (polyS_v1 m g χ))) (by norm_num)))
  · exact polyS_smul _ (polyS_sum fun j => polyS_sum fun l => polyS_sum fun k => polyS_smul _
      (polyS_le (polyS_yj m j (polyS_yj m l (polyS_yj m k h0))) (by norm_num)))

/-- The equation for `v₃`. -/
theorem hasDerivAt_v3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : 𝓢(Pos d, ℂ) →ₗ[ℂ] E) (s : ℝ) :
    HasDerivAt (fun s => L (v3 m g G T χ s)) (L (bracket m g G T χ s)) s :=
  hasDerivAt_boole L (polyS_bracket m g G T χ) s

end

/-! ## Parity -/

/-- The functions with `f(-p) = ε f(p)`. -/
def parS (d : ℕ) (ε : ℂ) : Submodule ℂ 𝓢(Pos d, ℂ) where
  carrier := {f | ∀ p, f (-p) = ε * f p}
  add_mem' hf hg p := by rw [add_apply, add_apply, hf p, hg p, mul_add]
  zero_mem' p := by simp
  smul_mem' a f hf p := by rw [smul_apply, smul_apply, hf p, smul_eq_mul, smul_eq_mul]; ring

section Parity

variable {ε : ℂ} {f : 𝓢(Pos d, ℂ)} {B : ℕ → ℝ} {m : Pos d → ℝ}

theorem parS_dj (hf : f ∈ parS d ε) (j : Fin d) : Dj j f ∈ parS d (-ε) := fun p => by
  change (∂_{eb j} f : 𝓢(Pos d, ℂ)) (-p) = -ε * (∂_{eb j} f : 𝓢(Pos d, ℂ)) p
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h1 : (fun p => f (-p)) = fun p => ε * f p := funext hf
  have h2 : HasFDerivAt (fun p => f (-p)) (-(fderiv ℝ f (-p))) p := by
    have := (f.hasFDerivAt (-p)).comp p (hasFDerivAt_id p).neg
    refine this.congr_fderiv ?_
    ext v; simp
  have h3 : HasFDerivAt (fun p => ε * f p) (ε • fderiv ℝ f p) p := (f.hasFDerivAt p).const_mul ε
  have h4 := congrArg (fun T : Pos d →L[ℝ] ℂ => T (eb j)) (h2.unique (h1 ▸ h3))
  simp only [neg_apply, smul_apply, smul_eq_mul] at h4
  rw [neg_mul, ← h4, neg_neg]

theorem pd_neg (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p) (j : Fin d) (p : Pos d) :
    pd j m (-p) = -pd j m p := by
  have h2 : HasFDerivAt (fun p => m (-p)) (-(fderiv ℝ m (-p))) p := by
    have := (hm.differentiable (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg
    refine this.congr_fderiv ?_
    ext v; simp
  rw [funext hme] at h2
  rw [pd, pd, h2.fderiv, neg_apply, neg_neg]

theorem parS_mj (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p) (hf : f ∈ parS d ε) (j : Fin d) :
    Mj m j f ∈ parS d (-ε) := fun p => by
  have ht := (hm.pd_one j).temperate one_pos
  rw [Mj, SchwartzMap.smulLeftCLM_apply_apply ht, SchwartzMap.smulLeftCLM_apply_apply ht,
    pd_neg hm hme, hf p, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- `Y_j(s)` exchanges even and odd functions. -/
theorem parS_yj (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p) (hf : f ∈ parS d ε) (s : ℝ)
    (j : Fin d) : Yj m s j f ∈ parS d (-ε) :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ (parS_dj hf j))
    (Submodule.smul_mem _ _ (parS_mj hm hme hf j))

variable {χ : 𝓢(Pos d, ℂ)} (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ)
  (T : Fin d → Fin d → Fin d → ℝ)

/-- `v₁` is odd if `χ` is even. -/
theorem parS_v1 (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p) (hχ : χ ∈ parS d ε) (s : ℝ) :
    v1 m g χ s ∈ parS d (-ε) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (parS_dj hχ j)) (Submodule.smul_mem _ _ (parS_mj hm hme hχ j)))

/-- `v₂` is even if `χ` is even. -/
theorem parS_v2 (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p) (hχ : χ ∈ parS d ε) (s : ℝ) :
    v2 m g G χ s ∈ parS d ε := by
  have hD := fun {ε : ℂ} {f : 𝓢(Pos d, ℂ)} (hf : f ∈ parS d ε) (j : Fin d) => parS_dj hf j
  have hM := fun {ε : ℂ} {f : 𝓢(Pos d, ℂ)} (hf : f ∈ parS d ε) (j : Fin d) =>
    parS_mj hm hme hf j
  rw [← neg_neg ε]
  refine Submodule.add_mem _
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
  · exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hD (hD hχ l) j)) (Submodule.smul_mem _ _ (hD (hM hχ l) j)))
      (Submodule.smul_mem _ _ (hM (hD hχ l) j))) (Submodule.smul_mem _ _ (hM (hM hχ l) j))
  · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hD (hD hχ l) j))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (hD (hM hχ l) j) (hM (hD hχ l) j))))
      (Submodule.smul_mem _ _ (hM (hM hχ l) j))

theorem parS_bracket (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p) (hχ : χ ∈ parS d ε) (s : ℝ) :
    bracket m g G T χ s ∈ parS d (-ε) := by
  have hY := fun {ε : ℂ} {f : 𝓢(Pos d, ℂ)} (hf : f ∈ parS d ε) (j : Fin d) =>
    parS_yj hm hme hf s j
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (hY (parS_v2 g G hm hme hχ s) j)
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ ?_)
    simpa only [neg_neg] using hY (hY (parS_v1 g hm hme hχ s) l) j
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    simpa only [neg_neg] using hY (hY (hY hχ k) l) j

/-- **`v₃` is odd** if `m` and `χ` are even. -/
theorem v3_neg (hm : CbB 1 B m) (hme : ∀ p, m (-p) = m p) (hχ : ∀ p, χ (-p) = χ p) (s : ℝ)
    (p : Pos d) : v3 m g G T χ s (-p) = -v3 m g G T χ s p := by
  have h1 : χ ∈ parS d 1 := fun p => by rw [hχ, one_mul]
  have h2 := parS_bracket g G T hm hme h1
  have h3 : v3 m g G T χ s ∈ parS d (-1) := Submodule.smul_mem _ _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (h2 _)) (Submodule.smul_mem _ _ (h2 _)))
      (Submodule.smul_mem _ _ (h2 _))) (Submodule.smul_mem _ _ (h2 _)))
      (Submodule.smul_mem _ _ (h2 _)))
  rw [h3 p, neg_one_mul]

end Parity

/-! ## Growth -/

section Growth

variable {ι : Type*} {n : ℕ} {F : ι → ℝ → 𝓢(Pos d, ℂ)} {m : Pos d → ℝ}

/-- A smaller time. -/
theorem grow_scale (hF : Grow n F) {a : ℝ} (ha : |a| ≤ 1) : Grow n fun i s => F i (a * s) :=
  fun T => by
    obtain ⟨A, hA, h1⟩ := hF T
    refine ⟨A, hA, fun i s => (h1 i _).trans ?_⟩
    have h2 : |a * s| ≤ |s| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha
    gcongr

/-- A numerical factor. -/
theorem grow_smul (hF : Grow n F) (a : ℂ) : Grow n fun i s => a • F i s :=
  hF.mono_smul a 0 (c := fun _ => a) (fun s => by simp) (by omega)

theorem grow_boole (hF : Grow n F) : Grow (n + 1) fun i s => boole (F i) s := by
  have h0 : Grow n fun i _ => F i 0 := by
    simpa only [zero_mul] using grow_scale hF (a := 0) (by simp)
  have h1 := fun (a : ℝ) (ha : |a| ≤ 1) => grow_scale hF ha
  refine Grow.mono_smul (1 / 90) 1 (fun s => by ring) (((((grow_smul h0 7).add
    (grow_smul (h1 (1 / 4) ?_) 32)).add (grow_smul (h1 (1 / 2) ?_) 12)).add
    (grow_smul (h1 (3 / 4) ?_) 32)).add (grow_smul hF 7)) (by omega) <;>
  · rw [abs_of_pos (by norm_num)]; norm_num

variable (χ : 𝓢(Pos d, ℂ)) {g : ι → Fin d → ℝ} {G : ι → Fin d → Fin d → ℝ}
  {T : ι → Fin d → Fin d → Fin d → ℝ} {C C' C'' : ℝ}

theorem grow_bracket (hg : ∀ i j, |g i j| ≤ C) (hG : ∀ i j l, |G i j l| ≤ C')
    (hT : ∀ i j l k, |T i j l k| ≤ C'') :
    Grow 5 fun i s => bracket m (g i) (G i) (T i) χ s := by
  refine grow_smul (Grow.add (Grow.add ?_ (grow_smul ?_ _)) (grow_smul ?_ _)) _
  · exact Grow.sum _ fun j => Grow.bdd (fun i => hg i j) ((grow_v2 χ hg hG).yj j)
  · exact Grow.sum _ fun j => Grow.sum _ fun l => Grow.bdd (fun i => hG i j l)
      ((((grow_v1 χ hg).yj l).yj j).mono (by norm_num))
  · exact Grow.sum _ fun j => Grow.sum _ fun l => Grow.sum _ fun k => Grow.bdd
      (fun i => hT i j l k) (((((Grow.const χ).yj k).yj l).yj j).mono (by norm_num))

/-- `v₃` grows at most like `(1+|s|)⁶`. -/
theorem grow_v3 (hg : ∀ i j, |g i j| ≤ C) (hG : ∀ i j l, |G i j l| ≤ C')
    (hT : ∀ i j l k, |T i j l k| ≤ C'') :
    Grow 6 fun i s => v3 m (g i) (G i) (T i) χ s := grow_boole (grow_bracket χ hg hG hT)

end Growth

end NextOrder.Fourth.Rods.R2
