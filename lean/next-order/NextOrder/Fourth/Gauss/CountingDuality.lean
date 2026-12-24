module

public import NextOrder.Fourth.Gauss.TestDensity
public import NextOrder.Fourth.Gauss.ToolsReal
public import NextOrder.Sphere.Duality

/-!
# Duality with a bound for the number of negative directions (node A2)

Let the form `h² ∫ |∇u|² - ∫ (V - κ) u²` be nonnegative on a subspace of the test functions of
codimension `n κ`, for every `κ > δ`.  Then for every density `ρ`
`∫ V ρ - δ ∫ ρ - ∫_δ^∞ n(κ) dκ ≤ h² T(ρ)`.

Proof.  An admissible `γ` is a sum over a Bessel family `ψ_i`.  The real and imaginary parts of
finitely many `ψ_i` are approximated in `H¹` by test functions `u_1, …, u_M` with Gram matrix `≤ θ`,
`θ = 1 + O(ε)`.  If the matrix `B_ij = h² (∇u_i, ∇u_j) - ∫ (V - δ) u_i u_j` were `< -t` on a
subspace of `ℝ^M` of dimension `> n(δ + t/θ)`, some `u = ∑ c_i u_i`, `c ≠ 0`, would be killed by the
functionals, a contradiction.  So `-tr B ≤ θ ∫_δ^∞ n` by `neg_trace_le`.  Let `ε → 0`, then exhaust
the family.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos IsWeakGradient IsH1Density OneBody Admissible dirichlet kinetic MemH1)
open NextOrder.Fourth.Gauss (TestFun gradSq)
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.G13

variable {d : ℕ}

/-! ### Quadratic forms of `L²` functions -/

/-- A bounded weight times the product of two `L²` functions is integrable. -/
theorem integrable_weight {W a b : Pos d → ℝ} (hW : Continuous W) {C : ℝ} (hC : ∀ x, |W x| ≤ C)
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) : Integrable fun x => W x * (a x * b x) :=
  (ha.integrable_mul hb).bdd_mul (c := C) hW.aestronglyMeasurable (.of_forall hC)

/-- A finite combination of `L²` functions. -/
theorem memLp_comb {ι : Type*} [Fintype ι] {a : ι → Pos d → ℝ} (ha : ∀ i, MemLp (a i) 2 volume)
    (c : ι → ℝ) : MemLp (fun x => ∑ i, c i * a i x) 2 volume :=
  memLp_finsetSum _ fun i _ => (ha i).const_mul (c i)

/-- The quadratic form of a finite combination of `L²` functions. -/
theorem quad_comb {ι : Type*} [Fintype ι] {W : Pos d → ℝ} (hW : Continuous W) {C : ℝ}
    (hC : ∀ x, |W x| ≤ C) {a : ι → Pos d → ℝ} (ha : ∀ i, MemLp (a i) 2 volume) (c : ι → ℝ) :
    ∫ x, W x * (∑ i, c i * a i x) ^ 2 =
      ∑ i, c i * ∑ j, (∫ x, W x * (a i x * a j x)) * c j := by
  have e (x : Pos d) : W x * (∑ i, c i * a i x) ^ 2 =
      ∑ i, ∑ j, c i * c j * (W x * (a i x * a j x)) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi (i j : ι) : Integrable fun x => c i * c j * (W x * (a i x * a j x)) :=
    (integrable_weight hW hC (ha i) (ha j)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

/-- Quadratic forms with a bounded weight are continuous in `L²`. -/
theorem quad_close {W f u : Pos d → ℝ} (hW : Continuous W) {C : ℝ} (hC : ∀ x, |W x| ≤ C)
    (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) {ε : ℝ} (hε : 0 < ε)
    (h : ∫ x, (f x - u x) ^ 2 ≤ ε ^ 2) :
    |(∫ x, W x * f x ^ 2) - ∫ x, W x * u x ^ 2| ≤ C * (ε ^ 2 + ε + ε * ∫ x, f x ^ 2) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have i1 : Integrable fun x => W x * f x ^ 2 := by
    simpa only [sq] using integrable_weight hW hC hf hf
  have i2 : Integrable fun x => W x * u x ^ 2 := by
    simpa only [sq] using integrable_weight hW hC hu hu
  have i3 : Integrable fun x => (f x - u x) ^ 2 := (hf.sub hu).integrable_sq
  have i4 : Integrable fun x => C * ((1 + 1 / ε) * (f x - u x) ^ 2 + ε * f x ^ 2) :=
    ((i3.const_mul _).add (hf.integrable_sq.const_mul _)).const_mul C
  rw [← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  have key (x : Pos d) : |W x * f x ^ 2 - W x * u x ^ 2| ≤
      C * ((1 + 1 / ε) * (f x - u x) ^ 2 + ε * f x ^ 2) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul (hC x) ?_ (abs_nonneg _) hC0
    have e1 : 0 ≤ (ε * f x - (f x - u x)) ^ 2 / ε := by positivity
    have e2 : 0 ≤ (ε * f x + (f x - u x)) ^ 2 / ε := by positivity
    have e3 : (ε * f x - (f x - u x)) ^ 2 / ε =
        ε * f x ^ 2 - 2 * f x * (f x - u x) + 1 / ε * (f x - u x) ^ 2 := by
      field_simp; ring
    have e4 : (ε * f x + (f x - u x)) ^ 2 / ε =
        ε * f x ^ 2 + 2 * f x * (f x - u x) + 1 / ε * (f x - u x) ^ 2 := by
      field_simp; ring
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f x - u x)]
  refine (integral_mono (i1.sub i2).abs i4 key).trans ?_
  rw [integral_const_mul, integral_add (i3.const_mul _) (hf.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have : (1 + 1 / ε) * ∫ x, (f x - u x) ^ 2 ≤ (1 + 1 / ε) * ε ^ 2 :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have e : (1 + 1 / ε) * ε ^ 2 = ε ^ 2 + ε := by field_simp
  linarith

/-- Bessel's inequality for a finite real family bounds its Gram matrix. -/
theorem gram_le {ι : Type*} [Fintype ι] {f : ι → Pos d → ℝ} (hf : ∀ i, MemLp (f i) 2 volume)
    (hB : ∀ φ : Pos d → ℝ, MemLp φ 2 volume →
      ∑ i, (∫ x, f i x * φ x) ^ 2 ≤ ∫ x, φ x ^ 2) (c : ι → ℝ) :
    ∫ x, (∑ i, c i * f i x) ^ 2 ≤ ∑ i, c i ^ 2 := by
  have hφ := memLp_comb hf c
  set φ : Pos d → ℝ := fun x => ∑ i, c i * f i x
  have h1 := hB φ hφ
  have e : ∫ x, φ x ^ 2 = ∑ i, c i * ∫ x, f i x * φ x := by
    have e1 (x : Pos d) : φ x ^ 2 = ∑ i, c i * (f i x * φ x) := by
      rw [sq]
      nth_rw 1 [show φ x = ∑ i, c i * f i x from rfl]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1]
    have hi (i : ι) : Integrable fun x => c i * (f i x * φ x) :=
      ((hf i).integrable_mul hφ).const_mul (c i)
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c fun i => ∫ x, f i x * φ x
  rw [← e] at h2
  have h3 : 0 ≤ ∫ x, φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h4 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h5 : (∫ x, φ x ^ 2) ^ 2 ≤ (∑ i, c i ^ 2) * ∫ x, φ x ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_left h1 h4)
  rcases h3.eq_or_lt with h6 | h6
  · rw [← h6]; exact h4
  · nlinarith

/-! ### Finitely many test functions -/

/-- The change of variables `κ = δ + t/θ`. -/
theorem integral_shift {F : ℝ → ℝ} {δ θ : ℝ} (hθ : 0 < θ) (hF : IntegrableOn F (Ioi δ)) :
    IntegrableOn (fun t => F (δ + θ⁻¹ * t)) (Ioi 0) ∧
      ∫ t in Ioi 0, F (δ + θ⁻¹ * t) = θ * ∫ κ in Ioi δ, F κ := by
  have hp : MeasurePreserving (fun t : ℝ => δ + t) volume volume :=
    measurePreserving_add_left volume δ
  have he : MeasurableEmbedding fun t : ℝ => δ + t := measurableEmbedding_addLeft δ
  have hs : (fun t : ℝ => δ + t) ⁻¹' Ioi δ = Ioi 0 := by ext t; simp
  have h1 : IntegrableOn (fun t => F (δ + t)) (Ioi 0) := by
    have := (hp.integrableOn_comp_preimage he (f := F) (s := Ioi δ)).2 hF
    rwa [hs] at this
  have h2 : ∫ t in Ioi 0, F (δ + t) = ∫ κ in Ioi δ, F κ := by
    have := hp.setIntegral_preimage_emb he F (Ioi δ)
    rwa [hs] at this
  refine ⟨?_, ?_⟩
  · refine (integrableOn_Ioi_comp_mul_left_iff (fun t => F (δ + t)) 0 (inv_pos.2 hθ)).2 ?_
    rwa [mul_zero]
  · rw [integral_comp_mul_left_Ioi (fun t => F (δ + t)) 0 (inv_pos.2 hθ), mul_zero, h2, inv_inv,
      smul_eq_mul]

/-- Rearrangement of a finite sum. -/
theorem sum_form {ι κ : Type*} [Fintype ι] [Fintype κ] (M : κ → ι → ι → ℝ) (N : ι → ι → ℝ)
    (s : ℝ) (c : ι → ℝ) : ∑ i, c i * ∑ j, (s * (∑ k, M k i j) - N i j) * c j =
      s * (∑ k, ∑ i, c i * ∑ j, M k i j * c j) - ∑ i, c i * ∑ j, N i j * c j := by
  have e : ∑ k, ∑ i, c i * ∑ j, M k i j * c j = ∑ i, c i * ∑ j, (∑ k, M k i j) * c j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [e, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e' : ∑ j, (s * (∑ k, M k i j) - N i j) * c j =
      s * (∑ j, (∑ k, M k i j) * c j) - ∑ j, N i j * c j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e']; ring

/-- The bound for finitely many test functions whose Gram matrix is at most `θ`. -/
theorem test_bound {V : Pos d → ℝ} (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) (h1 : ∀ x, V x ≤ 1)
    {h δ : ℝ} {n : ℝ → ℕ} (hn : IntegrableOn (fun κ => (n κ : ℝ)) (Ioi δ))
    (H : ∀ κ > δ, ∃ Λ : TestFun d →ₗ[ℝ] (Fin (n κ) → ℝ), ∀ u : TestFun d, Λ u = 0 →
      ∫ x, (V x - κ) * (u : Pos d → ℝ) x ^ 2 ≤ h ^ 2 * gradSq (u : Pos d → ℝ))
    {ι : Type*} [Fintype ι] (u : ι → TestFun d) {θ : ℝ} (hθ : 0 < θ)
    (hG : ∀ c : ι → ℝ, ∫ x, (∑ i, c i * (u i : Pos d → ℝ) x) ^ 2 ≤ θ * ∑ i, c i ^ 2) :
    ∑ i, ((∫ x, (V x - δ) * (u i : Pos d → ℝ) x ^ 2) - h ^ 2 * gradSq (u i : Pos d → ℝ)) ≤
      θ * ∫ κ in Ioi δ, (n κ : ℝ) := by
  classical
  have hL (v : TestFun d) : MemLp (v : Pos d → ℝ) 2 volume :=
    v.2.1.continuous.memLp_of_hasCompactSupport v.2.2
  have hL' (v : TestFun d) (k : Fin d) :
      MemLp (fun x => fderiv ℝ (v : Pos d → ℝ) x (EuclideanSpace.single k 1)) 2 volume :=
    (Kinetic.isWeakGradient_of_contDiff v.2.1 v.2.2).memLp_grad k
  have hW (κ : ℝ) : Continuous fun x => V x - κ := hV.sub continuous_const
  have hC (κ : ℝ) (x : Pos d) : |V x - κ| ≤ 1 + |κ| := by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_of_nonneg (h0 x)]; exact h1 x
  let B : Matrix ι ι ℝ := fun i j =>
    h ^ 2 * (∑ k, ∫ x, 1 * (fderiv ℝ (u i : Pos d → ℝ) x (EuclideanSpace.single k 1) *
      fderiv ℝ (u j : Pos d → ℝ) x (EuclideanSpace.single k 1))) -
      ∫ x, (V x - δ) * ((u i : Pos d → ℝ) x * (u j : Pos d → ℝ) x)
  have hB : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    change B j i = B i j
    simp only [B, mul_comm ((u i : Pos d → ℝ) _), mul_comm (fderiv ℝ (u i : Pos d → ℝ) _ _)]
  -- the combination of the test functions
  let U (c : ι → ℝ) : TestFun d := ∑ i, c i • u i
  have hU (c : ι → ℝ) (x : Pos d) : (U c : Pos d → ℝ) x = ∑ i, c i * (u i : Pos d → ℝ) x := by
    simp [U]
  have hU' (c : ι → ℝ) (k : Fin d) (x : Pos d) :
      fderiv ℝ (U c : Pos d → ℝ) x (EuclideanSpace.single k 1) =
        ∑ i, c i * fderiv ℝ (u i : Pos d → ℝ) x (EuclideanSpace.single k 1) := by
    have e : (U c : Pos d → ℝ) = fun x => ∑ i, c i * (u i : Pos d → ℝ) x := funext (hU c)
    have hd (i : ι) : HasFDerivAt (fun x => c i * (u i : Pos d → ℝ) x) _ x :=
      ((u i).2.1.differentiable (by simp) x).hasFDerivAt.const_mul (c i)
    have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hd i
    rw [e, hs.fderiv]
    simp
  have quad (c : ι → ℝ) : ∑ i, c i * ∑ j, B i j * c j =
      h ^ 2 * gradSq (U c : Pos d → ℝ) - ∫ x, (V x - δ) * (U c : Pos d → ℝ) x ^ 2 := by
    have e1 := quad_comb (hW δ) (hC δ) (fun i => hL (u i)) c
    have e2 (k : Fin d) := quad_comb (W := fun _ => 1) continuous_const (C := 1) (by simp)
      (fun i => hL' (u i) k) c
    simp only [gradSq, hU, hU']
    rw [e1]
    simp only [one_mul] at e2
    simp only [e2, B, one_mul]
    exact sum_form _ _ _ _
  obtain ⟨hi, he⟩ := integral_shift hθ hn
  have key := Gauss.neg_trace_le B hB (fun t => n (δ + θ⁻¹ * t)) hi fun t ht S hS => ?_
  · rw [he] at key
    refine le_of_eq_of_le ?_ key
    change _ = -∑ i, B i i
    simp only [B, gradSq, one_mul, ← sq, ← Finset.sum_neg_distrib, neg_sub]
  · have hκ : δ < δ + θ⁻¹ * t := by
      have : 0 < θ⁻¹ * t := by positivity
      linarith
    obtain ⟨Λ, hΛ⟩ := H _ hκ
    by_contra hlt
    push Not at hlt
    let A : S →ₗ[ℝ] (Fin (n (δ + θ⁻¹ * t)) → ℝ) :=
      Λ ∘ₗ (∑ i, ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap).smulRight
        (u i)) ∘ₗ S.subtype
    have hker : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨c, hcA, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
    have hc1 : Λ (U (c : EuclideanSpace ℝ ι)) = 0 := by
      have : A c = 0 := hcA
      simpa [A, U] using this
    have h2 := hΛ _ hc1
    have h3 := hS c c.2 (by simpa using hc0)
    have e3 : inner ℝ (c : EuclideanSpace ℝ ι) (Matrix.toEuclideanLin B c) =
        ∑ i, (c : EuclideanSpace ℝ ι) i * ∑ j, B i j * (c : EuclideanSpace ℝ ι) j := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [e3, quad, EuclideanSpace.norm_sq_eq] at h3
    simp only [Real.norm_eq_abs, sq_abs] at h3
    have h4 := hG (c : EuclideanSpace ℝ ι)
    simp only [← hU] at h4
    set v := U (c : EuclideanSpace ℝ ι)
    have i1 : Integrable fun x => (V x - δ) * (v : Pos d → ℝ) x ^ 2 := by
      simpa only [sq] using integrable_weight (hW δ) (hC δ) (hL v) (hL v)
    have e4 : ∫ x, (V x - (δ + θ⁻¹ * t)) * (v : Pos d → ℝ) x ^ 2 =
        (∫ x, (V x - δ) * (v : Pos d → ℝ) x ^ 2) - θ⁻¹ * t * ∫ x, (v : Pos d → ℝ) x ^ 2 := by
      rw [← integral_const_mul, ← integral_sub i1 ((hL v).integrable_sq.const_mul _)]
      exact integral_congr_ae (.of_forall fun x => by ring)
    rw [e4] at h2
    have h5 : θ⁻¹ * t * ∫ x, (v : Pos d → ℝ) x ^ 2 ≤
        θ⁻¹ * t * (θ * ∑ i, (c : EuclideanSpace ℝ ι) i ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have e5 : θ⁻¹ * t * (θ * ∑ i, (c : EuclideanSpace ℝ ι) i ^ 2) =
        t * ∑ i, (c : EuclideanSpace ℝ ι) i ^ 2 := by field_simp
    linarith

/-! ### Finitely many functions of `H¹` -/

/-- The bound for finitely many functions of `H¹` whose Gram matrix is at most `1`. -/
theorem family_bound {V : Pos d → ℝ} (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) (h1 : ∀ x, V x ≤ 1)
    {h δ : ℝ} (hδ : 0 ≤ δ) {n : ℝ → ℕ} (hn : IntegrableOn (fun κ => (n κ : ℝ)) (Ioi δ))
    (H : ∀ κ > δ, ∃ Λ : TestFun d →ₗ[ℝ] (Fin (n κ) → ℝ), ∀ u : TestFun d, Λ u = 0 →
      ∫ x, (V x - κ) * (u : Pos d → ℝ) x ^ 2 ≤ h ^ 2 * gradSq (u : Pos d → ℝ))
    {ι : Type*} [Fintype ι] {f : ι → Pos d → ℝ} {g : ι → Fin d → Pos d → ℝ}
    (hf : ∀ i, IsWeakGradient (f i) (g i))
    (hG : ∀ c : ι → ℝ, ∫ x, (∑ i, c i * f i x) ^ 2 ≤ ∑ i, c i ^ 2) :
    ∑ i, ((∫ x, (V x - δ) * f i x ^ 2) - h ^ 2 * ∑ j, ∫ x, g i j x ^ 2) ≤
      ∫ κ in Ioi δ, (n κ : ℝ) := by
  set I := ∫ κ in Ioi δ, (n κ : ℝ)
  have hW : Continuous fun x => V x - δ := hV.sub continuous_const
  have hC (x : Pos d) : |V x - δ| ≤ 1 + δ := by
    rw [abs_le]; constructor <;> linarith [h0 x, h1 x]
  set M : ℝ := (Fintype.card ι : ℝ) with hMdef
  -- the error is linear in `ε`
  let R : ℝ → ℝ := fun ε => (1 + ε * (1 + 2 * M)) * I +
    ∑ i, ((1 + δ) * (ε ^ 2 + ε + ε * ∫ x, f i x ^ 2) +
      h ^ 2 * ∑ j, 1 * (ε ^ 2 + ε + ε * ∫ x, g i j x ^ 2))
  have hR : Tendsto R (𝓝[>] 0) (𝓝 I) := by
    have hc : Continuous R := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [R] using this
  refine ge_of_tendsto hR ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  choose u hu hfu hgu using fun i => Gauss.h1_approx (hf i) (pow_pos hε0 2)
  have huL (i : ι) : MemLp (u i) 2 volume := (hu i).1.continuous.memLp_of_hasCompactSupport (hu i).2
  have huL' (i : ι) (j : Fin d) :
      MemLp (fun x => fderiv ℝ (u i) x (EuclideanSpace.single j 1)) 2 volume :=
    (Kinetic.isWeakGradient_of_contDiff (hu i).1 (hu i).2).memLp_grad j
  have hgu' (i : ι) (j : Fin d) :
      ∫ x, (g i j x - fderiv ℝ (u i) x (EuclideanSpace.single j 1)) ^ 2 ≤ ε ^ 2 :=
    (Finset.single_le_sum (f := fun j => ∫ x, (g i j x - fderiv ℝ (u i) x
      (EuclideanSpace.single j 1)) ^ 2) (fun j _ => integral_nonneg fun x => sq_nonneg _)
      (Finset.mem_univ j)).trans (hgu i)
  have hθ : 0 < 1 + ε * (1 + 2 * M) := by positivity
  -- the Gram matrix of the test functions
  have gram (c : ι → ℝ) : ∫ x, (∑ i, c i * u i x) ^ 2 ≤
      (1 + ε * (1 + 2 * M)) * ∑ i, c i ^ 2 := by
    have i1 := (memLp_comb (fun i => (hf i).memLp) c).integrable_sq
    have i2 (i : ι) : Integrable fun x => (f i x - u i x) ^ 2 :=
      ((hf i).memLp.sub (huL i)).integrable_sq
    have i3 : Integrable fun x => ∑ i, (f i x - u i x) ^ 2 := integrable_finsetSum _ fun i _ => i2 i
    have p (x : Pos d) : (∑ i, c i * u i x) ^ 2 ≤ (1 + ε) * (∑ i, c i * f i x) ^ 2 +
        (1 + 1 / ε) * (∑ i, c i ^ 2) * ∑ i, (f i x - u i x) ^ 2 := by
      have e1 : ∑ i, c i * u i x = (∑ i, c i * f i x) - ∑ i, c i * (f i x - u i x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have e2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c fun i => f i x - u i x
      rw [e1]
      set a := ∑ i, c i * f i x
      set b := ∑ i, c i * (f i x - u i x)
      have e3 : 0 ≤ (ε * a + b) ^ 2 / ε := by positivity
      have e4 : (ε * a + b) ^ 2 / ε = ε * a ^ 2 + 2 * a * b + 1 / ε * b ^ 2 := by
        field_simp; ring
      have e5 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1 + 1 / ε by positivity)
      rw [mul_assoc]
      nlinarith
    refine (integral_mono (memLp_comb huL c).integrable_sq
      ((i1.const_mul _).add (i3.const_mul _)) p).trans ?_
    have e1 := integral_add (i1.const_mul (1 + ε))
      (i3.const_mul ((1 + 1 / ε) * ∑ i, c i ^ 2))
    refine e1.le.trans ?_
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => i2 i]
    have e2 : ∑ i, ∫ x, (f i x - u i x) ^ 2 ≤ M * ε ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => hfu i).trans ?_
      simp [M]
    set K := ∑ i, c i ^ 2
    have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e3 : (1 + 1 / ε) * K * ∑ i, ∫ x, (f i x - u i x) ^ 2 ≤ (1 + 1 / ε) * K * (M * ε ^ 2) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    have e4 : (1 + 1 / ε) * K * (M * ε ^ 2) = K * M * (ε ^ 2 + ε) := by field_simp
    have e5 : (1 + ε) * ∫ x, (∑ i, c i * f i x) ^ 2 ≤ (1 + ε) * K :=
      mul_le_mul_of_nonneg_left (hG c) (by positivity)
    have hM : 0 ≤ K * M := by positivity
    nlinarith [mul_nonneg hM (mul_nonneg hε0.le (sub_nonneg.2 hε1))]
  have main := test_bound hV h0 h1 hn H (fun i => (⟨u i, hu i⟩ : TestFun d)) hθ gram
  refine le_trans ?_ (add_le_add_left main _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have q1 := (abs_le.1 (quad_close hW hC (hf i).memLp (huL i) hε0 (hfu i))).2
  have q2 : gradSq (u i) - ∑ j, 1 * (ε ^ 2 + ε + ε * ∫ x, g i j x ^ 2) ≤
      ∑ j, ∫ x, g i j x ^ 2 := by
    rw [gradSq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (abs_le.1 (quad_close (W := fun _ => 1) continuous_const (C := 1) (by simp)
      ((hf i).memLp_grad j) (huL' i j) hε0 (hgu' i j))).1
    simp only [one_mul] at this ⊢
    linarith
  have q3 := mul_le_mul_of_nonneg_left q2 (sq_nonneg h)
  rw [mul_sub] at q3
  change _ ≤ (∫ x, (V x - δ) * u i x ^ 2) - h ^ 2 * gradSq (u i) + _
  linarith

/-! ### Real and imaginary parts, and the sum over the family -/

/-- The real part (`b = true`) and the imaginary part (`b = false`) of an orbital without spin. -/
noncomputable def part (b : Bool) : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℝ :=
  (if b then Complex.reCLM else Complex.imCLM).comp
    ((EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ).restrictScalars ℝ)

theorem sum_part_sq (v : EuclideanSpace ℂ (Fin 1)) : ∑ b, part b v ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Complex.sq_norm, Complex.normSq_apply]
  simp [part, pow_two]

/-- Sum of the weighted squares of the two parts. -/
theorem sum_integral_part {W : Pos d → ℝ} (hW : Continuous W) {C : ℝ} (hC : ∀ x, |W x| ≤ C)
    {ψ : Pos d → EuclideanSpace ℂ (Fin 1)} (hψ : MemLp ψ 2 volume) :
    ∑ b, ∫ x, W x * part b (ψ x) ^ 2 = ∫ x, W x * ‖ψ x‖ ^ 2 := by
  have hb (b : Bool) : MemLp (fun x => part b (ψ x)) 2 volume := (part b).comp_memLp' hψ
  have hi (b : Bool) : Integrable fun x => W x * part b (ψ x) ^ 2 := by
    simpa only [sq] using integrable_weight hW hC (hb b) (hb b)
  rw [← integral_finsetSum _ fun b _ => hi b]
  simp only [← Finset.mul_sum, sum_part_sq]

/-- The square of the inner product with a real function. -/
theorem enorm_inner_sq (ψ : OneBody d 1) {φ : Pos d → ℝ} (hφ : MemLp φ 2 volume)
    (hΦ : MemLp (fun x => φ x • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1))) 2 volume) :
    ‖inner ℂ ψ hΦ.toLp‖ₑ ^ 2 = ENNReal.ofReal (∑ b, (∫ x, part b (ψ x) * φ x) ^ 2) := by
  have hi (b : Bool) : Integrable fun x => part b (ψ x) * φ x :=
    ((part b).comp_memLp' (Lp.memLp ψ)).integrable_mul hφ
  have e : inner ℂ ψ hΦ.toLp = ∫ x, (((part true (ψ x) * φ x : ℝ) : ℂ) -
      ((part false (ψ x) * φ x : ℝ) : ℂ) * Complex.I) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ.coeFn_toLp] with x hx
    rw [hx, PiLp.inner_apply]
    apply Complex.ext <;> simp [part, mul_comm]
  rw [e, integral_sub (hi true).ofReal ((hi false).ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp
  ring

/-- Real sums from sums in `[0,∞]`. -/
theorem hasSum_of_ofReal {α : Type*} {a : α → ℝ} (h0 : ∀ i, 0 ≤ a i) {S : ℝ} (hS : 0 ≤ S)
    (h : ∑' i, ENNReal.ofReal (a i) = ENNReal.ofReal S) : HasSum a S := by
  have h1 := ENNReal.hasSum_toReal (f := fun i => ENNReal.ofReal (a i))
    (by rw [h]; exact ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top, h, ENNReal.toReal_ofReal hS] at h1
  simpa only [ENNReal.toReal_ofReal (h0 _)] using h1

/-- `∑_n ∫ W |ψ_n|² = ∫ W ρ` if `∑_n |ψ_n|² = ρ`. -/
theorem hasSum_density {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) {α : Type*} [Countable α]
    {ψ : α → OneBody d 1} (hψ : ∀ᵐ x, ∑' n, ‖ψ n x‖ₑ ^ 2 = ENNReal.ofReal (ρ x)) {W : Pos d → ℝ}
    (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x) {C : ℝ} (hC : ∀ x, |W x| ≤ C) :
    HasSum (fun n => ∫ x, W x * ‖ψ n x‖ ^ 2) (∫ x, W x * ρ x) := by
  have h0 : 0 ≤ᵐ[volume] fun x => W x * ρ x := by
    filter_upwards [hρ.nonneg] with x hx using mul_nonneg (hW0 x) hx
  have hi : Integrable fun x => W x * ρ x :=
    hρ.integrable.bdd_mul (c := C) hW.aestronglyMeasurable (.of_forall hC)
  refine hasSum_of_ofReal (fun n => integral_nonneg fun x => mul_nonneg (hW0 x) (sq_nonneg _))
    (integral_nonneg_of_ae h0) ?_
  have e (n : α) : ENNReal.ofReal (∫ x, W x * ‖ψ n x‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (W x) * ‖ψ n x‖ₑ ^ 2 := by
    have hn : Integrable fun x => W x * ‖ψ n x‖ ^ 2 :=
      ((Lp.memLp (ψ n)).integrable_norm_pow (by norm_num)).bdd_mul (c := C)
        hW.aestronglyMeasurable (.of_forall hC)
    rw [ofReal_integral_eq_lintegral_ofReal hn
      (.of_forall fun x => mul_nonneg (hW0 x) (sq_nonneg _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hW0 x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e]
  have hm (n : α) : AEMeasurable fun x => ENNReal.ofReal (W x) * ‖ψ n x‖ₑ ^ 2 :=
    hW.measurable.ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable (ψ n)).eNorm.pow_const 2)
  rw [ofReal_integral_eq_lintegral_ofReal hi h0, ← lintegral_tsum hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hψ] with x hx
  rw [ENNReal.tsum_mul_left, hx, ENNReal.ofReal_mul (hW0 x)]

/-- The bound for one admissible operator of finite kinetic energy. -/
theorem admissible_bound {ρ : Pos d → ℝ} (hρ : IsH1Density ρ)
    {V : Pos d → ℝ} (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x)
    (h1 : ∀ x, V x ≤ 1) {h δ : ℝ} (hδ : 0 ≤ δ) {n : ℝ → ℕ}
    (hn : IntegrableOn (fun κ => (n κ : ℝ)) (Ioi δ))
    (H : ∀ κ > δ, ∃ Λ : TestFun d →ₗ[ℝ] (Fin (n κ) → ℝ), ∀ u : TestFun d, Λ u = 0 →
      ∫ x, (V x - κ) * (u : Pos d → ℝ) x ^ 2 ≤ h ^ 2 * gradSq (u : Pos d → ℝ))
    {γ : OneBody d 1 →L[ℂ] OneBody d 1} (hγ : Admissible γ ρ) (hk : kinetic γ ≠ ⊤) :
    (∫ x, V x * ρ x) - δ * (∫ x, ρ x) - ∫ κ in Ioi δ, (n κ : ℝ) ≤ h ^ 2 * (kinetic γ).toReal := by
  obtain ⟨w, ψ, hw, hB, hd, hkin⟩ := hγ.exists_bessel hρ
  have : Countable w := hw
  have hV' (x : Pos d) : |V x| ≤ 1 := by rw [abs_of_nonneg (h0 x)]; exact h1 x
  have hW : Continuous fun x => V x - δ := hV.sub continuous_const
  have hC (x : Pos d) : |V x - δ| ≤ 1 + δ := by
    rw [abs_le]; constructor <;> linarith [h0 x, h1 x]
  rw [hkin] at hk ⊢
  -- every orbital has a weak gradient
  have hfin (m : w) : MemH1 (ψ m) :=
    Kinetic.dirichlet_lt_top_iff.1 (ne_top_of_tsum_ne_top hk m).lt_top
  choose G hG using hfin
  -- the three sums
  have s1 := hasSum_density hρ hd hV h0 hV'
  have s2 := hasSum_density hρ hd (W := fun _ => 1) continuous_const (by simp) (C := 1) (by simp)
  have s3 : HasSum (fun m => (dirichlet (ψ m)).toReal) (∑' m, dirichlet (ψ m)).toReal := by
    have := ENNReal.hasSum_toReal hk
    rwa [← ENNReal.tsum_toReal_eq fun m => ne_top_of_tsum_ne_top hk m] at this
  have s4 := (s1.sub (s2.mul_left δ)).sub (s3.mul_left (h ^ 2))
  simp only [one_mul] at s4
  have key := hasSum_le_of_sum_le s4 (c := ∫ κ in Ioi δ, (n κ : ℝ)) fun F => ?_
  · linarith
  -- finitely many orbitals
  have fam := family_bound hV h0 h1 hδ hn H (ι := F × Bool)
    (f := fun i x => part i.2 (ψ i.1 x)) (g := fun i j x => part i.2 (G i.1 j x))
    (fun i => (hG i.1).comp_clm (part i.2)) (gram_le (fun i => (part i.2).comp_memLp'
      (Lp.memLp (ψ i.1))) fun φ hφ => ?_)
  · refine le_of_eq_of_le ?_ fam
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_sub_distrib, sum_integral_part hW hC (Lp.memLp (ψ m)), ← Finset.mul_sum,
      Finset.sum_comm]
    have e1 (j : Fin d) : ∑ b, ∫ x, part b (G m j x) ^ 2 = ∫ x, ‖G m j x‖ ^ 2 := by
      simpa only [one_mul] using sum_integral_part (W := fun _ => 1) continuous_const (C := 1)
        (by simp) ((hG m).memLp_grad j)
    have e2 : (dirichlet (ψ m)).toReal = ∑ j, ∫ x, ‖G m j x‖ ^ 2 := by
      rw [Kinetic.dirichlet_eq (hG m), ENNReal.toReal_sum fun j _ =>
        (Kinetic.lintegral_sq_lt_top ((hG m).memLp_grad j)).ne]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Sphere.lintegral_enorm_sq_eq ((hG m).memLp_grad j),
        ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]
    have i1 : Integrable fun x => ‖ψ m x‖ ^ 2 := (Lp.memLp (ψ m)).integrable_norm_pow (by norm_num)
    have i2 : Integrable fun x => V x * ‖ψ m x‖ ^ 2 :=
      i1.bdd_mul (c := 1) hV.aestronglyMeasurable (.of_forall hV')
    have e3 : ∫ x, (V x - δ) * ‖ψ m x‖ ^ 2 =
        (∫ x, V x * ‖ψ m x‖ ^ 2) - δ * ∫ x, ‖ψ m x‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_sub i2 (i1.const_mul δ)]
      exact integral_congr_ae (.of_forall fun x => by ring)
    simp only [e1]
    rw [e2, e3]
  · -- Bessel's inequality for the parts
    have hΦ := Sphere.memLp_two_smul hφ (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1))
    have b1 := (sum_le_tsum F).trans (hB hΦ.toLp)
    simp only [enorm_inner_sq _ hφ hΦ] at b1
    have b2 : ‖hΦ.toLp‖ₑ ^ 2 = ENNReal.ofReal (∫ x, φ x ^ 2) := by
      rw [Kinetic.enorm_sq_eq_lintegral]
      have : ∫⁻ x, ‖(hΦ.toLp : OneBody d 1) x‖ₑ ^ 2 =
          ∫⁻ x, ‖φ x • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1))‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hΦ.coeFn_toLp] with x hx
        rw [hx]
      rw [this, Sphere.lintegral_enorm_sq_eq hΦ]
      simp [norm_smul]
    rw [b2, ← ENNReal.ofReal_sum_of_nonneg fun m _ => Finset.sum_nonneg fun b _ => sq_nonneg _,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sq_nonneg _)] at b1
    rw [Fintype.sum_prod_type]
    rwa [← Finset.sum_coe_sort F] at b1

end NextOrder.Fourth.G13

namespace NextOrder.Fourth.Gauss

/-- A2.  **Duality with a bound for the number of negative directions.**  If for every `κ > δ` the
form `h² ∫ |∇u|² - ∫ (V - κ) u²` is nonnegative on the test functions that are killed by `n κ`
linear functionals, then `∫ V ρ - δ ∫ ρ - ∫_δ^∞ n(κ) dκ ≤ h² T(ρ)`. -/
theorem dual_count {d : ℕ} (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : IsH1Density ρ)
    (hT : energyT .whole ρ ≠ 0) {V : Pos d → ℝ} (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x)
    (h1 : ∀ x, V x ≤ 1) {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) {n : ℝ → ℕ}
    (hn : IntegrableOn (fun κ => (n κ : ℝ)) (Ioi δ))
    (H : ∀ κ > δ, ∃ Λ : TestFun d →ₗ[ℝ] (Fin (n κ) → ℝ), ∀ u : TestFun d, Λ u = 0 →
      ∫ x, (V x - κ) * (u : Pos d → ℝ) x ^ 2 ≤ h ^ 2 * gradSq (u : Pos d → ℝ)) :
    (∫ x, V x * ρ x) - δ * (∫ x, ρ x) - ∫ κ in Ioi δ, (n κ : ℝ) ≤ h ^ 2 * energyT .whole ρ := by
  have _ := hd -- the proof works in every dimension
  have e : energyT .whole ρ = (Kinetic.kineticInf 1 ρ).toReal := rfl
  have ht : Kinetic.kineticInf 1 ρ ≠ ⊤ := fun ht => hT (by rw [e, ht, ENNReal.toReal_top])
  have hh2 : 0 < h ^ 2 := by positivity
  rw [e, ← div_le_iff₀' hh2, ← ENNReal.ofReal_le_iff_le_toReal ht]
  refine le_iInf₂ fun γ hγ => ?_
  by_cases hk : kinetic γ = ⊤
  · rw [hk]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal hk, div_le_iff₀' hh2]
    exact G13.admissible_bound hρ hV h0 h1 hδ hn H hγ hk

end NextOrder.Fourth.Gauss
