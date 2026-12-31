/-
D69N formalization, the route to `WitnessHartree`: node F2, the second-order formula.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# F2, the second-order formula

`F2_SecondOrder_holds` proves `F2_SecondOrder` (`D69N/Route/Statements.lean`).  This is a
self-contained lemma of Hilbert-space perturbation theory (written proof: `notes/PROOF-DIPOLE.md`
§3, Lemma 3.1, parts (a)–(d), node P1 N22); it has no inputs from other route nodes.

The constant delivered is `C = (8/7) (γ+1)/γ`, which dominates the `(8/7) c_T²` of part (a) and the
`c_T²` of part (c), with `c_T² = 1 + 1/γ`.  The whole argument is: test the residual hypothesis
with `h = χ`, `u`, `χ + κ w`, `k`, use `T(·,u) = 0`, `⟨u,·⟩`-orthogonality, and the self-adjointness
of `B`, and absorb `(γ/8)‖χ‖² ≤ T(χ)/8` into the Gårding lower bound `γ‖ιz‖² ≤ (T z z).re` that
holds for every `z ⟂ u`. -/

set_option autoImplicit false

@[expose] public section

open scoped ComplexConjugate

namespace D69N

/-- **F2, second-order formula.**  For `γ > 0` there is `C = (8/7)(γ+1)/γ > 0` so that, for a
Hermitian form `T` on a complex Hilbert space `V ↪ H` with `T(·,u) = 0`, `‖u‖ = 1`,
`T(f) ≥ γ‖f - ⟨u,f⟩u‖²`, a bounded self-adjoint `B` on `H` with `‖B‖ + |δ| ≤ γ/8`, and
`ψ = κ u + χ` (`χ ⟂ u`, `κ ∈ ℂ` arbitrary) with `|T(h,ψ) + ⟨h,(B-δ)ψ⟩| ≤ ε‖h‖_T` for all `h`:
(a) `‖χ‖_T ≤ C(‖Bu‖|κ| + ε)`; (b) `|κ||δ - ⟨u,Bu⟩| ≤ ‖Bu‖‖χ‖ + ε`; (c) if `w ⟂ u` and
`Tw = Bu - ⟨u,Bu⟩u`, then `‖χ + κw‖_T ≤ C((‖B‖+|δ|)‖χ‖ + ε)`; (d) if `k ⟂ u` and `Tk = g`, then
`|⟨g,χ⟩ + κ⟨k,Bu⟩ + ⟨Bk,χ⟩ - δ⟨k,χ⟩| ≤ ε‖k‖_T`.  Here `‖h‖_T = (T(h,h) + ‖h‖²)^{1/2}`. -/
theorem F2_SecondOrder_holds : F2_SecondOrder := by
  intro γ hγ
  refine ⟨8 / 7 * ((γ + 1) / γ), by positivity, ?_⟩
  intro V H _ _ _ _ _ _ ι T B u χ κ δ ε hTherm hsa hu hTu hgard hχu hBδ hε hres
  -- self-adjoint relation
  have hBadj : B.adjoint = B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hsa
  have hBsa : ∀ x y : H, (inner ℂ x (B y) : ℂ) = inner ℂ (B x) y := by
    intro x y; rw [← ContinuousLinearMap.adjoint_inner_left, hBadj]
  -- T h (κ•u+χ) = T h χ
  have hTψ : ∀ h : V, T h (κ • u + χ) = T h χ := by
    intro h; rw [map_add, map_smul, hTu h, smul_zero, zero_add]
  -- χ ⟂ u on the H side
  have hχu' : (inner ℂ (ι χ) (ι u) : ℂ) = 0 := by
    rw [← inner_conj_symm, hχu, map_zero]
  -- diagonal nonneg
  have hTnn : ∀ z : V, 0 ≤ (T z z).re := fun z => le_trans (by positivity) (hgard z)
  -- tNorm facts
  have htsq : ∀ z : V, tNorm ι T z ^ 2 = (T z z).re + ‖ι z‖ ^ 2 := by
    intro z; rw [tNorm, Real.sq_sqrt (add_nonneg (hTnn z) (sq_nonneg _))]
  have htnn : ∀ z : V, 0 ≤ tNorm ι T z := fun z => Real.sqrt_nonneg _
  have hnorm_le : ∀ z : V, ‖ι z‖ ≤ tNorm ι T z := by
    intro z
    have h1 : ‖ι z‖ ^ 2 ≤ tNorm ι T z ^ 2 := by rw [htsq z]; linarith [hTnn z]
    calc ‖ι z‖ = Real.sqrt (‖ι z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (tNorm ι T z ^ 2) := Real.sqrt_le_sqrt h1
      _ = tNorm ι T z := Real.sqrt_sq (Real.sqrt_nonneg _)
  -- Gårding for u-orthogonal vectors
  have horth : ∀ z : V, (inner ℂ (ι u) (ι z) : ℂ) = 0 → γ * ‖ι z‖ ^ 2 ≤ (T z z).re := by
    intro z hz; have := hgard z; rwa [hz, zero_smul, sub_zero] at this
  -- endgame: (T z z).re ≤ M * tNorm z with z ⟂ u gives tNorm z ≤ (γ+1)/γ * M
  have hfin : ∀ (z : V) (M : ℝ), (inner ℂ (ι u) (ι z) : ℂ) = 0 → 0 ≤ M →
      (T z z).re ≤ M * tNorm ι T z → tNorm ι T z ≤ (γ + 1) / γ * M := by
    intro z M hz hM hle
    have hz2 := horth z hz
    have ht2 := htsq z
    have hmain : γ * tNorm ι T z ^ 2 ≤ (γ + 1) * M * tNorm ι T z := by
      nlinarith [hz2, ht2, hle, hTnn z, hγ, htnn z, mul_le_mul_of_nonneg_left hle hγ.le]
    rcases eq_or_lt_of_le (htnn z) with h0 | h0
    · rw [← h0]; exact mul_nonneg (div_nonneg (by linarith) hγ.le) hM
    · have h4 : γ * tNorm ι T z ≤ (γ + 1) * M :=
        le_of_mul_le_mul_right (by nlinarith [hmain]) h0
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; nlinarith [h4]
  -- general expansion of ⟨y, Bψ - δψ⟩ when y ⟂ u (on the H side)
  have hBresExp : ∀ (y : H), (inner ℂ y (ι u) : ℂ) = 0 →
      (inner ℂ y (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ)) : ℂ)
        = κ * inner ℂ y (B (ι u)) + inner ℂ y (B (ι χ)) - (δ : ℂ) * inner ℂ y (ι χ) := by
    intro y hy
    simp only [map_add, map_smul, smul_add, smul_smul, inner_add_right, inner_sub_right,
      inner_smul_right, hy]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- part (a)
    have hnormBres : ‖inner ℂ (ι χ) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))‖
        ≤ ‖B (ι u)‖ * ‖κ‖ * ‖ι χ‖ + (‖B‖ + |δ|) * ‖ι χ‖ ^ 2 := by
      rw [hBresExp (ι χ) hχu']
      have t1 : ‖κ * inner ℂ (ι χ) (B (ι u))‖ ≤ ‖B (ι u)‖ * ‖κ‖ * ‖ι χ‖ := by
        rw [norm_mul]
        calc ‖κ‖ * ‖inner ℂ (ι χ) (B (ι u))‖ ≤ ‖κ‖ * (‖ι χ‖ * ‖B (ι u)‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖B (ι u)‖ * ‖κ‖ * ‖ι χ‖ := by ring
      have t2 : ‖inner ℂ (ι χ) (B (ι χ))‖ ≤ ‖B‖ * ‖ι χ‖ ^ 2 := by
        calc ‖inner ℂ (ι χ) (B (ι χ))‖ ≤ ‖ι χ‖ * ‖B (ι χ)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ι χ‖ * (‖B‖ * ‖ι χ‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
          _ = ‖B‖ * ‖ι χ‖ ^ 2 := by ring
      have t3 : ‖(δ : ℂ) * inner ℂ (ι χ) (ι χ)‖ ≤ |δ| * ‖ι χ‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |δ| * ‖inner ℂ (ι χ) (ι χ)‖ ≤ |δ| * (‖ι χ‖ * ‖ι χ‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
          _ = |δ| * ‖ι χ‖ ^ 2 := by ring
      calc ‖κ * inner ℂ (ι χ) (B (ι u)) + inner ℂ (ι χ) (B (ι χ)) - (δ : ℂ) * inner ℂ (ι χ) (ι χ)‖
          ≤ ‖κ * inner ℂ (ι χ) (B (ι u))‖ + ‖inner ℂ (ι χ) (B (ι χ))‖
              + ‖(δ : ℂ) * inner ℂ (ι χ) (ι χ)‖ := by
            have h5 := norm_sub_le (κ * inner ℂ (ι χ) (B (ι u)) + inner ℂ (ι χ) (B (ι χ)))
              ((δ : ℂ) * inner ℂ (ι χ) (ι χ))
            have h6 := norm_add_le (κ * inner ℂ (ι χ) (B (ι u))) (inner ℂ (ι χ) (B (ι χ)))
            linarith
        _ ≤ ‖B (ι u)‖ * ‖κ‖ * ‖ι χ‖ + (‖B‖ + |δ|) * ‖ι χ‖ ^ 2 := by
              rw [add_mul]; linarith [t1, t2, t3]
    have baseA : (T χ χ).re
        ≤ ε * tNorm ι T χ + ‖B (ι u)‖ * ‖κ‖ * ‖ι χ‖ + (‖B‖ + |δ|) * ‖ι χ‖ ^ 2 := by
      have hr := hres χ
      rw [hTψ χ] at hr
      have e : (T χ χ).re
          = (T χ χ + inner ℂ (ι χ) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))).re
            - (inner ℂ (ι χ) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))).re := by
        rw [Complex.add_re]; ring
      rw [e]
      have b1 : (T χ χ + inner ℂ (ι χ) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))).re
          ≤ ε * tNorm ι T χ := le_trans (Complex.re_le_norm _) hr
      have b2 : -(inner ℂ (ι χ) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))).re
          ≤ ‖B (ι u)‖ * ‖κ‖ * ‖ι χ‖ + (‖B‖ + |δ|) * ‖ι χ‖ ^ 2 :=
        le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)) hnormBres
      linarith [b1, b2]
    have habs : (‖B‖ + |δ|) * ‖ι χ‖ ^ 2 ≤ 1 / 8 * (T χ χ).re := by
      have h1 : (‖B‖ + |δ|) * ‖ι χ‖ ^ 2 ≤ γ / 8 * ‖ι χ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hBδ (sq_nonneg _)
      nlinarith [h1, horth χ hχu]
    have hcross : ‖B (ι u)‖ * ‖κ‖ * ‖ι χ‖ ≤ ‖B (ι u)‖ * ‖κ‖ * tNorm ι T χ :=
      mul_le_mul_of_nonneg_left (hnorm_le χ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hAbound : (T χ χ).re ≤ 8 / 7 * (‖B (ι u)‖ * ‖κ‖ + ε) * tNorm ι T χ := by
      nlinarith [baseA, habs, hcross, htnn χ]
    calc tNorm ι T χ
        ≤ (γ + 1) / γ * (8 / 7 * (‖B (ι u)‖ * ‖κ‖ + ε)) :=
          hfin χ _ hχu (by positivity) hAbound
      _ = 8 / 7 * ((γ + 1) / γ) * (‖B (ι u)‖ * ‖κ‖ + ε) := by ring
  · -- part (b)
    have htu1 : tNorm ι T u = 1 := by
      rw [tNorm, hTu u, Complex.zero_re, hu, zero_add, one_pow, Real.sqrt_one]
    have e0 : (T u) (κ • u + χ) = 0 := by rw [hTψ u, hTherm u χ, hTu χ, map_zero]
    have hexp : (inner ℂ (ι u) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ)) : ℂ)
        = inner ℂ (B (ι u)) (ι χ) - κ * ((δ : ℂ) - inner ℂ (ι u) (B (ι u))) := by
      simp only [map_add, map_smul, smul_add, smul_smul, inner_add_right, inner_sub_right,
        inner_smul_right, hχu]
      rw [hBsa (ι u) (ι χ), inner_self_eq_norm_sq_to_K, hu]
      push_cast; ring
    have hreu : (T u) (κ • u + χ)
          + inner ℂ (ι u) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))
        = inner ℂ (B (ι u)) (ι χ) - κ * ((δ : ℂ) - inner ℂ (ι u) (B (ι u))) := by
      rw [e0, zero_add, hexp]
    have hb := hres u
    rw [hreu, htu1, mul_one] at hb
    have key : ‖κ * ((δ : ℂ) - inner ℂ (ι u) (B (ι u)))‖ ≤ ‖inner ℂ (B (ι u)) (ι χ)‖ + ε := by
      have h7 := norm_sub_le (inner ℂ (B (ι u)) (ι χ))
        (inner ℂ (B (ι u)) (ι χ) - κ * ((δ : ℂ) - inner ℂ (ι u) (B (ι u))))
      rw [sub_sub_cancel] at h7
      linarith [h7, hb]
    calc ‖κ‖ * ‖(δ : ℂ) - inner ℂ (ι u) (B (ι u))‖
        = ‖κ * ((δ : ℂ) - inner ℂ (ι u) (B (ι u)))‖ := (norm_mul _ _).symm
      _ ≤ ‖inner ℂ (B (ι u)) (ι χ)‖ + ε := key
      _ ≤ ‖B (ι u)‖ * ‖ι χ‖ + ε := by
            linarith [norm_inner_le_norm (𝕜 := ℂ) (B (ι u)) (ι χ)]
  · -- part (c)
    intro w hwu hTw
    have hζu : (inner ℂ (ι u) (ι (χ + κ • w)) : ℂ) = 0 := by
      rw [map_add, map_smul, inner_add_right, inner_smul_right, hχu, hwu]; ring
    have hζu' : (inner ℂ (ι (χ + κ • w)) (ι u) : ℂ) = 0 := by
      rw [← inner_conj_symm, hζu, map_zero]
    have hTζw : (T (χ + κ • w)) w = inner ℂ (ι (χ + κ • w)) (B (ι u)) := by
      rw [hTw (χ + κ • w), inner_sub_right, inner_smul_right, hζu']; ring
    have hexpζ := hBresExp (ι (χ + κ • w)) hζu'
    have hsplit : (T (χ + κ • w)) (χ + κ • w)
        = (T (χ + κ • w)) (κ • u + χ) + κ * inner ℂ (ι (χ + κ • w)) (B (ι u)) := by
      have hh := map_add (T (χ + κ • w)) χ (κ • w)
      rw [map_smul] at hh
      rw [hh, smul_eq_mul, hTζw, ← hTψ (χ + κ • w)]
    have hζeq : (T (χ + κ • w)) (χ + κ • w)
          + inner ℂ (ι (χ + κ • w)) (B (ι χ)) - (δ : ℂ) * inner ℂ (ι (χ + κ • w)) (ι χ)
        = (T (χ + κ • w)) (κ • u + χ)
          + inner ℂ (ι (χ + κ • w)) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ)) := by
      rw [hsplit, hexpζ]; ring
    have hA : (T (χ + κ • w)) (χ + κ • w)
        = ((T (χ + κ • w)) (κ • u + χ)
            + inner ℂ (ι (χ + κ • w)) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ)))
          - inner ℂ (ι (χ + κ • w)) (B (ι χ)) + (δ : ℂ) * inner ℂ (ι (χ + κ • w)) (ι χ) := by
      linear_combination hζeq
    have hPnorm : ‖inner ℂ (ι (χ + κ • w)) (B (ι χ))‖ ≤ ‖B‖ * ‖ι χ‖ * ‖ι (χ + κ • w)‖ := by
      calc ‖inner ℂ (ι (χ + κ • w)) (B (ι χ))‖ ≤ ‖ι (χ + κ • w)‖ * ‖B (ι χ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖ι (χ + κ • w)‖ * (‖B‖ * ‖ι χ‖) :=
            mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
        _ = ‖B‖ * ‖ι χ‖ * ‖ι (χ + κ • w)‖ := by ring
    have hQnorm : ‖(δ : ℂ) * inner ℂ (ι (χ + κ • w)) (ι χ)‖ ≤ |δ| * ‖ι χ‖ * ‖ι (χ + κ • w)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |δ| * ‖inner ℂ (ι (χ + κ • w)) (ι χ)‖ ≤ |δ| * (‖ι (χ + κ • w)‖ * ‖ι χ‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
        _ = |δ| * ‖ι χ‖ * ‖ι (χ + κ • w)‖ := by ring
    have hCbound : ((T (χ + κ • w)) (χ + κ • w)).re
        ≤ ((‖B‖ + |δ|) * ‖ι χ‖ + ε) * tNorm ι T (χ + κ • w) := by
      rw [hA, Complex.add_re, Complex.sub_re]
      have b1 : ((T (χ + κ • w)) (κ • u + χ)
            + inner ℂ (ι (χ + κ • w)) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ))).re
          ≤ ε * tNorm ι T (χ + κ • w) := le_trans (Complex.re_le_norm _) (hres (χ + κ • w))
      have b2 : -(inner ℂ (ι (χ + κ • w)) (B (ι χ))).re ≤ ‖B‖ * ‖ι χ‖ * ‖ι (χ + κ • w)‖ :=
        le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)) hPnorm
      have b3 : ((δ : ℂ) * inner ℂ (ι (χ + κ • w)) (ι χ)).re ≤ |δ| * ‖ι χ‖ * ‖ι (χ + κ • w)‖ :=
        le_trans (Complex.re_le_norm _) hQnorm
      have hnz := hnorm_le (χ + κ • w)
      nlinarith [b1, b2, b3,
        mul_le_mul_of_nonneg_left hnz (mul_nonneg (norm_nonneg B) (norm_nonneg (ι χ))),
        mul_le_mul_of_nonneg_left hnz (mul_nonneg (abs_nonneg δ) (norm_nonneg (ι χ)))]
    have hMc : (0 : ℝ) ≤ (‖B‖ + |δ|) * ‖ι χ‖ + ε := by positivity
    calc tNorm ι T (χ + κ • w)
        ≤ (γ + 1) / γ * ((‖B‖ + |δ|) * ‖ι χ‖ + ε) :=
          hfin (χ + κ • w) _ hζu hMc hCbound
      _ ≤ 8 / 7 * ((γ + 1) / γ) * ((‖B‖ + |δ|) * ‖ι χ‖ + ε) := by
          nlinarith [mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ γ + 1) hγ.le) hMc]
  · -- part (d)
    intro k g hku hk
    have hku' : (inner ℂ (ι k) (ι u) : ℂ) = 0 := by rw [← inner_conj_symm, hku, map_zero]
    have e1 : (T k) (κ • u + χ) = inner ℂ g (ι χ) := by
      rw [hTψ k, hTherm k χ, hk χ, inner_conj_symm]
    have e2 : (inner ℂ (ι k) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ)) : ℂ)
        = κ * inner ℂ (ι k) (B (ι u)) + inner ℂ (B (ι k)) (ι χ)
          - (δ : ℂ) * inner ℂ (ι k) (ι χ) := by
      rw [hBresExp (ι k) hku', hBsa (ι k) (ι χ)]
    have hcomb : inner ℂ g (ι χ) + κ * inner ℂ (ι k) (B (ι u)) + inner ℂ (B (ι k)) (ι χ)
          - (δ : ℂ) * inner ℂ (ι k) (ι χ)
        = (T k) (κ • u + χ) + inner ℂ (ι k) (B (ι (κ • u + χ)) - (δ : ℂ) • ι (κ • u + χ)) := by
      rw [e1, e2]; ring
    rw [hcomb]; exact hres k

end D69N
