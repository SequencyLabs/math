/-
D69N formalization, the route to `WitnessHartree`: node H3 of `BLUEPRINT.md`, Hardy's inequality
and the operator core of the one-proton Hamiltonian.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.OperatorCoreAux
public import D69N.Route.OperatorCoreAuxHardy

/-!
# Hardy's inequality and the operator core (node H3)

The statement `H3_OperatorCore` (file `D69N/Route/Statements.lean`) is the conjunction of

* **Hardy's inequality.**  For every `u ∈ H¹((ℝ³))` the function `|u|²/|x|²` is integrable and
  `∫ |u|²/|x|² ≤ 4 Σ_a ∫ |∂_a u|²`.  (Here the single electron lives in `ℝ³`; `x 0` is its
  position.)
* **The operator core.**  If `u ∈ H¹` and `h u = G ∈ L²` weakly, there are test functions
  `u_m → u`, `∇u_m → ∇u`, `h u_m → G` in `L²`, preserving the parities of `u`.

`H3_OperatorCore_holds` proves both.  Hardy's inequality is `H3_hardy` in
`D69N/Route/OperatorCoreAuxHardy.lean`.

## Proof of the second part

Let `V = -1/|x|` (`atomPot`) and `h u = G` weakly.  By Hardy's inequality `V u ∈ L²`, so the weak
Laplacian `Δu = 2 (V u - G)` is in `L²` (`OperatorCore.weakLaplacian`).  Take
`U_m = χ_m (ρ_m ⋆ u)`, `ρ_m` the mollifier and `χ_m` the cutoff at radius `m + 1`.

* `Δ(ρ_m ⋆ u) = ρ_m ⋆ Δu` (`OperatorCore.sum_partialDeriv_mollify`), hence
  `h (ρ_m ⋆ u) - G = (ρ_m ⋆ G - G) - (ρ_m ⋆ (V u) - V u) + V (ρ_m ⋆ u - u)`
  (`OperatorCore.hOp_mollify`).  The first two terms tend to `0` in `L²`, and by Hardy's inequality
  `‖V (ρ_m ⋆ u - u)‖ ≤ 2 ‖ρ_m ⋆ ∇u - ∇u‖ → 0` (`OperatorCore.tendsto_atomPot_mul_mollify`).
* `h (χ_m v) = χ_m h v - ∇χ_m·∇v - ½ Δχ_m v` (`OperatorCore.hOp_mul`), with `∇χ_m`, `Δχ_m` of
  size `O(1/m)`.
* `ρ_m` and `χ_m` depend on `|x|` only, so `U_m` is even in every coordinate in which `u` is even.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

namespace OperatorCore

/-! ## The potential and Hardy's inequality -/

theorem measurable_atomPot : Measurable atomPot :=
  ((measurable_const.div (continuous_apply (0 : Fin 1)).norm.measurable)).neg

/-- `|(1/|x|) w|² = |w|²/|x|²`. -/
theorem norm_atomPot_mul_sq (w : Pos 1 → ℂ) (x : Pos 1) :
    ‖(atomPot x : ℂ) * w x‖ ^ 2 = ‖w x‖ ^ 2 / ‖x 0‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, atomPot, neg_sq, div_pow,
    one_pow]
  ring

/-- `u/|x| ∈ L²` for `u ∈ H¹(ℝ³)`, by Hardy's inequality. -/
theorem memLp_atomPot_mul (u : H1Fun 1) :
    MemLp (fun x => (atomPot x : ℂ) * u.ψ x) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
  · exact (Complex.measurable_ofReal.comp measurable_atomPot).aestronglyMeasurable.mul
      u.ψ_memLp.aestronglyMeasurable
  · simp only [norm_atomPot_mul_sq]
    exact (H3_hardy u).1

/-- If `h u = G` weakly for `u ∈ H¹(ℝ³)`, then `Δu = 2 (-u/|x| - G)` weakly. -/
theorem weakLaplacian {u : H1Fun 1} {G : Pos 1 → ℂ} (hG : MemLp G 2 volume)
    (h : WeakEq atomPot u G) (φ : Pos 1 → ℂ) (hφ : IsTestFunction φ) :
    ∑ j, ∑ a, ∫ x, u.grad j a x * partialDeriv φ j a x
      = -∫ x, (2 * (((atomPot x : ℂ) * u.ψ x) - G x)) * φ x := by
  have h1 := h _ hφ.conj
  simp only [partialDeriv_conj hφ, Complex.conj_conj] at h1
  have i1 : Integrable fun x => ((atomPot x : ℂ) * u.ψ x) * φ x :=
    (memLp_atomPot_mul u).integrable_mul hφ.memLp_two
  have i2 : Integrable fun x => G x * φ x := hG.integrable_mul hφ.memLp_two
  have e1 : ∫ x, (2 * (((atomPot x : ℂ) * u.ψ x) - G x)) * φ x
      = 2 * ((∫ x, ((atomPot x : ℂ) * u.ψ x) * φ x) - ∫ x, G x * φ x) := by
    rw [← integral_sub i1 i2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : ∫ x, (atomPot x : ℂ) * (u.ψ x * φ x) = ∫ x, ((atomPot x : ℂ) * u.ψ x) * φ x :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  simp only [mul_comm (φ _), mul_comm (partialDeriv φ _ _ _)] at h1
  rw [e2] at h1
  rw [e1]
  linear_combination 2 * h1

/-- If `h u = G` weakly then
`h (ρ_n ⋆ u) = ρ_n ⋆ G - ρ_n ⋆ (V u) + V (ρ_n ⋆ u)` at every point, `V = -1/|x|`. -/
theorem hOp_mollify (n : ℕ) {u : H1Fun 1} {G : Pos 1 → ℂ} (hG : MemLp G 2 volume)
    (h : WeakEq atomPot u G) (x : Pos 1) :
    hOp (mollify n u.ψ) x = mollify n G x - mollify n (fun x => (atomPot x : ℂ) * u.ψ x) x
      + (atomPot x : ℂ) * mollify n u.ψ x := by
  have hloc : ∀ {f : Pos 1 → ℂ}, MemLp f 2 volume → LocallyIntegrable f volume := fun hf =>
    hf.locallyIntegrable one_le_two
  have h1 := sum_partialDeriv_mollify n (fun j a => hloc (u.grad_memLp j a))
    (weakLaplacian hG h) x
  have h2 := congrFun (mollify_smul n 2 ((fun x => (atomPot x : ℂ) * u.ψ x) - G)) x
  rw [mollify_sub n (hloc (memLp_atomPot_mul u)) (hloc hG)] at h2
  simp only [Pi.sub_apply] at h2
  rw [h2] at h1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at h1
  have hpd : ∀ a, partialDeriv (mollify n u.ψ) 0 a = mollify n (u.grad 0 a) := fun a =>
    partialDeriv_mollify_of_hasWeakPartial n (hloc u.ψ_memLp) (u.weak 0 a)
  simp only [hOp, hpd, h1]
  ring

/-- `h (χ v) = χ (h v) - Σ_a (∂_aχ ∂_a v + ½ ∂_a²χ v)` for smooth `χ`, `v`. -/
theorem hOp_mul {χ v : Pos 1 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hv : ContDiff ℝ ∞ v) (x : Pos 1) :
    hOp (fun x => χ x * v x) x = χ x * hOp v x
      + ∑ a, (-1 * (partialDeriv χ 0 a x * partialDeriv v 0 a x)
        + -(1 / 2) * (partialDeriv (partialDeriv χ 0 a) 0 a x * v x)) := by
  simp only [hOp, partialDeriv_partialDeriv_mul hχ hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Finite sums of sequences that tend to `0` in `L²` tend to `0` in `L²`. -/
theorem tendsto_sum {a : Fin 3 → ℕ → Pos 1 → ℂ}
    (h : ∀ i, Filter.Tendsto (fun m => eLpNorm (a i m) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => eLpNorm (fun x => ∑ i, a i m x) 2 volume) Filter.atTop (nhds 0) := by
  refine (tendsto_add (tendsto_add (h 0) (h 1)) (h 2)).congr fun m => ?_
  congr 1
  funext x
  simp [Fin.sum_univ_three]

/-- `V (ρ_m ⋆ u) → V u` in `L²` for `u ∈ H¹(ℝ³)`, `V = -1/|x|`: Hardy's inequality for
`ρ_m ⋆ u - u`. -/
theorem tendsto_atomPot_mul_mollify (u : H1Fun 1) :
    Filter.Tendsto (fun m => eLpNorm (fun x => (atomPot x : ℂ) * (mollify m u.ψ - u.ψ) x) 2 volume)
      Filter.atTop (nhds 0) := by
  have hloc : ∀ {f : Pos 1 → ℂ}, MemLp f 2 volume → LocallyIntegrable f volume := fun hf =>
    hf.locallyIntegrable one_le_two
  -- the difference as an element of `H¹`
  let w : ℕ → H1Fun 1 := fun m =>
    { ψ := mollify m u.ψ - u.ψ
      grad := fun j a => mollify m (u.grad j a) - u.grad j a
      ψ_memLp := (mollify_memLp m u.ψ_memLp).sub u.ψ_memLp
      grad_memLp := fun j a => (mollify_memLp m (u.grad_memLp j a)).sub (u.grad_memLp j a)
      weak := fun j a => by
        have h1 := HasWeakPartial.add (hloc (mollify_memLp m u.ψ_memLp))
          (hloc (mollify_memLp m (u.grad_memLp j a)))
          (hloc (u.ψ_memLp.const_mul (-1))) (hloc ((u.grad_memLp j a).const_mul (-1)))
          (hasWeakPartial_mollify m (hloc u.ψ_memLp) (u.weak j a)) ((u.weak j a).const_mul (-1))
        have e : ∀ f g : Pos 1 → ℂ, (fun x => f x + -1 * g x) = f - g := fun f g =>
          funext fun x => by rw [Pi.sub_apply]; ring
        rwa [e, e] at h1 }
  refine tendsto_eLpNorm_of_integral_sq (fun m => memLp_atomPot_mul (w m)) ?_
  have hz : ∀ a, Filter.Tendsto (fun m => ∫ x, ‖(w m).grad 0 a x‖ ^ 2) Filter.atTop (nhds 0) :=
    fun a => by
      have h := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (v := fun _ : Pos 1 => (0 : ℂ))
        (fun m => (w m).grad_memLp 0 a) MemLp.zero' (by
          have e : ∀ m, ((w m).grad 0 a - fun _ => (0 : ℂ)) = mollify m (u.grad 0 a) - u.grad 0 a :=
            fun m => sub_zero _
          simp only [e]
          exact tendsto_eLpNorm_mollify_sub (u.grad_memLp 0 a))
      simpa using h
  have hs : Filter.Tendsto (fun m => 4 * ∑ a, ∫ x, ‖(w m).grad 0 a x‖ ^ 2) Filter.atTop
      (nhds 0) := by
    have h := (tendsto_finsetSum Finset.univ fun a _ => hz a).const_mul 4
    simpa using h
  refine squeeze_zero (fun m => integral_nonneg fun x => by positivity) (fun m => ?_) hs
  have h := (H3_hardy (w m)).2
  simp only [← norm_atomPot_mul_sq] at h
  exact h

/-- **The operator core** (the second conjunct of `H3_OperatorCore`).  If `u ∈ H¹(ℝ³)` and
`h u = G ∈ L²` weakly, the test functions `U_m = χ_m (ρ_m ⋆ u)`, `χ_m` the cutoff at radius
`m + 1`, satisfy `U_m → u`, `∇U_m → ∇u`, `h U_m → G` in `L²`, and they are even in every
coordinate in which `u` is even. -/
theorem H3_core (u : H1Fun 1) (G : Pos 1 → ℂ) (hG : MemLp G 2 volume) (h : WeakEq atomPot u G) :
    ∃ U : ℕ → Pos 1 → ℂ, (∀ m, IsTestFunction (U m)) ∧
      Filter.Tendsto (fun m => eLpNorm (U m - u.ψ) 2 volume) Filter.atTop (nhds 0) ∧
      (∀ a, Filter.Tendsto (fun m => eLpNorm (partialDeriv (U m) 0 a - u.grad 0 a) 2 volume)
        Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun m => eLpNorm (hOp (U m) - G) 2 volume) Filter.atTop (nhds 0) ∧
      ∀ a, (∀ᵐ x, u.ψ (refl a x) = u.ψ x) → ∀ m x, U m (refl a x) = U m x := by
  have hloc : ∀ {f : Pos 1 → ℂ}, MemLp f 2 volume → LocallyIntegrable f volume := fun hf =>
    hf.locallyIntegrable one_le_two
  have hRpos : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by positivity
  -- the cutoffs and their derivatives
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℕ → Pos 1 → ℂ, χ = fun (m : ℕ) x => (cutoff 1 ((m : ℝ) + 1) x : ℂ) :=
    ⟨_, rfl⟩
  have hχ : ∀ m, IsTestFunction (χ m) := fun m => by
    rw [hχdef]; exact isTestFunction_cutoff 1 (hRpos m)
  obtain ⟨C₁, -, hC₁⟩ := exists_cutoff_deriv_bound
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_cutoff_deriv2_bound 1
  have hχ1 : ∀ a m x, ‖partialDeriv (χ m) 0 a x‖ ≤ C₁ / ((m : ℝ) + 1) := fun a m x => by
    rw [hχdef]; exact hC₁ 1 _ (hRpos m) x 0 a
  have hχ2 : ∀ a m x, ‖partialDeriv (partialDeriv (χ m) 0 a) 0 a x‖ ≤ C₂ / ((m : ℝ) + 1) :=
    fun a m x => by
      have h1 := hC₂ _ (hRpos m) x 0 a
      rw [hχdef]
      refine h1.trans (div_le_div_of_nonneg_left hC₂0 (hRpos m) ?_)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
  -- the mollifications
  have hv : ∀ m, ContDiff ℝ ∞ (mollify m u.ψ) := fun m => mollify_contDiff m (hloc u.ψ_memLp)
  have hpd : ∀ m a, partialDeriv (mollify m u.ψ) 0 a = mollify m (u.grad 0 a) := fun m a =>
    partialDeriv_mollify_of_hasWeakPartial m (hloc u.ψ_memLp) (u.weak 0 a)
  have hmeas : ∀ {f : Pos 1 → ℂ}, MemLp f 2 volume → ∀ m, AEStronglyMeasurable (mollify m f)
      volume := fun hf m => (mollify_memLp m hf).aestronglyMeasurable
  have hd1 : ∀ a, Filter.Tendsto (fun m => eLpNorm
      (fun x => partialDeriv (χ m) 0 a x * mollify m u.ψ x) 2 volume) Filter.atTop (nhds 0) :=
    fun a => tendsto_small_mul C₁
      (fun m => ((hχ m).partialDeriv 0 a).1.continuous.aestronglyMeasurable) (hmeas u.ψ_memLp)
      (hχ1 a) (fun m => eLpNorm_mollify_le m u.ψ_memLp) u.ψ_memLp
  refine ⟨fun m x => χ m x * mollify m u.ψ x, fun m => ⟨(hχ m).1.mul (hv m), (hχ m).2.mul_right⟩,
    ?_, fun a => ?_, ?_, fun a ha m x => ?_⟩
  · have h1 := tendsto_cutoff_mul_sub (hmeas u.ψ_memLp) u.ψ_memLp
      (tendsto_eLpNorm_mollify_sub u.ψ_memLp)
    rw [hχdef]
    exact h1
  · have h1 := tendsto_cutoff_mul_sub (hmeas (u.grad_memLp 0 a)) (u.grad_memLp 0 a)
      (tendsto_eLpNorm_mollify_sub (u.grad_memLp 0 a))
    refine (tendsto_add h1 (hd1 a)).congr fun m => ?_
    congr 1
    funext x
    have hx := partialDeriv_mul ((hχ m).1.differentiable (by simp) x)
      ((hv m).differentiable (by simp) x) 0 a
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hx, hpd m a]
    simp only [hχdef]
    ring
  · -- `h (ρ_m ⋆ u) → G`
    have hVu := memLp_atomPot_mul u
    have hE : ∀ m, hOp (mollify m u.ψ) - G = ((mollify m G - G)
        + fun x => -1 * (mollify m (fun x => (atomPot x : ℂ) * u.ψ x)
          - fun x => (atomPot x : ℂ) * u.ψ x) x)
        + fun x => (atomPot x : ℂ) * (mollify m u.ψ - u.ψ) x := fun m => by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [hOp_mollify m hG h x]
      ring
    have hmV : Measurable fun x : Pos 1 => (atomPot x : ℂ) :=
      Complex.measurable_ofReal.comp measurable_atomPot
    have h1 : Filter.Tendsto (fun m => eLpNorm (hOp (mollify m u.ψ) - G) 2 volume)
        Filter.atTop (nhds 0) := by
      simp only [hE]
      refine tendsto_add (tendsto_add (tendsto_eLpNorm_mollify_sub hG) ?_)
        (tendsto_atomPot_mul_mollify u)
      exact tendsto_of_le_mul 1 (fun m => ((hmeas hVu m).sub hVu.aestronglyMeasurable).const_mul _)
        (fun m x => by rw [norm_mul, norm_neg, norm_one]) (tendsto_eLpNorm_mollify_sub hVu)
    have hm1 : ∀ m, AEStronglyMeasurable (hOp (mollify m u.ψ)) volume := fun m => by
      have e : hOp (mollify m u.ψ) = fun x => mollify m G x
          - mollify m (fun x => (atomPot x : ℂ) * u.ψ x) x + (atomPot x : ℂ) * mollify m u.ψ x :=
        funext fun x => hOp_mollify m hG h x
      rw [e]
      exact ((hmeas hG m).sub (hmeas hVu m)).add
        (hmV.aestronglyMeasurable.mul (hmeas u.ψ_memLp m))
    have h2 := tendsto_cutoff_mul_sub hm1 hG h1
    -- the terms with derivatives of the cutoff
    have h3 : ∀ a, Filter.Tendsto (fun m => eLpNorm
        ((fun x => -1 * (partialDeriv (χ m) 0 a x * mollify m (u.grad 0 a) x))
          + fun x => -(1 / 2) * (partialDeriv (partialDeriv (χ m) 0 a) 0 a x * mollify m u.ψ x))
        2 volume) Filter.atTop (nhds 0) := fun a => by
      have hc1 : ∀ m, AEStronglyMeasurable (partialDeriv (χ m) 0 a) volume := fun m =>
        ((hχ m).partialDeriv 0 a).1.continuous.aestronglyMeasurable
      have hc2 : ∀ m, AEStronglyMeasurable (partialDeriv (partialDeriv (χ m) 0 a) 0 a) volume :=
        fun m => (((hχ m).partialDeriv 0 a).partialDeriv 0 a).1.continuous.aestronglyMeasurable
      refine tendsto_add ?_ ?_
      · exact tendsto_of_le_mul 1
          (fun m => ((hc1 m).mul (hmeas (u.grad_memLp 0 a) m)).const_mul _) (fun m x => by simp)
          (tendsto_small_mul C₁ hc1 (hmeas (u.grad_memLp 0 a)) (hχ1 a)
            (fun m => eLpNorm_mollify_le m (u.grad_memLp 0 a)) (u.grad_memLp 0 a))
      · exact tendsto_of_le_mul (1 / 2) (fun m => ((hc2 m).mul (hmeas u.ψ_memLp m)).const_mul _)
          (fun m x => by simp)
          (tendsto_small_mul C₂ hc2 (hmeas u.ψ_memLp) (hχ2 a)
            (fun m => eLpNorm_mollify_le m u.ψ_memLp) u.ψ_memLp)
    refine (tendsto_add h2 (tendsto_sum h3)).congr fun m => ?_
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hOp_mul (hχ m).1 (hv m) x]
    simp only [hpd, hχdef]
    ring
  · simp only [hχdef, OddCoulomb.cutoff_refl, mollify_refl_of_even m ha x]

end OperatorCore

/-- **Node H3.**  Hardy's inequality `∫ |u|²/|x|² ≤ 4 ‖∇u‖²` on `H¹(ℝ³)`; and if `u ∈ H¹` and
`h u = G ∈ L²` weakly, `h = -½Δ - 1/|x|`, there are `U_m ∈ C_c^∞` with `U_m → u`, `∇U_m → ∇u`,
`h U_m → G` in `L²`, even in every coordinate in which `u` is even. -/
theorem H3_OperatorCore_holds : H3_OperatorCore :=
  ⟨H3_hardy, OperatorCore.H3_core⟩

end D69N
