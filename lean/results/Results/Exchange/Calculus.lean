import Results.Exchange.Calculus.Chain

/-! Package B7: calculus. Radial functions, the chain rule, and the identities (4.1), (6.6). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

variable {n : ℕ}

/-- The Laplacian on `(ℝ³)^n` is the sum of the Laplacians in the electron variables. -/
theorem lapR_eq_sum {G : Pos n → ℝ} {x : Pos n} (hG : ContDiffAt ℝ 2 G x) :
    lapR G x = ∑ i, lapi i G x := by
  unfold lapR lapi
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Calculus.lap_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Calculus.fderiv2_slice hG, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Radial functions. -/
theorem radial {g : ℝ → ℝ} {c y : E3} (hy : y ≠ c) (hg : ContDiffAt ℝ 2 g ‖y - c‖) :
    gradient (fun z => g ‖z - c‖) y = (deriv g ‖y - c‖ / ‖y - c‖) • (y - c) ∧
    Laplacian.laplacian (fun z => g ‖z - c‖) y
      = deriv (deriv g) ‖y - c‖ + 2 * deriv g ‖y - c‖ / ‖y - c‖ := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  obtain ⟨h1, h2⟩ := Calculus.comp (g := fun z : E3 => ‖z - c‖) (y := y) hg
    (Calculus.contDiffAt_dist hy)
  obtain ⟨d1, d2⟩ := Calculus.dist_E3 hy
  have hunit : ‖‖y - c‖⁻¹ • (y - c)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  rw [h1, h2, d1, d2, hunit, smul_smul, ← div_eq_mul_inv]
  exact ⟨rfl, by ring⟩

/-- Chain rule in one electron variable. -/
theorem comp_E3 {k : ℝ → ℝ} {g : E3 → ℝ} {y : E3} (hk : ContDiffAt ℝ 2 k (g y))
    (hg : ContDiffAt ℝ 2 g y) :
    gradient (fun z => k (g z)) y = deriv k (g y) • gradient g y ∧
    Laplacian.laplacian (fun z => k (g z)) y
      = deriv k (g y) * Laplacian.laplacian g y + deriv (deriv k) (g y) * ‖gradient g y‖ ^ 2 :=
  Calculus.comp hk hg

/-- Laplacian of a constant times the exponential of `g`. -/
private theorem lap_const_exp (K : ℝ) {g : E3 → ℝ} {y : E3} (hg : ContDiffAt ℝ 2 g y) :
    Laplacian.laplacian (fun z => K * Real.exp (g z)) y
      = K * Real.exp (g y) * (Laplacian.laplacian g y + ‖gradient g y‖ ^ 2) := by
  have hd : deriv (fun t => K * Real.exp t) = fun t => K * Real.exp t := by
    funext t
    exact ((Real.hasDerivAt_exp t).const_mul K).deriv
  have h := (comp_E3 (k := fun t => K * Real.exp t)
    (contDiffAt_const.mul Real.contDiff_exp.contDiffAt) hg).2
  rw [h, hd, hd]
  ring

/-- (4.1): `(H - E)(U e^G) = (W - δ + 𝓛G) U e^G`, written without `E`. -/
theorem hcl_exp {C : Fin n → E3} (hC : Function.Injective C) (a : ℝ) {x : Pos n}
    (hx : x ∉ sing C) {G : Pos n → ℝ} (hG : ContDiffAt ℝ 2 G x) :
    Hcl (pot C a) (fun y => Uprod C y * Real.exp (G y)) x
      = (-(n / 2) + Wpot C a x + Lc C G x) * (Uprod C x * Real.exp (G x)) := by
  have hne : ∀ i, x i ≠ C i := fun i h => hx (Or.inl ⟨i, i, h⟩)
  set S : Pos n → ℝ := fun y => Uprod C y * Real.exp (G y) with hS
  have hSd : ContDiffAt ℝ 2 S x := by
    have hU : ContDiffAt ℝ 2 (Uprod C) x := by
      unfold Uprod hyd
      refine contDiffAt_prod fun i _ => ?_
      have h2 : ContDiffAt ℝ 2 (fun y : Pos n => y i) x := contDiffAt_pi.1 contDiffAt_id i
      have h1 : ContDiffAt ℝ 2 (fun y : Pos n => ‖y i - C i‖) x :=
        (h2.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 (hne i))
      exact h1.neg.exp.div_const _
    exact hU.mul hG.exp
  have hlap : ∀ i, lapi i S x
      = S x * (lapi i G x - 2 / ‖x i - C i‖ + ‖gradi i G x‖ ^ 2
        - 2 * inner ℝ (‖x i - C i‖⁻¹ • (x i - C i)) (gradi i G x) + 1) := by
    intro i
    set r : E3 → ℝ := fun y => ‖y - C i‖ with hr
    set g : E3 → ℝ := fun y => G (Function.update x i y) with hg
    set K : ℝ := (∏ j ∈ Finset.univ.erase i, hyd (x j - C j)) / Real.sqrt Real.pi with hK
    have hslice : (fun y => S (Function.update x i y))
        = fun y => K * Real.exp ((g - r) y) := by
      funext y
      have hprod : Uprod C (Function.update x i y)
          = (∏ j ∈ Finset.univ.erase i, hyd (x j - C j)) * hyd (y - C i) := by
        unfold Uprod
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
        refine congrArg (fun t => t * hyd (y - C i)) (Finset.prod_congr rfl fun j hj => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [hS, hprod, hK, Pi.sub_apply, hg, hr]
      rw [sub_eq_add_neg (G _), Real.exp_add]
      unfold hyd
      ring
    have hgd : ContDiffAt ℝ 2 g (x i) := Calculus.contDiffAt_slice hG i
    have hrd : ContDiffAt ℝ 2 r (x i) := Calculus.contDiffAt_dist (hne i)
    have hval : K * Real.exp ((g - r) (x i)) = S x := by
      rw [← congrFun hslice (x i), Function.update_eq_self]
    have hgrad : gradient (g - r) (x i)
        = gradient g (x i) - ‖x i - C i‖⁻¹ • (x i - C i) := by
      rw [← (Calculus.dist_E3 (hne i)).1]
      unfold gradient
      rw [fderiv_sub (hgd.differentiableAt (by simp)) (hrd.differentiableAt (by simp)),
        map_sub]
    have hunit : ‖‖x i - C i‖⁻¹ • (x i - C i)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne i)))]
    have hsubd : ContDiffAt ℝ 2 (g - r) (x i) := hgd.sub hrd
    unfold lapi gradi
    rw [hslice, lap_const_exp K hsubd, hval, hgd.laplacian_sub hrd,
      (Calculus.dist_E3 (hne i)).2, hgrad, norm_sub_sq_real, hunit, real_inner_comm]
    ring
  have hsum : -(1 / 2 : ℝ) * ∑ i, lapi i S x
      = (Lc C G x + ∑ i, 1 / ‖x i - C i‖ - n / 2) * S x := by
    have hn : (n : ℝ) / 2 = ∑ _i : Fin n, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    unfold Lc
    rw [hn, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlap i]
    ring
  unfold Hcl
  rw [lapR_eq_sum hSd, hsum]
  unfold Wpot
  ring

/-- (6.6): products of one-electron functions. -/
theorem hcl_prod {C : Fin n → E3} (hC : Function.Injective C) (a : ℝ) {x : Pos n}
    {g : Fin n → E3 → ℝ} (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x i)) :
    Hcl (pot C a) (fun y => ∏ i, Real.exp (g i (y i))) x
      = (-(n / 2) + ∑ i, rho C (g i) (x i) + n * (n - 1) / (2 * a)
        + ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖) * ∏ i, Real.exp (g i (x i)) := by
  set S : Pos n → ℝ := fun y => ∏ i, Real.exp (g i (y i)) with hS
  have hSd : ContDiffAt ℝ 2 S x := by
    refine contDiffAt_prod fun i _ => ?_
    have h2 : ContDiffAt ℝ 2 (fun y : Pos n => y i) x := contDiffAt_pi.1 contDiffAt_id i
    exact (ContDiffAt.comp (f := fun y : Pos n => y i) x (hg i) h2).exp
  have hlap : ∀ i, lapi i S x
      = S x * (Laplacian.laplacian (g i) (x i) + ‖gradient (g i) (x i)‖ ^ 2) := by
    intro i
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, Real.exp (g j (x j)) with hK
    have hslice : (fun y => S (Function.update x i y)) = fun y => K * Real.exp (g i y) := by
      funext y
      simp only [hS]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
      refine congrArg (fun t => t * Real.exp (g i y)) (Finset.prod_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hval : K * Real.exp (g i (x i)) = S x := by
      rw [← congrFun hslice (x i), Function.update_eq_self]
    unfold lapi
    rw [hslice, lap_const_exp K (hg i), hval]
  have hpot : pot C a x = -(∑ i, ∑ l, 1 / ‖x i - C l‖)
      + (∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖) + n * (n - 1) / (2 * a) := by
    classical
    unfold pot labPot
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image fun _ _ _ _ h => hC h]
  have hrho : ∑ i, rho C (g i) (x i)
      = (n : ℝ) / 2 - 1 / 2 * ∑ i, (Laplacian.laplacian (g i) (x i)
          + ‖gradient (g i) (x i)‖ ^ 2) - ∑ i, ∑ l, 1 / ‖x i - C l‖ := by
    have hn : (n : ℝ) / 2 = ∑ _i : Fin n, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hn, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rho
    ring
  have hsum : ∑ i, lapi i S x = S x * ∑ i, (Laplacian.laplacian (g i) (x i)
      + ‖gradient (g i) (x i)‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hlap i
  unfold Hcl
  rw [lapR_eq_sum hSd, hsum, hpot, hrho]
  have hSx : (∏ i, Real.exp (g i (x i))) = S x := rfl
  rw [hSx]
  ring

end Results.Exchange
