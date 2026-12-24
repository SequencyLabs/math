module

public import NextOrder.Assembly.Correction
public import NextOrder.Results.Expansion
public import NextOrder.Fourth.OneVariable.Algebra
public import NextOrder.Fourth.OneVariable.DensityExpansion
public import NextOrder.Fourth.OneVariable.UpperBound

/-!
# Theorem E: densities of one variable

`oneVariable`: for `d ≥ 2` and every smooth positive periodic density on `ℝ^d` that depends on one
coordinate only,

`T_h(ρ) = B(ρ) + h²β_d P(ρ) + h⁴T₄(ρ) + O(h⁵)`,

with the coefficient `T₄` of Hodges.

* `fourthOrder_oneVar`: the same with constants `C, h₀`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology
open Kinetic (Pos IsBessel dirichlet)
open scoped InnerProductSpace Real ENNReal ContDiff

namespace NextOrder.Fourth

namespace OV

variable {n : ℕ} {Λ : ℝ} {ρ : Pos (n+1) → ℝ} {i : Fin (n+1)} {r : ℝ → ℝ}

theorem semiT_eq (hρ : InClass (.periodic Λ) ρ) {h : ℝ} (hh : 0 < h) :
    semiT (.periodic Λ) h ρ = h^(n+3) * (latInf (latt Λ) (mult (h^(n+1))⁻¹ ρ)).toReal := by
  have hm := hρ.mult (N := (h ^ (n+1))⁻¹) (by positivity)
  rw [semiT, energyT, kineticE_periodic (by omega) hm]

/-- **Theorem E for `d = n+1`**, with explicit quantifiers.

*Proof.*  `T_h ≥ F = ∫ V_hρ - h^d Tr(-h²Δ-V_h)_-` per cell (`lower_oneVar`), with the potential
`V_h` of `algebra_oneVar`.  The trial states of `upper_oneVar` have the energy
`F + ∫ V_h S + O(h⁶)` and the density `h^{-d}(ρ + S)` with `S = O(h⁴)` and a gradient of the same
size.  The correction of the density (`Asm.correction`, with the parameter `t = h³`) costs `O(h⁵)`.
The value of `F` is given by `dens1_expansion` and `algebra_oneVar`. -/
theorem fourthOrder_oneVar (hn : 1 ≤ n) (hρ : InClass (.periodic Λ) ρ) (hr : ∀ x, ρ x = r (x i)) :
    ∃ C h0, 0 < h0 ∧ ∀ h, 0 < h → h < h0 →
      |semiT (.periodic Λ) h ρ - (energyB (.periodic Λ) ρ +
        h^2 * (expectedCoeff (n+1 : ℕ) * energyP (.periodic Λ) ρ) +
          h^4 * hodgesCoeff (.periodic Λ) ρ)| ≤ C * h^5 := by
  have hΛ : 0 < Λ := hρ.geom.1
  obtain ⟨W, Vf, M, v0, v1, C₁, h₁, K, hC₁, hh₁, hK, hW, alg⟩ := algebra_oneVar hn hρ hr
  set c := 4 * v1 + 2 with hc
  have hs0 : (1:ℝ)/2 ≤ (n:ℝ)/2 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C₂, h₂, hC₂, hh₂, one⟩ := dens1_expansion (s := (n:ℝ)/2) hs0 (M := M) (v0 := v0)
    (v1 := v1) (c := c) (by linarith)
  obtain ⟨C₃, h₃, hC₃, hh₃, two⟩ := dens1_expansion (s := (n:ℝ)/2 + 1) (by linarith) (M := M)
    (v0 := v0) (v1 := v1) (c := c) (by linarith)
  obtain ⟨A, c₀, hA, hc₀, corr⟩ := Asm.correction (d := n+1) (by omega) hρ
  set Q := Geom.cell (n+1) (.periodic Λ) with hQ
  set b := aN n / (n/2 + 1) with hb
  have haN : 0 ≤ aN n := div_nonneg measureReal_nonneg (by positivity)
  have hb0 : 0 ≤ b := by positivity
  set vQ := volume.real Q with hvQ
  have hvQ0 : 0 ≤ vQ := measureReal_nonneg
  set B := energyB (.periodic Λ) ρ
  set P₂ := expectedCoeff (n+1 : ℕ) * energyP (.periodic Λ) ρ
  set T₄ := hodgesCoeff (.periodic Λ) ρ
  set L := 1 + aN n * C₂ + C₁ with hL
  have hL0 : 0 ≤ L := by positivity
  set CF := C₁ + Λ^n * b * (C₃ * Λ) with hCF
  have hCF0 : 0 ≤ CF := by positivity
  refine ⟨CF + (|P₂| + |T₄| + CF + K * L * vQ + 1 + A * (L^2 * vQ + 1 + L^2 * vQ)),
    min (min h₁ (min h₂ h₃)) (min 1 (c₀ / (L + 1))), by positivity, fun h hh hlt => ?_⟩
  obtain ⟨⟨hlt1, hlt2, hlt3⟩, hlt4, hlt5⟩ := by simpa only [lt_min_iff] using hlt
  obtain ⟨hVW, hV, hVp, a1, a2, a3⟩ := alg h hh hlt1
  set V : ℝ → ℝ := Vf h with hVdef
  have hV0 : ∀ t, 0 ≤ V t := fun t => hV.v0_pos.le.trans (hV.lower t)
  obtain ⟨o1, o2⟩ := one V hV h hh hlt2
  obtain ⟨p1, -⟩ := two V hV h hh hlt3
  have pw (j k : ℕ) (hjk : k ≤ j) : h^j ≤ h^k := pow_le_pow_of_le_one hh.le hlt4.le hjk
  -- the functional
  set D₁ := h * ∫ t in 0..Λ, dens1 (n/2 + 1) h c V t with hD₁
  set F := Λ^n * (∫ t in 0..Λ, V t * r t) - Λ^n * b * D₁ with hF
  have hFT : |F - (B + h^2 * P₂ + h^4 * T₄)| ≤ CF * h^5 := by
    have e1 : |D₁ - ∫ t in 0..Λ, mainD (n/2 + 1) h V t| ≤ C₃ * Λ * h^5 := by
      have i1 : IntervalIntegrable (fun t => h * dens1 (n/2 + 1) h c V t) volume 0 Λ :=
        (continuous_const.mul (continuous_dens1 _ _ _ _)).intervalIntegrable _ _
      have i2 := (continuous_mainD hV (n/2 + 1) h).intervalIntegrable (μ := volume) 0 Λ
      rw [hD₁, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Λ)
        (f := fun t => h * dens1 (n/2 + 1) h c V t - mainD (n/2 + 1) h V t) (C := C₃ * h^5)
        fun t _ => by rw [Real.norm_eq_abs]; exact p1 t
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hΛ] at this
      linarith
    have e2 : F - (B + h^2 * P₂ + h^4 * T₄) =
        (Λ^n * ((∫ t in 0..Λ, V t * r t) - b * ∫ t in 0..Λ, mainD (n/2 + 1) h V t) -
          (B + h^2 * P₂ + h^4 * T₄)) -
        Λ^n * b * (D₁ - ∫ t in 0..Λ, mainD (n/2 + 1) h V t) := by rw [hF]; ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ Λ^n * b by positivity)]
    have q6 : C₁ * h^6 ≤ C₁ * h^5 := mul_le_mul_of_nonneg_left (pw 6 5 (by norm_num)) hC₁
    calc _ ≤ C₁ * h^6 + Λ^n * b * (C₃ * Λ * h^5) := by gcongr
      _ ≤ C₁ * h^5 + Λ^n * b * (C₃ * Λ * h^5) := by linarith
      _ = _ := by rw [hCF]; ring
  have hlow : F ≤ semiT (.periodic Λ) h ρ := by
    have := lower_oneVar hn hρ hr hV.smooth.continuous hVp hV0 hV.upper (c := c) (by linarith) hh
    rw [semiT_eq hρ hh, hF]; linarith
  -- the upper bound
  have hup : semiT (.periodic Λ) h ρ ≤ F +
      (|P₂| + |T₄| + CF + K * L * vQ + 1 + A * (L^2 * vQ + 1 + L^2 * vQ)) * h^5 := by
    obtain ⟨g, q, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := upper_oneVar hn hΛ i hV.smooth.continuous
      hVp hV0 hV.upper (c := c) (by linarith) hh (show 0 < h^6 by positivity)
    set S : Pos (n+1) → ℝ := fun x => h^(n+1) * q x - ρ x with hS
    have hS0 (x) : |S x| ≤ L * h^4 := by
      have e : S x = (h^(n+1) * q x - aN n * (h * dens1 (n/2) h c V (x i))) +
          aN n * (h * dens1 (n/2) h c V (x i) - mainD (n/2) h V (x i)) +
          (aN n * mainD (n/2) h V (x i) - r (x i)) := by rw [hS]; simp only [hr]; ring
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_of_nonneg haN]
      have u1 := g7 x
      have u2 := mul_le_mul_of_nonneg_left (o1 (x i)) haN
      have u3 := a1 (x i)
      have u4 : aN n * (C₂ * h^5) ≤ aN n * (C₂ * h^4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pw 5 4 (by norm_num)) hC₂) haN
      have u5 := pw 6 4 (by norm_num)
      have u6 : L * h^4 = h^4 + aN n * (C₂ * h^4) + C₁ * h^4 := by rw [hL]; ring
      linarith
    have hS1 (x y) (hd : ‖x - y‖ ≤ h) : |S x - S y| ≤ L * h^4 * ‖x - y‖ := by
      have e : S x - S y = ((h^(n+1) * q x - aN n * (h * dens1 (n/2) h c V (x i))) -
            (h^(n+1) * q y - aN n * (h * dens1 (n/2) h c V (y i)))) +
          aN n * ((h * dens1 (n/2) h c V (x i) - mainD (n/2) h V (x i)) -
            (h * dens1 (n/2) h c V (y i) - mainD (n/2) h V (y i))) +
          ((aN n * mainD (n/2) h V (x i) - r (x i)) -
            (aN n * mainD (n/2) h V (y i) - r (y i))) := by
        rw [hS]; simp only [hr]; ring
      have hxy : |x i - y i| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) i
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_of_nonneg haN]
      have hn0 := norm_nonneg (x - y)
      have u1 := g8 x y
      have u2 := mul_le_mul_of_nonneg_left (o2 (y i) (x i) (hxy.trans hd)) haN
      have u3 := a2 (x i) (y i)
      have u4 : aN n * (C₂ * h^4 * |x i - y i|) ≤ aN n * (C₂ * h^4 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (by positivity)) haN
      have u5 : h^6 * ‖x - y‖ ≤ h^4 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (pw 6 4 (by norm_num)) hn0
      have u7 : C₁ * h^4 * |x i - y i| ≤ C₁ * h^4 * ‖x - y‖ := by gcongr
      have u6 : L * h^4 * ‖x - y‖ = h^4 * ‖x - y‖ + aN n * (C₂ * h^4 * ‖x - y‖) +
        C₁ * h^4 * ‖x - y‖ := by rw [hL]; ring
      linarith
    have cρ : ContDiff ℝ 1 ρ := hρ.smooth.of_le (by simp)
    have cS : ContDiff ℝ 1 S := (contDiff_const.mul g2).sub cρ
    have hvol : volume Q < ⊤ := (Ret.volume_cell_ne_top _ _).lt_top
    have ht : 0 < h^3 := by positivity
    have ht1 : h^3 < 1 := pow_lt_one₀ hh.le hlt4 (by norm_num)
    have key := corr h hh (h^3) ht ht1 g q g1 g2 g3 g4 g5 g6 fun x => by
      refine (hS0 x).trans ?_
      have : h * (L + 1) ≤ c₀ := by
        rw [lt_div_iff₀ (by positivity)] at hlt5; exact hlt5.le
      have h3 : L * h^4 = L * h * h^3 := by ring
      rw [h3]; gcongr; nlinarith
    -- the five terms
    have i0 : IntegrableOn S Q := Asm.integrableOn_cell cS.continuous
    have t1 : ∫ x in Q, S x ^ 2 ≤ L^2 * vQ * h^8 := by
      have := norm_setIntegral_le_of_norm_le_const (f := fun x => S x ^ 2) (C := (L * h^4)^2) hvol
        fun x _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hS0 x) 2
      have h3 := (le_abs_self _).trans this
      calc _ ≤ _ := h3
        _ = _ := by rw [hvQ]; ring
    have t2 : ∫ x in Q, ‖h^(n+1) • fderiv ℝ q x - fderiv ℝ ρ x‖ ^ 2 ≤ L^2 * vQ * h^8 := by
      have b1 (x) : ‖h^(n+1) • fderiv ℝ q x - fderiv ℝ ρ x‖ ≤ L * h^4 := by
        have d1 : HasFDerivAt S (h^(n+1) • fderiv ℝ q x - fderiv ℝ ρ x) x :=
          (((g2.differentiable one_ne_zero) x).hasFDerivAt.const_mul _).sub
            ((cρ.differentiable one_ne_zero) x).hasFDerivAt
        refine d1.le_of_lip' (by positivity) ?_
        filter_upwards [Metric.closedBall_mem_nhds x hh] with y hy
        exact hS1 y x (by simpa [dist_eq_norm] using hy)
      have := norm_setIntegral_le_of_norm_le_const
        (f := fun x => ‖h^(n+1) • fderiv ℝ q x - fderiv ℝ ρ x‖ ^ 2) (C := (L * h^4)^2) hvol
        fun x _ => by rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (b1 x) 2
      have h3 := (le_abs_self _).trans this
      calc _ ≤ _ := h3
        _ = _ := by rw [hvQ]; ring
    have cW : Continuous fun x : Pos (n+1) => W (x i) := by
      have : (fun x : Pos (n+1) => W (x i)) = potential ρ := (funext hW).symm
      rw [this]; exact (hρ.adm (by omega)).smooth.continuous
    have cVx : Continuous fun x : Pos (n+1) => V (x i) :=
      hV.smooth.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have t3 : ∫ x in Q, V (x i) * (h^(n+1) * q x) =
        Λ^n * (∫ t in 0..Λ, V t * r t) + ∫ x in Q, V (x i) * S x := by
      rw [← integral_cell_coord hΛ i (fun t => V t * r t), ← integral_add]
      · refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [hS, hr]; ring
      · have : Continuous fun x : Pos (n+1) => V (x i) * r (x i) := by
          have e : (fun x : Pos (n+1) => V (x i) * r (x i)) = fun x => V (x i) * ρ x := by
            funext x; rw [hr]
          rw [e]; exact cVx.mul cρ.continuous
        exact Asm.integrableOn_cell this
      · exact Asm.integrableOn_cell (cVx.mul cS.continuous)
    have t4 : |(∫ x in Q, V (x i) * S x) - ∫ x in Q, W (x i) * S x| ≤ K * L * vQ * h^6 := by
      have j1 : IntegrableOn (fun x : Pos (n+1) => V (x i) * S x) Q :=
        Asm.integrableOn_cell (cVx.mul cS.continuous)
      have j2 : IntegrableOn (fun x : Pos (n+1) => W (x i) * S x) Q :=
        Asm.integrableOn_cell (cW.mul cS.continuous)
      rw [← integral_sub j1 j2]
      have := norm_setIntegral_le_of_norm_le_const
        (f := fun x : Pos (n+1) => V (x i) * S x - W (x i) * S x) (C := K * h^2 * (L * h^4)) hvol
        fun x _ => by
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hVW (x i)) (hS0 x) (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs] at this
      calc _ ≤ _ := this
        _ = _ := by rw [hvQ]; ring
    have eS : (fun x => h^(n+1) * q x - ρ x) = S := rfl
    have eW : ∫ x in Q, potential ρ x * (h^(n+1) * q x - ρ x) = ∫ x in Q, W (x i) * S x := by
      simp only [hW, hS]
    have eB : bulkR Q ρ = B := (energyB_eq_bulkR hρ).symm
    rw [eW, eB, ← semiT_eq hρ hh] at key
    rw [t3] at g9
    set X := (∫ x in Q, V (x i) * S x) - ∫ x in Q, W (x i) * S x with hX
    have h9 : h^(n+1+2) * (∑' m, dirichlet (g m : Pos (n+1) → ℂ)).toReal ≤
        F + (∫ x in Q, V (x i) * S x) + h^6 := by
      rw [hF, hD₁, hb]; linarith
    have hBF : B - F ≤ h^2 * (|P₂| + |T₄| + CF) := by
      have q1 := (abs_le.1 hFT).1
      have q2 : -(h^2 * P₂) ≤ h^2 * |P₂| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg h)
      have q3 : -(h^4 * T₄) ≤ h^2 * |T₄| := by
        have q5 : h^4 * (-T₄) ≤ h^4 * |T₄| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
        have q6 : h^4 * |T₄| ≤ h^2 * |T₄| :=
          mul_le_mul_of_nonneg_right (pw 4 2 (by norm_num)) (abs_nonneg _)
        linarith
      have q4 : CF * h^5 ≤ h^2 * CF := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pw 5 2 (by norm_num)) hCF0
      linarith
    have hinv : (h^3)⁻¹ * h^8 = h^5 := by field_simp
    have r1 : (h^3)⁻¹ * (∫ x in Q, S x ^ 2) ≤ L^2 * vQ * h^5 := by
      calc _ ≤ (h^3)⁻¹ * (L^2 * vQ * h^8) := by gcongr
        _ = L^2 * vQ * ((h^3)⁻¹ * h^8) := by ring
        _ = _ := by rw [hinv]
    have r2 : h^2 * (h^3 + (h^3)⁻¹ * ∫ x in Q, ‖h^(n+1) • fderiv ℝ q x - fderiv ℝ ρ x‖ ^ 2) ≤
        (1 + L^2 * vQ) * h^5 := by
      calc _ ≤ h^2 * (h^3 + (h^3)⁻¹ * (L^2 * vQ * h^8)) := by gcongr
        _ = h^5 + L^2 * vQ * h^2 * ((h^3)⁻¹ * h^8) := by ring
        _ = h^5 + L^2 * vQ * h^7 := by rw [hinv]; ring
        _ ≤ h^5 + L^2 * vQ * h^5 := by
            have := mul_le_mul_of_nonneg_left (pw 7 5 (by norm_num))
              (show 0 ≤ L^2 * vQ by positivity)
            linarith
        _ = _ := by ring
    have r3 : (1 - h^3) * (X + h^6) ≤ (K * L * vQ + 1) * h^5 := by
      have z1 : X + h^6 ≤ (K * L * vQ + 1) * h^6 := by linarith [(abs_le.1 t4).2]
      have z2 : (K * L * vQ + 1) * h^6 ≤ (K * L * vQ + 1) * h^5 :=
        mul_le_mul_of_nonneg_left (pw 6 5 (by norm_num)) (by positivity)
      have z3 : 0 ≤ (K * L * vQ + 1) * h^6 := by positivity
      calc _ ≤ (1 - h^3) * ((K * L * vQ + 1) * h^6) :=
            mul_le_mul_of_nonneg_left z1 (by linarith)
        _ ≤ 1 * ((K * L * vQ + 1) * h^6) := by gcongr; linarith
        _ ≤ _ := by linarith
    have r4 : h^3 * (B - F) ≤ (|P₂| + |T₄| + CF) * h^5 := by
      calc _ ≤ h^3 * (h^2 * (|P₂| + |T₄| + CF)) := by gcongr
        _ = _ := by ring
    have r5 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 1 - h^3 by linarith)
    have r6 := mul_le_mul_of_nonneg_left (add_le_add r1 r2) hA
    have e6 : (1 - h^3) * (F + (∫ x in Q, V (x i) * S x) + h^6) =
        F + (1 - h^3) * (X + h^6) - h^3 * F + (1 - h^3) * ∫ x in Q, W (x i) * S x := by
      rw [hX]; ring
    rw [e6] at r5
    refine key.trans ?_
    calc _ ≤ F + (1 - h^3) * (X + h^6) + h^3 * (B - F) +
          A * (L^2 * vQ * h^5 + (1 + L^2 * vQ) * h^5) := by linarith
      _ ≤ F + (K * L * vQ + 1) * h^5 + (|P₂| + |T₄| + CF) * h^5 +
          A * (L^2 * vQ * h^5 + (1 + L^2 * vQ) * h^5) := by linarith
      _ = _ := by ring
  -- the end
  have hrest : 0 ≤ (|P₂| + |T₄| + CF + K * L * vQ + 1 + A * (L^2 * vQ + 1 + L^2 * vQ)) * h^5 := by
    positivity
  rw [abs_le] at hFT ⊢
  constructor
  · have := hFT.1; rw [add_mul]; linarith
  · have := hFT.2; rw [add_mul]; linarith

end OV

/-- **Theorem E.**  For smooth, strictly positive periodic densities that depend on one coordinate
only, the gradient expansion holds through the fourth order, with the coefficient of Hodges, at
every contrast and in every dimension `d ≥ 2`; the remainder is `O(h⁵)`. -/
theorem oneVariable : OneVariable := by
  intro d hd Λ ρ hρ ⟨i, r, hr⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, h₀, hh₀, H⟩ := OV.fourthOrder_oneVar (by omega) hρ hr
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.1.le 5)]
  exact H h hh.1 hh.2

end NextOrder.Fourth
