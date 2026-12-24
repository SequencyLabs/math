module

public import NextOrder.Locality.Link
public import NextOrder.Fourth.OneVariable.Coefficient
public import NextOrder.Fourth.OneVariable.Constants
public import NextOrder.Fourth.OneVariable.OneDim

/-!
# The potential for a density of one variable, and the value of the energy

`algebra_oneVar`: let `ρ(x) = r(x_i)` be a smooth positive periodic density on `ℝ^{n+1}`.  There are
potentials `V_h = W + h²U`, `W = potential ρ`, such that the main term of the density of
`1(-h²Δ - V_h < 0)` is `r + O(h⁴)`, and such that

`Λ^n (∫_0^Λ V_h r - b ∫_0^Λ mainD(n/2+1, V_h)) = B(ρ) + h²β_d P(ρ) + h⁴T₄(ρ) + O(h⁶)`,

`T₄` the coefficient of Hodges.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped Real ContDiff

namespace NextOrder.Fourth.OV

variable {n : ℕ} {Λ : ℝ}

/-! ## The main terms in the notation of `mD` -/

theorem coeff_density (hn : 1 ≤ n) (h : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    aN n * mainD (n/2) h V x = mD (L0 (n+1)) (n/2 + 1/2) (h^2) V x := by
  have e (k : ℕ) (v : ℝ) : mN (L0 (n+1)) (n/2 + 1/2) k v = aN n * Nk (n/2) k v := by
    rw [mN, Nk, L0_eq_cS hn]; ring
  simp only [mainD, mD, e]
  ring

theorem coeff_energy (hn : 1 ≤ n) (h : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    aN n / (n/2 + 1) * mainD (n/2 + 1) h V x =
      mD (L0 (n+1) / (n/2 + 1/2 + 1)) (n/2 + 1/2 + 1) (h^2) V x := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := cS_succ (s := n/2) (by positivity)
  have hb : (n:ℝ)/2 + 1 + 1/2 = n/2 + 1/2 + 1 := by ring
  have e (k : ℕ) (v : ℝ) : mN (L0 (n+1) / (n/2 + 1/2 + 1)) (n/2 + 1/2 + 1) k v =
      aN n / (n/2 + 1) * Nk (n/2 + 1) k v := by
    rw [mN, Nk, L0_eq_cS hn, h1, hb]
    have h2 : (n:ℝ)/2 + 1 ≠ 0 := by positivity
    have h3 : (n:ℝ)/2 + 3/2 = n/2 + 1/2 + 1 := by ring
    rw [h3]
    have h4 : (n:ℝ)/2 + 1/2 + 1 ≠ 0 := by positivity
    field_simp
  simp only [mainD, mD, e]
  ring

theorem contDiff_two_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := by
  exact_mod_cast contDiff_infty.1 hf 2

/-! ## The potential -/

section Density
variable {ρ : Pos (n+1) → ℝ} {i : Fin (n+1)} {r : ℝ → ℝ} (hρ : InClass (.periodic Λ) ρ)
  (hr : ∀ x, ρ x = r (x i))
include hρ hr

theorem smPer_r : SmPer Λ r ∧ ∀ t, 0 < r t := by
  have e (t : ℝ) : r t = ρ (t • EuclideanSpace.single i (1:ℝ)) := by rw [hr]; simp
  refine ⟨⟨?_, fun t => ?_⟩, fun t => by rw [e]; exact hρ.pos _⟩
  · rw [funext e]
    exact hρ.smooth.comp (contDiff_id.smul contDiff_const)
  · have h1 := hρ.geom.2 (Pi.single i 1) (t • EuclideanSpace.single i (1:ℝ))
    rw [hr, hr] at h1
    simpa [latticeVec] using h1

/-- The potential as a function of one variable. -/
theorem exists_W : ∃ W : ℝ → ℝ, SmPer Λ W ∧ (∀ t, 0 < W t) ∧ (∀ x, potential ρ x = W (x i)) ∧
    ∀ t, r t = mN (L0 (n+1)) (n/2 + 1/2) 0 (W t) := by
  obtain ⟨h1, h2⟩ := smPer_r hρ hr
  have hL := Dyn.L0_pos (n+1)
  refine ⟨fun t => (r t / L0 (n+1)) ^ (2 / (n+1 : ℕ) : ℝ), ⟨?_, fun t => by rw [h1.per]⟩,
    fun t => Real.rpow_pos_of_pos (div_pos (h2 t) hL) _, fun x => by rw [potential, hr],
    fun t => ?_⟩
  · exact (h1.smooth.div_const _).rpow_const_of_ne fun t => (div_pos (h2 t) hL).ne'
  · have h3 := Asm.L0_mul_potential_rpow (d := n+1) (ρ := ρ) (by omega)
      (x := t • EuclideanSpace.single i (1:ℝ)) (hρ.pos _)
    rw [potential, hr] at h3
    have e : (t • EuclideanSpace.single i (1:ℝ) : Pos (n+1)) i = t := by simp
    have e' : ((n+1 : ℕ) : ℝ)/2 = n/2 + 1/2 := by push_cast; ring
    rw [e, e'] at h3
    rw [mN]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero, sub_zero]
    exact h3.symm

end Density

/-! ## The three coefficients -/

section Coefficients
variable {ρ : Pos (n+1) → ℝ} {i : Fin (n+1)} {r W : ℝ → ℝ} (hρ : InClass (.periodic Λ) ρ)
  (hr : ∀ x, ρ x = r (x i)) (hW : SmPer Λ W) (h0 : ∀ t, 0 < W t)
  (hWr : ∀ t, r t = mN (L0 (n+1)) (n/2 + 1/2) 0 (W t))
include hρ hr

/-- `B(ρ) = Λ^n ∫ (W r - p(W))`. -/
theorem energyB_one (hWp : ∀ x, potential ρ x = W (x i))
    (hWr : ∀ t, r t = mN (L0 (n+1)) (n/2 + 1/2) 0 (W t)) (h0 : ∀ t, 0 < W t) :
    energyB (.periodic Λ) ρ = Λ^n * ∫ t in 0..Λ, (W t * mN (L0 (n+1)) (n/2 + 1/2) 0 (W t) -
      mN (L0 (n+1) / (n/2 + 1/2 + 1)) (n/2 + 1/2 + 1) 0 (W t)) := by
  have hΛ : 0 < Λ := hρ.geom.1
  rw [energyB_eq_bulkR hρ, bulkR, ← integral_const_mul,
    ← integral_cell_coord hΛ i fun t => W t * mN (L0 (n+1)) (n/2 + 1/2) 0 (W t) -
      mN (L0 (n+1) / (n/2 + 1/2 + 1)) (n/2 + 1/2 + 1) 0 (W t)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [Asm.tfConst_mul_rpow (by omega) (hρ.pos x), hWp, hr, hWr]
  have hw := h0 (x i)
  have h1 : (n:ℝ)/2 + 1/2 + 1 ≠ 0 := by positivity
  simp only [mN, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero, sub_zero]
  rw [Real.rpow_add_one hw.ne' (n/2 + 1/2)]
  push_cast
  have h2 : (n:ℝ) + 1 + 2 ≠ 0 := by positivity
  field_simp
  ring

include hW h0 hWr

omit hρ hr in
theorem hasDerivAt_r (t : ℝ) : HasDerivAt r (mN (L0 (n+1)) (n/2 + 1/2) 1 (W t) *
    iteratedDeriv 1 W t) t := by
  have hW1 := hW.hasDerivAt 0
  simp only [iteratedDeriv_zero] at hW1
  rw [funext hWr]
  exact hasDerivAt_mN _ _ 0 (hW1 t) (h0 t).ne'

omit hρ hr in
theorem iteratedDeriv_r (t : ℝ) : iteratedDeriv 1 r t = mN (L0 (n+1)) (n/2 + 1/2) 1 (W t) *
      iteratedDeriv 1 W t ∧
    iteratedDeriv 2 r t = mN (L0 (n+1)) (n/2 + 1/2) 2 (W t) * iteratedDeriv 1 W t *
      iteratedDeriv 1 W t + mN (L0 (n+1)) (n/2 + 1/2) 1 (W t) * iteratedDeriv 2 W t := by
  have hW1 := hW.hasDerivAt 0
  simp only [iteratedDeriv_zero] at hW1
  have h1 (t : ℝ) : iteratedDeriv 1 r t = mN (L0 (n+1)) (n/2 + 1/2) 1 (W t) *
      iteratedDeriv 1 W t := by
    rw [iteratedDeriv_one]; exact (hasDerivAt_r hW h0 hWr t).deriv
  refine ⟨h1 t, ?_⟩
  have h2 := (hasDerivAt_mN (L0 (n+1)) (n/2 + 1/2) 1 (hW1 t) (h0 t).ne').mul (hW.hasDerivAt 1 t)
  rw [iteratedDeriv_succ, funext h1]
  exact h2.deriv

/-- `β_d P(ρ) = Λ^n ∫ψ₁`. -/
theorem energyP_one : expectedCoeff (n+1 : ℕ) * energyP (.periodic Λ) ρ =
    Λ^n * ∫ x in 0..Λ, -(1/6 * iteratedDeriv 2 W x * mN (L0 (n+1)) (n/2 + 1/2) 1 (W x) +
      1/12 * iteratedDeriv 1 W x^2 * mN (L0 (n+1)) (n/2 + 1/2) 2 (W x)) := by
  have hΛ : 0 < Λ := hρ.geom.1
  have hL := Dyn.L0_pos (n+1)
  have ha : (0:ℝ) < n/2 + 1/2 := by positivity
  obtain ⟨hr1, -⟩ := smPer_r hρ hr
  rw [integral_psi1 hW h0 hL ha, energyP_eq_gradR hρ, gradR, ← integral_const_mul,
    ← integral_cell_coord hΛ i fun x => (n/2 + 1/2 - 1)/(3*(n/2 + 1/2)) *
      ((mN (L0 (n+1)) (n/2 + 1/2) 1 (W x) * iteratedDeriv 1 W x)^2 /
        (4 * mN (L0 (n+1)) (n/2 + 1/2) 0 (W x)))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [(norm_gradient_one (contDiff_two_of_smooth hr1.smooth) hr x).2, sq_abs, hr x,
    (iteratedDeriv_r hW h0 hWr (x i)).1, hWr (x i), expectedCoeff]
  congr 1
  push_cast
  have : (n:ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- `T₄(ρ) = Λ^n ∫ψ₂`. -/
theorem hodges_one {S T : ℝ → ℝ}
    (hS : ∀ x, S x = (n/2 + 1/2 : ℝ) * iteratedDeriv 1 W x / W x)
    (hT : ∀ x, T x = (n/2 + 1/2 : ℝ) * iteratedDeriv 2 W x / W x +
      (n/2 + 1/2 : ℝ)*((n/2 + 1/2 : ℝ)-1) * iteratedDeriv 1 W x^2 / W x^2) :
    hodgesCoeff (.periodic Λ) ρ = Λ^n * ∫ x in 0..Λ,
      (2*(n/2 + 1/2 : ℝ)-2)*(2*(n/2 + 1/2 : ℝ)+1)/(360*(2*(n/2 + 1/2 : ℝ))) *
        (mN (L0 (n+1)) (n/2 + 1/2) 1 (W x) / (n/2 + 1/2 : ℝ) * (T x^2 -
          (2*(n/2 + 1/2 : ℝ)+6)/(2*(2*(n/2 + 1/2 : ℝ)+1)) * (T x * S x^2) +
            1/(2*(n/2 + 1/2 : ℝ)) * S x^4)) := by
  have hΛ : 0 < Λ := hρ.geom.1
  have hL := Dyn.L0_pos (n+1)
  obtain ⟨a, haa⟩ : ∃ a : ℝ, a = n/2 + 1/2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [haa]; positivity
  have hd : (n:ℝ) + 1 = 2 * a := by rw [haa]; ring
  obtain ⟨hr1, hr0⟩ := smPer_r hρ hr
  rw [← integral_cell_coord hΛ i fun x => (2*(n/2 + 1/2 : ℝ)-2)*(2*(n/2 + 1/2 : ℝ)+1)/
    (360*(2*(n/2 + 1/2 : ℝ))) * (mN (L0 (n+1)) (n/2 + 1/2) 1 (W x) / (n/2 + 1/2 : ℝ) * (T x^2 -
          (2*(n/2 + 1/2 : ℝ)+6)/(2*(2*(n/2 + 1/2 : ℝ)+1)) * (T x * S x^2) +
            1/(2*(n/2 + 1/2 : ℝ)) * S x^4)), hodgesCoeff, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  have h2r : ContDiff ℝ 2 r := contDiff_two_of_smooth hr1.smooth
  obtain ⟨d1, d2⟩ := iteratedDeriv_r hW h0 hWr (x i)
  rw [hodgesDensity, lap_one h2r hr x, (norm_gradient_one h2r hr x).1, hr x]
  rw [← haa] at hS hT hWr d1 d2 ⊢
  have hw := h0 (x i)
  have hrp := hr0 (x i)
  obtain ⟨v0, v1, v2, -, -, -⟩ := mN_values (L0 (n+1)) a hw
  have hu := Real.rpow_pos_of_pos hw (a-4)
  -- `L₀^{2/d} r^{1-2/d} = L₀ W^{a-1}`
  have e1 : L0 (n+1) ^ (2 / (n+1 : ℕ) : ℝ) * r (x i) ^ (1 - 2 / (n+1 : ℕ) : ℝ) =
      L0 (n+1) * (W (x i) ^ (a-4 : ℝ) * W (x i)^3) := by
    have hq : (2 / (n+1 : ℕ) : ℝ) = 1/a := by push_cast; rw [hd]; field_simp
    have h3 : r (x i) = L0 (n+1) * W (x i) ^ a := by
      rw [hWr, mN]; simp
    have hWa : 0 < W (x i) ^ a := Real.rpow_pos_of_pos hw _
    rw [hq, h3, Real.mul_rpow hL.le hWa.le, ← mul_assoc, ← Real.rpow_add hL, ← Real.rpow_mul hw.le,
      ← Real.rpow_natCast (W (x i)) 3, ← Real.rpow_add hw]
    have e2 : 1/a + (1 - 1/a) = 1 := by ring
    have e3 : a * (1 - 1/a) = a - 4 + (3:ℕ) := by field_simp; push_cast; ring
    rw [e2, Real.rpow_one, e3]
  have eS : iteratedDeriv 1 r (x i) / r (x i) = S (x i) := by
    rw [d1, hWr, hS, v1, v0]; field_simp
  have eT : iteratedDeriv 2 r (x i) / r (x i) = T (x i) := by
    rw [d2, hWr, hT, v2, v1, v0]; field_simp; ring
  have eA : |iteratedDeriv 1 r (x i)| / r (x i) = |S (x i)| := by
    rw [← eS, abs_div, abs_of_pos hrp]
  have hla : mN (L0 (n+1)) a 1 (W (x i)) / a = L0 (n+1) * (W (x i) ^ (a-4 : ℝ) * W (x i)^3) := by
    rw [v1]; field_simp
  have h4 : |S (x i)|^4 = S (x i)^4 := by
    calc _ = (|S (x i)|^2)^2 := by ring
      _ = _ := by rw [sq_abs]; ring
  rw [eT, eA, sq_abs, h4, hla, ← e1]
  push_cast
  rw [hd]
  ring

end Coefficients

/-! ## The result -/

/-- **The algebra.** -/
theorem algebra_oneVar {ρ : Pos (n+1) → ℝ} {i : Fin (n+1)} {r : ℝ → ℝ} (hn : 1 ≤ n)
    (hρ : InClass (.periodic Λ) ρ) (hr : ∀ x, ρ x = r (x i)) :
    ∃ (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (M v0 v1 C h0 K : ℝ), 0 ≤ C ∧ 0 < h0 ∧ 0 ≤ K ∧
      (∀ x, potential ρ x = W (x i)) ∧
      ∀ h, 0 < h → h < h0 →
        (∀ t, |V h t - W t| ≤ K * h^2) ∧ Pot1 M v0 v1 (V h) ∧ (∀ t, V h (t + Λ) = V h t) ∧
        (∀ x, |aN n * mainD (n/2) h (V h) x - r x| ≤ C * h^4) ∧
        (∀ x x', |(aN n * mainD (n/2) h (V h) x - r x) -
          (aN n * mainD (n/2) h (V h) x' - r x')| ≤ C * h^4 * |x - x'|) ∧
        |Λ^n * ((∫ t in 0..Λ, V h t * r t) - aN n / (n/2 + 1) *
            ∫ t in 0..Λ, mainD (n/2 + 1) h (V h) t) -
          (energyB (.periodic Λ) ρ + h^2 * (expectedCoeff (n+1) * energyP (.periodic Λ) ρ) +
            h^4 * hodgesCoeff (.periodic Λ) ρ)| ≤ C * h^6 := by
  have hΛ : 0 < Λ := hρ.geom.1
  have hL := Dyn.L0_pos (n+1)
  obtain ⟨W, hW, h0, hWp, hWr⟩ := exists_W hρ hr
  set a : ℝ := n/2 + 1/2 with haa
  have ha : 0 < a := by positivity
  set L := L0 (n+1) with hLL
  set U := Ucorr L a W with hU
  have hUs : SmPer Λ U := smPer_Ucorr hW h0 hL ha
  obtain ⟨ε₀, a₀, b₀, he0, he1, ha₀, hV⟩ := exists_range hW h0 hΛ hUs
  obtain ⟨M, hM⟩ := exists_pot1 hW hUs hΛ he1 ha₀ hV
  obtain ⟨K, hK⟩ := hUs.bdd hΛ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  -- the density
  obtain ⟨C₁, hC₁, den⟩ := (density_expansion hW hUs hΛ he0 he1 ha₀ hV
    (mN_mul_Ucorr h0 hL ha)).lipschitz fun _ => rfl
  -- the energy
  let ψ0 : ℝ → ℝ := fun x => W x * mN L a 0 (W x) - mN (L/(a+1)) (a+1) 0 (W x)
  let ψ1 : ℝ → ℝ := fun x => -(1/6 * iteratedDeriv 2 W x * mN L a 1 (W x) +
      1/12 * iteratedDeriv 1 W x^2 * mN L a 2 (W x))
  let ψ2 : ℝ → ℝ := fun x => -(mN L a 1 (W x) * U x^2 / 2 +
      1/6 * (iteratedDeriv 2 U x * mN L a 1 (W x) +
        iteratedDeriv 2 W x * mN L a 2 (W x) * U x) +
      1/12 * (2 * iteratedDeriv 1 W x * iteratedDeriv 1 U x * mN L a 2 (W x) +
        iteratedDeriv 1 W x^2 * mN L a 3 (W x) * U x) +
      (1/60 * iteratedDeriv 4 W x * mN L a 2 (W x) +
        (1/30 * (iteratedDeriv 1 W x * iteratedDeriv 3 W x) + 1/40 * iteratedDeriv 2 W x^2) *
          mN L a 3 (W x) +
        11/360 * (iteratedDeriv 1 W x^2 * iteratedDeriv 2 W x) * mN L a 4 (W x) +
        1/288 * iteratedDeriv 1 W x^4 * mN L a 5 (W x)))
  obtain ⟨C₂, hC₂, -, ene⟩ := energy_expansion hW hUs hΛ he0 he1 ha₀ hV (ψ0 := ψ0) (ψ1 := ψ1)
    (ψ2 := ψ2) (by positivity) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have cW := hW.smooth.continuous
  have cU := hUs.smooth.continuous
  have cw := fun k => (hW.iter k).smooth.continuous
  have cu := fun k => (hUs.iter k).smooth.continuous
  have cm := fun k => (hW.mN h0 L a k).smooth.continuous
  have c0 : Continuous ψ0 := (cW.mul (cm 0)).sub (hW.mN h0 _ _ 0).smooth.continuous
  have c1 : Continuous ψ1 := by
    have := cm 1; have := cm 2; have := cw 1; have := cw 2
    fun_prop
  have c2 : Continuous ψ2 := by
    have := cm 1; have := cm 2; have := cm 3; have := cm 4; have := cm 5
    have := cw 1; have := cw 2; have := cw 3; have := cw 4; have := cu 1; have := cu 2
    fun_prop
  have I0 : energyB (.periodic Λ) ρ = Λ^n * ∫ t in 0..Λ, ψ0 t := energyB_one hρ hr hWp hWr h0
  have I1 : expectedCoeff (n+1 : ℕ) * energyP (.periodic Λ) ρ = Λ^n * ∫ t in 0..Λ, ψ1 t :=
    energyP_one hρ hr hW h0 hWr
  have I2 : hodgesCoeff (.periodic Λ) ρ = Λ^n * ∫ t in 0..Λ, ψ2 t :=
    (hodges_one hρ hr hW h0 hWr (S := fun x => a * iteratedDeriv 1 W x / W x)
      (T := fun x => a * iteratedDeriv 2 W x / W x + a*(a-1) * iteratedDeriv 1 W x^2 / W x^2)
      (fun _ => rfl) fun _ => rfl).trans (congrArg (Λ^n * ·)
        (integral_psi2 hW h0 hL ha (fun _ => rfl) fun _ => rfl).symm)
  refine ⟨W, fun h t => W t + h^2 * U t, M, a₀, b₀, C₁ + Λ^n * (C₂ * Λ), ε₀, K, by positivity, he0,
    hK0, hWp, fun h hh hlt => ?_⟩
  have hh1 : h ≤ 1 := (hlt.trans_le he1).le
  have hε : h^2 ∈ Ioo 0 ε₀ := ⟨by positivity, by nlinarith⟩
  have hpot := hM (h^2) ⟨hε.1.le, hε.2.le⟩
  obtain ⟨d1, d2⟩ := den (h^2) hε
  have e4 : (h^2)^2 = h^4 := by ring
  have hC : C₁ * h^4 ≤ (C₁ + Λ^n * (C₂ * Λ)) * h^4 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  rw [e4] at d1 d2
  refine ⟨fun t => ?_, hpot, fun t => ?_, fun x => ?_, fun x x' => ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg h), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK t) (sq_nonneg h)
  · change W (t + Λ) + h^2 * U (t + Λ) = W t + h^2 * U t
    rw [hW.per, hUs.per]
  · rw [coeff_density hn, hWr]
    exact (d1 x).trans hC
  · rw [coeff_density hn, coeff_density hn, hWr, hWr]
    exact (d2 x x').trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  · have cV : Continuous fun t => W t + h^2 * U t := cW.add (continuous_const.mul cU)
    have cr : Continuous r := (smPer_r hρ hr).1.smooth.continuous
    have cM := continuous_mainD hpot (n/2 + 1) h
    set F : ℝ → ℝ := fun x => (W x + h^2 * U x) * mN L a 0 (W x) +
      -1 * mD (L/(a+1)) (a+1) (h^2) (fun t => W t + h^2 * U t) x with hF
    have eF (t : ℝ) : F t = (W t + h^2 * U t) * r t -
        aN n / (n/2 + 1) * mainD (n/2 + 1) h (fun t => W t + h^2 * U t) t := by
      rw [coeff_energy hn, hWr]; simp only [hF]; ring
    have cF : Continuous F := by
      rw [funext eF]; exact (cV.mul cr).sub (continuous_const.mul cM)
    have i1 : (∫ t in 0..Λ, (W t + h^2 * U t) * r t) - aN n / (n/2 + 1) *
        ∫ t in 0..Λ, mainD (n/2 + 1) h (fun t => W t + h^2 * U t) t = ∫ t in 0..Λ, F t := by
      have j1 : Continuous fun t => (W t + h^2 * U t) * r t := cV.mul cr
      have j2 : Continuous fun t => aN n / (n/2 + 1) *
        mainD (n/2 + 1) h (fun t => W t + h^2 * U t) t := continuous_const.mul cM
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (j1.intervalIntegrable _ _) (j2.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ => (eF t).symm
    have j1 : Continuous fun t => h^2 * ψ1 t := continuous_const.mul c1
    have j2 : Continuous fun t => (h^2)^2 * ψ2 t := continuous_const.mul c2
    have j3 : Continuous fun t => ψ0 t + h^2 * ψ1 t := c0.add j1
    have cψ : Continuous fun t => ψ0 t + h^2 * ψ1 t + (h^2)^2 * ψ2 t := j3.add j2
    have i2 : ∫ t in 0..Λ, (ψ0 t + h^2 * ψ1 t + (h^2)^2 * ψ2 t) = (∫ t in 0..Λ, ψ0 t) +
        h^2 * (∫ t in 0..Λ, ψ1 t) + (h^2)^2 * ∫ t in 0..Λ, ψ2 t := by
      rw [intervalIntegral.integral_add (j3.intervalIntegrable _ _) (j2.intervalIntegrable _ _),
        intervalIntegral.integral_add (c0.intervalIntegrable _ _) (j1.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have i3 : |(∫ t in 0..Λ, F t) - ∫ t in 0..Λ, (ψ0 t + h^2 * ψ1 t + (h^2)^2 * ψ2 t)| ≤
        C₂ * (h^2)^3 * Λ := by
      rw [← intervalIntegral.integral_sub (cF.intervalIntegrable _ _) (cψ.intervalIntegrable _ _)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Λ)
        (f := fun t => F t - (ψ0 t + h^2 * ψ1 t + (h^2)^2 * ψ2 t)) (C := C₂ * (h^2)^3)
        fun t _ => by rw [Real.norm_eq_abs]; exact ene (h^2) hε t
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hΛ] at this
    have I1' : expectedCoeff (n+1) * energyP (.periodic Λ) ρ = Λ^n * ∫ t in 0..Λ, ψ1 t := I1
    rw [i1, I0, I1', I2]
    have e5 : Λ^n * (∫ t in 0..Λ, F t) - (Λ^n * (∫ t in 0..Λ, ψ0 t) +
        h^2 * (Λ^n * ∫ t in 0..Λ, ψ1 t) + h^4 * (Λ^n * ∫ t in 0..Λ, ψ2 t)) =
        Λ^n * ((∫ t in 0..Λ, F t) - ∫ t in 0..Λ, (ψ0 t + h^2 * ψ1 t + (h^2)^2 * ψ2 t)) := by
      rw [i2]; ring
    rw [e5, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Λ^n)]
    calc _ ≤ Λ^n * (C₂ * (h^2)^3 * Λ) := by gcongr
      _ = Λ^n * (C₂ * Λ) * h^6 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC₁

end NextOrder.Fourth.OV
