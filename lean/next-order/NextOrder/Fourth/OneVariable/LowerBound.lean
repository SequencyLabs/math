module

public import NextOrder.Assembly.Lower
public import NextOrder.Fourth.OneVariable.Constants
public import NextOrder.Fourth.OneVariable.VectorDerivative

/-!
# The lower bound for densities of one variable

`lower_oneVar`: for `ρ(x) = r(x_i)` and every continuous `Λ`-periodic `V ≥ 0`,

`Λ^n ∫_0^Λ V r ≤ h^{n+3} T_per(h^{-(n+1)}ρ) + Λ^n b h ∫_0^Λ dens1(n/2+1)`,

where `dens1 s` is the density of `max(-H,0)^s`, `H = -h²∂² - V` on `L²(ℝ)`, and
`b = (2π)^{-n}|B₁|/(n/2+1)`.

**Proof.**  The bound for one orbital (`lower_orbital`) is summed over a Bessel family, shell by
shell (`Asm.tsum_orbit_le`).  Then the thickness `τ` of the shells goes to `0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology NextOrder.Asm
open Kinetic (Pos fourierMul mulFn IsBessel dirichlet)
open scoped InnerProductSpace ComplexConjugate Real ENNReal

namespace NextOrder.Fourth.OV

variable {n : ℕ} {h c v1 Λ : ℝ} {V : ℝ → ℝ}

theorem kf_eq (s c a : ℝ) : kf s c c⁻¹ a = max (c - ev c a) 0 ^ s * ev c a^2 := rfl

/-- `V(x_i)` is periodic. -/
theorem coord_periodic {f : ℝ → ℝ} (hper : ∀ t, f (t + Λ) = f t) (i : Fin (n+1))
    (a : Fin (n+1) → ℤ) (x : Pos (n+1)) : f ((x + latt Λ a) i) = f (x i) := by
  have := (show Function.Periodic f Λ from hper).int_mul (a i) (x i)
  rw [mul_comm] at this
  exact this

theorem continuous_coord (i : Fin (n+1)) : Continuous fun x : Pos (n+1) => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- The square of the norm of a function of the resolvent, applied to a point vector. -/
theorem enorm_fcal_eP (P : PotR V v1 c) (i : Fin (n+1)) (h : ℝ) {S : Set (Pos n)}
    (hS : MeasurableSet S) (hSb : volume S ≠ ⊤) {f : ℝ → ℝ} (hf : Continuous f)
    (x : Pos (n+1)) : ‖fcal f (AP i h c V) (eP i h c V S x)‖ₑ^2 =
      ENNReal.ofReal (volume.real S * quad h c V (fun a => f a * f a) (x i)) := by
  rw [← Kinetic.ofReal_norm_sq, norm_fcal_eP P i h hS hSb hf, quad_sq hf]

theorem cont_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => f a * g a := hf.mul hg

theorem cont_cmul {f : ℝ → ℝ} (b : ℝ) (hf : Continuous f) : Continuous fun a => b * f a :=
  continuous_const.mul hf

/-- The sum over the shells of `|S_j| max(-E-τj,0)(E+c)²`. -/
def lowS (n : ℕ) (h τ c : ℝ) (J : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * (lowF c (τ*j) a * lowF c (τ*j) a)

theorem continuous_lowS (hc : 0 < c) (n : ℕ) (h τ : ℝ) (J : ℕ) : Continuous (lowS n h τ c J) :=
  continuous_finsetSum _ fun j _ => cont_cmul _
    (cont_mul (continuous_lowF hc (τ*j)) (continuous_lowF hc (τ*j)))

theorem quad_lowS (hc : 0 < c) (n : ℕ) (h τ : ℝ) (J : ℕ) (t : ℝ) :
    quad h c V (lowS n h τ c J) t = ∑ j ∈ Finset.range J, volume.real (shell n h τ j) *
      quad h c V (fun a => lowF c (τ*j) a * lowF c (τ*j) a) t := by
  have cl := fun j : ℕ => cont_mul (continuous_lowF hc (τ*j)) (continuous_lowF hc (τ*j))
  have h1 := quad_sum (h := h) (c := c) (V := V) (Finset.range J)
    (k := fun j a => volume.real (shell n h τ j) * (lowF c (τ*j) a * lowF c (τ*j) a))
    (fun j => cont_cmul _ (cl j)) t
  exact h1.trans (Finset.sum_congr rfl fun j _ => quad_const_mul (cl j) _ _)

theorem quad_lowF_nonneg (hc : 0 < c) (h t : ℝ) (x : ℝ) :
    0 ≤ quad h c V (fun a => lowF c t a * lowF c t a) x := by
  rw [quad_sq (continuous_lowF hc t)]; positivity

/-- The lower bound per cell for shells of the thickness `τ`. -/
theorem lower_shells (P : PotR V v1 c) (hv : v1 < c) (hper : ∀ t, V (t + Λ) = V t) (hΛ : 0 < Λ)
    (hh : 0 < h) {τ : ℝ} (hτ : 0 < τ) {J : ℕ} (hJ : v1 ≤ τ * J) (i : Fin (n+1))
    (ρ : Pos (n+1) → ℝ) :
    ∫⁻ x in Geom.cell (n+1) (.periodic Λ), ENNReal.ofReal (V (x i)) * ENNReal.ofReal (ρ x) ≤
      ENNReal.ofReal (h^2) * latInf (latt Λ) ρ +
        ENNReal.ofReal (∫ x in Geom.cell (n+1) (.periodic Λ),
          quad h c V (lowS n h τ c J) (x i)) := by
  have hc := P.c_pos
  have hQ := isTiling_cell (d := n+1) hΛ
  have cl := fun j : ℕ => continuous_lowF hc (τ*j)
  refine le_mul_latInf_add (by simpa using hh.ne') ENNReal.ofReal_ne_top fun g hg hr => ?_
  rw [← tsum_potential (U := fun x : Pos (n+1) => ENNReal.ofReal (V (x i))) hQ hr
    (ENNReal.measurable_ofReal.comp (P.cont.comp (continuous_coord i)).measurable)
    fun a x => by rw [coord_periodic hper]]
  refine (tsum_le_tsum fun m => lower_orbital P hv hh hτ hJ i (g m)).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left]
  gcongr
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  have key (j : ℕ) : ∑' m, ‖fcal (lowF c (τ*j)) (AP i h c V)
      ((AP i h c V * PiP i (shell n h τ j)) (g m))‖ₑ^2 ≤
      ∫⁻ x in Geom.cell (n+1) (.periodic Λ), ENNReal.ofReal (volume.real (shell n h τ j) *
        quad h c V (fun a => lowF c (τ*j) a * lowF c (τ*j) a) (x i)) := by
    have mS := measurableSet_shell n h τ j
    have vS := volume_shell_ne_top hh n τ j
    have hA := latComm_AP P hper i h
    refine (tsum_orbit_le hQ hg (adjoint_AP_mul_PiP P i h mS)
      (represents_eP P hh hper i mS vS) (hA.fcal (lowF c (τ*j)))
      (hA.mul fun _ _ => (Kinetic.shift_fourierMul _ _ _).symm)).trans_eq ?_
    exact lintegral_congr fun x => enorm_fcal_eP P i h mS vS (cl j) x
  have hn0 (j : ℕ) (x : Pos (n+1)) : 0 ≤ volume.real (shell n h τ j) *
      quad h c V (fun a => lowF c (τ*j) a * lowF c (τ*j) a) (x i) :=
    mul_nonneg measureReal_nonneg (quad_lowF_nonneg hc h _ _)
  have hi (j : ℕ) : IntegrableOn (fun x : Pos (n+1) => volume.real (shell n h τ j) *
      quad h c V (fun a => lowF c (τ*j) a * lowF c (τ*j) a) (x i))
      (Geom.cell (n+1) (.periodic Λ)) :=
    Asm.integrableOn_cell (continuous_const.mul
      ((continuous_quad h c V _).comp (continuous_coord i)))
  refine (Finset.sum_le_sum fun j _ => key j).trans_eq ?_
  simp only [quad_lowS hc]
  rw [integral_finsetSum _ fun j _ => hi j,
    ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg (hn0 j)]
  exact Finset.sum_congr rfl fun j _ =>
    (ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hn0 j))).symm

/-- The sum over the shells is a function of the resolvent that is close to `max(-E,0)^{n/2+1}`. -/
theorem shells_quad_le (hn : 1 ≤ n) (hc : 0 < c) (hv1 : 0 ≤ v1) (hh : 0 < h) {τ : ℝ} (hτ : 0 < τ)
    {J : ℕ} (hJ : τ * J ≤ v1 + 1) {K : ℝ} (hK : ∀ x, ‖eR h c V x‖ ≤ K) (t : ℝ) :
    quad h c V (lowS n h τ c J) t ≤
      bN n h / (n/2+1) * dens1 (n/2+1) h c V t +
        τ * (bN n h * (v1+1) ^ (n/2 : ℝ) * c^2 * K^2) := by
  have hs : (0:ℝ) < n/2 + 1 := by positivity
  have hb : 0 ≤ bN n h := div_nonneg measureReal_nonneg (by positivity)
  have ck : Continuous (kf (n/2+1) c c⁻¹) := continuous_kf hs (inv_pos.2 hc)
  set m := τ * (bN n h * (v1+1) ^ (n/2 : ℝ) * c^2) with hm
  have hm0 : 0 ≤ m := by positivity
  have h1 := quad_mono (h := h) (c := c) (V := V) (k' := fun a => bN n h / (n/2+1) *
    kf (n/2+1) c c⁻¹ a + m) (continuous_lowS hc n h τ J)
    ((cont_cmul _ ck).add continuous_const) (fun a _ => ?_) t
  · refine h1.trans ?_
    rw [quad_add (cont_cmul _ ck) continuous_const, quad_const_mul ck, dens1_eq_quad]
    gcongr
    have h2 := quad_const_mul (h := h) (c := c) (V := V) (k := fun _ => 1) continuous_const m t
    simp only [mul_one] at h2
    have h3 : quad h c V (fun _ => 1) t = ‖eR h c V t‖^2 := by
      have := quad_sq (f := fun _ => 1) continuous_const h c V t
      rw [fcal_const 1 (isSelfAdjoint_AR h c V)] at this
      simpa using this
    rw [h2, h3]
    calc m * ‖eR h c V t‖^2 ≤ m * K^2 := by gcongr; exact hK t
      _ = _ := by rw [hm]; ring
  · have he := (ev_pos hc a).le
    have h2 := shells_energy_le hn hh hτ J (c - ev c a)
    have h3 : (τ * J) ^ (n/2 : ℝ) ≤ (v1+1) ^ (n/2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hJ (by positivity)
    calc _ = (∑ j ∈ Finset.range J, volume.real (shell n h τ j) *
          max (c - ev c a - τ*j) 0) * ev c a^2 := by
          rw [lowS, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lowF_sq, sub_right_comm]; ring
      _ ≤ (bN n h / (n/2 + 1) * max (c - ev c a) 0 ^ (n/2 + 1 : ℝ) +
          τ * (bN n h * (τ*J) ^ (n/2 : ℝ))) * ev c a^2 := by gcongr
      _ = bN n h / (n/2 + 1) * kf (n/2+1) c c⁻¹ a +
          τ * (bN n h * (τ*J) ^ (n/2 : ℝ)) * ev c a^2 := by rw [kf_eq]; ring
      _ ≤ bN n h / (n/2 + 1) * kf (n/2+1) c c⁻¹ a +
          τ * (bN n h * (v1+1) ^ (n/2 : ℝ)) * c^2 := by
          gcongr; exact ev_le hc a
      _ = _ := by rw [hm]; ring

/-- **The lower bound.** -/
theorem lower_oneVar {ρ : Pos (n+1) → ℝ} {i : Fin (n+1)} {r : ℝ → ℝ} (hn : 1 ≤ n)
    (hρ : InClass (.periodic Λ) ρ) (hr : ∀ x, ρ x = r (x i)) (hV : Continuous V)
    (hper : ∀ t, V (t + Λ) = V t) (h0 : ∀ t, 0 ≤ V t) (h1 : ∀ t, V t ≤ v1) (hc : 4 * v1 + 2 ≤ c)
    (hh : 0 < h) : Λ^n * ∫ t in 0..Λ, V t * r t ≤
      h^(n+3) * (latInf (latt Λ) (mult (h^(n+1))⁻¹ ρ)).toReal +
        Λ^n * (aN n / (n/2 + 1)) * (h * ∫ t in 0..Λ, dens1 (n/2 + 1) h c V t) := by
  have hΛ : 0 < Λ := hρ.geom.1
  have hv1 : 0 ≤ v1 := (h0 0).trans (h1 0)
  have hc0 : 0 < c := by linarith
  have P : PotR V v1 c := ⟨hV, h0, h1, hc0, by linarith⟩
  obtain ⟨K, hK, hK1, -⟩ := exists_norm_eR hh hc0 V
  set Q := Geom.cell (n+1) (.periodic Λ) with hQ
  have hfin := latInf_mult_ne_top (d := n+1) (by omega) hρ (c := (h^(n+1))⁻¹) (by positivity)
  set T := (latInf (latt Λ) (mult (h^(n+1))⁻¹ ρ)).toReal with hT
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  set K₂ := bN n h * (v1+1) ^ (n/2 : ℝ) * c^2 * K^2 with hK₂
  have hb : 0 ≤ bN n h := div_nonneg measureReal_nonneg (by positivity)
  have hK₂0 : 0 ≤ K₂ := by positivity
  set I := ∫ x in Q, dens1 (n/2+1) h c V (x i) with hI
  have cρ : Continuous ρ := hρ.smooth.continuous
  have cVi : Continuous fun x : Pos (n+1) => V (x i) := hV.comp (continuous_coord i)
  have cd : Continuous fun x : Pos (n+1) => dens1 (n/2+1) h c V (x i) :=
    (continuous_dens1 _ h c V).comp (continuous_coord i)
  -- shells of the thickness `τ`
  have key (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) : (h^(n+1))⁻¹ * ∫ x in Q, V (x i) * ρ x ≤
      h^2 * T + bN n h / (n/2+1) * I + τ * (K₂ * volume.real Q) := by
    set J := ⌈v1/τ⌉₊ with hJ
    have hJ1 : v1 ≤ τ * J := by
      have := Nat.le_ceil (v1/τ); rw [div_le_iff₀ hτ] at this; linarith
    have hJ2 : τ * J ≤ v1 + 1 := by
      have := (Nat.ceil_lt_add_one (div_nonneg hv1 hτ.le)).le
      have h2 := mul_le_mul_of_nonneg_left this hτ.le
      rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at h2
      linarith
    have h2 := lower_shells P (by linarith) hper hΛ hh hτ hJ1 i (mult (h^(n+1))⁻¹ ρ)
    set k : ℝ → ℝ := lowS n h τ c J with hk
    have cq : Continuous fun x : Pos (n+1) => quad h c V k (x i) :=
      (continuous_quad h c V k).comp (continuous_coord i)
    have h3 : ∫ x in Q, quad h c V k (x i) ≤
        bN n h / (n/2+1) * I + τ * (K₂ * volume.real Q) := by
      have e1 : bN n h / (n/2+1) * I + τ * (K₂ * volume.real Q) =
          ∫ x in Q, (bN n h / (n/2+1) * dens1 (n/2+1) h c V (x i) + τ * K₂) := by
        have cd' : Continuous fun x : Pos (n+1) =>
          bN n h / (n/2+1) * dens1 (n/2+1) h c V (x i) := continuous_const.mul cd
        rw [integral_add (Asm.integrableOn_cell cd') (Asm.integrableOn_cell continuous_const),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        ring
      rw [e1]
      exact integral_mono (Asm.integrableOn_cell cq)
        (Asm.integrableOn_cell ((continuous_const.mul cd).add continuous_const)) fun x =>
          shells_quad_le hn hc0 hv1 hh hτ hJ2 hK1 (x i)
    have hr0 : ∀ x, 0 ≤ mult (h^(n+1))⁻¹ ρ x := fun x =>
      mul_nonneg (by positivity) (hρ.pos x).le
    have h4 : ∫⁻ x in Q, ENNReal.ofReal (V (x i)) * ENNReal.ofReal (mult (h^(n+1))⁻¹ ρ x) =
        ENNReal.ofReal ((h^(n+1))⁻¹ * ∫ x in Q, V (x i) * ρ x) := by
      rw [← integral_const_mul]
      have e2 : ∀ x, (h^(n+1))⁻¹ * (V (x i) * ρ x) = V (x i) * mult (h^(n+1))⁻¹ ρ x := fun x => by
        simp only [mult]; ring
      simp only [e2]
      rw [← lintegral_cell_ofReal (f := fun x => V (x i) * mult (h^(n+1))⁻¹ ρ x)
        (cVi.mul (continuous_const.mul cρ)) (fun x => mul_nonneg (h0 _) (hr0 x)) Λ]
      exact lintegral_congr fun x => (ENNReal.ofReal_mul (h0 _)).symm
    have h5 : 0 ≤ ∫ x in Q, quad h c V k (x i) := integral_nonneg fun x => by
      beta_reduce
      rw [hk, quad_lowS hc0]
      exact Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (quad_lowF_nonneg hc0 h _ _)
    rw [h4, ← ENNReal.ofReal_toReal hfin, ← hT, ← ENNReal.ofReal_mul (sq_nonneg h),
      ← ENNReal.ofReal_add (by positivity) h5,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  -- the limit `τ → 0`
  have lim : (h^(n+1))⁻¹ * ∫ x in Q, V (x i) * ρ x ≤ h^2 * T + bN n h / (n/2+1) * I := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set B := K₂ * volume.real Q with hB
    have hB0 : 0 ≤ B := mul_nonneg hK₂0 measureReal_nonneg
    refine (key (min 1 (ε/(B+1))) (by positivity) (min_le_left _ _)).trans ?_
    gcongr
    calc min 1 (ε/(B+1)) * B ≤ ε/(B+1) * (B+1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε := by field_simp
  have hhn : 0 < h^(n+1) := by positivity
  have h6 := mul_le_mul_of_nonneg_left lim hhn.le
  rw [mul_inv_cancel_left₀ hhn.ne'] at h6
  have e3 : ∫ x in Q, V (x i) * ρ x = Λ^n * ∫ t in 0..Λ, V t * r t := by
    rw [← integral_cell_coord hΛ i (fun t => V t * r t)]
    simp only [hr]; rfl
  have e4 : I = Λ^n * ∫ t in 0..Λ, dens1 (n/2+1) h c V t :=
    integral_cell_coord hΛ i (dens1 (n/2+1) h c V)
  rw [e3, e4] at h6
  refine h6.trans_eq ?_
  rw [← pow_mul_bN hh n]
  ring

end NextOrder.Fourth.OV
