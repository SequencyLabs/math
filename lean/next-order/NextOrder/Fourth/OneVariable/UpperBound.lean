module

public import NextOrder.Fourth.OneVariable.TrialFamily

/-!
# Trial states for densities of one variable

`upper_oneVar`: for every continuous `Λ`-periodic `V ≥ 0` and `h, ε > 0` there is a Bessel family
whose density `q` satisfies `|h^{n+1}q(x) - aN h dens1(n/2)(x_i)| ≤ ε`, with a Lipschitz constant
`≤ ε` for the difference, and whose kinetic energy per cell is at most

`∫_Q V(x_i) h^{n+1}q dx - Λ^n b h ∫_0^Λ dens1(n/2+1) + ε`.

**Proof.**  The family of `TrialFamily`, for a thickness `τ` of the shells and a width `η = τ` of
the Fermi step that go to `0`.  Here `h` is fixed, and only the continuity of `s ↦ max(s,0)^{n/2}`
is used.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology NextOrder.Asm
open Kinetic (Pos IsBessel dirichlet)
open scoped InnerProductSpace ComplexConjugate Real ENNReal

namespace NextOrder.Fourth.OV

variable {n : ℕ} {h c v1 Λ : ℝ} {V : ℝ → ℝ}

/-- The continuity of `s ↦ max(s,0)^{n/2}`, uniformly on `[0,v₁]`. -/
theorem exists_modulus (hn : 1 ≤ n) (v1 : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ κ, 0 < κ ∧ κ ≤ 1 ∧
    ∀ s ∈ Icc 0 v1, ∀ t, |t - s| ≤ κ →
      |max t 0 ^ (n/2 : ℝ) - max s 0 ^ (n/2 : ℝ)| ≤ δ := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : Continuous fun s : ℝ => max s 0 ^ (n/2 : ℝ) :=
    (continuous_id.max continuous_const).rpow_const fun _ => .inr (by positivity)
  obtain ⟨κ, hκ, h1⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1:ℝ)) (b := v1 + 1)).uniformContinuousOn_of_continuous
      hc.continuousOn) δ hδ
  refine ⟨min 1 (κ/2), by positivity, min_le_left _ _, fun s hs t ht => ?_⟩
  have h2 := abs_le.1 (ht.trans (min_le_left _ _))
  have h3 := h1 t ⟨by linarith [hs.1, h2.1], by linarith [hs.2, h2.2]⟩ s
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by
      rw [Real.dist_eq]
      exact (ht.trans (min_le_right _ _)).trans_lt (by linarith))
  rw [Real.dist_eq] at h3
  exact h3.le

section Functions
variable (hn : 1 ≤ n) (hc : 0 < c) (hh : 0 < h) {τ : ℝ} (hτ : 0 < τ) {J : ℕ}
include hn hc hh hτ

/-- The density function: `h^{n+1}upS` is close to `aN h max(-E,0)^{n/2}(E+c)²`. -/
theorem abs_upS_sub_le {η δ a : ℝ} (hη : 0 < η) (hs : c - ev c a ≤ τ * J)
    (h1 : |max (c - ev c a - η) 0 ^ (n/2 : ℝ) - max (c - ev c a) 0 ^ (n/2 : ℝ)| ≤ δ)
    (h2 : |max (c - ev c a + τ) 0 ^ (n/2 : ℝ) - max (c - ev c a) 0 ^ (n/2 : ℝ)| ≤ δ) :
    |h^(n+1) * upS n h τ c η J a - aN n * h * kf (n/2) c c⁻¹ a| ≤ aN n * h * c^2 * δ := by
  have he := ev_pos hc a
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  obtain ⟨h3, h4⟩ := shells_density hn hh hτ J hη hs
  have hhn : 0 < h^n := by positivity
  set X := ∑ j ∈ Finset.range J, volume.real (shell n h τ j) *
    stepF η (c - ev c a - τ*j) with hX
  have e1 : upS n h τ c η J a = X * ev c a^2 := by
    rw [upS, hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [upF_sq, sub_right_comm]; ring
  have e2 : h^(n+1) * upS n h τ c η J a - aN n * h * kf (n/2) c c⁻¹ a =
      h * ev c a^2 * (h^n * X - aN n * max (c - ev c a) 0 ^ (n/2 : ℝ)) := by
    rw [e1, kf_eq]; ring
  have ha := aN_nonneg n
  have h5 : |h^n * X - aN n * max (c - ev c a) 0 ^ (n/2 : ℝ)| ≤ aN n * δ := by
    have b1 := mul_le_mul_of_nonneg_left h3 hhn.le
    have b2 := mul_le_mul_of_nonneg_left h4 hhn.le
    rw [← mul_assoc, pow_mul_bN hh] at b1 b2
    have c1 := mul_le_mul_of_nonneg_left (abs_le.1 h1).1 ha
    have c2 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 ha
    rw [abs_le]
    constructor <;> linarith
  rw [e2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h * ev c a^2)]
  calc _ ≤ h * c^2 * (aN n * δ) := by gcongr; exact ev_le hc a
    _ = _ := by ring

theorem upS_le {η a : ℝ} (hη : 0 < η) (hs : c - ev c a ≤ τ * J) (hv : c - ev c a + τ ≤ v1 + 1)
    (hv1 : 0 ≤ v1) : |h^(n+1) * upS n h τ c η J a| ≤ aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ) := by
  have he := ev_pos hc a
  obtain ⟨-, h4⟩ := shells_density hn hh hτ J hη hs
  have hhn : 0 < h^n := by positivity
  have h5 : max (c - ev c a + τ) 0 ^ (n/2 : ℝ) ≤ (v1+1) ^ (n/2 : ℝ) :=
    Real.rpow_le_rpow (le_max_right _ _) (max_le hv (by linarith)) (by positivity)
  have hb : 0 ≤ bN n h := div_nonneg measureReal_nonneg (by positivity)
  have e1 : upS n h τ c η J a = (∑ j ∈ Finset.range J, volume.real (shell n h τ j) *
      stepF η (c - ev c a - τ*j)) * ev c a^2 := by
    rw [upS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [upF_sq, sub_right_comm]; ring
  have h0 : 0 ≤ ∑ j ∈ Finset.range J, volume.real (shell n h τ j) *
      stepF η (c - ev c a - τ*j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (stepF_nonneg _ _)
  rw [e1, abs_of_nonneg (by positivity)]
  calc _ ≤ h^(n+1) * (bN n h * (v1+1) ^ (n/2 : ℝ) * c^2) := by
        gcongr
        · exact h4.trans (by gcongr)
        · exact ev_le hc a
    _ = _ := by rw [← pow_mul_bN hh n]; ring

/-- The energy function: `h^{n+1}enS` is almost at least `b h max(-E,0)^{n/2+1}(E+c)²`. -/
theorem enS_ge {η a : ℝ} (hη : 0 < η) (hs : c - ev c a ≤ τ * J) (hJ : τ * J ≤ v1 + 1) :
    aN n / (n/2+1) * h * kf (n/2+1) c c⁻¹ a - η * (aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ)) ≤
      h^(n+1) * enS n h τ c η J a := by
  have he := ev_pos hc a
  have h3 := shells_energy_ge hn hh hτ J hη hs
  have hb : 0 ≤ bN n h := div_nonneg measureReal_nonneg (by positivity)
  have e1 : enS n h τ c η J a = (∑ j ∈ Finset.range J, volume.real (shell n h τ j) *
      (stepF η (c - ev c a - τ*j) * (c - ev c a - τ*j))) * ev c a^2 := by
    rw [enS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [enF_sq hη, sub_right_comm]; ring
  have hJ0 : 0 ≤ τ * J := by positivity
  have hp : 0 ≤ bN n h * (v1+1) ^ (n/2 : ℝ) :=
    mul_nonneg hb (Real.rpow_nonneg (hJ0.trans hJ) _)
  have h6 : bN n h * (τ*J) ^ (n/2 : ℝ) * ev c a^2 ≤ bN n h * (v1+1) ^ (n/2 : ℝ) * c^2 := by
    gcongr
    exact ev_le hc a
  have hhn : 0 < h^(n+1) := by positivity
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (sq_nonneg (ev c a))) hhn.le
  rw [e1, kf_eq, ← pow_mul_bN hh n]
  refine le_trans ?_ h7
  have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hhn.le hη.le)
  have e2 : h^(n+1) = h^n * h := pow_succ _ _
  rw [e2] at h8 ⊢
  set T := (τ*J) ^ (n/2 : ℝ)
  set T' := (v1+1) ^ (n/2 : ℝ)
  set X := max (c - ev c a) 0 ^ (n/2 + 1 : ℝ)
  have e3 : h^n * bN n h / (n/2+1) * h * (X * ev c a^2) - η * (h^n * bN n h * h * c^2 * T') =
      h^n * h * ((bN n h / (n/2+1) * X - η * (bN n h * T)) * ev c a^2) +
        (h^n * h * η * (bN n h * T * ev c a^2) - h^n * h * η * (bN n h * T' * c^2)) := by ring
  rw [e3]
  linarith

end Functions

/-- **Trial states.** -/
theorem upper_oneVar (hn : 1 ≤ n) (hΛ : 0 < Λ) (i : Fin (n+1)) (hV : Continuous V)
    (hper : ∀ t, V (t + Λ) = V t) (h0 : ∀ t, 0 ≤ V t) (h1 : ∀ t, V t ≤ v1)
    (hc : 4 * v1 + 2 ≤ c) {ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ (g : ℕ → L2 (n+1)) (q : Pos (n+1) → ℝ), IsBessel (orbit (latt Λ) g) ∧ ContDiff ℝ 1 q ∧
      (∀ x, 0 ≤ q x) ∧ (∀ a x, q (x + latt Λ a) = q x) ∧
      (∀ᵐ x, ∑' p, ‖orbit (latt Λ) g p x‖ₑ ^ 2 = ENNReal.ofReal (q x)) ∧
      ∑' m, dirichlet (g m : Pos (n+1) → ℂ) ≠ ⊤ ∧
      (∀ x, |h^(n+1) * q x - aN n * (h * dens1 (n/2) h c V (x i))| ≤ ε) ∧
      (∀ x y, |(h^(n+1) * q x - aN n * (h * dens1 (n/2) h c V (x i))) -
        (h^(n+1) * q y - aN n * (h * dens1 (n/2) h c V (y i)))| ≤ ε * ‖x - y‖) ∧
      h^(n+3) * (∑' m, dirichlet (g m : Pos (n+1) → ℂ)).toReal ≤
        (∫ x in Geom.cell (n+1) (.periodic Λ), V (x i) * (h^(n+1) * q x)) -
          Λ^n * (aN n / (n/2 + 1)) * (h * ∫ t in 0..Λ, dens1 (n/2 + 1) h c V t) + ε := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hv1 : 0 ≤ v1 := (h0 0).trans (h1 0)
  have hc0 : 0 < c := by linarith
  have hvc : v1 < c := by linarith
  have P : PotR V v1 c := ⟨hV, h0, h1, hc0, by linarith⟩
  obtain ⟨K, hK, hK1, hK2⟩ := exists_norm_eR hh hc0 V
  set Q := Geom.cell (n+1) (.periodic Λ) with hQ
  set vQ := volume.real Q with hvQ
  have hvQ0 : 0 ≤ vQ := measureReal_nonneg
  have ha := aN_nonneg n
  -- the parameters
  set δ := ε / (2 * (aN n * h * c^2 * K^2) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨κ, hκ, hκ1, hmod⟩ := exists_modulus hn v1 hδ0
  set M := aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ) * K^2 * vQ with hM
  have hM0 : 0 ≤ M := by positivity
  set τ := min κ (ε / (2 * M + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hτκ : τ ≤ κ := min_le_left _ _
  have hτ1 : τ ≤ 1 := hτκ.trans hκ1
  have hτM : 2 * (τ * M) ≤ ε := by
    have : τ * (2 * M + 1) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    linarith
  set J := ⌈v1/τ⌉₊ with hJ
  have hJ1 : v1 ≤ τ * J := by
    have := Nat.le_ceil (v1/τ); rw [div_le_iff₀ hτ] at this; linarith
  have hJ2 : τ * J ≤ v1 + 1 := by
    have := (Nat.ceil_lt_add_one (div_nonneg hv1 hτ.le)).le
    have h2 := mul_le_mul_of_nonneg_left this hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at h2
    linarith
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_trial_family P hvc hper hΛ hh hτ hτ J i
  -- functions on the spectrum
  have hspec : ∀ a ∈ spectrum ℝ (AR h c V), c - ev c a ∈ Icc 0 v1 := fun a haa => by
    obtain ⟨b1, b2⟩ := AR_bounds P h (r := 2 * v1) le_rfl (by linarith)
    have b3 : a ≤ (c - v1)⁻¹ := by
      have := (le_abs_self a).trans ((spectrum.norm_le_norm_of_mem haa).trans b2)
      rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
    have b4 : 0 < c - v1 := by linarith
    have b5 := inv_anti₀ (lt_max_of_lt_right (inv_pos.2 hc0))
      (max_le b3 (inv_anti₀ b4 (by linarith)))
    rw [inv_inv] at b5
    have b6 : c - v1 ≤ ev c a := b5
    exact ⟨by linarith [ev_le hc0 a], by linarith⟩
  have cu := continuous_upS hc0 n h τ τ J
  have cn := continuous_enS hc0 n h τ τ J
  have hs1 : (0:ℝ) < n/2 := by positivity
  have hs2 : (0:ℝ) < n/2 + 1 := by positivity
  have ck1 : Continuous (kf (n/2) c c⁻¹) := continuous_kf hs1 (inv_pos.2 hc0)
  have ck2 : Continuous (kf (n/2+1) c c⁻¹) := continuous_kf hs2 (inv_pos.2 hc0)
  set F := quad h c V (upS n h τ c τ J) with hF
  have cF : ContDiff ℝ 1 F := contDiff_quad hh hc0 V _
  -- the density
  have hd := abs_quad_le (V := V) (k := fun a => h^(n+1) * upS n h τ c τ J a -
    aN n * h * kf (n/2) c c⁻¹ a) hK1 hK2 (ε := aN n * h * c^2 * δ) (by positivity)
    fun a haa => by
      obtain ⟨b1, b2⟩ := hspec a haa
      refine abs_upS_sub_le hn hc0 hh hτ hτ (b2.trans hJ1) (hmod _ ⟨b1, b2⟩ _ ?_)
        (hmod _ ⟨b1, b2⟩ _ ?_)
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]; exact hτκ
      · rw [add_sub_cancel_left, abs_of_pos hτ]; exact hτκ
  have hde (t : ℝ) : quad h c V (fun a => h^(n+1) * upS n h τ c τ J a -
      aN n * h * kf (n/2) c c⁻¹ a) t = h^(n+1) * F t - aN n * (h * dens1 (n/2) h c V t) := by
    rw [quad_sub (cont_cmul _ cu) (cont_cmul _ ck1), quad_const_mul cu, quad_const_mul ck1,
      dens1_eq_quad, mul_assoc (aN n)]
  have hδ1 : 2 * (aN n * h * c^2 * δ) * K^2 ≤ ε := by
    have : δ * (2 * (aN n * h * c^2 * K^2) + 1) = ε := by rw [hδ]; field_simp
    linarith
  obtain ⟨hd1, hd2⟩ := hd
  simp only [hde] at hd1 hd2
  -- the energy
  have hF0 (t : ℝ) : 0 ≤ F t := by
    have := quad_shells (h := h) (c := c) (V := V) (fun j : ℕ => continuous_upF hc0 τ (τ*j))
      (fun j => volume.real (shell n h τ j)) J t
    refine le_of_le_of_eq ?_ this.symm
    exact Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hF1 (t : ℝ) : h^(n+1) * F t ≤ aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ) * K^2 := by
    have h3 := (abs_quad_le (V := V) (k := fun a => h^(n+1) * upS n h τ c τ J a) hK1 hK2
      (ε := aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ)) (by positivity) fun a haa => by
        obtain ⟨b1, b2⟩ := hspec a haa
        exact upS_le hn hc0 hh hτ hτ (b2.trans hJ1) (by linarith) hv1).1 t
    rw [quad_const_mul cu] at h3
    exact (le_abs_self _).trans h3
  set Ge := quad h c V (enS n h τ c τ J) with hGe
  have hG1 (t : ℝ) : aN n / (n/2+1) * (h * dens1 (n/2+1) h c V t) -
      τ * (aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ) * K^2) ≤ h^(n+1) * Ge t := by
    set m := τ * (aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ)) with hm
    have hm0 : 0 ≤ m := by positivity
    have h3 := quad_mono (h := h) (V := V) (k := fun a => aN n / (n/2+1) * h *
      kf (n/2+1) c c⁻¹ a - m) (k' := fun a => h^(n+1) * enS n h τ c τ J a)
      ((cont_cmul _ ck2).sub continuous_const) (cont_cmul _ cn) (fun a haa =>
        enS_ge hn hc0 hh hτ hτ ((hspec a haa).2.trans hJ1) hJ2) t
    rw [quad_sub (cont_cmul _ ck2) continuous_const, quad_const_mul ck2, quad_const_mul cn] at h3
    have h4 := (abs_quad_le (V := V) (k := fun _ => m) hK1 hK2 hm0 fun a _ => by
      rw [abs_of_nonneg hm0]).1 t
    have h5 := (le_abs_self _).trans h4
    rw [dens1_eq_quad]
    calc _ = aN n / (n/2+1) * h * quad h c V (kf (n/2+1) c c⁻¹) t - m * K^2 := by rw [hm]; ring
      _ ≤ _ := by linarith
  have cFi : Continuous fun x : Pos (n+1) => F (x i) := cF.continuous.comp (continuous_coord i)
  have cGi : Continuous fun x : Pos (n+1) => Ge (x i) :=
    (continuous_quad h c V _).comp (continuous_coord i)
  have cVi : Continuous fun x : Pos (n+1) => V (x i) := hV.comp (continuous_coord i)
  refine ⟨g, fun x => F (x i), hg1, cF.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff,
    fun x => hF0 _, fun a x => ?_, hg2, hg3, fun x => ?_, fun x y => ?_, ?_⟩
  · exact coord_periodic (fun t => quad_periodic P h hper cu t) i a x
  · refine (hd1 (x i)).trans ?_
    have : 0 ≤ aN n * h * c^2 * δ * K^2 := by positivity
    linarith
  · refine (hd2 (x i) (y i)).trans ?_
    have hxy : |x i - y i| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) i
    gcongr
  · have hhn : 0 < h^(n+1) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hg4 hhn.le
    have e1 : h^(n+1) * (h^2 * (∑' m, dirichlet (g m : Pos (n+1) → ℂ)).toReal) =
        h^(n+3) * (∑' m, dirichlet (g m : Pos (n+1) → ℂ)).toReal := by ring
    have e2 : ∫ x in Q, V (x i) * (h^(n+1) * F (x i)) =
        h^(n+1) * ∫ x in Q, V (x i) * F (x i) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by ring)
    have hvol : volume Q ≠ ⊤ := (Asm.volume_cell_lt_top Λ).ne
    have b1 : h^(n+1) * (τ * ∫ x in Q, F (x i)) ≤ τ * M := by
      have b2 : ∫ x in Q, h^(n+1) * F (x i) ≤
          ∫ _ in Q, aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ) * K^2 :=
        integral_mono (Asm.integrableOn_cell (continuous_const.mul cFi))
          (Asm.integrableOn_cell continuous_const) fun x => hF1 (x i)
      rw [integral_const_mul, setIntegral_const, smul_eq_mul] at b2
      calc _ = τ * (h^(n+1) * ∫ x in Q, F (x i)) := by ring
        _ ≤ τ * (vQ * (aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ) * K^2)) := by gcongr
        _ = _ := by rw [hM]; ring
    have b3 : Λ^n * (aN n / (n/2 + 1)) * (h * ∫ t in 0..Λ, dens1 (n/2 + 1) h c V t) - τ * M ≤
        h^(n+1) * ∫ x in Q, Ge (x i) := by
      have cd : Continuous fun x : Pos (n+1) =>
          aN n / (n/2+1) * (h * dens1 (n/2+1) h c V (x i)) :=
        continuous_const.mul (continuous_const.mul
          ((continuous_dens1 _ h c V).comp (continuous_coord i)))
      have b2 : ∫ x in Q, (aN n / (n/2+1) * (h * dens1 (n/2+1) h c V (x i)) -
          τ * (aN n * h * c^2 * (v1+1) ^ (n/2 : ℝ) * K^2)) ≤ ∫ x in Q, h^(n+1) * Ge (x i) :=
        integral_mono (Asm.integrableOn_cell (cd.sub continuous_const))
          (Asm.integrableOn_cell (continuous_const.mul cGi)) fun x => hG1 (x i)
      rw [integral_sub (Asm.integrableOn_cell cd) (Asm.integrableOn_cell continuous_const),
        integral_const_mul (aN n / (n/2+1)), integral_const_mul h, integral_const_mul (h^(n+1)),
        setIntegral_const, smul_eq_mul, integral_cell_coord hΛ i (dens1 (n/2+1) h c V)] at b2
      refine le_trans (le_of_eq ?_) b2
      rw [hM]; ring
    rw [e1] at h3
    rw [e2]
    linarith

end NextOrder.Fourth.OV
