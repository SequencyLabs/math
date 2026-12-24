module

public import NextOrder.Fourth.Gauss.SphereGreen
public import NextOrder.Fourth.Stub.G11

/-!
# Separation of variables (A3)

A test function `u` is expanded in harmonics on every sphere, `u_a(r) = ∫_S P_a(ω) u(rω) dω`.  With
`G_a(y) = e^{(d-2)y/2} u_a(e^y)` Parseval's identity and Bessel's inequality for the gradient give

`∫ w u² = ∑_a ∫ w(e^y) e^{2y} G_a² dy`, `∫ |∇u|² ≥ ∑_a ∫ (G_a'² + ν² G_a²) dy`, `ν = l + (d-2)/2`.

So the form `h² ∫|∇u|² - ∫ w u²` is nonnegative if all `u_a` vanish at the points of `S_l`
(`radial_codim`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal ContDiff

namespace NextOrder.Fourth.Gauss

namespace G12

variable {d : ℕ}

/-- Polar coordinates in the variable `y = log r`. -/
theorem integral_polar_exp (hd : 0 < d) {F : Pos d → ℝ} (hF : Integrable F) :
    Integrable (fun y : ℝ => Real.exp y ^ d * sph fun x => F (Real.exp y • x)) ∧
      ∫ x, F x = ∫ y : ℝ, Real.exp y ^ d * sph fun x => F (Real.exp y • x) := by
  obtain ⟨h1, h2⟩ := integral_polar_sph hd hF
  have e (y : ℝ) : Real.exp y • (Real.exp y ^ (d - 1) * sph fun x => F (Real.exp y • x)) =
      Real.exp y ^ d * sph fun x => F (Real.exp y • x) := by
    rw [smul_eq_mul, ← mul_assoc, mul_pow_sub_one hd.ne']
  constructor
  · have h3 := (integrable_comp_exp _).2 h1
    exact h3.congr (.of_forall e)
  · rw [h2, ← integral_comp_exp]
    exact integral_congr_ae (.of_forall e)

theorem exists_radius {f : Pos d → ℝ} (hfc : HasCompactSupport f) :
    ∃ R > 0, ∀ x, R ≤ ‖x‖ → f x = 0 ∧ ∀ j, Sphere.pd f j x = 0 := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  refine ⟨|R| + 1, by positivity, fun x hx => ?_⟩
  have h1 : x ∉ tsupport f := fun h => by
    have h2 : ‖x‖ ≤ R := by simpa using hR h
    linarith [le_abs_self R]
  refine ⟨image_eq_zero_of_notMem_tsupport h1, fun j => ?_⟩
  have h2 : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => h1 (tsupport_fderiv_subset ℝ h)
  rw [Sphere.pd, h2]; rfl

theorem exists_bound {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (h0 : ∀ r ≥ R, g r = 0) :
    ∃ M, 0 ≤ M ∧ ∀ r ≥ 0, |g r| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨|M|, abs_nonneg _, fun r hr => ?_⟩
  rcases le_total r R with h | h
  · exact (hM r ⟨hr, h⟩).trans (le_abs_self _)
  · rw [h0 r h, abs_zero]; exact abs_nonneg _

/-- The cross term in the radial form is a total derivative. -/
theorem cross_term {μ R : ℝ} (hμ : 0 ≤ μ) {G G' g : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ y, HasDerivAt G (G' y) y) (hG' : Continuous G') (hz : ∀ y ≥ Real.log R, G y = 0)
    (h0 : ∀ r ≥ R, g r = 0) (hb : 0 < μ → Tendsto G atBot (𝓝 0))
    (h1 : ∀ y, G y * G' y = Real.exp (2 * μ * y) * g (Real.exp y)) :
    Integrable (fun y => 2 * μ * (G y * G' y)) ∧ ∫ y, 2 * μ * (G y * G' y) = 0 := by
  rcases hμ.eq_or_lt with h | h
  · simp [← h]
  have cG : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  obtain ⟨M, hM0, hM⟩ := exists_bound hg h0
  have hi : Integrable fun y => 2 * μ * (G y * G' y) := by
    have h2 := (integrable_indicator_iff measurableSet_Iic).2
      ((integrableOn_exp_mul_Iic (by positivity : 0 < 2 * μ) (Real.log R)).const_mul (2 * μ * M))
    refine h2.mono' (by fun_prop) (.of_forall fun y => ?_)
    by_cases hy : y ≤ Real.log R
    · rw [indicator_of_mem (mem_Iic.2 hy), h1, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * μ), abs_mul, abs_of_pos (Real.exp_pos _)]
      have := hM _ (Real.exp_pos y).le
      have h3 := Real.exp_pos (2 * μ * y)
      calc _ ≤ 2 * μ * (Real.exp (2 * μ * y) * M) := by gcongr
        _ = _ := by ring
    · rw [hz y (not_le.1 hy).le, indicator_of_notMem (by simpa using hy)]; simp
  refine ⟨hi, ?_⟩
  have h3 (y : ℝ) : HasDerivAt (fun y => μ * G y ^ 2) (2 * μ * (G y * G' y)) y :=
    (((hG y).pow 2).const_mul μ).congr_deriv (by simp; ring)
  have h4 : Tendsto (fun y => μ * G y ^ 2) atBot (𝓝 0) := by
    simpa using ((hb h).pow 2).const_mul μ
  have h5 : Tendsto (fun y => μ * G y ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.log R)] with y hy
    rw [hz y hy]; simp
  rw [integral_of_hasDerivAt_of_tendsto h3 hi h4 h5, sub_zero]

/-- The radial energy density of the component `a` at the radius `r`. -/
noncomputable def dens (H : Harmonics d) (f : Pos d → ℝ) (a : Σ l, Fin (H.D l)) (r : ℝ) : ℝ :=
  H.rad' f a r ^ 2 + a.1 * (a.1 + d - 2) * (H.rad f a r / r) ^ 2

theorem dens_nonneg (hd : 2 ≤ d) (H : Harmonics d) (f : Pos d → ℝ) (a : Σ l, Fin (H.D l))
    (r : ℝ) : 0 ≤ dens H f a r := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 ≤ (a.1 : ℝ) + d - 2 := by have := (Nat.cast_nonneg a.1 : (0 : ℝ) ≤ a.1); linarith
  unfold dens; positivity

section Channel

variable (H : Harmonics d) {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
  (a : Σ l, Fin (H.D l))

include hf in
theorem continuous_rad : Continuous (H.rad f a) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_rad H hf a r).continuousAt

include hf hfc in
theorem integrable_grad (hd : 2 ≤ d) :
    Integrable (fun y : ℝ => Real.exp y ^ d *
      sph fun x => ∑ j, Sphere.pd f j (Real.exp y • x) ^ 2) ∧
    gradSq f = ∫ y : ℝ, Real.exp y ^ d *
      sph fun x => ∑ j, Sphere.pd f j (Real.exp y • x) ^ 2 := by
  have cg := fun j => continuous_pd hf j
  have hi (j : Fin d) : Integrable fun x => Sphere.pd f j x ^ 2 := by
    simp_rw [pow_two]
    exact ((cg j).mul (cg j)).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ _).mul_right
  have h := integral_polar_exp (by omega : 0 < d) (integrable_finsetSum Finset.univ fun j _ => hi j)
  refine ⟨h.1, Eq.trans ?_ h.2⟩
  rw [integral_finsetSum _ fun j _ => hi j]; rfl

include hf hfc in
theorem integrable_dens (hd : 2 ≤ d) :
    Integrable fun y : ℝ => Real.exp y ^ d * dens H f a (Real.exp y) := by
  have c1 := continuous_rad H hf a
  have c2 := continuous_rad' H hf a
  have hc : Continuous fun y : ℝ => Real.exp y ^ d * dens H f a (Real.exp y) := by
    unfold dens
    have : Continuous fun y : ℝ => H.rad f a (Real.exp y) / Real.exp y :=
      (c1.comp Real.continuous_exp).div Real.continuous_exp fun y => (Real.exp_pos y).ne'
    fun_prop
  refine (integrable_grad hf hfc hd).1.mono' hc.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (dens_nonneg hd H f a _))]
  have h := bessel_gradient hd H hf (Real.exp_pos y) {a}
  rw [Finset.sum_singleton] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

include hf in
theorem hasSum_rad (r : ℝ) : HasSum (fun a => H.rad f a r ^ 2) (sph fun x => f (r • x) ^ 2) :=
  H.parseval (fun x => f (r • x)) (hf.continuous.comp (by fun_prop))

include hf hfc in
theorem integrable_sq : Integrable fun x => f x ^ 2 := by
  simp_rw [pow_two]
  exact (hf.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_right

include hf hfc in
theorem integrable_rad {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ} (hC : ∀ r, |w r| ≤ C)
    (hd : 2 ≤ d) :
    Integrable fun y : ℝ => w (Real.exp y) * (Real.exp y ^ d * H.rad f a (Real.exp y) ^ 2) := by
  have c1 := continuous_rad H hf a
  refine ((integral_polar_exp (by omega : 0 < d) (integrable_sq hf hfc)).1.const_mul C).mono'
    (by fun_prop) (.of_forall fun y => ?_)
  have h1 : H.rad f a (Real.exp y) ^ 2 ≤ _ :=
    le_hasSum (hasSum_rad H hf (Real.exp y)) a fun b _ => sq_nonneg _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have h2 := hC (Real.exp y)
  have h3 : 0 ≤ C := (abs_nonneg _).trans h2
  gcongr

include hf hfc in
/-- **One channel**: the radial inequality for the component `a`. -/
theorem channel (hd : 2 ≤ d) {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ} (hC : ∀ r, |w r| ≤ C)
    {h : ℝ} {S : Finset ℝ} (hS : ∀ z ∈ S, 0 < z) (hP : RadPos (nuu d a.1) h w S)
    (h0 : ∀ z ∈ S, H.rad f a z = 0) :
    ∫ y : ℝ, w (Real.exp y) * (Real.exp y ^ d * H.rad f a (Real.exp y) ^ 2) ≤
      h ^ 2 * ∫ y : ℝ, Real.exp y ^ d * dens H f a (Real.exp y) := by
  obtain ⟨R, hR, hRf⟩ := exists_radius hfc
  have c1 := continuous_rad H hf a
  have c2 := continuous_rad' H hf a
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have z0 : sph (fun _ : Pos d => (0 : ℝ)) = 0 := by simp [sph]
  have hn (r : ℝ) (hr : R ≤ r) (x : Pos d) (hx : ‖x‖ = 1) : R ≤ ‖r • x‖ := by
    rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (hR.le.trans hr)]; exact hr
  have z1 (r : ℝ) (hr : r ≥ R) : H.rad f a r = 0 := by
    rw [Harmonics.rad, ← z0]
    exact sph_congr fun x hx => by rw [(hRf _ (hn r hr x hx)).1, mul_zero]
  set μ : ℝ := ((d : ℝ) - 2) / 2 with hμ
  have hμ0 : 0 ≤ μ := by rw [hμ]; linarith
  let G : ℝ → ℝ := fun y => Real.exp (μ * y) * H.rad f a (Real.exp y)
  let v : ℝ → ℝ := fun r => μ * H.rad f a r + r * H.rad' f a r
  let G' : ℝ → ℝ := fun y => Real.exp (μ * y) * v (Real.exp y)
  have cv : Continuous v := by fun_prop
  have cG' : Continuous G' := by fun_prop
  have hG (y : ℝ) : HasDerivAt G (G' y) y := by
    have e1 := ((hasDerivAt_id y).const_mul μ).exp.mul
      ((hasDerivAt_rad H hf a (Real.exp y)).comp y (Real.hasDerivAt_exp y))
    refine e1.congr_deriv ?_
    simp only [G', v, id, Function.comp]; ring
  have hz (y : ℝ) (hy : y ≥ Real.log R) : G y = 0 := by
    have : Real.exp y ≥ R := (Real.log_le_iff_le_exp hR).1 hy
    simp only [G, z1 _ this, mul_zero]
  have hexp : Tendsto (fun y => H.rad f a (Real.exp y)) atBot (𝓝 (H.rad f a 0)) :=
    (c1.tendsto 0).comp Real.tendsto_exp_atBot
  have hb (h : 0 < μ) : Tendsto G atBot (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot h)).mul hexp
    simpa using this
  have hlim : Tendsto G atBot (𝓝 0) ∨ (nuu d a.1 = 0 ∧ ∃ C, ∀ y, |G y| ≤ C) := by
    rcases hμ0.eq_or_lt with h | h
    · have hG1 (y : ℝ) : G y = H.rad f a (Real.exp y) := by simp [G, ← h]
      by_cases ha : a.1 = 0
      · refine .inr ⟨by rw [nuu, ha, ← hμ, ← h]; simp, ?_⟩
        obtain ⟨M, -, hM⟩ := exists_bound c1 z1
        exact ⟨M, fun y => by rw [hG1]; exact hM _ (Real.exp_pos y).le⟩
      · refine .inl ?_
        have e : H.rad f a 0 = 0 := by
          have : H.rad f a 0 = f 0 * sph (ev (H.P a.1 a.2)) := by
            rw [Harmonics.rad, ← sph_const_mul]
            exact sph_congr fun x _ => by rw [zero_smul]; ring
          rw [this, sph_ev_eq_zero hd H a ha, mul_zero]
        rw [← e]; exact hexp.congr fun y => (hG1 y).symm
    · exact .inl (hb h)
  have hD := cross_term hμ0 (g := fun r => H.rad f a r * v r) (by fun_prop) hG cG' hz
    (fun r hr => by simp only [z1 r hr, zero_mul]) hb fun y => by
      simp only [G, G']
      rw [show 2 * μ * y = μ * y + μ * y by ring, Real.exp_add]; ring
  have key (y : ℝ) : h ^ 2 * (G' y ^ 2 + nuu d a.1 ^ 2 * G y ^ 2) -
      w (Real.exp y) * Real.exp (2 * y) * G y ^ 2 =
      h ^ 2 * (Real.exp y ^ d * dens H f a (Real.exp y) + 2 * μ * (G y * G' y)) -
        w (Real.exp y) * (Real.exp y ^ d * H.rad f a (Real.exp y) ^ 2) := by
    have e1 : Real.exp y ^ d = Real.exp (μ * y) ^ 2 * Real.exp y ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; rw [hμ]; push_cast; ring
    have e2 : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [← Real.exp_natCast_mul]; simp
    have e3 : (d : ℝ) = 2 * μ + 2 := by rw [hμ]; ring
    have h3 := (Real.exp_pos y).ne'
    have e4 : nuu d a.1 = a.1 + μ := by rw [nuu, hμ]
    rw [e1, e2, e4, dens, e3]
    simp only [G, G', v]
    field_simp
    ring
  have i1 := integrable_dens H hf hfc a hd
  have i2 := integrable_rad H hf hfc a hw hC hd
  have i3 : Integrable fun y : ℝ =>
      Real.exp y ^ d * dens H f a (Real.exp y) + 2 * μ * (G y * G' y) := i1.add hD.1
  have hI := hP G G' hG cG' ⟨_, hz⟩ hlim
    (fun z hzS => by simp only [G]; rw [Real.exp_log (hS z hzS), h0 z hzS, mul_zero])
    (((i3.const_mul (h ^ 2)).sub i2).congr (.of_forall fun y => (key y).symm))
  simp_rw [key] at hI
  rw [integral_sub (i3.const_mul (h ^ 2)) i2, integral_const_mul,
    integral_add i1 hD.1, hD.2, add_zero] at hI
  linarith

end Channel

/-- The form is nonnegative on the functions whose radial parts vanish at the given points. -/
theorem form_le (hd : 2 ≤ d) (H : Harmonics d) {f : Pos d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ} (hC : ∀ r, |w r| ≤ C)
    {h : ℝ} {S : ℕ → Finset ℝ} (hS : ∀ l, ∀ z ∈ S l, 0 < z)
    (hP : ∀ l, RadPos (nuu d l) h w (S l))
    (h0 : ∀ a : Σ l, Fin (H.D l), ∀ z ∈ S a.1, H.rad f a z = 0) :
    ∫ x, w ‖x‖ * f x ^ 2 ≤ h ^ 2 * gradSq f := by
  have hd0 : 0 < d := by omega
  have hsq := integrable_sq hf hfc
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hwi : Integrable fun x : Pos d => w ‖x‖ * f x ^ 2 :=
    hsq.bdd_mul (c := C) (by fun_prop) (.of_forall fun x => hC _)
  have e1 (y : ℝ) : (Real.exp y ^ d * sph fun x => w ‖Real.exp y • x‖ * f (Real.exp y • x) ^ 2) =
      w (Real.exp y) * (Real.exp y ^ d * sph fun x => f (Real.exp y • x) ^ 2) := by
    rw [sph_congr (g := fun x => w (Real.exp y) * f (Real.exp y • x) ^ 2), sph_const_mul]
    · ring
    · intro x hx
      rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (Real.exp_pos y).le]
  have h1 : HasSum (fun a => ∫ y : ℝ, w (Real.exp y) *
      (Real.exp y ^ d * H.rad f a (Real.exp y) ^ 2)) (∫ x, w ‖x‖ * f x ^ 2) := by
    rw [(integral_polar_exp hd0 hwi).2]
    simp_rw [e1]
    refine hasSum_integral_of_dominated_convergence
      (fun a y => C * (Real.exp y ^ d * H.rad f a (Real.exp y) ^ 2))
      (fun a => (integrable_rad H hf hfc a hw hC hd).1) (fun a => .of_forall fun y => ?_)
      (.of_forall fun y => (((hasSum_rad H hf _).mul_left _).mul_left _).summable) ?_
      (.of_forall fun y => ((hasSum_rad H hf _).mul_left _).mul_left _)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    · refine ((integral_polar_exp hd0 hsq).1.const_mul C).congr (.of_forall fun y => ?_)
      exact (((hasSum_rad H hf _).mul_left _).mul_left _).tsum_eq.symm
  refine le_of_tendsto' h1 fun F => ?_
  calc _ ≤ ∑ a ∈ F, h ^ 2 * ∫ y : ℝ, Real.exp y ^ d * dens H f a (Real.exp y) :=
        Finset.sum_le_sum fun a _ => channel H hf hfc a hd hw hC (hS _) (hP _) (h0 a)
    _ = h ^ 2 * ∫ y : ℝ, ∑ a ∈ F, Real.exp y ^ d * dens H f a (Real.exp y) := by
        rw [integral_finsetSum _ fun a _ => integrable_dens H hf hfc a hd, Finset.mul_sum]
    _ ≤ h ^ 2 * gradSq f := by
        rw [(integrable_grad hf hfc hd).2]
        refine mul_le_mul_of_nonneg_left (integral_mono
          (integrable_finsetSum _ fun a _ => integrable_dens H hf hfc a hd)
          (integrable_grad hf hfc hd).1 fun y => ?_) (sq_nonneg h)
        simp only [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (bessel_gradient hd H hf (Real.exp_pos y) F)
          (by positivity)

/-- The radial parts are linear in the function. -/
noncomputable def radL (H : Harmonics d) (a : Σ l, Fin (H.D l)) (z : ℝ) :
    TestFun d →ₗ[ℝ] ℝ where
  toFun u := H.rad u a z
  map_add' u v := by
    have cp := continuous_ev (H.P a.1 a.2)
    have cu := u.2.1.continuous
    have cv := v.2.1.continuous
    simp only [Harmonics.rad]
    rw [← sph_add (by fun_prop) (by fun_prop)]
    exact sph_congr fun x _ => by simp [mul_add]
  map_smul' c u := by
    simp only [Harmonics.rad, RingHom.id_apply, smul_eq_mul]
    rw [← sph_const_mul]
    exact sph_congr fun x _ => by simp; ring

/-- A3 for a given orthonormal basis of harmonics. -/
theorem radial_codim_of_harmonics (hd : 2 ≤ d) (B : Harmonics d) {w : ℝ → ℝ}
    (hw : Continuous w) {C : ℝ} (hC : ∀ r, |w r| ≤ C) {h : ℝ} {k : ℕ → ℕ} {l₀ : ℕ}
    (hk : ∀ l ≥ l₀, k l = 0)
    (H : ∀ l, ∃ S : Finset ℝ, S.card ≤ k l ∧ (∀ z ∈ S, 0 < z) ∧ RadPos (nuu d l) h w S) :
    ∃ (n : ℕ) (Λ : TestFun d →ₗ[ℝ] (Fin n → ℝ)),
      (n : ℝ) ≤ ∑ l ∈ Finset.range l₀, mult d l * k l ∧
      ∀ u : TestFun d, Λ u = 0 →
        ∫ x, w ‖x‖ * (u : Pos d → ℝ) x ^ 2 ≤ h ^ 2 * gradSq (u : Pos d → ℝ) := by
  choose S hSk hS hP using H
  let ι : Type := Σ l : Fin l₀, Fin (B.D l) × S l
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, LinearMap.pi fun i =>
    radL B ⟨(e.symm i).1, (e.symm i).2.1⟩ (e.symm i).2.2, ?_, fun u hu => ?_⟩
  · have h1 : Fintype.card ι = ∑ l ∈ Finset.range l₀, B.D l * (S l).card := by
      simp only [ι, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      exact (Finset.sum_range fun l => B.D l * (S l).card).symm
    rw [h1]; push_cast
    refine Finset.sum_le_sum fun l _ => ?_
    have h2 := B.D_le hd l
    have h3 : ((S l).card : ℝ) ≤ k l := by exact_mod_cast hSk l
    exact mul_le_mul h2 h3 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h2)
  · refine form_le hd B u.2.1 u.2.2 hw hC hS hP fun a z hz => ?_
    by_cases hl : a.1 < l₀
    · let i : ι := ⟨⟨a.1, hl⟩, a.2, ⟨z, hz⟩⟩
      have h1 := congrFun hu (e i)
      rw [LinearMap.pi_apply, e.symm_apply_apply i] at h1
      exact h1
    · have h1 := hSk a.1
      rw [hk _ (not_lt.1 hl), Nat.le_zero, Finset.card_eq_zero] at h1
      rw [h1] at hz; exact absurd hz (Finset.notMem_empty z)

end G12

open G12

/-- **A3.**  Separation of variables, only the upper bound for the number of negative
directions: if the radial form of every angular momentum `l` is nonnegative on the functions that
vanish at `k l` points, then the form `h² ∫|∇u|² - ∫ w(|x|) u²` is nonnegative on a subspace of the
test functions of codimension at most `∑ mult d l * k l`. -/
theorem radial_codim {d : ℕ} (hd : 2 ≤ d) {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ}
    (hC : ∀ r, |w r| ≤ C) {h : ℝ} (hh : 0 < h) {k : ℕ → ℕ} {l₀ : ℕ} (hk : ∀ l ≥ l₀, k l = 0)
    (H : ∀ l, ∃ S : Finset ℝ, S.card ≤ k l ∧ (∀ z ∈ S, 0 < z) ∧ RadPos (nuu d l) h w S) :
    ∃ (n : ℕ) (Λ : TestFun d →ₗ[ℝ] (Fin n → ℝ)),
      (n : ℝ) ≤ ∑ l ∈ Finset.range l₀, mult d l * k l ∧
      ∀ u : TestFun d, Λ u = 0 →
        ∫ x, w ‖x‖ * (u : Pos d → ℝ) x ^ 2 ≤ h ^ 2 * gradSq (u : Pos d → ℝ) := by
  have _ := hh
  obtain ⟨B⟩ := exists_harmonics hd
  exact radial_codim_of_harmonics hd B hw hC hk H

end NextOrder.Fourth.Gauss
