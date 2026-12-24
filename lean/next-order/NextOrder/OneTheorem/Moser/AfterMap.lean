module

public import NextOrder.OneTheorem.Moser.AfterWeights
public import NextOrder.OneTheorem.Stub.B6
public import NextOrder.OneTheorem.Stub.F3
public import NextOrder.OneTheorem.Stub.F4

/-!
# The orbitals after the map and their energy (Lemma 17)

Package F6; `notes/onetheorem/PROOF.md`, Section 10.

* `F6.exists_facts`: what Lemma 5 says about the density error `r = h^d dens P - f` and the kinetic
  energy density of a projection `P`;
* `F6.holder_ratio`: the seminorm of `r/f` in `C^{1/2}` on a ball of the size of the local length;
* `n21` (N21): Lemma 14 gives a vector field `Z` with `div(fZ) = r`, Lemma 16 a map `id - w` of the
  torus, and `v_i = (f/g)^{1/2} u_i` after the map are the orbitals.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

namespace F6

variable {d : ℕ}

/-! ## Integrals -/

/-- From a lower integral over the centred cell to an integral over `[0,ℓ)^d`. -/
theorem int_le_of_lint {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Pos d → ℝ} (hF : Continuous F)
    (hp : Geom.Invariant F (.periodic ℓ)) (h0 : ∀ x, 0 ≤ F x) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ x in centredCell d ℓ, ENNReal.ofReal (F x) ≤ ENNReal.ofReal b) :
    ∫ x in tcell d ℓ, F x ≤ b := by
  rw [integral_two_cells hℓ hF hp]
  rw [← ofReal_integral_eq_lintegral_ofReal (intCell hF) (.of_forall h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 h

/-- Sums over `Fin S.card` and over `S`. -/
theorem sum_idx (S : Finset ℕ) (G : ℕ → ℝ) :
    ∑ i : Fin S.card, G (S.equivFin.symm i) = ∑ i ∈ S, G i := by
  rw [Equiv.sum_comp S.equivFin.symm fun i : S => G i]
  exact Finset.sum_coe_sort S G

/-! ## The seminorm of `r/f` -/

/-- `|r| ≤ G f` and `|∇(r/f)| ≤ L` on a ball give the seminorm in `C^{1/2}`. -/
theorem holder_ratio {q : Pos d → ℝ} (hq : ContDiff ℝ 1 q) {x : Pos d} {R G L : ℝ} (hL : 0 ≤ L)
    (h1 : ∀ y ∈ Metric.ball x R, |q y| ≤ G) (h2 : ∀ y ∈ Metric.ball x R, ‖fderiv ℝ q y‖ ≤ L) :
    HolderOnWith (Real.toNNReal √(2 * G * L)) (1 / 2) q (Metric.ball x R) := by
  intro y hy z hz
  have hG : 0 ≤ G := (abs_nonneg _).trans (h1 y hy)
  have e1 : |q y - q z| ≤ 2 * G := by
    have := abs_sub (q y) (q z)
    linarith [h1 y hy, h1 z hz]
  have e2 : |q y - q z| ≤ L * dist y z := by
    have := (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hq.differentiable (by simp)) u) h2 hz hy
    rwa [← dist_eq_norm y z, Real.norm_eq_abs] at this
  have e3 : |q y - q z| ≤ √(2 * G * L) * dist y z ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    calc |q y - q z| ^ 2 = |q y - q z| * |q y - q z| := sq _
      _ ≤ 2 * G * (L * dist y z) := mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [edist_dist, edist_dist, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
  change _ ≤ ENNReal.ofReal _ * _
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa using e3)

/-! ## The density error of the projection -/

section Ground

variable {h ℓ : ℝ} {f : Pos d → ℝ} {m : ℕ} {ψ : Fin m → Pos d → ℝ} {A₁ : ℝ} {c' : Fin m → ℝ}
  {V' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {S : Finset ℕ}

theorem rP_eq_rT : rP h f φ S = rT h f φ fun i => if i ∈ S then 1 else 0 := by
  funext x
  rw [rT, rP, tsum_eq_sum (s := S) fun i hi => by simp [hi]]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by simp [hi]

theorem mix_of_ground (G : Ground h ℓ f ψ A₁ c' V' e φ S) :
    Mix h ℓ f ψ A₁ c' V' e φ fun i => if i ∈ S then 1 else 0 :=
  ⟨⟨G.smooth, G.per, G.eq, G.eig, fun i => by by_cases h : i ∈ S <;> simp [h],
    fun i hi => by simp [G.neg i hi], fun i hi => by
      have : i ∉ S := fun h => by linarith [G.nonpos i h]
      simp [this]⟩, G.bd⟩

theorem smooth_rP (hE : ∀ i, ContDiff ℝ ∞ (φ i)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rP h f φ S) :=
  (contDiff_const.mul (ContDiff.sum fun i _ => (hE i).norm_sq ℝ)).sub hf

theorem per_rP (hE : ∀ i, Geom.Invariant (φ i) (.periodic ℓ))
    (hf : Geom.Invariant f (.periodic ℓ)) : Geom.Invariant (rP h f φ S) (.periodic ℓ) :=
  fun k x => by simp only [rP, hE _ k x, hf k x]

/-- `∫ r = 0`, because the number of orbitals is right. -/
theorem integral_rP {u : Pos d → ℝ} (hh : 0 < h) (hE : Eig ℓ h u e φ) (hf : Continuous f)
    (hS : (S.card : ℝ) = (h ^ d)⁻¹ * ∫ x in tcell d ℓ, f x) :
    ∫ x in tcell d ℓ, rP h f φ S x = 0 := by
  have hc := hE.cont_sq
  simp only [rP]
  rw [integral_sub (intT (by fun_prop)) (intT hf), integral_const_mul,
    integral_finsetSum _ fun i _ => intT (hc i)]
  simp only [hE.integral_sq, Finset.sum_const, nsmul_eq_mul, mul_one, hS]
  field_simp
  ring

end Ground

/-- **What Lemma 5 says about a projection**, with the weights of `Wts`.  All constants come before
the test space. -/
theorem exists_facts (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) {ε r₀ : ℝ} (hε : 0 < ε)
    (hr : 1 ≤ r₀) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ K c₁ Kr : ℝ,
    1 ≤ K ∧ 0 < c₁ ∧ 1 ≤ Kr ∧ ∀ (R : ℝ) (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → Wts δ K c₁ h ℓ f j ∧
      ∀ c' V' e φ S, Ground h ℓ f ψ A₁ c' V' e φ S → ∀ x,
        |rP h f φ S x| ≤ Kr * h ^ (1 / 5 : ℝ) * f x ∧
        ‖fderiv ℝ (rP h f φ S) x‖ ≤ Kr * f x / sc δ f j x ∧
        |h ^ 2 * lapl (rP h f φ S) x| ≤ Kr * (f x * Wp f x * kap δ h f j x) ∧
        kinD h (fun i : Fin S.card => φ (S.equivFin.symm i)) x ≤ Kr * (f x * Wp f x) ∧
        |pot d f h V' x| ≤ 2 * Wp f x ∧
        ‖fderiv ℝ (pot d f h V') x‖ ≤ (K + 1) * Wp f x / sc δ f j x := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  obtain ⟨δ1, p1, H1⟩ := n10 d hd ρ hρ ε r₀ hε hr
  obtain ⟨δ2, p2, H2⟩ := exists_wts hd ρ ε r₀
  refine ⟨min δ1 δ2, by positivity, fun δ hδ hle A => ?_⟩
  obtain ⟨A', H1⟩ := H1 δ hδ (hle.trans (min_le_left _ _)) A
  obtain ⟨K, c₁, hK, hc₁, H2⟩ := H2 δ hδ (hle.trans (min_le_right _ _)) A
  have hA' : A' ≤ |A'| := le_abs_self _
  have hA0 : 0 ≤ |A'| := abs_nonneg _
  have hK0 : 0 < K := by linarith
  have hAK : |A'| ≤ |A'| * K := le_mul_of_one_le_right hA0 hK
  refine ⟨K, c₁, |A'| * K + d + 1, hK, hc₁, by nlinarith, fun R m ψ A₁ hψ => ?_⟩
  have hAK2 : A' ≤ |A'| * K + d + 1 := by linarith
  filter_upwards [H1 R m ψ A₁ hψ, H2, exists_pot hd hρ δ R ψ A₁ hψ, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h H1 H2 H3 (hh : 0 < h) hh1 ℓ f j F T
  have W := H2 ℓ f j T.toTorusD
  refine ⟨W, fun c' V' e φ S G => ?_⟩
  have hℓ : 0 < ℓ := one_pos.trans_le T.side
  have pot1 := H3 ε r₀ A ℓ f j F T c' V' G.bd G.smooth G.per G.eq
  have M := H1 ℓ f j F T c' V' e φ _ (mix_of_ground G)
  rw [← rP_eq_rT] at M
  have pr := per_rP (h := h) (S := S) G.eig.per T.f_per
  have Mx : ∀ x, 0 < Mt f j x := fun x => mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1
  have hkin : ∀ x, kinD h (fun i : Fin S.card => φ (S.equivFin.symm i)) x =
      h ^ (d + 2) * ∑' i, (if i ∈ S then 1 else 0) * ∑ a, ‖fderiv ℝ (φ i) x (eb a)‖ ^ 2 := by
    intro x
    rw [kinD, sum_idx S fun i => ∑ a, ‖fderiv ℝ (φ i) x (eb a)‖ ^ 2,
      tsum_eq_sum (s := S) fun i hi => by simp [hi]]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  -- on the centred cell
  have key : ∀ x ∈ centredCell d ℓ,
      |rP h f φ S x| ≤ (|A'| * K + d + 1) * h ^ (1 / 5 : ℝ) * f x ∧
      ‖fderiv ℝ (rP h f φ S) x‖ ≤ (|A'| * K + d + 1) * f x / sc δ f j x ∧
      |h ^ 2 * lapl (rP h f φ S) x| ≤ (|A'| * K + d + 1) * (f x * Wp f x * kap δ h f j x) ∧
      kinD h (fun i : Fin S.card => φ (S.equivFin.symm i)) x ≤
        (|A'| * K + d + 1) * (f x * Wp f x) := by
    intro x hx
    obtain ⟨m1, m2, m3, m4⟩ := M x hx
    have fx := (T.pos x).1
    have jx := (T.pos x).2
    have Wx := W.W_pos x
    have sx := W.s_pos x
    have kx : 0 ≤ kap δ h f j x := by have := Mx x; unfold kap; positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e1 : h * Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹ = kap δ h f j x * f x := by
        rw [kap, f_eq (f := f) jx, show (1 - 1 / d - δ : ℝ) = -(1 / d) - δ + 1 by ring,
          Real.rpow_add_one (Mx x).ne']
        ring
      rw [e1] at m1
      have e2 : |h * nz d f x * V' x| ≤ d / 2 * h ^ (1 / 5 : ℝ) * f x := by
        have n0 : 0 ≤ nz d f x := by have := L0_pos d; unfold nz; positivity
        calc |h * nz d f x * V' x| = nz d f x * (h * |V' x|) := by
              rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg n0]; ring
          _ ≤ nz d f x * (h ^ (1 / 2 : ℝ) * Wp f x) := mul_le_mul_of_nonneg_left (pot1 x).1 n0
          _ = h ^ (1 / 2 : ℝ) * (nz d f x * Wp f x) := by ring
          _ = h ^ (1 / 2 : ℝ) * (d / 2 * f x) := by rw [nz_mul_W (by omega) fx]
          _ ≤ h ^ (1 / 5 : ℝ) * (d / 2 * f x) := by
              gcongr ?_ * _
              exact Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by norm_num)
          _ = _ := by ring
      calc |rP h f φ S x| = |(rP h f φ S x - h * nz d f x * V' x) + h * nz d f x * V' x| := by
            rw [sub_add_cancel]
        _ ≤ A' * (kap δ h f j x * f x) + d / 2 * h ^ (1 / 5 : ℝ) * f x :=
            (abs_add_le _ _).trans (add_le_add m1 e2)
        _ ≤ |A'| * ((K * h ^ (1 / 5 : ℝ)) * f x) + d / 2 * h ^ (1 / 5 : ℝ) * f x := by
            have := W.kap_le x
            gcongr
        _ = (|A'| * K + d / 2) * h ^ (1 / 5 : ℝ) * f x := by ring
        _ ≤ _ := by
            have : (d : ℝ) / 2 ≤ d + 1 := by linarith
            gcongr ?_ * _ * _
            linarith
    · refine m2.trans ?_
      rw [div_eq_mul_inv]
      change A' * f x * (sc δ f j x)⁻¹ ≤ _
      gcongr
    · refine m3.trans ?_
      calc _ = A' * (f x * Wp f x * kap δ h f j x) := by rw [Wp, kap]; ring
        _ ≤ _ := by gcongr
    · rw [hkin]
      refine m4.trans ?_
      calc _ = A' * (f x * Wp f x) := by rw [Wp]; ring
        _ ≤ _ := by gcongr
  intro x
  have Wx := W.W_pos x
  have sx := W.s_pos x
  obtain ⟨k, hk⟩ := exists_shift hℓ x
  have pM : Mt f j (x + latticeVec ℓ k) = Mt f j x := by simp only [Mt, T.j_per k x, T.f_per k x]
  have pD : ∀ i, fderiv ℝ (φ i) (x + latticeVec ℓ k) = fderiv ℝ (φ i) x := fun i =>
    per_fderiv (G.eig.per i) k x
  have h1 := key _ hk
  simp only [pr k x, per_fderiv pr k x, per_lapl pr k x, kinD, sc, Wp, kap, T.f_per k x,
    T.j_per k x, pM, pD] at h1
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, ?_, ?_⟩
  · have h2 := (pot1 x).1
    have h3 : h ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hh.le hh1.le (by norm_num)
    calc |pot d f h V' x| ≤ |Wp f x| + |h * V' x| := abs_add_le _ _
      _ ≤ Wp f x + 1 * Wp f x := by
          rw [abs_of_pos Wx, abs_mul, abs_of_pos hh]
          exact add_le_add le_rfl (h2.trans (mul_le_mul_of_nonneg_right h3 Wx.le))
      _ = _ := by ring
  · have e1 : HasFDerivAt (pot d f h V') (fderiv ℝ (Wp f) x + h • fderiv ℝ V' x) x :=
      ((W.W_smooth.differentiable (by simp)) x).hasFDerivAt.add
        (((G.smooth.differentiable (by simp)) x).hasFDerivAt.const_mul h)
    rw [e1.fderiv]
    calc _ ≤ K * Wp f x / sc δ f j x + Wp f x / sc δ f j x := by
          refine (norm_add_le _ _).trans (add_le_add (W.W1 x) ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          exact (pot1 x).2
      _ = _ := by ring

/-! ## The map of the torus -/

/-- `h^p → 0` for `p > 0`. -/
theorem rpow_tendsto {p : ℝ} (hp : 0 < p) : Tendsto (fun h : ℝ => h ^ p) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem norm_gradient_eq (f : Pos d → ℝ) (x : Pos d) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- **Lemmas 14 and 16 for the density error `r`**: the map `id - w` of the torus, and the bounds
for the weighted norms of `w` and `r`. -/
theorem exists_map (hd : 1 ≤ d) {K c₁ Kr c₀ : ℝ} (hK : 1 ≤ K) (hKr : 1 ≤ Kr)
    (h0 : 0 < c₀) (h01 : c₀ ≤ c₁) (h02 : c₀ ≤ 1) (Az : ℝ) : ∃ KD : ℝ, 0 ≤ KD ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (δ r₀ ℓ : ℝ) (f j r : Pos d → ℝ) (N : ℝ), 0 < ℓ → Wts δ K c₁ h ℓ f j →
    ContDiff ℝ ∞ f → Continuous j → ContDiff ℝ ∞ r → (∀ x, 0 < f x ∧ 0 < j x) →
    Geom.Invariant f (.periodic ℓ) → Geom.Invariant j (.periodic ℓ) →
    Geom.Invariant r (.periodic ℓ) →
    (∀ x, |r x| ≤ Kr * h ^ (1 / 5 : ℝ) * f x ∧ ‖fderiv ℝ r x‖ ≤ Kr * f x / sc δ f j x) →
    (∃ Z : Pos d → Pos d, ContDiff ℝ ∞ Z ∧ Geom.Invariant Z (.periodic ℓ) ∧
      (∀ x, ∑ i, pd i (fun y => f y * Z y i) x = r x) ∧
      Z2 c₀ δ ℓ f j Z ≤ ENNReal.ofReal Az * NN2 r₀ δ ℓ f j r ∧
      ∀ (x : Pos d) (G₀ : ℝ) (G₁ : ℝ≥0) (N : ℝ), 0 ≤ N →
        (∀ y ∈ Metric.ball x (len c₀ δ f j x), |r y| ≤ G₀ * f y) →
        HolderOnWith G₁ (1 / 2) (fun y => r y / f y) (Metric.ball x (len c₀ δ f j x)) →
        NN2 r₀ δ ℓ f j r ≤ ENNReal.ofReal (N ^ 2) →
        ‖Z x‖ / len c₀ δ f j x + ‖fderiv ℝ Z x‖ ≤
          Az * (G₀ + len c₀ δ f j x ^ (1 / 2 : ℝ) * G₁ + h ^ (-(7 / 8) : ℝ) * N)) →
    0 ≤ N → N ≤ h → NN2 r₀ δ ℓ f j r ≤ ENNReal.ofReal (N ^ 2) →
    (∀ x, |r x| ≤ f x / 2) ∧ ∃ w φ' : Pos d → Pos d, TMap ℓ w φ' ∧
      (∀ y, f (y - w y) * (1 - fderiv ℝ w y).det = f y + r y) ∧
      (∀ y, ‖fderiv ℝ w y‖ ≤ 1 / 4 ∧ ‖w y‖ ≤ sc δ f j y ∧ ‖w y‖ ≤ c₁ * sc δ f j y) ∧
      ∫ x in tcell d ℓ, f x * Wp f x * (‖fderiv ℝ w x‖ ^ 2 +
        (sc δ f j x)⁻¹ ^ 2 * ‖w x‖ ^ 2) ≤ KD * N ^ 2 ∧
      ∫ x in tcell d ℓ, r x ^ 2 * Wp f x / f x ≤ KD * N ^ 2 := by
  obtain ⟨Am, q₀, hq₀, H⟩ := n20 d hd (2 + K + Kr)
  have hK0 : 0 < K := by linarith
  have hKr0 : 0 < Kr := by linarith
  refine ⟨K * (|Am| * |Az|) + K, by positivity, ?_⟩
  -- the small parameter
  set q : ℝ → ℝ := fun h => |Az| * (Kr * h ^ (1 / 5 : ℝ) +
    √(2 * (Kr * h ^ (1 / 5 : ℝ)) * (2 * (Kr + K))) + h ^ (1 / 8 : ℝ)) with hq
  have tq : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have t1 := (rpow_tendsto (p := 1 / 5) (by norm_num)).const_mul Kr
    have t2 := ((t1.const_mul 2).mul_const (2 * (Kr + K))).sqrt
    have t3 := ((t1.add t2).add (rpow_tendsto (p := 1 / 8) (by norm_num))).const_mul |Az|
    simpa [hq] using t3
  have tG := (rpow_tendsto (p := 1 / 5) (by norm_num)).const_mul Kr
  have tA := tq.const_mul |Am|
  rw [mul_zero] at tG tA
  filter_upwards [tq.eventually (gt_mem_nhds hq₀),
    tG.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tA.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), self_mem_nhdsWithin]
    with h s1 s2 s3 (hh : 0 < h) δ r₀ ℓ f j r N hℓ W hf cj hr hpos hfp hjp hrp hrb hZ hN0 hN hNN
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := hZ
  have hr2 : ∀ x, |r x| ≤ f x / 2 := fun x => by
    refine (hrb x).1.trans ?_
    have := mul_le_mul_of_nonneg_right s2.le (hpos x).1.le
    linarith
  refine ⟨hr2, ?_⟩
  have fx := fun x => (hpos x).1
  have jx := fun x => (hpos x).2
  have sx := W.s_pos
  have hl : ∀ x, len c₀ δ f j x = c₀ * sc δ f j x := fun x => by rw [len, sc]; ring
  have lx : ∀ x, 0 < len c₀ δ f j x := fun x => by rw [hl]; exact mul_pos h0 (sx x)
  have ls : ∀ x, len c₀ δ f j x ≤ sc δ f j x := fun x => by
    rw [hl]; exact mul_le_of_le_one_left (sx x).le h02
  have lc : ∀ x, len c₀ δ f j x ≤ c₁ * sc δ f j x := fun x => by
    rw [hl]; exact mul_le_mul_of_nonneg_right h01 (sx x).le
  have Mx : ∀ x, 0 < Mt f j x := fun x => mul_pos (pow_pos (jx x) d) (fx x)
  have ox : ∀ x, 0 < omg δ f j x := fun x => by
    have := Mx x; have := jx x; unfold omg; positivity
  -- the size of `Z`
  have hZq : ∀ x, ‖Z x‖ / len c₀ δ f j x + ‖fderiv ℝ Z x‖ ≤ q h := fun x => by
    set G : ℝ := Kr * h ^ (1 / 5 : ℝ) with hG
    have hG0 : 0 ≤ G := by positivity
    have hs := sx x
    have hsn : ∀ y ∈ Metric.ball x (len c₀ δ f j x), sc δ f j x ≤ 2 * sc δ f j y := fun y hy =>
      (W.two x y ((by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy).le.trans (lc x)))).1.2
    have hcd : ContDiff ℝ 1 fun y => r y / f y :=
      (hr.div hf fun y => (fx y).ne').of_le (by simp)
    have a1 : ∀ y ∈ Metric.ball x (len c₀ δ f j x), |r y / f y| ≤ G := fun y _ => by
      rw [abs_div, abs_of_pos (fx y), div_le_iff₀ (fx y)]
      exact (hrb y).1
    have a2 : ∀ y ∈ Metric.ball x (len c₀ δ f j x),
        ‖fderiv ℝ (fun y => r y / f y) y‖ ≤ 2 * (Kr + K) / sc δ f j x := fun y hy => by
      have hfy := fx y
      have hsy := sx y
      have b0 : HasFDerivAt (fun y => (f y)⁻¹) (-(f y ^ 2)⁻¹ • fderiv ℝ f y) y :=
        (hasDerivAt_inv hfy.ne').comp_hasFDerivAt y
          ((hf.differentiable (by simp)) y).hasFDerivAt
      have b1 : HasFDerivAt (fun y => r y * (f y)⁻¹)
          (r y • (-(f y ^ 2)⁻¹ • fderiv ℝ f y) + (f y)⁻¹ • fderiv ℝ r y) y :=
        ((hr.differentiable (by simp)) y).hasFDerivAt.mul b0
      simp only [div_eq_mul_inv] at b1 ⊢
      rw [b1.fderiv]
      simp only [← div_eq_mul_inv]
      have b3 : |r y| ≤ f y := (hr2 y).trans (by linarith)
      calc ‖r y • (-(f y ^ 2)⁻¹ • fderiv ℝ f y) + (f y)⁻¹ • fderiv ℝ r y‖ ≤
            |r y| * ((f y ^ 2)⁻¹ * ‖fderiv ℝ f y‖) + (f y)⁻¹ * ‖fderiv ℝ r y‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, norm_smul, norm_neg, norm_inv, norm_inv,
              Real.norm_of_nonneg hfy.le, Real.norm_of_nonneg (by positivity : 0 ≤ f y ^ 2),
              Real.norm_eq_abs]
        _ ≤ f y * ((f y ^ 2)⁻¹ * (K * f y / sc δ f j y)) +
              (f y)⁻¹ * (Kr * f y / sc δ f j y) := by
            gcongr
            · exact W.f1 y
            · exact (hrb y).2
        _ = (Kr + K) / sc δ f j y := by field_simp; ring
        _ ≤ (Kr + K) / (sc δ f j x / 2) := by
            gcongr
            linarith [hsn y hy]
        _ = _ := by field_simp
    have a3 := z5 x G _ N hN0 (fun y _ => (hrb y).1)
      (holder_ratio hcd (by positivity) a1 a2) hNN
    refine a3.trans ?_
    have a4 : len c₀ δ f j x ^ (1 / 2 : ℝ) *
        (Real.toNNReal √(2 * G * (2 * (Kr + K) / sc δ f j x)) : ℝ) ≤
        √(2 * G * (2 * (Kr + K))) := by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (lx x).le]
      refine Real.sqrt_le_sqrt ?_
      calc len c₀ δ f j x * (2 * G * (2 * (Kr + K) / sc δ f j x)) ≤
            sc δ f j x * (2 * G * (2 * (Kr + K) / sc δ f j x)) := by gcongr; exact ls x
        _ = _ := by field_simp
    have a5 : h ^ (-(7 / 8) : ℝ) * N ≤ h ^ (1 / 8 : ℝ) := by
      calc h ^ (-(7 / 8) : ℝ) * N ≤ h ^ (-(7 / 8) : ℝ) * h := by gcongr
        _ = _ := by rw [← Real.rpow_add_one hh.ne']; norm_num
    have a6 : 0 ≤ len c₀ δ f j x ^ (1 / 2 : ℝ) *
        (Real.toNNReal √(2 * G * (2 * (Kr + K) / sc δ f j x)) : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (lx x).le _) (NNReal.coe_nonneg _)
    have a7 : 0 ≤ h ^ (-(7 / 8) : ℝ) * N := by positivity
    calc _ ≤ |Az| * (G + len c₀ δ f j x ^ (1 / 2 : ℝ) *
          (Real.toNNReal √(2 * G * (2 * (Kr + K) / sc δ f j x)) : ℝ) + h ^ (-(7 / 8) : ℝ) * N) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ q h := by
          simp only [hq]
          gcongr
  have cl : Continuous (len c₀ δ f j) := by
    have : len c₀ δ f j = fun x => c₀ * sc δ f j x := funext hl
    rw [this]; exact continuous_const.mul W.s_cont
  have pl : Geom.Invariant (len c₀ δ f j) (.periodic ℓ) := fun k x => by
    rw [hl, hl, W.s_per k x]
  have hsl : ∀ {g : ℝ} (x : Pos d), 0 ≤ g → g / sc δ f j x ≤ g / len c₀ δ f j x := fun x hg =>
    div_le_div_of_nonneg_left hg (lx x) (ls x)
  obtain ⟨w, φ', w1, w2, w3, w4, w5, w6, w7, w8⟩ := H ℓ (q h) f r (len c₀ δ f j) (omg δ f j) Z hℓ
    ((add_nonneg (div_nonneg (norm_nonneg _) (lx 0).le) (norm_nonneg _)).trans (hZq 0)) s1.le
    hf hr z1 cl W.omg_cont
    (fun x => ⟨fx x, lx x, ox x, hr2 x, by
      rw [norm_gradient_eq]
      have := fx x
      refine (W.f1 x).trans ((hsl x (by positivity)).trans ?_)
      have := lx x
      gcongr
      linarith, by
      rw [norm_gradient_eq]
      have := fx x
      refine (hrb x).2.trans ((hsl x (by positivity)).trans ?_)
      have := lx x
      gcongr
      linarith, hZq x, z3 x⟩)
    (fun x y hxy => by
      obtain ⟨t1, -, -, t4⟩ := W.two x y (by rw [norm_sub_rev]; exact hxy.trans (lc x))
      have := ox x
      refine ⟨?_, ?_, t4.1.trans (by gcongr; linarith)⟩
      · rw [hl, hl]; have := t1.1; nlinarith
      · rw [hl, hl]; have := t1.2; nlinarith) hfp hrp z2 pl W.omg_per
  have hq0 : 0 ≤ q h :=
    (add_nonneg (div_nonneg (norm_nonneg _) (lx 0).le) (norm_nonneg _)).trans (hZq 0)
  have w9 : ∀ y, ‖w y‖ / len c₀ δ f j y + ‖fderiv ℝ w y‖ ≤ 1 / 4 := fun y =>
    (w7 y).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hq0).trans s3.le)
  have w10 : ∀ y, ‖w y‖ ≤ len c₀ δ f j y := fun y => by
    have h1 := w9 y
    have h2 := norm_nonneg (fderiv ℝ w y)
    have h3 : ‖w y‖ / len c₀ δ f j y ≤ 1 := by linarith
    rwa [div_le_one (lx y)] at h3
  -- the weighted norms
  have cf := hf.continuous
  have cW : Continuous (Wp f) := W.W_smooth.continuous
  have cs1 : Continuous fun x => (sc δ f j x)⁻¹ := W.s_cont.inv₀ fun x => (sx x).ne'
  have cl1 : Continuous fun x => (len c₀ δ f j x)⁻¹ := cl.inv₀ fun x => (lx x).ne'
  have co := W.omg_cont
  have cM : Continuous (Mt f j) := (cj.pow d).mul cf
  have cDw : Continuous fun x => ‖fderiv ℝ w x‖ := (w1.continuous_fderiv (by simp)).norm
  have cDZ : Continuous fun x => ‖fderiv ℝ Z x‖ := (z1.continuous_fderiv (by simp)).norm
  have cw := w1.continuous
  have cZ := z1.continuous
  have pM : Geom.Invariant (Mt f j) (.periodic ℓ) := fun k x => by simp only [Mt, hjp k x, hfp k x]
  have iZ : ∫ x in tcell d ℓ, omg δ f j x * (‖fderiv ℝ Z x‖ ^ 2 +
      (len c₀ δ f j x)⁻¹ ^ 2 * ‖Z x‖ ^ 2) ≤ |Az| * N ^ 2 := by
    refine int_le_of_lint hℓ (by fun_prop) (fun k x => by
      simp only [W.omg_per k x, per_fderiv z2 k x, pl k x, z2 k x]) (fun x => by
      have := ox x; positivity) (by positivity) ?_
    refine z4.trans ?_
    calc ENNReal.ofReal Az * NN2 r₀ δ ℓ f j r ≤ ENNReal.ofReal |Az| * ENNReal.ofReal (N ^ 2) := by
          gcongr
          exact le_abs_self _
      _ = _ := (ENNReal.ofReal_mul (abs_nonneg _)).symm
  have iD : ∫ x in tcell d ℓ, f x * Wp f x * (‖fderiv ℝ w x‖ ^ 2 +
      (sc δ f j x)⁻¹ ^ 2 * ‖w x‖ ^ 2) ≤ K * (|Am| * |Az|) * N ^ 2 := by
    calc _ ≤ ∫ x in tcell d ℓ, K * (omg δ f j x * (‖fderiv ℝ w x‖ ^ 2 +
          (len c₀ δ f j x)⁻¹ ^ 2 * ‖w x‖ ^ 2)) := by
          refine mono_cell (by fun_prop) (by fun_prop) fun x => ?_
          have h1 := W.fW_le x
          have h2 := ls x
          have h3 := lx x
          have h4 := sx x
          have h5 := ox x
          rw [← mul_assoc]
          gcongr
      _ = K * ∫ x in tcell d ℓ, omg δ f j x * (‖fderiv ℝ w x‖ ^ 2 +
          (len c₀ δ f j x)⁻¹ ^ 2 * ‖w x‖ ^ 2) := integral_const_mul _ _
      _ ≤ K * (|Am| * (|Az| * N ^ 2)) := by
          gcongr
          refine w8.trans ?_
          have h5 : 0 ≤ ∫ x in tcell d ℓ, omg δ f j x * (‖fderiv ℝ Z x‖ ^ 2 +
              (len c₀ δ f j x)⁻¹ ^ 2 * ‖Z x‖ ^ 2) :=
            integral_nonneg fun x => by have := ox x; simp only [Pi.zero_apply]; positivity
          calc _ ≤ |Am| * ∫ x in tcell d ℓ, omg δ f j x * (‖fderiv ℝ Z x‖ ^ 2 +
                (len c₀ δ f j x)⁻¹ ^ 2 * ‖Z x‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) h5
            _ ≤ _ := by gcongr
      _ = _ := by ring
  have cR : Continuous fun x => r x ^ 2 * Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d :=
    ((hr.continuous.pow 2).mul (cM.rpow_const fun x => .inl (Mx x).ne')).mul (cj.pow d)
  have iR : ∫ x in tcell d ℓ, r x ^ 2 * Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d ≤
      N ^ 2 := by
    refine int_le_of_lint hℓ cR (fun k x => by simp only [hrp k x, pM k x, hjp k x]) (fun x => by
      have := Mx x; have := jx x; positivity) (by positivity) ?_
    exact le_add_self.trans hNN
  have iR2 : ∫ x in tcell d ℓ, r x ^ 2 * Wp f x / f x ≤ K * N ^ 2 := by
    calc _ ≤ ∫ x in tcell d ℓ,
          K * (r x ^ 2 * Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d) := by
          refine mono_cell (((hr.continuous.pow 2).mul cW).div cf fun x => (fx x).ne')
            (continuous_const.mul cR) fun x => ?_
          calc r x ^ 2 * Wp f x / f x = r x ^ 2 * (Wp f x / f x) := by ring
            _ ≤ r x ^ 2 * (K * (Mt f j x ^ (-(7 / 4 - 2 / d) + 2 * δ : ℝ) * j x ^ d)) :=
                mul_le_mul_of_nonneg_left (W.Wf_le x) (sq_nonneg _)
            _ = _ := by ring
      _ = K * _ := integral_const_mul _ _
      _ ≤ _ := by gcongr
  refine ⟨w, φ', ⟨w1, w2, w3, w4, w5⟩, w6, fun y => ⟨?_, (w10 y).trans (ls y),
    (w10 y).trans (lc y)⟩, iD.trans ?_, iR2.trans ?_⟩
  · have h1 : 0 ≤ ‖w y‖ / len c₀ δ f j y := div_nonneg (norm_nonneg _) (lx y).le
    linarith [w9 y]
  · gcongr; linarith
  · have : 0 ≤ K * (|Am| * |Az|) := by positivity
    gcongr; linarith

end F6

set_option maxHeartbeats 800000 in
/-- **N21 (Lemma 17 with Lemmas 14 and 16).** -/
theorem n21 : N21 := by
  intro d hd ρ hρ ε r₀ hε hr
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ1, p1, H1⟩ := F6.exists_facts hd hρ hε hr
  obtain ⟨δ2, p2, H2⟩ := n17_18 d hd ρ hρ ε r₀ hε hr
  refine ⟨min δ1 δ2, by positivity, fun δ hδ hle A => ?_⟩
  obtain ⟨K, c₁, Kr, hK, hc₁, hKr, H1⟩ := H1 δ hδ (hle.trans (min_le_left _ _)) A
  obtain ⟨c17, hc17, H2⟩ := H2 δ hδ (hle.trans (min_le_right _ _)) A
  obtain ⟨c₀, h0, h00, h01, h02⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c17 ∧ c₀ ≤ c₁ ∧ c₀ ≤ 1 :=
    ⟨min c17 (min c₁ 1), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨Az, H2⟩ := H2 c₀ h0 h00
  obtain ⟨KD, hKD, H3⟩ := F6.exists_map hd1 hK hKr h0 h01 h02 Az
  obtain ⟨Co, hCo, Ho⟩ := transport_orb d
  obtain ⟨Ce, hCe, He⟩ := F6.exists_energy_bound d
  have hK0 : 0 < K := by linarith
  have hKr0 : 0 < Kr := by linarith
  have hd0 : (0 : ℝ) ≤ d := by positivity
  set Ke : ℝ := 8 * K + d * K + Kr + 2 with hKe
  have hdK : 0 ≤ d * K := by positivity
  set Q : ℝ := √(K * KD) with hQ
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  refine ⟨K ^ 2 + 4 * Co * Kr + Ce * Ke ^ 2 * (2 * KD + Q), 1 / 2, by norm_num,
    fun R m ψ A₁ hψ => ?_⟩
  have ts := (F6.rpow_tendsto (p := 3 / 8) (by norm_num)).const_mul (Ce * Ke ^ 2 * Q)
  rw [mul_zero] at ts
  filter_upwards [H1 R m ψ A₁ hψ, H2, H3, ts.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin]
    with h H1 H2 H3 s1 (hh : 0 < h) ℓ f j F T c' V' e φ S G hS N hN0 hN hNN
  obtain ⟨W, H1⟩ := H1 ℓ f j F T
  have B := H1 c' V' e φ S G
  have hℓ : 0 < ℓ := one_pos.trans_le T.side
  set r := rP h f φ S with hr'
  have rs : ContDiff ℝ ∞ r := F6.smooth_rP G.eig.smooth T.f_smooth
  have rp : Geom.Invariant r (.periodic ℓ) := F6.per_rP G.eig.per T.f_per
  have r0 : ∫ x in tcell d ℓ, r x = 0 :=
    F6.integral_rP hh G.eig T.f_smooth.continuous (by rw [T.mass]; exact hS)
  obtain ⟨hr2, w, φ', hT, hdet, hw, hD, hR⟩ := H3 δ r₀ ℓ f j r N hℓ W T.f_smooth
    T.j_smooth.continuous rs T.pos T.f_per T.j_per rp (fun x => ⟨(B x).1, (B x).2.1⟩)
    (H2 ℓ f j F T r rs rp r0) hN0 hN hNN
  have fx := fun x => (T.pos x).1
  have sx := W.s_pos
  have Wx := W.W_pos
  -- the orbitals before the map
  set u : Fin S.card → Pos d → ℂ := fun i => φ (S.equivFin.symm i) with hu
  set g : Pos d → ℝ := fun x => f x + r x with hg
  have gs : ContDiff ℝ ∞ g := T.f_smooth.add rs
  have gp : Geom.Invariant g (.periodic ℓ) := fun k x => by simp only [hg, T.f_per k x, rp k x]
  have gx : ∀ x, f x / 2 ≤ g x := fun x => by
    have := neg_abs_le (r x); have := hr2 x; simp only [hg]; linarith
  have pos : ∀ x, 0 < f x ∧ 0 < g x := fun x => ⟨fx x, by linarith [fx x, gx x]⟩
  have us : ∀ i, ContDiff ℝ ∞ (u i) := fun i => G.eig.smooth _
  have up : ∀ i, Geom.Invariant (u i) (.periodic ℓ) := fun i => G.eig.per _
  have ud : ∀ x, h ^ d * ∑ i, ‖u i x‖ ^ 2 = g x := fun x => by
    rw [hu]
    simp only
    rw [F6.sum_idx S fun i => ‖φ i x‖ ^ 2]
    simp only [hg, hr', rP]; ring
  have uo : ∀ i i', ∫ x in tcell d ℓ, conj (u i x) * u i' x = if i = i' then 1 else 0 :=
    fun i i' => by
      rw [hu]
      simp only [G.eig.orth, Subtype.val_injective.eq_iff, S.equivFin.symm.injective.eq_iff]
  have hsm : ∀ y, F6.Two (F6.Wp f y) (F6.Wp f (y - w y)) := fun y =>
    (W.two y (y - w y) (by rw [sub_sub_cancel_left, norm_neg]; exact (hw y).2.2)).2.2.1
  obtain ⟨v1, v2, v3, v4, v5⟩ := Ho h ℓ S.card f g u w φ' hh hℓ T.f_smooth gs pos T.f_per gp us up
    uo ud hT hdet fun y => (hw y).1
  have hAen : 0 ≤ Ce * Ke ^ 2 * (2 * KD + Q) := by positivity
  have hAorb : 0 ≤ K ^ 2 + 4 * Co * Kr := by positivity
  refine ⟨vT f g φ' u, ⟨fun i => (v1 i).of_le (by simp), v2, v3, v4, fun x => ?_⟩, ?_⟩
  · -- the energy density
    have hx := fx x
    have hWx := Wx x
    have hsx := sx x
    set y := φ' x with hy
    have hyx : y - w y = x := hT.right x
    have hW2 : F6.Wp f y ≤ 2 * F6.Wp f x := by have := (hsm y).2; rwa [hyx] at this
    have e1 : h ^ 2 * (‖fderiv ℝ f x‖ ^ 2 / (4 * f x)) ≤ K ^ 2 * (f x * F6.Wp f x) := by
      calc h ^ 2 * (‖fderiv ℝ f x‖ ^ 2 / (4 * f x)) ≤
            h ^ 2 * ((K * f x / F6.sc δ f j x) ^ 2 / (4 * f x)) := by gcongr; exact W.f1 x
        _ = 1 / 4 * (K ^ 2 * (f x * (h ^ 2 * (F6.sc δ f j x)⁻¹ ^ 2))) := by field_simp
        _ ≤ 1 * (K ^ 2 * (f x * F6.Wp f x)) := by
            gcongr
            · norm_num
            · exact W.s_big x
        _ = _ := one_mul _
    have e2 : Co * (f x / g y) * kinD h u y ≤ 4 * Co * Kr * (f x * F6.Wp f x) := by
      have hfy := fx y
      have hWy := Wx y
      calc Co * (f x / g y) * kinD h u y ≤
            Co * (f x / (f y / 2)) * (Kr * (f y * (2 * F6.Wp f x))) := by
            have q1 : kinD h u y ≤ Kr * (f y * (2 * F6.Wp f x)) :=
              (B y).2.2.2.1.trans (by gcongr)
            have q2 : f x / g y ≤ f x / (f y / 2) := by gcongr; exact gx y
            have q3 : 0 < g y := (pos y).2
            exact mul_le_mul (mul_le_mul_of_nonneg_left q2 hCo) q1
              (by unfold kinD; positivity) (by positivity)
        _ = _ := by field_simp; ring
    have e3 := v5 x
    calc kinD h (vT f g φ' u) x ≤ K ^ 2 * (f x * F6.Wp f x) + 4 * Co * Kr * (f x * F6.Wp f x) :=
          e3.trans (add_le_add e1 e2)
      _ = (K ^ 2 + 4 * Co * Kr) * f x * F6.Wp f x := by ring
      _ ≤ (K ^ 2 + 4 * Co * Kr + Ce * Ke ^ 2 * (2 * KD + Q)) * f x * F6.Wp f x := by
          gcongr ?_ * _ * _; linarith
  · -- the energy
    have Us : ContDiff ℝ ∞ (pot d f h V') := W.W_smooth.add (contDiff_const.mul G.smooth)
    have Up : Geom.Invariant (pot d f h V') (.periodic ℓ) := fun k x => by
      simp only [pot, T.f_per k x, G.per k x]
    have hE := He h ℓ Ke S.card f g (pot d f h V') (F6.sc δ f j) (F6.Wp f) (F6.kap δ h f j) u
      (fun i => e (S.equivFin.symm i)) w φ' hh hℓ (by linarith) T.f_smooth gs Us W.s_cont
      W.W_smooth.continuous W.kap_cont pos (fun x => ⟨sx x, Wx x, by
        have : 0 < Mt f j x := mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1
        unfold F6.kap; positivity⟩) T.f_per gp Up us up
      (fun i => G.eig.integral_sq _) (fun i x => G.eig.eig _ x) ud hT hdet (fun y => (hw y).1)
      (fun y => (hw y).2.1) (fun x => ?_) (fun x z hz => ?_) (fun x => ?_) (fun x => ?_)
      (fun x => ?_)
    · rw [F6.sum_idx S e] at hE
      refine hE.trans ?_
      have cf := T.f_smooth.continuous
      have cW : Continuous (F6.Wp f) := W.W_smooth.continuous
      have ck := W.kap_cont
      have cs1 : Continuous fun x => (F6.sc δ f j x)⁻¹ := W.s_cont.inv₀ fun x => (sx x).ne'
      have cw := hT.smooth.continuous
      have cDw : Continuous fun x => ‖fderiv ℝ w x‖ :=
        (hT.smooth.continuous_fderiv (by simp)).norm
      have cr1 : Continuous fun x => √(f x * F6.Wp f x) := (cf.mul cW).sqrt
      have cr2 : Continuous fun x => √(f x / F6.Wp f x) :=
        (cf.div cW fun x => (Wx x).ne').sqrt
      have iG : ∫ x in tcell d ℓ, (√(f x * F6.Wp f x) * ‖fderiv ℝ w x‖) ^ 2 ≤ KD * N ^ 2 := by
        refine le_trans (F6.mono_cell (by fun_prop) (by fun_prop) fun x => ?_) hD
        have := fx x; have := Wx x
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      have t3 : ∫ x in tcell d ℓ, |f x * F6.Wp f x * F6.kap δ h f j x * ‖fderiv ℝ w x‖| ≤
          Q * (h * N) := by
        have q1 := F6.cs (ℓ := ℓ) (F := fun x => √(f x * F6.Wp f x) * F6.kap δ h f j x)
          (G := fun x => √(f x * F6.Wp f x) * ‖fderiv ℝ w x‖) (cr1.mul ck) (cr1.mul cDw)
        have q2 : ∀ x, √(f x * F6.Wp f x) * F6.kap δ h f j x *
            (√(f x * F6.Wp f x) * ‖fderiv ℝ w x‖) =
            f x * F6.Wp f x * F6.kap δ h f j x * ‖fderiv ℝ w x‖ := fun x => by
          have q3 := Real.mul_self_sqrt (mul_pos (fx x) (Wx x)).le
          linear_combination F6.kap δ h f j x * ‖fderiv ℝ w x‖ * q3
        have q4 : ∀ x, (√(f x * F6.Wp f x) * F6.kap δ h f j x) ^ 2 =
            f x * F6.Wp f x * F6.kap δ h f j x ^ 2 := fun x => by
          rw [mul_pow, Real.sq_sqrt (mul_pos (fx x) (Wx x)).le]
        simp only [q2, q4] at q1
        refine q1.trans ?_
        calc _ ≤ √(K * h ^ 2) * √(KD * N ^ 2) := by gcongr; exact W.int1
          _ = _ := by
              rw [← Real.sqrt_mul (by positivity), hQ,
                show K * h ^ 2 * (KD * N ^ 2) = K * KD * (h * N) ^ 2 by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have t4 : ∫ x in tcell d ℓ, |f x * (F6.sc δ f j x)⁻¹ ^ 2 * ‖fderiv ℝ w x‖| ≤
          Q * (h ^ (-(1 / 8) : ℝ) * N) := by
        have q1 := F6.cs (ℓ := ℓ) (F := fun x => √(f x / F6.Wp f x) * (F6.sc δ f j x)⁻¹ ^ 2)
          (G := fun x => √(f x * F6.Wp f x) * ‖fderiv ℝ w x‖) (cr2.mul (cs1.pow 2)) (cr1.mul cDw)
        have q2 : ∀ x, √(f x / F6.Wp f x) * (F6.sc δ f j x)⁻¹ ^ 2 *
            (√(f x * F6.Wp f x) * ‖fderiv ℝ w x‖) =
            f x * (F6.sc δ f j x)⁻¹ ^ 2 * ‖fderiv ℝ w x‖ := fun x => by
          have hfx := fx x; have hWx := Wx x
          have q3 : √(f x / F6.Wp f x) * √(f x * F6.Wp f x) = f x := by
            rw [← Real.sqrt_mul (by positivity),
              show f x / F6.Wp f x * (f x * F6.Wp f x) = f x ^ 2 by field_simp,
              Real.sqrt_sq hfx.le]
          linear_combination (F6.sc δ f j x)⁻¹ ^ 2 * ‖fderiv ℝ w x‖ * q3
        have q4 : ∀ x, (√(f x / F6.Wp f x) * (F6.sc δ f j x)⁻¹ ^ 2) ^ 2 =
            f x / F6.Wp f x * (F6.sc δ f j x)⁻¹ ^ 4 := fun x => by
          rw [mul_pow, Real.sq_sqrt (div_pos (fx x) (Wx x)).le, ← pow_mul]
        simp only [q2, q4] at q1
        refine q1.trans ?_
        calc _ ≤ √(K * h ^ (-(1 / 4) : ℝ)) * √(KD * N ^ 2) := by gcongr; exact W.int2
          _ = _ := by
              have q5 : h ^ (-(1 / 4) : ℝ) = (h ^ (-(1 / 8) : ℝ)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
              rw [← Real.sqrt_mul (by positivity), hQ, q5,
                show K * (h ^ (-(1 / 8) : ℝ)) ^ 2 * (KD * N ^ 2) =
                  K * KD * (h ^ (-(1 / 8) : ℝ) * N) ^ 2 by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have t2 : ∫ x in tcell d ℓ, (g x - f x) ^ 2 * F6.Wp f x / f x ≤ KD * N ^ 2 := by
        simpa only [hg, add_sub_cancel_left] using hR
      have t5 : Ce * Ke ^ 2 * (h ^ 2 * (Q * (h ^ (-(1 / 8) : ℝ) * N))) ≤ h ^ (2 + 1 / 2 : ℝ) := by
        have q1 : h ^ 2 * (h ^ (-(1 / 8) : ℝ) * h) = h ^ (2 + 1 / 2 : ℝ) * h ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_add_one hh.ne', ← Real.rpow_two, ← Real.rpow_add hh,
            ← Real.rpow_add hh]
          norm_num
        calc Ce * Ke ^ 2 * (h ^ 2 * (Q * (h ^ (-(1 / 8) : ℝ) * N))) ≤
              Ce * Ke ^ 2 * (h ^ 2 * (Q * (h ^ (-(1 / 8) : ℝ) * h))) := by gcongr
          _ = (Ce * Ke ^ 2 * Q * h ^ (3 / 8 : ℝ)) * h ^ (2 + 1 / 2 : ℝ) := by
              linear_combination Ce * Ke ^ 2 * Q * q1
          _ ≤ 1 * h ^ (2 + 1 / 2 : ℝ) := by gcongr
          _ = _ := one_mul _
      have hNh : 0 ≤ N ^ 2 + h * N := by positivity
      have hCK : 0 ≤ Ce * Ke ^ 2 := by positivity
      calc _ ≤ h ^ d * ∑ i ∈ S, e i + (∫ x in tcell d ℓ, pot d f h V' x * f x) +
            Ce * Ke ^ 2 * (KD * N ^ 2 + KD * N ^ 2 + Q * (h * N) +
              h ^ 2 * (Q * (h ^ (-(1 / 8) : ℝ) * N))) := by gcongr
        _ = h ^ d * ∑ i ∈ S, e i + (∫ x in tcell d ℓ, pot d f h V' x * f x) +
            Ce * Ke ^ 2 * (2 * KD * N ^ 2 + Q * (h * N)) +
              Ce * Ke ^ 2 * (h ^ 2 * (Q * (h ^ (-(1 / 8) : ℝ) * N))) := by ring
        _ ≤ h ^ d * ∑ i ∈ S, e i + (∫ x in tcell d ℓ, pot d f h V' x * f x) +
            (K ^ 2 + 4 * Co * Kr + Ce * Ke ^ 2 * (2 * KD + Q)) * (N ^ 2 + h * N) +
              h ^ (2 + 1 / 2 : ℝ) := by
            refine add_le_add (add_le_add le_rfl ?_) t5
            have q1 : 2 * KD * N ^ 2 + Q * (h * N) ≤ (2 * KD + Q) * (N ^ 2 + h * N) := by
              have : 0 ≤ h * N := by positivity
              nlinarith [mul_nonneg hKD this, mul_nonneg hQ0 (sq_nonneg N)]
            calc _ ≤ Ce * Ke ^ 2 * ((2 * KD + Q) * (N ^ 2 + h * N)) := by gcongr
              _ = 0 * (N ^ 2 + h * N) + Ce * Ke ^ 2 * (2 * KD + Q) * (N ^ 2 + h * N) := by ring
              _ ≤ (K ^ 2 + 4 * Co * Kr) * (N ^ 2 + h * N) +
                    Ce * Ke ^ 2 * (2 * KD + Q) * (N ^ 2 + h * N) := by gcongr
              _ = _ := by ring
    · have := fx x; have := sx x
      refine (W.f1 x).trans ?_
      gcongr; linarith
    · have hfx := fx x; have hsx := sx x; have hsz := sx z
      have hzx : ‖z - x‖ ≤ c₁ * F6.sc δ f j x := by
        obtain ⟨t, ht, rfl⟩ := segment_eq_image' ℝ x (x - w x) ▸ hz
        rw [add_sub_cancel_left, sub_sub_cancel_left, norm_smul, norm_neg,
          Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hw x).2.2
      obtain ⟨t1, t2, -, -⟩ := W.two x z hzx
      calc ‖iteratedFDeriv ℝ 2 f z‖ ≤ K * f z / F6.sc δ f j z ^ 2 := W.f2 z
        _ ≤ K * (2 * f x) / (F6.sc δ f j x / 2) ^ 2 := by
            gcongr
            · exact t2.1
            · linarith [t1.2]
        _ = 8 * K * f x / F6.sc δ f j x ^ 2 := by field_simp; ring
        _ ≤ _ := by gcongr; linarith
    · have := Wx x; have := sx x
      refine ⟨(B x).2.2.2.2.1.trans (by gcongr; linarith), (B x).2.2.2.2.2.trans ?_⟩
      gcongr; linarith
    · have := fx x; have := Wx x
      refine (B x).2.2.2.1.trans ?_
      gcongr; linarith
    · have hfx := fx x; have hWx := Wx x; have hsx := sx x
      have hkx : 0 ≤ F6.kap δ h f j x := by
        have : 0 < Mt f j x := mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1
        unfold F6.kap; positivity
      have e1 : lapl g x = lapl f x + lapl r x := by
        simp only [lapl, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have q1 : pd i g = fun y => pd i f y + pd i r y := funext fun y => by
          rw [pd, hg, fderiv_fun_add ((T.f_smooth.differentiable (by simp)) y)
            ((rs.differentiable (by simp)) y)]
          rfl
        rw [q1, pd, fderiv_fun_add
          (((Op.Cell.contDiff_pd T.f_smooth i).differentiable (by simp)) x)
          (((Op.Cell.contDiff_pd rs i).differentiable (by simp)) x)]
        rfl
      rw [e1, mul_add]
      refine (abs_add_le _ _).trans ?_
      rw [mul_add]
      refine add_le_add ?_ ((B x).2.2.1.trans (by gcongr; linarith))
      calc |h ^ 2 * lapl f x| = h ^ 2 * |lapl f x| := by rw [abs_mul, abs_of_pos (by positivity)]
        _ ≤ h ^ 2 * (d * (K * f x / F6.sc δ f j x ^ 2)) := by
            gcongr
            exact (F6.abs_lapl_le T.f_smooth x).trans (by gcongr; exact W.f2 x)
        _ = d * K * (h ^ 2 * (f x * (F6.sc δ f j x)⁻¹ ^ 2)) := by field_simp
        _ ≤ _ := by gcongr; linarith

end NextOrder.OneTheorem.Upper
