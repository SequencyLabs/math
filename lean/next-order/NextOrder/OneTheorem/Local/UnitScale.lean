module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Stub.B5
public import NextOrder.Fourth.Rods.LocalPotential

/-!
# The torus operator at the local scale (Section 6.2, "The class")

Fix a point `x₀` of the torus of Lemma 1 and put `x = x₀ + l₀y`, `l₀ = l(x₀)`, `W₀ = W(x₀)`,
`k = h/(√W₀ l₀)`.  `exists_unit`: the operator `K = -k²Δ - u`, `u(y) = (W+hV)(x₀+l₀y)/W₀`, is in the
setting `LocalAt` of Lemma 4, with the potential `u' = 1 + cb(·/2)(u-1)` on `ℝ^d`.  The bound `G`
for the gradient of `u'` does not depend on the test space; the bounds of the other derivatives do.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper.B6

variable {d : ℕ}

/-! ## 1. The cut-off function `cb(y/2)` -/

/-- The cut-off function `cb(y/2)`: `1` for `|y| ≤ 1`, `0` for `|y| ≥ 3/2`. -/
def cut2 (y : Pos d) : ℝ := cb ((1 / 2 : ℝ) • y)

theorem contDiff_cut2 : ContDiff ℝ ∞ (cut2 : Pos d → ℝ) :=
  contDiff_cb.comp (contDiff_const_smul _)

theorem norm_half (y : Pos d) : ‖(1 / 2 : ℝ) • y‖ = ‖y‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring

theorem cut2_one {y : Pos d} (h : ‖y‖ ≤ 1) : cut2 y = 1 :=
  cb_eq_one (by rw [norm_half]; linarith)

theorem cut2_zero {y : Pos d} (h : 3 / 2 ≤ ‖y‖) : cut2 y = 0 :=
  cb_eq_zero (by rw [norm_half]; linarith)

theorem cut2_mem (y : Pos d) : cut2 y ∈ Icc (0 : ℝ) 1 := cb_mem _

theorem exists_cbB_cut2 (d : ℕ) : ∃ Bc : ℕ → ℝ, CbB 1 Bc (cut2 : Pos d → ℝ) := by
  refine NextOrder.Fourth.R5.exists_CbB_of_hasCompactSupport contDiff_cut2
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 2)) fun y hy => ?_)
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (cut2_zero (not_le.1 h).le)

theorem iteratedFDeriv_congr {f g : Pos d → ℝ} {x : Pos d} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have h1 : f =ᶠ[𝓝[univ] x] g := by rwa [nhdsWithin_univ]
  simpa only [iteratedFDerivWithin_univ] using
    h1.iteratedFDerivWithin_eq (𝕜 := ℝ) h.eq_of_nhds n

theorem norm_iteratedFDeriv_zero' (n : ℕ) (x : Pos d) :
    ‖iteratedFDeriv ℝ n (fun _ : Pos d => (0 : ℝ)) x‖ = 0 := by
  refine le_antisymm (((CbB.const 1 0).norm_iteratedFDeriv_le n x).trans ?_) (norm_nonneg _)
  simp

/-- The bounds of the derivatives of `cb(·/2) g`. -/
def cutB (Bc D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Bc i * D (n - i)

/-- Only the derivatives of `g` in the ball `|y| < 2` are needed for `cb(·/2) g`. -/
theorem cbB_cut_mul {Bc D : ℕ → ℝ} (hc : CbB 1 Bc (cut2 : Pos d → ℝ)) {g : Pos d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hD : ∀ n y, ‖y‖ < 2 → ‖iteratedFDeriv ℝ n g y‖ ≤ D n) :
    CbB 1 (cutB Bc D) fun y => cut2 y * g y := by
  have hD0 : ∀ n, 0 ≤ D n := fun n => (norm_nonneg _).trans (hD n 0 (by simp))
  refine ⟨hc.smooth.mul hg, fun n y => ?_⟩
  rw [one_pow, one_mul]
  rcases lt_or_ge ‖y‖ 2 with hy | hy
  · refine (norm_iteratedFDeriv_mul_le (N := ∞) hc.smooth hg y
      (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := hc.norm_iteratedFDeriv_le i y
    have h2 := hD (n - i) y hy
    have h3 := hc.nonneg zero_le_one i
    gcongr
  · have h1 : (fun y => cut2 y * g y) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (3 / 2 : ℝ) < ‖y‖ by linarith)] with z hz
      rw [cut2_zero (le_of_lt hz), zero_mul]
    rw [iteratedFDeriv_congr h1 n, norm_iteratedFDeriv_zero']
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (hc.nonneg zero_le_one i)) (hD0 _)

/-! ## 2. Dilations -/

theorem contDiff_dil {G : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) (x₀ : Pos d) (l : ℝ) :
    ContDiff ℝ ∞ fun y => G (x₀ + l • y) :=
  hG.comp (contDiff_const.add (contDiff_const_smul l))

theorem norm_iteratedFDeriv_dil {G : Pos d → ℝ} (hG : ContDiff ℝ ∞ G) (x₀ : Pos d) (l c : ℝ)
    (n : ℕ) (y : Pos d) : ‖iteratedFDeriv ℝ n (fun y => c * G (x₀ + l • y)) y‖ =
      |c| * (|l| ^ n * ‖iteratedFDeriv ℝ n G (x₀ + l • y)‖) := by
  have h1 : ContDiff ℝ n fun z => G (x₀ + z) :=
    (hG.of_le (by exact_mod_cast le_top)).comp (contDiff_const.add contDiff_id)
  have h2 : ContDiff ℝ n fun y => G (x₀ + l • y) :=
    (contDiff_dil hG x₀ l).of_le (by exact_mod_cast le_top)
  have h3 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c) (h2.contDiffAt (x := y))
  have h4 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) l h1) y
  have h5 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := G) n x₀ (l • y)
  simp only [smul_eq_mul] at h3
  rw [h3, h4, h5, norm_smul, norm_smul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]

/-- **A slowly varying function in local units**: `g(x₀ + c₀s(x₀)y)/g(x₀)` has bounded derivatives
for `|y| < 2`. -/
theorem sv_dil {s g : Pos d → ℝ} {C : ℕ → ℝ} (hg : SV s C g) {x₀ : Pos d} (hs : 0 < s x₀)
    {c₀ : ℝ} (hc : 0 < c₀)
    (h1 : ∀ x, ‖x - x₀‖ ≤ 2 * c₀ * s x₀ → s x₀ ≤ 2 * s x ∧ g x ≤ 2 * g x₀) (n : ℕ) {y : Pos d}
    (hy : ‖y‖ < 2) : ‖iteratedFDeriv ℝ n (fun y => (g x₀)⁻¹ * g (x₀ + (c₀ * s x₀) • y)) y‖ ≤
      2 * |C n| * (2 * c₀) ^ n := by
  have hl : 0 < c₀ * s x₀ := by positivity
  have hg0 := hg.pos x₀
  set x := x₀ + (c₀ * s x₀) • y with hx
  have h2 : ‖x - x₀‖ ≤ 2 * c₀ * s x₀ := by
    rw [hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith
  obtain ⟨h3, h4⟩ := h1 x h2
  have hsx : 0 < s x := by linarith
  rw [norm_iteratedFDeriv_dil hg.smooth, abs_of_pos (inv_pos.2 hg0), abs_of_pos hl, ← hx]
  calc (g x₀)⁻¹ * ((c₀ * s x₀) ^ n * ‖iteratedFDeriv ℝ n g x‖)
      ≤ (g x₀)⁻¹ * ((c₀ * s x₀) ^ n * (|C n| * (s x)⁻¹ ^ n * (2 * g x₀))) := by
        gcongr
        refine (hg.deriv n x).trans ?_
        have := hg.pos x
        gcongr
        exact le_abs_self _
    _ = 2 * |C n| * (c₀ * s x₀ * (s x)⁻¹) ^ n := by rw [mul_pow (c₀ * s x₀)]; field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
        rw [← div_eq_mul_inv, div_le_iff₀ hsx]
        nlinarith

/-! ## 3. The potential `V` on the torus -/

theorem exists_shift {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Pos d) :
    ∃ a : Fin d → ℤ, x + latticeVec ℓ a ∈ centredCell d ℓ :=
  ((isTiling_centredCell (d := d) hℓ).existsUnique x).exists

section Potential

variable {ℓ r l : ℝ} {V' v : Pos d → ℝ} {x₀ : Pos d}

/-- `V = 0` on the ball `x₀ + l₀B₂`, if `x₀` is far from the support of `V`. -/
theorem pot_far (hr : 1 ≤ r) (hℓ : 8 * r ≤ ℓ) (hp : Geom.Invariant V' (.periodic ℓ))
    (hV : ∀ x ∈ centredCell d ℓ, V' x = v x) (hv : ∀ x, r ≤ ‖x‖ → v x = 0)
    (hx₀ : x₀ ∈ centredCell d ℓ) (h0 : 2 * r + 2 ≤ ‖x₀‖) (hl : 8 * l ≤ 1 + ‖x₀‖) (hl' : 8 * l ≤ ℓ)
    {x : Pos d} (hx : ‖x - x₀‖ < 2 * l) : V' x = 0 := by
  by_contra h
  obtain ⟨a, ha⟩ := exists_shift (d := d) (by linarith : 0 < ℓ) x
  set x' := x + latticeVec ℓ a with hx'
  have h1 : V' x' = V' x := hp a x
  have h2 : ‖x'‖ < r := by
    by_contra h3
    exact h (by rw [← h1, hV _ ha, hv _ (not_lt.1 h3)])
  by_cases ha0 : a = 0
  · have h3 : x' = x := by
      rw [hx', ha0]
      ext i
      simp [latticeVec]
    rw [h3] at h2
    have h4 : ‖x₀‖ ≤ ‖x‖ + ‖x - x₀‖ := by
      have := norm_sub_le x (x - x₀)
      rwa [sub_sub_cancel] at this
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
    have h3 : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    have h4 : x' i = x i + ℓ * a i := by simp [hx', latticeVec]
    have h5 : |x i - x₀ i| ≤ ‖x - x₀‖ := by simpa using PiLp.norm_apply_le (x - x₀) i
    have h6 : |x' i| ≤ ‖x'‖ := by simpa using PiLp.norm_apply_le x' i
    have h7 := hx₀ i
    have h8 : |ℓ * a i| = ℓ * |(a i : ℝ)| := by rw [abs_mul, abs_of_pos (by linarith)]
    have h9 : ℓ ≤ |ℓ * a i| := by rw [h8]; nlinarith
    rw [abs_le] at h5 h6
    rcases le_abs.1 h9 with h9 | h9 <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

/-- `V` is not changed near points `x₀` that are not far from its support. -/
theorem pot_near (hc : BR d (3 * r + 3) ⊆ centredCell d ℓ) (hr : 1 ≤ r)
    (hV : ∀ x ∈ centredCell d ℓ, V' x = v x) (h0 : ‖x₀‖ < 2 * r + 2) (hl : 8 * l ≤ 1 + ‖x₀‖)
    {x : Pos d} (hx : ‖x - x₀‖ < 2 * l) : V' x = v x := by
  refine hV x (hc ?_)
  rw [mem_ball_zero_iff]
  have h4 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
    have := norm_add_le x₀ (x - x₀)
    rwa [add_sub_cancel] at this
  linarith

end Potential

theorem ev_mul_le (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ h : ℝ in 𝓝[>] 0, h * a ≤ b := by
  have h1 : Tendsto (fun h : ℝ => h * a) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h * a) (𝓝 0) (𝓝 (0 * a)) := tendsto_id.mul_const a
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (gt_mem_nhds hb)] with h hh using hh.le

/-- The side of the torus is large. -/
theorem ev_side (hd : 1 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (ε r₀ δ : ℝ) (A : ℕ → ℝ) (r : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → 8 * r ≤ ℓ := by
  filter_upwards [ball_in_Omega hd hρ (|r| + 1), self_mem_nhdsWithin] with h h1 (hh : 0 < h)
    ℓ f j F T
  have h2 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  let x : Pos d := EuclideanSpace.single ⟨0, hd⟩ |r|
  have h3 : ‖x‖ = |r| := by simp [x]
  have h4 := T.inside x (by linarith [h1 x (by rw [mem_ball_zero_iff, h3]; linarith)])
  rw [h3] at h4
  linarith [le_abs_self r]

/-- **The derivatives of `V` in local units**, for all points `x₀` of the torus.  The numbers `D`
depend on the test space and on `A₁`. -/
theorem exists_pert (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (ε r₀ δ : ℝ) (A : ℕ → ℝ) {R : ℝ}
    {m : ℕ} {ψ : Fin m → Pos d → ℝ} (hψ : Test R ψ) (A₁ : ℝ) : ∃ (D₁ : ℝ) (D : ℕ → ℝ), 0 ≤ D₁ ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
      Mix h ℓ f ψ A₁ c V' e φ θ → (∀ x, |V' x| ≤ D₁) ∧ ∀ x₀ ∈ centredCell d ℓ, ∀ l, 0 < l →
        8 * l ≤ 1 + ‖x₀‖ → 8 * l ≤ ℓ → ∀ n y, ‖y‖ < 2 → ‖iteratedFDeriv ℝ n (fun y =>
          ((f x₀ / L0 d) ^ (2 / d : ℝ))⁻¹ * V' (x₀ + l • y)) y‖ ≤ D n := by
  have hd1 : 1 ≤ d := by omega
  set r : ℝ := max R 1 with hrdef
  have hr : 1 ≤ r := le_max_right _ _
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i =>
    (isCompact_closedBall (0 : Pos d) R).of_isClosed_subset (isClosed_tsupport _)
      ((hψ.2 i).trans Metric.ball_subset_closedBall)
  choose Bψ hBψ using fun i =>
    NextOrder.Fourth.R5.exists_CbB_of_hasCompactSupport (hψ.1 i) (hψc i)
  have hBψ0 : ∀ i n, 0 ≤ Bψ i n := fun i n => (hBψ i).nonneg zero_le_one n
  set Dv : ℕ → ℝ := fun n => ∑ i, |A₁| * Bψ i n with hDv
  have hDv0 : ∀ n, 0 ≤ Dv n := fun n => Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (hBψ0 i n)
  -- a lower bound for `W`
  have hpc : Continuous (potential ρ) := by
    unfold potential
    exact (hρ.smooth.continuous.div_const _).rpow_const fun x =>
      .inl (div_pos (hρ.pos x) (Sphere.L0_pos d)).ne'
  have hpp : ∀ x, 0 < potential ρ x := fun x =>
    Real.rpow_pos_of_pos (div_pos (hρ.pos x) (Sphere.L0_pos d)) _
  obtain ⟨x₁, -, hx₁⟩ := (isCompact_closedBall (0 : Pos d) (3 * r + 3)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hpc.continuousOn
  set w : ℝ := (potential ρ x₁)⁻¹ with hw
  have hw0 : 0 ≤ w := (inv_pos.2 (hpp x₁)).le
  refine ⟨Dv 0, fun n => w * ((r + 1) ^ n * Dv n), hDv0 0, ?_⟩
  filter_upwards [ball_in_Omega hd1 hρ (3 * r + 3), ev_side hd1 hρ ε r₀ δ A r,
    self_mem_nhdsWithin] with h h1 h2 (hh : 0 < h) ℓ f j F T c V' e φ θ hM
  have hℓ := h2 ℓ f j F T
  have hℓ0 : 0 < ℓ := by linarith
  have hcell := ball_in_cell T hh h1
  set v : Pos d → ℝ := fun x => ∑ i, c i * ψ i x with hv
  have hvs : ContDiff ℝ ∞ v := ContDiff.sum fun i _ => contDiff_const.mul (hψ.1 i)
  have hv0 : ∀ x, r ≤ ‖x‖ → v x = 0 := fun x hx => Finset.sum_eq_zero fun i _ => by
    have h3 : x ∉ tsupport (ψ i) := fun h => by
      have := (hψ.2 i) h
      rw [mem_ball_zero_iff] at this
      linarith [le_max_left R 1]
    rw [image_eq_zero_of_notMem_tsupport h3, mul_zero]
  have hvD : ∀ n x, ‖iteratedFDeriv ℝ n v x‖ ≤ Dv n := fun n x => by
    have h3 : iteratedFDeriv ℝ n v x = ∑ i, iteratedFDeriv ℝ n (fun x => c i * ψ i x) x := by
      have := iteratedFDeriv_sum_apply (𝕜 := ℝ) (n := n) (x := x) (u := Finset.univ)
        (f := fun i x => c i * ψ i x) fun i _ =>
          ((contDiff_const.mul (hψ.1 i)).of_le (by exact_mod_cast le_top)).contDiffAt
      rw [← this]
      congr 1
      ext z
      simp [hv]
    rw [h3]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (((hBψ i).const_mul (c i)).norm_iteratedFDeriv_le n x).trans ?_
    exact mul_le_mul_of_nonneg_right ((hM.bd i).trans (le_abs_self _)) (hBψ0 i n)
  refine ⟨fun x => ?_, fun x₀ hx₀ l hl hl1 hl2 n y hy => ?_⟩
  · obtain ⟨a, ha⟩ := exists_shift (d := d) hℓ0 x
    have h3 : V' (x + latticeVec ℓ a) = V' x := hM.per a x
    rw [← h3, hM.eq _ ha]
    simpa using hvD 0 (x + latticeVec ℓ a)
  · have hyl : ‖x₀ + l • y - x₀‖ < 2 * l := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]; nlinarith
    have hop : {z : Pos d | ‖z - x₀‖ < 2 * l} ∈ 𝓝 (x₀ + l • y) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hyl
    have hpow : 0 ≤ (r + 1) ^ n := by positivity
    rw [norm_iteratedFDeriv_dil hM.smooth]
    rcases le_or_gt (2 * r + 2) ‖x₀‖ with h0 | h0
    · have h3 : V' =ᶠ[𝓝 (x₀ + l • y)] fun _ => 0 := by
        filter_upwards [hop] with z hz
        exact pot_far hr hℓ hM.per hM.eq hv0 hx₀ h0 hl1 hl2 hz
      rw [iteratedFDeriv_congr h3 n, norm_iteratedFDeriv_zero', mul_zero, mul_zero]
      exact mul_nonneg hw0 (mul_nonneg hpow (hDv0 n))
    · have h3 : V' =ᶠ[𝓝 (x₀ + l • y)] v := by
        filter_upwards [hop] with z hz
        exact pot_near hcell hr hM.eq h0 hl1 hz
      have h5 : x₀ ∈ BR d (3 * r + 3) := by rw [mem_ball_zero_iff]; linarith
      have h6 : f x₀ = ρ x₀ := (T.eq x₀ (h1 x₀ h5)).1
      have h7 : potential ρ x₁ ≤ potential ρ x₀ := hx₁ (Metric.ball_subset_closedBall h5)
      have h8 : |((f x₀ / L0 d) ^ (2 / d : ℝ))⁻¹| ≤ w := by
        rw [h6]
        change |(potential ρ x₀)⁻¹| ≤ w
        rw [abs_of_pos (inv_pos.2 (hpp x₀))]
        exact inv_anti₀ (hpp x₁) h7
      have h9 : |l| ≤ r + 1 := by rw [abs_of_pos hl]; linarith
      rw [iteratedFDeriv_congr h3 n]
      gcongr
      exact hvD n _

/-! ## 4. Powers of the local Planck constant -/

/-- Powers of `1/h` are bounded by powers of `1/k`. -/
theorem rpow_neg_le {h k a : ℝ} {q : ℕ} (hh : 0 < h) (h1 : h ≤ 1) (hk : 0 < k)
    (hk1 : k ≤ h ^ (1 / 5 : ℝ)) (ha : 5 * a ≤ q) : h ^ (-a) ≤ (k ^ q)⁻¹ := by
  rw [Real.rpow_neg hh.le]
  refine inv_anti₀ (by positivity) ?_
  calc k ^ q ≤ (h ^ (1 / 5 : ℝ)) ^ q := by gcongr
    _ = h ^ ((q : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
    _ ≤ h ^ a := Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)

/-! ## 5. The setting of Lemma 4 -/

theorem jb_le (x : Pos d) : jb x ≤ 1 + ‖x‖ := by
  rw [jb, Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg x]

/-- **The setting of Lemma 4 at every point of the torus.** The numbers `c₀`, `G` and `q` do not
depend on the test space; `B' 1 = B 1`. -/
theorem exists_unit (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (ε r₀ : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A : ℕ → ℝ, ∃ (c₀ G : ℝ) (q : ℕ), 0 < c₀ ∧
    ∀ (B : ℕ → ℝ) (K : ℝ), G ≤ B 1 → 6 ≤ K ^ 2 →
    ∀ (R : ℝ) (m : ℕ) (ψ : Fin m → Pos d → ℝ) (A₁ : ℝ), Test R ψ →
    ∃ B' : ℕ → ℝ, (∀ n, B n ≤ B' n) ∧ B' 1 = B 1 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F,
      Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ, Mix h ℓ f ψ A₁ c V' e φ θ →
      ∀ x₀ ∈ centredCell d ℓ, ∀ l W₀ k : ℝ, l = len c₀ δ f j x₀ →
        W₀ = (f x₀ / L0 d) ^ (2 / d : ℝ) → k = h / (√W₀ * l) → k ≤ h ^ (1 / 5 : ℝ) ∧
        LocalAt B' K (1 / 8) q (ℓ / l) k 0 (fun y => pot d f h V' (x₀ + l • y) / W₀)
          (fun y => 1 + cut2 y * (pot d f h V' (x₀ + l • y) / W₀ - 1)) (fun i => e i / W₀)
          (fun i y => ((l ^ (d / 2 : ℝ) : ℝ) : ℂ) * φ i (x₀ + l • y)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ₀, hδ₀, hsc⟩ := TorusD.scales hd ρ ε r₀
  refine ⟨δ₀, hδ₀, fun δ hδ hle A => ?_⟩
  obtain ⟨Cs, hsv⟩ := TorusD.sv' hd1 ρ ε r₀ hδ A
  obtain ⟨Cl, hCl, hsc⟩ := hsc δ hδ hle A
  obtain ⟨c₁, hc₁, hball⟩ := SV.exists_ball (d := d) Cs Cs
  obtain ⟨Bc, hBc⟩ := exists_cbB_cut2 d
  set a : ℝ := |A 0| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set c₀ : ℝ := min (c₁ / 2) (1 / (8 * Cl * (Cl + a))) with hc₀def
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have h2c : 2 * c₀ ≤ c₁ := by linarith [min_le_left (c₁ / 2) (1 / (8 * Cl * (Cl + a)))]
  have hc8 : c₀ * (8 * Cl * (Cl + a)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right (c₁ / 2) (1 / (8 * Cl * (Cl + a))))
  set D₀ : ℕ → ℝ := fun n => 2 * |Cs n| * (2 * c₀) ^ n + 1 with hD₀
  refine ⟨c₀, |cutB Bc D₀ 1| + 1, ⌈5 * (a + Cl + 1)⌉₊, hc₀, ?_⟩
  have hq := Nat.le_ceil (5 * (a + Cl + 1))
  set q := ⌈5 * (a + Cl + 1)⌉₊
  intro B K hG hK R m ψ A₁ hψ
  obtain ⟨D₁, D, hD₁, hpert⟩ := exists_pert hd hρ ε r₀ δ A hψ A₁
  refine ⟨fun n => if n = 1 then B 1 else max (B n) (1 + |cutB Bc D₀ n| + |cutB Bc D n|),
    fun n => ?_, by simp, ?_⟩
  · by_cases hn : n = 1
    · simp [hn]
    · simp [hn]
  filter_upwards [hsc c₀ hc₀, hpert, ev_mul_le |cutB Bc D 1| one_pos,
    ev_mul_le (D 0) (by norm_num : (0 : ℝ) < 1 / 4), ev_mul_le D₁ one_pos,
    ev_mul_le (Cl + 1) one_pos, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)]
    with h h1 h2 e1 e2 e3 e4 (hh : 0 < h) hh1 ℓ f j F T c V' e φ θ hM x₀ hx₀ l W₀ k hl hW₀ hk
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h1 ℓ f j T.toTorusD x₀
  obtain ⟨g1, g2⟩ := h2 ℓ f j F T c V' e φ θ hM
  obtain ⟨S1, -, -, -, S5, -⟩ := hsv h ℓ f j T.toTorusD
  rw [← hl] at b1 b2 b6
  rw [← hW₀] at b4 b5 b6
  rw [← hk] at b6
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le one_pos T.side
  have hl0 : 0 < l := lt_of_lt_of_le (Real.rpow_pos_of_pos hh _) b1
  have hW0 : 0 < W₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hh _) b4
  have hk0 : 0 < k := by rw [hk]; have := Real.sqrt_pos.2 hW0; positivity
  have hj0 := (T.pos x₀).2
  refine ⟨b6, ?_⟩
  -- the size of `l`
  have hl8 : 8 * l ≤ ℓ := by
    calc 8 * l ≤ 8 * (Cl * c₀ * (Cl * ℓ)) := by
          have := mul_le_mul_of_nonneg_left b3 (mul_pos hCl hc₀).le
          linarith
      _ = c₀ * (8 * Cl * Cl) * ℓ := by ring
      _ ≤ c₀ * (8 * Cl * (Cl + a)) * ℓ := by gcongr; linarith
      _ ≤ 1 * ℓ := by gcongr
      _ = ℓ := one_mul _
  have hl8' : 8 * l ≤ 1 + ‖x₀‖ := by
    have h3 : j x₀ ≤ a * (1 + ‖x₀‖) := by
      refine (T.j_comp x₀ hx₀).2.trans ?_
      have := (jb_pos x₀).le
      exact mul_le_mul (le_abs_self _) (jb_le x₀) this ha0
    calc 8 * l ≤ 8 * (Cl * c₀ * (a * (1 + ‖x₀‖))) := by
          have := mul_le_mul_of_nonneg_left h3 (mul_pos hCl hc₀).le
          linarith
      _ = c₀ * (8 * Cl * a) * (1 + ‖x₀‖) := by ring
      _ ≤ c₀ * (8 * Cl * (Cl + a)) * (1 + ‖x₀‖) := by gcongr; linarith
      _ ≤ 1 * (1 + ‖x₀‖) := by gcongr
      _ = _ := one_mul _
  -- the two parts of the potential
  set W : Pos d → ℝ := fun x => (f x / L0 d) ^ (2 / d : ℝ) with hW
  set s : Pos d → ℝ := fun x => j x * Mt f j x ^ δ with hs
  have hls : l = c₀ * s x₀ := by rw [hl, len, hs]; ring
  have hWx : W x₀ = W₀ := hW₀.symm
  have hs0 : 0 < s x₀ := S1.pos x₀
  have hnear : ∀ x, ‖x - x₀‖ ≤ 2 * c₀ * s x₀ → s x₀ ≤ 2 * s x ∧ W x ≤ 2 * W x₀ ∧
      W x₀ ≤ 2 * W x := fun x hx => by
    have h3 : ‖x - x₀‖ ≤ c₁ * s x₀ := hx.trans (by gcongr)
    exact ⟨(hball s s S1 S1 x₀ x h3).2, (hball s W S1 S5 x₀ x h3)⟩
  set u₀ : Pos d → ℝ := fun y => W₀⁻¹ * W (x₀ + l • y) with hu₀
  set p : Pos d → ℝ := fun y => W₀⁻¹ * V' (x₀ + l • y) with hp
  have hu₀s : ContDiff ℝ ∞ u₀ := contDiff_const.mul (contDiff_dil S5.smooth x₀ l)
  have hps : ContDiff ℝ ∞ p := contDiff_const.mul (contDiff_dil hM.smooth x₀ l)
  have hu₀D : ∀ n y, ‖y‖ < 2 → ‖iteratedFDeriv ℝ n u₀ y‖ ≤ 2 * |Cs n| * (2 * c₀) ^ n := by
    intro n y hy
    have := sv_dil S5 hs0 hc₀ (fun x hx => ⟨(hnear x hx).1, (hnear x hx).2.1⟩) n hy
    rw [← hls, hWx] at this
    exact this
  have hu₀D' : ∀ n y, ‖y‖ < 2 → ‖iteratedFDeriv ℝ n (fun y => u₀ y - 1) y‖ ≤ D₀ n := by
    intro n y hy
    have h3 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (x := y) (f := u₀)
      (g := fun _ : Pos d => (1 : ℝ)) (hu₀s.of_le (by exact_mod_cast le_top)).contDiffAt
      contDiffAt_const
    have h4 : ‖iteratedFDeriv ℝ n (fun _ : Pos d => (1 : ℝ)) y‖ ≤ 1 := by
      refine ((CbB.const (d := d) 1 1).norm_iteratedFDeriv_le n y).trans ?_
      split_ifs <;> simp
    change ‖iteratedFDeriv ℝ n (u₀ - fun _ => 1) y‖ ≤ _
    rw [h3]
    exact (norm_sub_le _ _).trans (add_le_add (hu₀D n y hy) h4)
  have hpD : ∀ n y, ‖y‖ < 2 → ‖iteratedFDeriv ℝ n p y‖ ≤ D n := fun n y hy => by
    have := g2 x₀ hx₀ l hl0 hl8' hl8 n y hy
    rw [← hW₀] at this
    exact this
  have hsplit : ∀ y, pot d f h V' (x₀ + l • y) / W₀ = u₀ y + h * p y := fun y => by
    rw [pot, hu₀, hp, hW]; field_simp
  have hmid : ∀ y : Pos d, ‖y‖ < 2 → 1 / 2 ≤ u₀ y ∧ u₀ y ≤ 2 ∧ |h * p y| ≤ 1 / 4 := by
    intro y hy
    have h3 : ‖x₀ + l • y - x₀‖ ≤ 2 * c₀ * s x₀ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le, hls]
      nlinarith
    obtain ⟨-, h4, h5⟩ := hnear _ h3
    rw [hWx] at h4 h5
    refine ⟨?_, ?_, ?_⟩
    · rw [hu₀]
      simp only
      rw [← div_eq_inv_mul, le_div_iff₀ hW0]; linarith
    · rw [hu₀]
      simp only
      rw [← div_eq_inv_mul, div_le_iff₀ hW0]; linarith
    · have h6 := hpD 0 y hy
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h6
      rw [abs_mul, abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_left h6 hh.le).trans e2
  have hrange : ∀ y, 1 / 4 ≤ 1 + cut2 y * (pot d f h V' (x₀ + l • y) / W₀ - 1) ∧
      1 + cut2 y * (pot d f h V' (x₀ + l • y) / W₀ - 1) ≤ 4 := by
    intro y
    rcases lt_or_ge ‖y‖ 2 with hy | hy
    · obtain ⟨h3, h4, h5⟩ := hmid y hy
      obtain ⟨h6, h7⟩ := cut2_mem y
      rw [abs_le] at h5
      rw [hsplit]
      constructor <;> nlinarith [h5.1, h5.2]
    · rw [cut2_zero (by linarith)]; norm_num
  have hpots : ContDiff ℝ ∞ (pot d f h V') := S5.smooth.add (contDiff_const.mul hM.smooth)
  have hpotp : Geom.Invariant (pot d f h V') (.periodic ℓ) := fun a x => by
    simp only [pot, T.f_per a x, hM.per a x]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hl0]; linarith
  · refine le_trans ?_ (rpow_neg_le (a := a + Cl) hh hh1.le hk0 b6 (by linarith))
    have h3 : ℓ ≤ h ^ (-a) := T.side_le.trans
      (Real.rpow_le_rpow_of_exponent_ge hh hh1.le (neg_le_neg (le_abs_self _)))
    calc ℓ / l ≤ h ^ (-a) / h ^ Cl := by gcongr
      _ = h ^ (-(a + Cl)) := by rw [← Real.rpow_sub hh]; congr 1; ring
  · exact (contDiff_dil hpots x₀ l).div_const _
  · intro a y
    have h3 : x₀ + l • (y + latticeVec (ℓ / l) a) = (x₀ + l • y) + latticeVec ℓ a := by
      ext i
      simp only [latticeVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    simp only [h3, hpotp a _]
  · intro y
    refine le_trans ?_ (rpow_neg_le (a := Cl + 1) hh hh1.le hk0 b6 (by linarith))
    have h3 : pot d f h V' (x₀ + l • y) ≤ Cl + 1 := by
      have h4 := (h1 ℓ f j T.toTorusD (x₀ + l • y)).2.2.2.2.1
      have h5 : h * V' (x₀ + l • y) ≤ h * D₁ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (g1 _)) hh.le
      rw [pot]
      linarith
    calc pot d f h V' (x₀ + l • y) / W₀ ≤ (Cl + 1) / h ^ Cl := by gcongr
      _ ≤ h⁻¹ / h ^ Cl := by
          gcongr
          rw [← one_div, le_div_iff₀ hh]; linarith
      _ = h ^ (-(Cl + 1)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_sub hh]; congr 1; ring
  · have h3 := (CbB.const (d := d) 1 1).add zero_le_one ((cbB_cut_mul hBc
      (hu₀s.sub contDiff_const) hu₀D').add zero_le_one ((cbB_cut_mul hBc hps hpD).const_mul h))
    have h4 : (fun y => 1 + cut2 y * (pot d f h V' (x₀ + l • y) / W₀ - 1)) = fun y =>
        1 + (cut2 y * (u₀ y - 1) + h * (cut2 y * p y)) := by
      funext y; rw [hsplit]; ring
    rw [h4]
    refine h3.mono fun n => ?_
    have h5 : |h| * cutB Bc D n ≤ h * |cutB Bc D n| := by
      rw [abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hh.le
    have h6 := le_abs_self (cutB Bc D₀ n)
    by_cases hn : n = 1
    · subst hn
      simp only [one_ne_zero, ite_false, ite_true, zero_add]
      linarith
    · simp only [hn, ite_false]
      refine le_trans ?_ (le_max_right _ _)
      have h7 : h * |cutB Bc D n| ≤ 1 * |cutB Bc D n| := by gcongr
      have h8 : (if n = 0 then |(1 : ℝ)| else 0) ≤ 1 := by split_ifs <;> simp
      linarith
  · exact fun y => by linarith [(hrange y).1]
  · exact fun y => by linarith [(hrange y).2]
  · exact fun y => by linarith [(hrange y).1]
  · exact fun y => by linarith [(hrange y).2]
  · intro y hy
    rw [sub_zero] at hy
    rw [cut2_one hy]; ring
  · rw [hk]
    exact hM.eig.dilate hℓ0 hl0 hW0 x₀

end NextOrder.OneTheorem.Upper.B6
