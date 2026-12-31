import Results.Wall.Defs

/-! Package A32: a linear equation with holomorphic coefficients.  The solution is the sum of the
Picard terms `u₀ = x₀`, `u_{m+1}' = B u_m`, `u_{m+1}(0) = 0`; a real approximate solution is close
to it by Gronwall. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate Nat

noncomputable section

namespace Results.Wall

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- One Picard step: a holomorphic `g` with `g 0 = 0` and `g' = B f` on the disc. -/
private theorem holo_step {r₁ : ℝ} {B : ℂ → X →L[ℂ] X}
    (hB : DifferentiableOn ℂ B (Metric.ball 0 r₁)) {f : ℂ → X}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r₁)) :
    ∃ g : ℂ → X, g 0 = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r₁, HasDerivAt g (B z (f z)) z :=
  (hB.clm_apply hf).isExactOn_ball.with_val_at 0 0

omit [CompleteSpace X] in
/-- The factorial bound passes from one Picard term to the next. -/
private theorem holo_step_bound {β r₁ M : ℝ} {m : ℕ} {B : ℂ → X →L[ℂ] X}
    (hBb : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖B t‖ ≤ β) {f g : ℂ → X} (hg0 : g 0 = 0)
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) r₁, HasDerivAt g (B z (f z)) z)
    (hfb : ∀ z ∈ Metric.ball (0 : ℂ) r₁, ‖f z‖ ≤ M * ((β * ‖z‖) ^ m / m !))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₁) :
    ‖g z‖ ≤ M * ((β * ‖z‖) ^ (m + 1) / (m + 1)!) := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.ball (0 : ℂ) r₁ := by
    intro s hs
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g ((s : ℂ) * z))
      (z • B ((s : ℂ) * z) (f ((s : ℂ) * z))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).mul_const z
    exact (hg _ (hmem s hs)).scomp s h1
  have hbd : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => M * ((β * ‖z‖) ^ (m + 1) / (m + 1)!) * s ^ (m + 1))
      (M * ((β * ‖z‖) ^ (m + 1) / m !) * s ^ m) s := by
    intro s
    refine ((hasDerivAt_pow (m + 1) s).const_mul _).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s : ℝ => g ((s : ℂ) * z)) (a := 0) (b := 1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [hg0]) hbd (fun s hs => by
      have hs' := Set.Ico_subset_Icc_self hs
      have h1 := hfb _ (hmem s hs')
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at h1
      calc ‖z • B ((s : ℂ) * z) (f ((s : ℂ) * z))‖
          ≤ ‖z‖ * (β * (M * ((β * (s * ‖z‖)) ^ m / m !))) := by
            rw [norm_smul]
            gcongr
            exact (B _).le_of_opNorm_le_of_le (hBb _ (hmem s hs')) h1
        _ = M * ((β * ‖z‖) ^ (m + 1) / m !) * s ^ m := by ring)
    (Set.right_mem_Icc.2 zero_le_one)
  simpa using key

/-- The holomorphic solution of `Ψ' = B Ψ`, `Ψ 0 = x₀`, with its bound. -/
private theorem holo_sol {β r₁ : ℝ} (hβ : 0 ≤ β) (hr : 0 < r₁) {B : ℂ → X →L[ℂ] X}
    (hB : DifferentiableOn ℂ B (Metric.ball 0 r₁))
    (hBb : ∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖B t‖ ≤ β) (x₀ : X) :
    ∃ Ψ : ℂ → X, DifferentiableOn ℂ Ψ (Metric.ball 0 r₁) ∧ Ψ 0 = x₀ ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r₁, ‖Ψ z‖ ≤ Real.exp (β * r₁) * ‖x₀‖) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r₁, HasDerivAt Ψ (B z (Ψ z)) z := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := Metric.mem_ball_self hr
  have step : ∀ f : {f : ℂ → X // DifferentiableOn ℂ f (Metric.ball 0 r₁)},
      ∃ g : {g : ℂ → X // DifferentiableOn ℂ g (Metric.ball 0 r₁)},
        g.1 0 = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r₁, HasDerivAt g.1 (B z (f.1 z)) z := by
    intro f
    obtain ⟨g, hg0, hg⟩ := holo_step hB f.2
    exact ⟨⟨g, fun z hz => (hg z hz).differentiableAt.differentiableWithinAt⟩, hg0, hg⟩
  choose next hnext0 hnext using step
  let v : ℕ → {f : ℂ → X // DifferentiableOn ℂ f (Metric.ball 0 r₁)} :=
    fun m => Nat.rec ⟨fun _ => x₀, differentiableOn_const x₀⟩ (fun _ f => next f) m
  set u : ℕ → ℂ → X := fun m => (v m).1 with hu
  have hud : ∀ m, DifferentiableOn ℂ (u m) (Metric.ball 0 r₁) := fun m => (v m).2
  have hu00 : u 0 = fun _ => x₀ := rfl
  have hus0 : ∀ m, u (m + 1) 0 = 0 := fun m => hnext0 (v m)
  have hus : ∀ m, ∀ z ∈ Metric.ball (0 : ℂ) r₁, HasDerivAt (u (m + 1)) (B z (u m z)) z :=
    fun m => hnext (v m)
  have hub : ∀ m, ∀ z ∈ Metric.ball (0 : ℂ) r₁, ‖u m z‖ ≤ ‖x₀‖ * ((β * ‖z‖) ^ m / m !) := by
    intro m
    induction m with
    | zero => intro z _; simp [hu00]
    | succ m ih => exact fun z hz => holo_step_bound hBb (hus0 m) (hus m) ih hz
  set w : ℕ → ℝ := fun m => ‖x₀‖ * ((β * r₁) ^ m / m !)
  have hw : Summable w := (Real.summable_pow_div_factorial (β * r₁)).mul_left _
  have huw : ∀ m, ∀ z ∈ Metric.ball (0 : ℂ) r₁, ‖u m z‖ ≤ w m := by
    intro m z hz
    refine (hub m z hz).trans ?_
    rw [mem_ball_zero_iff] at hz
    simp only [w]
    gcongr
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) r₁, Summable fun m => u m z :=
    fun z hz => Summable.of_norm_bounded hw fun m => huw m z hz
  have hΨd : DifferentiableOn ℂ (fun z => ∑' m, u m z) (Metric.ball 0 r₁) :=
    Complex.differentiableOn_tsum_of_summable_norm hw hud Metric.isOpen_ball huw
  refine ⟨fun z => ∑' m, u m z, hΨd, ?_, ?_, ?_⟩
  · change ∑' m, u m 0 = x₀
    rw [tsum_eq_single 0]
    · rfl
    · intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact hus0 k
  · intro z hz
    have hexp : HasSum w (‖x₀‖ * Real.exp (β * r₁)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (β * r₁)).mul_left _
    rw [mul_comm]
    exact tsum_of_norm_bounded hexp fun m => huw m z hz
  · intro z hz
    have hd := Complex.hasSum_deriv_of_summable_norm hw hud Metric.isOpen_ball huw hz
    have h1 : HasSum (fun m => deriv (u (m + 1)) z) (B z (∑' m, u m z)) := by
      have : (fun m => deriv (u (m + 1)) z) = fun m => B z (u m z) :=
        funext fun m => (hus m z hz).deriv
      rw [this]
      exact (B z).hasSum (hsum z hz).hasSum
    have h2 := (hasSum_nat_add_iff (f := fun m => deriv (u m) z) 1).1 h1
    have h3 : deriv (u 0) z = 0 := by rw [hu00]; exact deriv_const z x₀
    rw [Finset.sum_range_one, h3, add_zero] at h2
    rw [← hd.unique h2]
    exact (hΨd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt

omit [CompleteSpace X] in
/-- Gronwall from zero initial value, to the right of `0`. -/
private theorem holo_gronwall {β ε a : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (ha : 0 ≤ a) {f f' : ℝ → X}
    (h0 : f 0 = 0) (hf : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) a, ‖f' x‖ ≤ β * ‖f x‖ + ε) :
    ‖f a‖ ≤ Real.exp (β * a) * (ε * a) := by
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := β)
    (ε := ε) (a := 0) (b := a) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simp [h0])
    (fun x hx => hb x (Set.Ico_subset_Icc_self hx)) a (Set.right_mem_Icc.2 ha)
  rw [sub_zero] at key
  refine key.trans ?_
  unfold gronwallBound
  split_ifs with h
  · simp [h]
  · have hpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm h)
    have h1 : Real.exp (β * a) - 1 ≤ β * a * Real.exp (β * a) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(β * a)))
        (Real.exp_nonneg (β * a))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    rw [zero_mul, zero_add]
    calc ε / β * (Real.exp (β * a) - 1) ≤ ε / β * (β * a * Real.exp (β * a)) := by
          gcongr
      _ = Real.exp (β * a) * (ε * a) := by field_simp

/-- A linear equation with holomorphic coefficients: an approximate real solution is close to a
bounded holomorphic function. -/
theorem holo_ode (β r₁ : ℝ) (hβ : 0 ≤ β) (hr : 0 < r₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (B : ℂ → X →L[ℂ] X)
      (ψ e : ℝ → X) (ε : ℝ), DifferentiableOn ℂ B (Metric.ball 0 r₁) →
      (∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖B t‖ ≤ β) →
      (∀ t : ℝ, |t| < r₁ → HasDerivAt ψ (B t (ψ t) + e t) t) → (∀ t : ℝ, |t| < r₁ → ‖e t‖ ≤ ε) →
        ∃ Ψ : ℂ → X, DifferentiableOn ℂ Ψ (Metric.ball 0 r₁) ∧
          (∀ t ∈ Metric.ball (0 : ℂ) r₁, ‖Ψ t‖ ≤ C * ‖ψ 0‖) ∧
          ∀ t : ℝ, |t| < r₁ → ‖ψ t - Ψ t‖ ≤ C * ε := by
  refine ⟨Real.exp (β * r₁) * max 1 r₁, by positivity, ?_⟩
  intro X _ _ _ B ψ e ε hB hBb hψ he
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0 (by simpa using hr))
  obtain ⟨Ψ, hΨd, hΨ0, hΨb, hΨ'⟩ := holo_sol hβ hr hB hBb (ψ 0)
  refine ⟨Ψ, hΨd, fun t ht => (hΨb t ht).trans ?_, fun t ht => ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.exp_nonneg _) (le_max_left _ _)) (norm_nonneg _)
  have hmem : ∀ s : ℝ, |s| < r₁ → (s : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
    intro s hs
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  set f : ℝ → X := fun s => ψ s - Ψ s with hfdef
  have hf0 : f 0 = 0 := by simp [hfdef, hΨ0]
  have hf : ∀ s : ℝ, |s| < r₁ → HasDerivAt f (B s (f s) + e s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => Ψ s) (B s (Ψ s)) s := by
      have := (hΨ' _ (hmem s hs)).scomp s (hasDerivAt_id s).ofReal_comp
      rwa [Complex.ofReal_one, one_smul] at this
    refine ((hψ s hs).sub h1).congr_deriv ?_
    simp only [hfdef, map_sub]
    abel
  have hfb : ∀ s : ℝ, |s| < r₁ → ‖B s (f s) + e s‖ ≤ β * ‖f s‖ + ε := fun s hs =>
    (norm_add_le _ _).trans
      (add_le_add ((B s).le_of_opNorm_le (hBb _ (hmem s hs)) _) (he s hs))
  have hfinal : Real.exp (β * |t|) * (ε * |t|) ≤ Real.exp (β * r₁) * max 1 r₁ * ε := by
    rw [mul_assoc, mul_comm (max 1 r₁)]
    gcongr
    exact ht.le.trans (le_max_right _ _)
  refine le_trans ?_ hfinal
  change ‖f t‖ ≤ _
  have habs : ∀ x ∈ Set.Icc (0 : ℝ) |t|, |x| < r₁ := fun x hx => by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans_lt ht
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at habs ⊢
    exact holo_gronwall hβ hε h hf0 (fun x hx => hf x (habs x hx)) (fun x hx => hfb x (habs x hx))
  · have hneg : ∀ x ∈ Set.Icc (0 : ℝ) |t|, |(-x)| < r₁ := fun x hx => by
      rw [abs_neg]; exact habs x hx
    have key := holo_gronwall (f := fun s => f (-s))
      (f' := fun s => -(B ((-s : ℝ) : ℂ) (f (-s)) + e (-s))) hβ hε (abs_nonneg t)
      (by simpa using hf0)
      (fun x hx => ((hf (-x) (hneg x hx)).scomp x (hasDerivAt_neg x)).congr_deriv
        (neg_one_smul ℝ _))
      (fun x hx => by
        rw [norm_neg]
        exact hfb (-x) (hneg x hx))
    have ht' : -|t| = t := by rw [abs_of_nonpos h, neg_neg]
    rwa [ht'] at key

end Results.Wall
