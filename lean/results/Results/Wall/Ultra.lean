import Results.Wall.Ultra.Motion
import Results.Wall.Ultra.Tests
import Results.Wall.Ultra.Limit

/-! Package A51 "Ultra": the limit amplitude.

* `Ultra/Basic.lean`: the cut-off `1_J f`; the vectors `(out_J two(f,g) Ψ_a)_a`.
* `Ultra/Motion.lean`: the local translations of Section 12 and what they do to orbitals.
* `Ultra/Tests.lean`: the failure of one test, at finite `k`.
* `Ultra/Limit.lean`: consequences of the properties of the limit map. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace UltraAux

/-- Supports in a larger set. -/
lemma suppIn_mono {U V : Set E3} (h : U ⊆ V) {f : Orbital} (hf : SuppIn U f) : SuppIn V f := by
  filter_upwards [hf] with x hx h1
  exact hx fun h2 => h1 (h h2)

/-- Smooth orbitals are supported where their function is. -/
lemma suppIn_smooth {U : Set E3} {f : Orbital} (hf : SmoothIn U f) : SuppIn U f := by
  obtain ⟨f', _, _, hs, he⟩ := hf
  filter_upwards [he] with x hx h
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport fun h' => h (hs h')

/-- The support of a translate. -/
lemma suppIn_shift {f : Orbital} {z p : E3} {r R : ℝ} (hf : SuppIn (Metric.ball z r) f)
    (h : ‖z‖ + ‖p‖ + r ≤ R) : SuppIn (Metric.ball 0 R) (shiftOrb p f) := by
  have hq := (measurePreserving_sub_right volume p).quasiMeasurePreserving
  filter_upwards [shiftOrb_ae p f, hq.ae hf] with x h1 h2 h3
  rw [h1]
  refine h2 fun h4 => h3 ?_
  rw [mem_ball_iff_norm] at h4
  rw [mem_ball_zero_iff]
  have h5 : x = (x - p - z) + z + p := by abel
  calc ‖x‖ = ‖(x - p - z) + z + p‖ := congrArg _ h5
    _ ≤ ‖x - p - z‖ + ‖z‖ + ‖p‖ := norm_add₃_le
    _ < R := by linarith

/-- The window lies in the cell. -/
lemma win_sub_K (P : Par) : win P.ρ 0 ⊆ P.K :=
  (Metric.ball_subset_ball (by have := P.ρ0; linarith : 4 * P.ρ ≤ 10 * P.ρ)).trans P.ball

/-- The support of the displacement lies in the window. -/
lemma closedBall_sub_win (P : Par) {z : E3} {σ : ℝ} (hz : ‖z‖ ≤ 3 * P.ρ) (hσ : σ ≤ P.ρ) :
    Metric.closedBall z (3 * σ / 4) ⊆ win P.ρ 0 := by
  intro y hy
  rw [mem_closedBall_iff_norm] at hy
  have h := norm_le_norm_sub_add y z
  have := P.ρ0
  change y ∈ Metric.ball (0 : E3) (4 * P.ρ)
  rw [mem_ball_zero_iff]
  linarith

/-- No nucleus is near the displacement. -/
lemma far_nuc {P : Par} (S : Sit P) {z : E3} {σ : ℝ} (hz : ‖z‖ ≤ 3 * P.ρ) (hσ : σ ≤ P.ρ)
    (m : Fin S.mol.M) : 3 * σ / 4 ≤ ‖S.mol.pos m - z‖ := by
  have h1 := S.free m
  have h2 := norm_le_norm_sub_add (S.mol.pos m) z
  have := P.ρ0
  linarith

/-- The window is measurable. -/
lemma meas_win (ρ : ℝ) : MeasurableSet (win ρ 0) := measurableSet_ball

/-- The vectors `u(f,g)` at finite `k`. -/
def xs {P : Par} (S : ℕ → Sit P) (f g : Orbital) (k : ℕ) :
    PiLp 2 (fun _ : Fin (S k).r => Sec (S k).n) :=
  vec (win P.ρ 0) (cut (meas_win P.ρ) f)
    (cut (meas_win P.ρ) g) (st (S k))

/-- The vectors at finite `k` are bounded. -/
lemma norm_xs_le {P : Par} (S : ℕ → Sit P) (f g : Orbital) (k : ℕ) :
    ‖xs S f g k‖ ≤ ‖f‖ * ‖g‖ := by
  have h := norm_vec_le (J := win P.ρ 0) measurableSet_ball
    (cut (meas_win P.ρ) f) (cut (meas_win P.ρ) g)
    (st (S k)) zero_le_one (sum_norm_toL2 (S k)).le
  rw [mul_one] at h
  exact h.trans (mul_le_mul (norm_cut_le _ _) (norm_cut_le _ _) (norm_nonneg _) (norm_nonneg _))

/-- The vectors form a bounded sequence. -/
lemma bdd_xs {P : Par} (S : ℕ → Sit P) (f g : Orbital) : Bdd (xs S f g) :=
  ⟨_, norm_xs_le S f g⟩

/-- For orbitals supported in the window there is no cut-off. -/
lemma xs_of_supp {P : Par} (S : ℕ → Sit P) {f g : Orbital} (hf : SuppIn (win P.ρ 0) f)
    (hg : SuppIn (win P.ρ 0) g) (k : ℕ) : xs S f g k = vec (win P.ρ 0) f g (st (S k)) := by
  unfold xs
  rw [cut_of_suppIn _ hf, cut_of_suppIn _ hg]

/-- Antilinearity in `f`. -/
lemma xs_left {P : Par} (S : ℕ → Sit P) (c : ℂ) (f f' g : Orbital) :
    xs S (c • f + f') g = (starRingEnd ℂ c) • xs S f g + xs S f' g := by
  funext k
  simp only [xs, cut_add, cut_smul, vec_left, Pi.add_apply, Pi.smul_apply]

/-- Antilinearity in `g`. -/
lemma xs_right {P : Par} (S : ℕ → Sit P) (c : ℂ) (f g g' : Orbital) :
    xs S f (c • g + g') = (starRingEnd ℂ c) • xs S f g + xs S f g' := by
  funext k
  simp only [xs, cut_add, cut_smul, vec_right, Pi.add_apply, Pi.smul_apply]

/-- Antisymmetry. -/
lemma xs_anti {P : Par} (S : ℕ → Sit P) (f g : Orbital) : xs S f g = (-1 : ℂ) • xs S g f := by
  funext k
  exact vec_anti _ _ _ _

section Lim

variable {P : Par} {𝒰 : Ultrafilter ℕ} {S : ℕ → Sit P} {𝒦 : Type} [NormedAddCommGroup 𝒦]
  [InnerProductSpace ℂ 𝒦] {cl : (∀ k, PiLp 2 (fun _ : Fin (S k).r => Sec (S k).n)) → 𝒦}

/-- The limit amplitude as a bounded sesquilinear map. -/
def limU (h : IsLim 𝒰 cl) : Orbital →L⋆[ℂ] Orbital →L⋆[ℂ] 𝒦 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (fun f g => cl (xs S f g))
      (fun f f' g => by
        have e := xs_left S 1 f f' g
        rw [one_smul, map_one, one_smul] at e
        rw [e, h.add (bdd_xs S f g) (bdd_xs S f' g)])
      (fun c f g => by
        have e := xs_left S c f 0 g
        have e0 : xs S 0 g = 0 := by
          have e1 := xs_left S 1 0 0 g
          rw [one_smul, add_zero, map_one, one_smul] at e1
          exact left_eq_add.1 e1
        rw [add_zero, e0, add_zero] at e
        rw [e, h.smul (bdd_xs S f g)])
      (fun f g g' => by
        have e := xs_right S 1 f g g'
        rw [one_smul, map_one, one_smul] at e
        rw [e, h.add (bdd_xs S f g) (bdd_xs S f g')])
      (fun c f g => by
        have e := xs_right S c f g 0
        have e0 : xs S f 0 = 0 := by
          have e1 := xs_right S 1 f 0 0
          rw [one_smul, add_zero, map_one, one_smul] at e1
          exact left_eq_add.1 e1
        rw [add_zero, e0, add_zero] at e
        rw [e, h.smul (bdd_xs S f g)]))
    1 (fun f g => by
      rw [one_mul]
      exact h.norm_le (norm_xs_le S f g))

/-- The value of `limU`. -/
lemma limU_apply (h : IsLim 𝒰 cl) (f g : Orbital) : limU h f g = cl (xs S f g) := rfl

/-- The bound of `limU`. -/
lemma norm_limU (h : IsLim 𝒰 cl) (f g : Orbital) : ‖limU h f g‖ ≤ ‖f‖ * ‖g‖ :=
  h.norm_le (norm_xs_le S f g)

/-- `limU` is antisymmetric. -/
lemma limU_anti (h : IsLim 𝒰 cl) (f g : Orbital) : limU h f g = -limU h g f := by
  rw [limU_apply, limU_apply, xs_anti, h.smul (bdd_xs S g f), neg_one_smul]

/-- `limU` is continuous. -/
lemma tendsto_limU (h : IsLim 𝒰 cl) {a a' : ℕ → Orbital} {f g : Orbital}
    (ha : Tendsto a atTop (𝓝 f)) (ha' : Tendsto a' atTop (𝓝 g)) :
    Tendsto (fun n => limU h (a n) (a' n)) atTop (𝓝 (limU h f g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 ha
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1 ha'
  have h3 : Tendsto (fun n => ‖a n - f‖ * ‖a' n‖ + ‖f‖ * ‖a' n - g‖) atTop
      (𝓝 (0 * ‖g‖ + ‖f‖ * 0)) := (h1.mul ha'.norm).add (h2.const_mul _)
  rw [zero_mul, mul_zero, add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
  have e : limU h (a n) (a' n) - limU h f g
      = limU h (a n - f) (a' n) + limU h f (a' n - g) := by
    rw [map_sub (limU h), sub_apply, map_sub (limU h f)]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_limU h _ _) (norm_limU h _ _))

/-- (12.1): no filter works in the limit. -/
lemma nofilter (h : IsLim 𝒰 cl) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {T : ℕ → Test P.ρ}
    (hT : DenseTests T) (htest : ∀ α, ∀ ε > 0, ∀ᶠ k in atTop, (S k).test (T α) ≤ ε)
    (f g : Fin 8 → Orbital) (horth : Orthonormal ℂ (Sum.elim f g))
    (hf : ∀ i, SuppIn (win P.ρ 0) (f i)) (hg : ∀ i, SuppIn (win P.ρ 0) (g i)) :
    Real.log 2 / 8 * ‖∑ i, limU h (f i) (g i)‖ ^ 2
      ≤ Real.log (3 / 2) * ∑ i, ∑ l, ‖limU h (f i) (g l)‖ ^ 2 := by
  obtain ⟨Cs, hCs, hfin⟩ := finite_filter P
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have step : ∀ n, ∃ f' g' : Fin 8 → Orbital, (∀ i, ‖f' i - f i‖ ≤ δ n) ∧
      (∀ i, ‖g' i - g i‖ ≤ δ n) ∧
      Real.log 2 / 8 * ‖∑ i, limU h (f' i) (g' i)‖ ^ 2
        ≤ Real.log (3 / 2) * ((∑ i, ∑ l, ‖limU h (f' i) (g' l)‖ ^ 2) + 64 * δ n * Cs)
          + δ n := by
    intro n
    obtain ⟨m, v, ε₁, hv, hε₁, htight⟩ := tests_tight P.ρ0 (hδ0 n)
    obtain ⟨α, h1, h2, h3⟩ := hT f g horth hf hg m v hv (min (δ n) ε₁) (lt_min (hδ0 n) hε₁)
    refine ⟨(T α).f, (T α).g, fun i => (h1 i).trans (min_le_left _ _),
      fun i => (h2 i).trans (min_le_left _ _), ?_⟩
    have hmode := htight (T α) fun i => by
      obtain ⟨v', hv', hle⟩ := h3 i
      exact ⟨v', hv', hle.trans (min_le_right _ _)⟩
    have sf : ∀ i, SuppIn (win P.ρ 0) ((T α).f i) := fun i =>
      suppIn_smooth ((T α).smooth (Sum.inl (Sum.inl i)))
    have sg : ∀ i, SuppIn (win P.ρ 0) ((T α).g i) := fun i =>
      suppIn_smooth ((T α).smooth (Sum.inl (Sum.inr i)))
    have hev : ∀ᶠ k in (𝒰 : Filter ℕ),
        Real.log 2 / 8 * ‖(∑ i, xs S ((T α).f i) ((T α).g i)) k‖ ^ 2
          ≤ Real.log (3 / 2) * ((∑ i, ∑ l, ‖xs S ((T α).f i) ((T α).g l) k‖ ^ 2)
              + 64 * δ n * Cs) + δ n := by
      filter_upwards [h𝒰 (htest α (δ n) (hδ0 n))] with k hk
      have := hfin (S k) (T α) (δ n) (δ n) (hδ0 n).le hmode hk
      simpa only [Finset.sum_apply, xs_of_supp S (sf _) (sg _)] using this
    have hb : Bdd (∑ i, xs S ((T α).f i) ((T α).g i)) := Bdd.sum _ fun i => bdd_xs S _ _
    have t1 := ((h.tendsto_norm hb).pow 2).const_mul (Real.log 2 / 8)
    rw [h.sum _ fun i => bdd_xs S _ _] at t1
    have t2 : Tendsto (fun k => ∑ i, ∑ l, ‖xs S ((T α).f i) ((T α).g l) k‖ ^ 2) 𝒰
        (𝓝 (∑ i, ∑ l, ‖limU h ((T α).f i) ((T α).g l)‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
        (h.tendsto_norm (bdd_xs S _ _)).pow 2
    have t3 := ((t2.add_const (64 * δ n * Cs)).const_mul (Real.log (3 / 2))).add_const (δ n)
    exact le_of_tendsto_of_tendsto t1 t3 hev
  choose f' g' hf' hg' hineq using step
  have hcv : ∀ (a : ℕ → Orbital) (b : Orbital), (∀ n, ‖a n - b‖ ≤ δ n) →
      Tendsto a atTop (𝓝 b) := fun a b hab =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hab hδt)
  have tf : ∀ i, Tendsto (fun n => f' n i) atTop (𝓝 (f i)) := fun i =>
    hcv _ _ fun n => hf' n i
  have tg : ∀ i, Tendsto (fun n => g' n i) atTop (𝓝 (g i)) := fun i =>
    hcv _ _ fun n => hg' n i
  have t1 : Tendsto (fun n => Real.log 2 / 8 * ‖∑ i, limU h (f' n i) (g' n i)‖ ^ 2) atTop
      (𝓝 (Real.log 2 / 8 * ‖∑ i, limU h (f i) (g i)‖ ^ 2)) :=
    (((tendsto_finsetSum _ fun i _ => tendsto_limU h (tf i) (tg i)).norm).pow 2).const_mul _
  have t2 : Tendsto (fun n => Real.log (3 / 2) *
        ((∑ i, ∑ l, ‖limU h (f' n i) (g' n l)‖ ^ 2) + 64 * δ n * Cs) + δ n) atTop
      (𝓝 (Real.log (3 / 2) *
        ((∑ i, ∑ l, ‖limU h (f i) (g l)‖ ^ 2) + 64 * 0 * Cs) + 0)) :=
    (((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
      ((tendsto_limU h (tf i) (tg l)).norm).pow 2).add
        ((hδt.const_mul 64).mul_const Cs)).const_mul _).add hδt
  rw [mul_zero, zero_mul, add_zero, add_zero] at t2
  exact le_of_tendsto_of_tendsto' t1 t2 hineq

/-- The holomorphic continuation: transported orbitals give a bounded holomorphic function. -/
lemma holo (h : IsLim 𝒰 cl) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0)) (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0))
    (hhol : ∀ (C r : ℝ) (Φ : ∀ k, ℂ → PiLp 2 (fun _ : Fin (S k).r => Sec (S k).n)), 0 ≤ C →
      (∀ k, DifferentiableOn ℂ (Φ k) (Metric.ball 0 r)) →
      (∀ k, ∀ t ∈ Metric.ball (0 : ℂ) r, ‖Φ k t‖ ≤ C) →
        DifferentiableOn ℂ (fun t => cl fun k => Φ k t) (Metric.ball 0 r))
    {r₁ Cm : ℝ} (hr₁ : r₁ ≤ 1 / 2) (hCm : 0 ≤ Cm)
    (hmot : ∀ (S : Sit P) (w : E3 → ℝ) (e : E3), IsPush P.K S.mol w e →
      ∃ Φ : ℂ → Fin S.r → Sec (S.n + 2),
        (∀ a, DifferentiableOn ℂ (fun t => Φ t a) (Metric.ball 0 r₁)) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) r₁, ∑ a, ‖Φ t a‖ ^ 2 ≤ Cm ^ 2) ∧
        ∀ t : ℝ, |t| < r₁ →
          ∑ a, ‖moved (push w e t) (S.ψ a).toL2 - Φ t a‖ ^ 2 ≤ (Cm * (S.γ + S.ξ)) ^ 2)
    {B c σ R : ℝ} (hB : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k bb x‖ ≤ B) (hB0 : 0 ≤ B)
    (hc : 0 < c) (hcB : c * B ≤ 1) (hσ : 0 < σ) (hσρ : σ ≤ P.ρ) {z e : E3}
    (hz : ‖z‖ ≤ 3 * P.ρ) (he : ‖e‖ = 1) (hR : R ≤ c * σ ^ 2 * r₁) {f g : Orbital}
    (F G : ℝ → Orbital)
    (hid : ∀ s : ℝ, |s * (c * σ ^ 2)| < R → IsMotion (win P.ρ 0) (push (wz c σ z) e s) →
      (∀ᵐ x, f x = ((jac (push (wz c σ z) e s) x : ℝ) : ℂ)
          • F (s * (c * σ ^ 2)) (push (wz c σ z) e s x)) ∧
      (∀ᵐ x, g x = ((jac (push (wz c σ z) e s) x : ℝ) : ℂ)
          • G (s * (c * σ ^ 2)) (push (wz c σ z) e s x)) ∧
      SuppIn (win P.ρ 0) (F (s * (c * σ ^ 2))) ∧ SuppIn (win P.ρ 0) (G (s * (c * σ ^ 2)))) :
    ∃ Φ : ℂ → 𝒦, DifferentiableOn ℂ Φ (Metric.ball 0 R) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R, ‖Φ t‖ ≤ Cm * ‖f‖ * ‖g‖) ∧
      ∀ t : ℝ, |t| < R → Φ t = limU h (F t) (G t) := by
  have hρ1 : P.ρ ≤ 1 := by
    have := P.ρ1
    linarith
  set a : ℝ := c * σ ^ 2 with ha
  have ha0 : 0 < a := mul_pos hc (pow_pos hσ 2)
  set w := wz c σ z with hw
  have hpush : ∀ (U : Set E3), win P.ρ 0 ⊆ U → ∀ k, IsPush U (S k).mol w e := fun U hU k =>
    wz_isPush hB hB0 hc.le hcB hσ (hσρ.trans hρ1) he
      ((closedBall_sub_win P hz hσρ).trans hU) (far_nuc (S k) hz hσρ)
  choose Φ hΦd hΦb hΦm using fun k => hmot (S k) w e (hpush P.K (win_sub_K P) k)
  set y : ∀ k, ℂ → PiLp 2 (fun _ : Fin (S k).r => Sec (S k).n) :=
    fun k t => vec (win P.ρ 0) f g (Φ k (t / (a : ℂ))) with hy
  have hmaps : ∀ t ∈ Metric.ball (0 : ℂ) R, t / (a : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, div_lt_iff₀ ha0, mul_comm]
    exact ht.trans_le hR
  have h0 : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hyb : ∀ k, ∀ t ∈ Metric.ball (0 : ℂ) R, ‖y k t‖ ≤ Cm * ‖f‖ * ‖g‖ := by
    intro k t ht
    rw [mul_assoc, mul_comm]
    exact norm_vec_le measurableSet_ball f g _ hCm (hΦb k _ (hmaps t ht))
  have hyd : ∀ k, DifferentiableOn ℂ (y k) (Metric.ball 0 R) := fun k =>
    (differentiableOn_vec (win P.ρ 0) f g (hΦd k)).comp
      (differentiable_id.div_const (a : ℂ)).differentiableOn hmaps
  refine ⟨fun t => cl fun k => y k t,
    hhol _ R y (mul_nonneg (mul_nonneg hCm (norm_nonneg _)) (norm_nonneg _)) hyd hyb,
    fun t ht => h.norm_le fun k => hyb k t ht, fun t ht => ?_⟩
  set s : ℝ := t / a with hs
  have hst : s * a = t := div_mul_cancel₀ t ha0.ne'
  have hsr : |s| < r₁ := by
    rw [hs, abs_div, abs_of_pos ha0, div_lt_iff₀ ha0, mul_comm]
    exact ht.trans_le hR
  have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rwa [mem_ball_zero_iff, Complex.norm_real]
  have hm : IsMotion (win P.ρ 0) (push w e s) :=
    push_motion (hpush _ subset_rfl 0) (hsr.le.trans hr₁)
  obtain ⟨i1, i2, i3, i4⟩ := hid s (by rwa [hst]) hm
  rw [hst] at i1 i2 i3 i4
  have hts : (t : ℂ) / (a : ℂ) = (s : ℂ) := by
    rw [hs, Complex.ofReal_div]
  have hb0 : Tendsto (fun k => ‖f‖ * ‖g‖ * (Cm * ((S k).γ + (S k).ξ))) 𝒰 (𝓝 0) := by
    have := (((hγ.add hξ).const_mul Cm).const_mul (‖f‖ * ‖g‖)).mono_left h𝒰
    simpa using this
  rw [limU_apply]
  refine (h.eq_of_tendsto (bdd_xs S _ _) ⟨_, fun k => hyb k t htb⟩ (fun k => ?_) hb0).symm
  have e1 : xs S (F t) (G t) k
      = vec (win P.ρ 0) f g (fun b => moved (push w e s) (st (S k) b)) := by
    rw [xs_of_supp S i3 i4]
    exact vec_moved measurableSet_ball hm i1 i2 _
  have e2 : y k t = vec (win P.ρ 0) f g (Φ k (s : ℂ)) := by
    rw [hy, ← hts]
  rw [e1, e2, vec_sub_state]
  refine norm_vec_le measurableSet_ball f g _ ?_ (hΦm k s hsr)
  exact mul_nonneg hCm (add_nonneg (S k).γ0 (S k).ξ0)

end Lim

end UltraAux

open UltraAux in
/-- The limit amplitude of a sequence of situations in which every test fails. -/
theorem exists_limAmp {P : Par} (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (S : ℕ → Sit P)
    (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0)) (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0))
    {T : ℕ → Test P.ρ} (hT : DenseTests T)
    (h : ∀ α, ∀ ε > 0, ∀ᶠ k in atTop, (S k).test (T α) ≤ ε) :
    ∃ C r₂ c₃ : ℝ, 0 ≤ C ∧ 0 < r₂ ∧ r₂ ≤ P.ρ / 8 ∧ 0 < c₃ ∧
      ∃ (𝒦 : Type) (_ : NormedAddCommGroup 𝒦) (_ : InnerProductSpace ℂ 𝒦) (_ : CompleteSpace 𝒦)
        (L : LimAmp P.ρ C r₂ c₃ 𝒦), ∀ f g : Orbital, SuppIn (win P.ρ 0) f → SuppIn (win P.ρ 0) g →
          Tendsto (fun k => ∑ a, ‖out (win P.ρ 0) (S k).n (two f g ((S k).ψ a).toL2)‖ ^ 2) 𝒰
            (𝓝 (‖L.U f g‖ ^ 2)) := by
  have hρ0 := P.ρ0
  have hρ1 : P.ρ ≤ 1 := by
    have := P.ρ1
    linarith
  obtain ⟨r₁, Cm, hr₁0, hr₁, hCm, hmot⟩ := motions P
  obtain ⟨B, hB0, hB⟩ := exists_bb_bound
  set c : ℝ := 1 / (1 + B) with hcdef
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by linarith)]
    linarith
  have hcB : c * B ≤ 1 := by
    rw [hcdef, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  obtain ⟨𝒦, i1, i2, i3, cl, hlin, hinn, hhol⟩ :=
    ultraproduct 𝒰 (fun k => PiLp 2 (fun _ : Fin (S k).r => Sec (S k).n))
  have hL : IsLim 𝒰 cl := ⟨hlin, hinn⟩
  set r₂ : ℝ := min (c * P.ρ ^ 2 * r₁) (P.ρ / 8) with hr₂
  set c₃ : ℝ := min (c * r₁) (1 / 4) with hc₃
  have hr₂0 : 0 < r₂ := lt_min (mul_pos (mul_pos hc (pow_pos hρ0 2)) hr₁0) (by linarith)
  have hr₂ρ : r₂ ≤ P.ρ / 8 := min_le_right _ _
  have hc₃0 : 0 < c₃ := lt_min (mul_pos hc hr₁0) (by norm_num)
  set C : ℝ := max 1 Cm with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCC : Cm ≤ C := le_max_right _ _
  have hmono : ∀ {D : ℝ}, D ≤ C → ∀ {v : 𝒦} (f g : Orbital), ‖v‖ ≤ D * ‖f‖ * ‖g‖ →
      ‖v‖ ≤ C * ‖f‖ * ‖g‖ := fun hD v f g hv =>
    hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) (norm_nonneg _))
  refine ⟨C, r₂, c₃, zero_le_one.trans hC1, hr₂0, hr₂ρ, hc₃0, 𝒦, i1, i2, i3,
    { U := limU hL
      bound := fun f g => hmono hC1 f g (by rw [one_mul]; exact norm_limU hL f g)
      anti := limU_anti hL
      nofilter := nofilter hL h𝒰 hT h
      both := ?_
      one := ?_ }, ?_⟩
  · intro z e f g hz he hf hg
    have key : ∀ p : Orbital, SuppIn (Metric.ball z (P.ρ / 4)) p → ∀ t : ℝ, |t| < r₂ →
        SuppIn (win P.ρ 0) (shiftOrb (t • e) p) := fun p hp t ht => by
      refine suppIn_shift hp ?_
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      linarith
    obtain ⟨Φ, h1, h2, h3⟩ := holo hL h𝒰 hγ hξ hhol hr₁ hCm hmot hB hB0 hc hcB hρ0 le_rfl
      hz he (R := r₂) (min_le_left _ _) (f := f) (g := g) (fun t => shiftOrb (t • e) f)
      (fun t => shiftOrb (t • e) g) (fun s hs hm => by
        have ht : |s * (c * P.ρ ^ 2)| ≤ P.ρ / 4 := by linarith
        exact ⟨orb_near hρ0 hc.le he hm ht hf, orb_near hρ0 hc.le he hm ht hg,
          key f hf _ hs, key g hg _ hs⟩)
    exact ⟨Φ, h1, fun t ht => hmono hCC f g (h2 t ht), h3⟩
  · intro z e σ f g hz he hσ hσρ hf hg
    have hσ1 : σ ≤ 1 := hσρ.trans hρ1
    have hR1 : c₃ * σ ^ 2 ≤ c * σ ^ 2 * r₁ := by
      have := mul_le_mul_of_nonneg_right (min_le_left (c * r₁) (1 / 4)) (sq_nonneg σ)
      rw [← hc₃] at this
      linarith
    have hR2 : c₃ * σ ^ 2 ≤ σ / 4 := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right (c * r₁) (1 / 4)) (sq_nonneg σ)
      rw [← hc₃] at h1
      have h2 : σ ^ 2 ≤ σ := by
        rw [sq]
        exact mul_le_of_le_one_left hσ.le hσ1
      linarith
    have key : ∀ t : ℝ, |t| < c₃ * σ ^ 2 → SuppIn (win P.ρ 0) (shiftOrb (t • e) f) :=
      fun t ht => by
        refine suppIn_shift hf ?_
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        linarith
    have hgJ : SuppIn (win P.ρ 0) g := suppIn_mono Set.sdiff_subset hg
    obtain ⟨Φ, h1, h2, h3⟩ := holo hL h𝒰 hγ hξ hhol hr₁ hCm hmot hB hB0 hc hcB hσ hσρ
      hz he (R := c₃ * σ ^ 2) hR1 (f := f) (g := g) (fun t => shiftOrb (t • e) f)
      (fun _ => g) (fun s hs hm => by
        have ht : |s * (c * σ ^ 2)| ≤ σ / 4 := hs.le.trans hR2
        exact ⟨orb_near hσ hc.le he hm ht hf, orb_far hσ hm hg, key _ hs, hgJ⟩)
    exact ⟨Φ, h1, fun t ht => hmono hCC f g (h2 t ht), h3⟩
  · intro f g hf hg
    have h1 := (hL.tendsto_norm (bdd_xs S f g)).pow 2
    refine h1.congr fun k => ?_
    rw [xs_of_supp S hf hg, norm_vec_sq]
    rfl

end Results.Wall
