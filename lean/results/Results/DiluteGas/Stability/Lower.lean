import Results.DiluteGas.Stability.Kernel
import Results.DiluteGas.Stability.Bg

/-! Stability of Jellium: `U_S(x) ≥ -C N` for every bounded background `S`. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal
open D69N (E3 Pos)

noncomputable section

namespace Results.DiluteGas.Stab

/-- `1` if `|z - y| < r`, else `0`. -/
def chi (r : ℝ) (z y : E3) : ℝ≥0∞ := if dist z y < r then 1 else 0

/-- `|S ∩ B(z,r)|`. -/
def vol (S : Set E3) (r : ℝ) (z : E3) : ℝ≥0∞ := ∫⁻ y in S, chi r z y

/-- `∫₀^∞ r⁻⁵ ∫ f(r,z) dz dr`. -/
def av (f : ℝ → E3 → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), wt r * ∫⁻ z, f r z

/-- The indicator is measurable. -/
theorem measurable_chi {α : Type} [MeasurableSpace α] {r : α → ℝ} {z y : α → E3}
    (hr : Measurable r) (hz : Measurable z) (hy : Measurable y) :
    Measurable fun a => chi (r a) (z a) (y a) :=
  Measurable.ite (measurableSet_lt (hz.dist hy) hr) measurable_const measurable_const

/-- The volume `|S ∩ B(z,r)|` is jointly measurable. -/
theorem measurable_vol (S : Set E3) : Measurable fun p : ℝ × E3 => vol S p.1 p.2 :=
  Measurable.lintegral_prod_right' (ν := volume.restrict S)
    (f := fun q : (ℝ × E3) × E3 => chi q.1.1 q.1.2 q.2)
    (measurable_chi measurable_fst.fst measurable_fst.snd measurable_snd)

/-- The radial integrand of `av` is measurable. -/
theorem measurable_slice {f : ℝ → E3 → ℝ≥0∞} (hf : Measurable fun p : ℝ × E3 => f p.1 p.2) :
    Measurable fun r => wt r * ∫⁻ z, f r z :=
  measurable_wt.mul (Measurable.lintegral_prod_right' (ν := volume) hf)

/-- `av` is additive. -/
theorem av_add {f g : ℝ → E3 → ℝ≥0∞} (hf : Measurable fun p : ℝ × E3 => f p.1 p.2) :
    av (fun r z => f r z + g r z) = av f + av g := by
  unfold av
  rw [← lintegral_add_left (measurable_slice hf)]
  refine lintegral_congr fun r => ?_
  rw [lintegral_add_left (f := f r) (hf.comp measurable_prodMk_left), mul_add]

/-- `av` commutes with finite sums. -/
theorem av_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → E3 → ℝ≥0∞}
    (hf : ∀ i, Measurable fun p : ℝ × E3 => f i p.1 p.2) :
    av (fun r z => ∑ i ∈ s, f i r z) = ∑ i ∈ s, av (f i) := by
  unfold av
  rw [← lintegral_finsetSum s fun i _ => measurable_slice (hf i)]
  refine lintegral_congr fun r => ?_
  rw [lintegral_finsetSum (f := fun i z => f i r z) s fun i _ =>
    (hf i).comp measurable_prodMk_left, Finset.mul_sum]

/-- A finite constant factor comes out of `av`. -/
theorem av_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℝ → E3 → ℝ≥0∞) :
    av (fun r z => c * f r z) = c * av f := by
  unfold av
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun r => ?_
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

/-- Tonelli: an integral over a third variable may be taken outside `av`. -/
theorem av_lintegral (S : Set E3) {f : E3 → ℝ → E3 → ℝ≥0∞}
    (hf : Measurable fun p : E3 × ℝ × E3 => f p.1 p.2.1 p.2.2) :
    av (fun r z => ∫⁻ y in S, f y r z) = ∫⁻ y in S, av (f y) := by
  have h1 : ∀ r, Measurable fun p : E3 × E3 => f p.2 r p.1 := fun r =>
    hf.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have h2 : Measurable fun p : (ℝ × E3) × E3 => f p.1.2 p.1.1 p.2 :=
    hf.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  have h3 : Measurable fun p : ℝ × E3 => wt p.1 * ∫⁻ z, f p.2 p.1 z :=
    (measurable_wt.comp measurable_fst).mul
      (Measurable.lintegral_prod_right' (ν := volume) h2)
  unfold av
  rw [← lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict S) (f := fun r y => wt r * ∫⁻ z, f y r z) h3.aemeasurable]
  refine lintegral_congr fun r => ?_
  rw [lintegral_lintegral_swap (ν := volume.restrict S) (f := fun z y => f y r z)
    (h1 r).aemeasurable,
    ← lintegral_const_mul (wt r)]
  exact Measurable.lintegral_prod_right' (ν := volume)
    (f := fun p : E3 × E3 => f p.1 r p.2)
    (hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

/-- `chi` in `z` is the indicator of a ball. -/
theorem chi_eq_indicator (r : ℝ) (x : E3) :
    (fun z => chi r z x) = (Metric.ball x r).indicator 1 := by
  funext z
  simp [chi, indicator, Metric.mem_ball]

/-- The integral of `chi` is the volume of the ball. -/
theorem lintegral_chi (r : ℝ) (x : E3) : ∫⁻ z, chi r z x = volume (Metric.ball (0 : E3) r) := by
  rw [chi_eq_indicator, lintegral_indicator_one Metric.isOpen_ball.measurableSet,
    Measure.addHaar_ball_center]

/-- `av` of the product of two indicators is the kernel. -/
theorem av_chi_chi (x y : E3) : av (fun r z => chi r z x * chi r z y) = ker x y := by
  unfold av ker
  refine lintegral_congr fun r => ?_
  congr 1
  rw [← lintegral_indicator_one
    (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet]
  refine lintegral_congr fun z => ?_
  rw [inter_indicator_one, Pi.mul_apply, ← chi_eq_indicator, ← chi_eq_indicator]

/-- `av` of point times background. -/
theorem av_chi_vol (S : Set E3) (x : E3) :
    av (fun r z => chi r z x * vol S r z) = ∫⁻ y in S, ker x y := by
  have e : (fun r z => chi r z x * vol S r z)
      = fun r z => ∫⁻ y in S, chi r z x * chi r z y := by
    funext r z
    rw [vol, lintegral_const_mul]
    exact measurable_chi measurable_const measurable_const measurable_id
  rw [e, av_lintegral S (f := fun y r z => chi r z x * chi r z y)]
  · simp only [av_chi_chi]
  · exact (measurable_chi measurable_snd.fst measurable_snd.snd measurable_const).mul
      (measurable_chi measurable_snd.fst measurable_snd.snd measurable_fst)

/-- `av` of background times background. -/
theorem av_vol_vol (S : Set E3) :
    av (fun r z => vol S r z * vol S r z) = ∫⁻ y in S, ∫⁻ y' in S, ker y y' := by
  have e : (fun r z => vol S r z * vol S r z)
      = fun r z => ∫⁻ y in S, chi r z y * vol S r z := by
    funext r z
    rw [lintegral_mul_const]
    · rfl
    · exact measurable_chi measurable_const measurable_const measurable_id
  rw [e, av_lintegral S (f := fun y r z => chi r z y * vol S r z)]
  · simp only [av_chi_vol]
  · exact (measurable_chi measurable_snd.fst measurable_snd.snd measurable_fst).mul
      ((measurable_vol S).comp measurable_snd)

/-- The weight of the one-particle error. -/
def eta (r : ℝ) : ℝ≥0∞ := if r < 1 then volume (Metric.ball (0 : E3) r) else 2⁻¹

/-- The error per particle. -/
def err : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), wt r * (volume (Metric.ball (0 : E3) r) * eta r)

/-- The error weight is measurable. -/
theorem measurable_eta : Measurable eta := by
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  exact Monotone.measurable fun a b h => measure_mono (Metric.ball_subset_ball h)

/-- `av` of the one-particle error. -/
theorem av_chi_eta (x : E3) : av (fun r z => chi r z x * eta r) = err := by
  unfold av err
  refine lintegral_congr fun r => ?_
  rw [lintegral_mul_const (f := fun z => chi r z x), lintegral_chi]
  exact measurable_chi measurable_const measurable_id measurable_const

/-- The error per particle is finite. -/
theorem err_ne_top : err ≠ ⊤ := by
  set A : ℝ := 4 * Real.pi / 3 with hA
  have hA0 : 0 < A := by positivity
  have hle : err ≤ ∫⁻ r in Ioi (0 : ℝ),
      ((Ioo (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (A ^ 2)) r
        + (Ioi (1 / 2 : ℝ)).indicator
            (fun r => ENNReal.ofReal (A / 2 * r ^ (-2 : ℝ))) r) := by
    unfold err
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    rw [volume_ball_eq 0 hr0.le, ← hA]
    unfold eta
    split_ifs with h
    · refine le_add_right ?_
      rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, h⟩), volume_ball_eq 0 hr0.le,
        ← hA, ← mul_assoc, wt_mul_ofReal hr0, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : A * r ^ (-2 : ℝ) * (A * r ^ 3) = A ^ 2 * r := by
        rw [Real.rpow_neg hr0.le, Real.rpow_two]
        field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) h.le
    · refine le_add_left ?_
      have h1 : r ∈ Ioi (1 / 2 : ℝ) := by
        have := not_lt.1 h
        exact mem_Ioi.2 (by linarith)
      rw [indicator_of_mem h1, ← mul_assoc, wt_mul_ofReal hr0,
        show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  refine ne_top_of_le_ne_top ?_ hle
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioo)]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    rw [lintegral_indicator measurableSet_Ioi,
      lintegral_inv_sq (by positivity) (by norm_num)]
    exact ENNReal.ofReal_ne_top

/-- The completed square `((n - v)² ≥ 0)`, pointwise in `r` and `z`. -/
theorem pointwise (S : Set E3) {N : ℕ} (x : Pos N) {r : ℝ} (hr : 0 < r) (z : E3) :
    ∑ i, chi r z (x i) * vol S r z
      ≤ (∑ i, ∑ j with i < j, chi r z (x i) * chi r z (x j))
        + 2⁻¹ * (vol S r z * vol S r z) + ∑ i, chi r z (x i) * eta r := by
  have hv : vol S r z ≤ volume (Metric.ball (0 : E3) r) := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    have : (fun y => chi r z y) = fun y => chi r y z := by
      funext y; simp [chi, dist_comm]
    rw [this, lintegral_chi]
  by_cases h : r < 1
  · refine le_add_left (Finset.sum_le_sum fun i _ => ?_)
    rw [eta, ite_eq_left h]
    gcongr
  have hvt : vol S r z ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_ball_eq 0 hr.le]; exact ENNReal.ofReal_ne_top) hv
  obtain ⟨t, ht, htv⟩ : ∃ t : ℝ, 0 ≤ t ∧ vol S r z = ENNReal.ofReal t :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hvt).symm⟩
  obtain ⟨a, ha, haa, hac⟩ : ∃ a : Fin N → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i * a i = a i) ∧
      ∀ i, chi r z (x i) = ENNReal.ofReal (a i) := by
    refine ⟨fun i => if dist z (x i) < r then 1 else 0, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · dsimp only; split_ifs <;> norm_num
    · unfold chi
      by_cases hd : dist z (x i) < r <;> simp [hd]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hp : ∀ i, 0 ≤ ∑ j with i < j, a i * a j := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (ha i) (ha j)
  have hP : 0 ≤ ∑ i, ∑ j with i < j, a i * a j := Finset.sum_nonneg fun i _ => hp i
  have e1 : ∑ i, chi r z (x i) * vol S r z = ENNReal.ofReal ((∑ i, a i) * t) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i) ht]
    exact Finset.sum_congr rfl fun i _ => by rw [hac, htv, ENNReal.ofReal_mul (ha i)]
  have e2 : ∑ i, ∑ j with i < j, chi r z (x i) * chi r z (x j)
      = ENNReal.ofReal (∑ i, ∑ j with i < j, a i * a j) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hp i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (ha i) (ha j)]
    exact Finset.sum_congr rfl fun j _ => by rw [hac, hac, ENNReal.ofReal_mul (ha i)]
  have e3 : ∑ i, chi r z (x i) * eta r = ENNReal.ofReal ((∑ i, a i) * 2⁻¹) := by
    rw [Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i) (by norm_num)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hac, eta, ite_eq_right h, h2, ENNReal.ofReal_mul (ha i)]
  have e4 : (2 : ℝ≥0∞)⁻¹ * (vol S r z * vol S r z) = ENNReal.ofReal (2⁻¹ * (t * t)) := by
    rw [htv, h2, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul (by norm_num)]
  rw [e1, e2, e3, e4, ← ENNReal.ofReal_add hP (by positivity),
    ← ENNReal.ofReal_add (add_nonneg hP (by positivity))
      (mul_nonneg (Finset.sum_nonneg fun i _ => ha i) (by norm_num))]
  refine ENNReal.ofReal_le_ofReal ?_
  have key := two_mul_pairs (fun i j => a i * a j) fun i j => mul_comm _ _
  simp only [← Finset.sum_mul_sum, haa] at key
  nlinarith [sq_nonneg ((∑ i, a i) - t)]

/-- The inequality after integration. -/
theorem integrated (S : Set E3) {N : ℕ} (x : Pos N) :
    ∑ i, ∫⁻ y in S, ker (x i) y
      ≤ (∑ i, ∑ j with i < j, ker (x i) (x j))
        + 2⁻¹ * (∫⁻ y in S, ∫⁻ y' in S, ker y y') + N * err := by
  have mc : ∀ y : E3, Measurable fun p : ℝ × E3 => chi p.1 p.2 y := fun y =>
    measurable_chi measurable_fst measurable_snd measurable_const
  have m1 : ∀ i, Measurable fun p : ℝ × E3 => chi p.1 p.2 (x i) * vol S p.1 p.2 := fun i =>
    (mc _).mul (measurable_vol S)
  have m2 : ∀ i j, Measurable fun p : ℝ × E3 => chi p.1 p.2 (x i) * chi p.1 p.2 (x j) :=
    fun i j => (mc _).mul (mc _)
  have m3 : ∀ i, Measurable fun p : ℝ × E3 => ∑ j with i < j,
      chi p.1 p.2 (x i) * chi p.1 p.2 (x j) := fun i =>
    Finset.measurable_sum _ fun j _ => m2 i j
  have m4 : Measurable fun p : ℝ × E3 => 2⁻¹ * (vol S p.1 p.2 * vol S p.1 p.2) :=
    measurable_const.mul ((measurable_vol S).mul (measurable_vol S))
  have m5 : ∀ i, Measurable fun p : ℝ × E3 => chi p.1 p.2 (x i) * eta p.1 := fun i =>
    (mc _).mul (measurable_eta.comp measurable_fst)
  have m6 : Measurable fun p : ℝ × E3 => ∑ i, ∑ j with i < j,
      chi p.1 p.2 (x i) * chi p.1 p.2 (x j) := Finset.measurable_sum _ fun i _ => m3 i
  have hmono : av (fun r z => ∑ i, chi r z (x i) * vol S r z)
      ≤ av (fun r z => (∑ i, ∑ j with i < j, chi r z (x i) * chi r z (x j))
        + 2⁻¹ * (vol S r z * vol S r z) + ∑ i, chi r z (x i) * eta r) :=
    setLIntegral_mono' measurableSet_Ioi fun r hr =>
      mul_le_mul_right (lintegral_mono fun z => pointwise S x hr z) _
  rw [av_sum _ m1, av_add (f := fun r z => (∑ i, ∑ j with i < j,
        chi r z (x i) * chi r z (x j)) + 2⁻¹ * (vol S r z * vol S r z))
      (g := fun r z => ∑ i, chi r z (x i) * eta r) (m6.add m4),
    av_add (f := fun r z => ∑ i, ∑ j with i < j, chi r z (x i) * chi r z (x j))
      (g := fun r z => 2⁻¹ * (vol S r z * vol S r z)) m6,
    av_sum _ m3, av_const_mul (by simp), av_vol_vol, av_sum _ m5] at hmono
  simp only [av_chi_vol, av_chi_eta] at hmono
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmono
  refine hmono.trans (le_of_eq ?_)
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [av_sum _ fun j => m2 i j]
  simp only [av_chi_chi]

/-- The kernel integrated over `S` is `c₀` times the potential. -/
theorem lintegral_ker (S : Set E3) (x : E3) : ∫⁻ y in S, ker x y = c₀ * pot S x := by
  have hae : ∀ᵐ y ∂volume.restrict S, ker x y = c₀ * gk x y := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ y : E3, y ≠ x := by simp [ae_iff, measure_singleton]
    exact this.mono fun y hy => ker_eq hy.symm
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ c₀_ne_top, pot]

/-- Stability: the energy per particle is bounded below, uniformly in the background. -/
theorem jell_lower : ∃ C : ℝ, ∀ {S : Set E3}, MeasurableSet S → Bornology.IsBounded S →
    ∀ {N : ℕ} (x : Pos N), Function.Injective x → -(C * N) ≤ jell S x := by
  refine ⟨err.toReal / c₀.toReal, fun {S} hm hb N x hx => ?_⟩
  have hc : 0 < c₀.toReal := ENNReal.toReal_pos c₀_ne_zero c₀_ne_top
  have hne : ∀ i, ∀ j ∈ Finset.univ.filter (i < ·), x i ≠ x j := fun i j hj h =>
    (Finset.mem_filter.1 hj).2.ne (hx h)
  set I : ℝ≥0∞ := ∑ i, pot S (x i) with hI
  set P : ℝ≥0∞ := ∑ i, ∑ j with i < j, gk (x i) (x j) with hP
  set J : ℝ≥0∞ := ∫⁻ y in S, pot S y with hJ
  have hIt : I ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => pot_ne_top hb _
  have hPt : P ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j hj =>
    gk_ne_top (hne i j hj)
  have hJt : J ≠ ⊤ := lintegral_pot_ne_top hm hb
  have key : c₀ * I ≤ c₀ * P + 2⁻¹ * (c₀ * J) + N * err := by
    have h := integrated S x
    have e1 : ∑ i, ∫⁻ y in S, ker (x i) y = c₀ * I := by
      simp only [lintegral_ker, hI, Finset.mul_sum]
    have e2 : ∑ i, ∑ j with i < j, ker (x i) (x j) = c₀ * P := by
      rw [hP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => ker_eq (hne i j hj)
    have e3 : ∫⁻ y in S, ∫⁻ y' in S, ker y y' = c₀ * J := by
      simp only [lintegral_ker]
      rw [lintegral_const_mul' _ _ c₀_ne_top]
    rwa [e1, e2, e3] at h
  have t1 : c₀ * P ≠ ⊤ := ENNReal.mul_ne_top c₀_ne_top hPt
  have t2 : 2⁻¹ * (c₀ * J) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top c₀_ne_top hJt)
  have t3 : (N : ℝ≥0∞) * err ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) err_ne_top
  have t4 := ENNReal.add_ne_top.2 ⟨t1, t2⟩
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t4, t3⟩) key
  rw [ENNReal.toReal_add t4 t3, ENNReal.toReal_add t1 t2] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] at hreal
  have hcoul : coul x = P.toReal := by
    rw [hP, ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.2 fun j hj =>
      gk_ne_top (hne i j hj)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_sum fun j hj => gk_ne_top (hne i j hj)]
    exact Finset.sum_congr rfl fun j _ => (toReal_gk _ _).symm
  have hsum : ∑ i, bg S (x i) = I.toReal := by
    rw [hI, ENNReal.toReal_sum fun i _ => pot_ne_top hb _]
    exact Finset.sum_congr rfl fun i _ => bg_eq hb _
  have hint : ∫ y in S, bg S y = J.toReal := integral_bg hb
  unfold jell
  rw [hcoul, hsum, hint, div_mul_eq_mul_div, neg_le, le_div_iff₀ hc]
  linarith

end Results.DiluteGas.Stab
