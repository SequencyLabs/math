module

public import NextOrder.OneTheorem.Fermi.KernelSums
public import NextOrder.OneTheorem.Fermi.Majorant
public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.Locality.Nodes

/-!
# Lemma 7 for one value of `h`

`C7.reduction_eig`: the reduction to the kernel of `Q²(K/k)` for an eigenbasis on the torus, from
bounds of the densities of `Q⁴`, `Q⁶` and of the kernel of `Q(K/k)` at a distance.  The cut-off is
the set `D + ℓℤ^d`, `D = B_{R+1/2}`; it is used on one side only.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate

namespace NextOrder.OneTheorem.Upper

namespace C7

variable {d : ℕ}

/-! ## 1. Elements of `L²(B_R)` -/

theorem integrable_LR {R : ℝ} (g : LR d R) : Integrable g (volume.restrict (BR d R)) :=
  (Lp.memLp g).integrable (by norm_num)

theorem integrable_sq_LR {R : ℝ} (g : LR d R) :
    Integrable (fun x => g x ^ 2) (volume.restrict (BR d R)) := (Lp.memLp g).integrable_sq

theorem norm_sq_LR {R : ℝ} (g : LR d R) : ‖g‖ ^ 2 = ∫ x in BR d R, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [sq]

/-- `(∫_{B_R} |g|)² ≤ |B_R| ‖g‖²`. -/
theorem sq_integral_abs_le {R : ℝ} (g : LR d R) :
    (∫ x in BR d R, |g x|) ^ 2 ≤ volume.real (BR d R) * ‖g‖ ^ 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ volume.real (BR d R) * (t * t) + (-2 * ∫ x in BR d R, |g x|) * t +
      ‖g‖ ^ 2 := fun t => by
    have i1 : Integrable (fun x => 2 * t * |g x|) (volume.restrict (BR d R)) :=
      (integrable_LR g).abs.const_mul _
    have h2 : ∫ x in BR d R, (g x ^ 2 - 2 * t * |g x| + t * t) =
        volume.real (BR d R) * (t * t) + (-2 * ∫ x in BR d R, |g x|) * t + ‖g‖ ^ 2 := by
      have i2 : Integrable (fun x => g x ^ 2 - 2 * t * |g x|) (volume.restrict (BR d R)) :=
        (integrable_sq_LR g).sub i1
      rw [integral_add i2 (integrable_const _), integral_sub (integrable_sq_LR g) i1,
        integral_const_mul, ← norm_sq_LR]
      simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      ring
    rw [← h2]
    refine integral_nonneg fun x => ?_
    have := sq_nonneg (|g x| - t)
    rw [sub_sq, sq_abs] at this
    simp only [Pi.zero_apply]
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  nlinarith

/-! ## 2. Sums over the eigenfunctions -/

variable {ℓ k : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

theorem rapid_eig {F : ℝ → ℝ} (hF : Rapid F) (hk : 0 < k) (e : ℕ → ℝ) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i, (1 + |e i|) ^ N * |F (e i / k)| ≤ C := by
  obtain ⟨C, hC⟩ := hF N
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ (1 + |(0 : ℝ)|) ^ N * |F 0|).trans (hC 0)
  refine ⟨(1 + k) ^ N * C, by positivity, fun i => ?_⟩
  have h1 : 1 + |e i| ≤ (1 + k) * (1 + |e i / k|) := by
    have h2 : |e i| = k * |e i / k| := by
      rw [abs_div, abs_of_pos hk, mul_div_cancel₀ _ hk.ne']
    nlinarith [abs_nonneg (e i / k)]
  calc (1 + |e i|) ^ N * |F (e i / k)|
      ≤ ((1 + k) * (1 + |e i / k|)) ^ N * |F (e i / k)| := by gcongr
    _ = (1 + k) ^ N * ((1 + |e i / k|) ^ N * |F (e i / k)|) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact hC _

/-- Bounds of the eigenfunctions, such that all sums converge. -/
theorem exists_beta (hE : Eig ℓ k u e φ) (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) : ∃ β : ℕ → ℝ,
    (∀ i x, ‖φ i x‖ ≤ β i) ∧
      ∀ F : ℝ → ℝ, Rapid F → Summable fun i => |F (e i / k)| * β i ^ 2 := by
  obtain ⟨N, C, hC, h⟩ := hE.deriv_poly hℓ hk hu hup 0
  refine ⟨fun i => C * (1 + |e i|) ^ N, fun i x => by simpa using h i x, fun F hF => ?_⟩
  obtain ⟨D, hD, h1⟩ := rapid_eig hF hk e (2 * N + (d + 1))
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((hE.summable_weight hd hℓ hk hu hup).mul_left (C ^ 2 * D))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc |F (e i / k)| * (C * (1 + |e i|) ^ N) ^ 2 * (1 + |e i|) ^ (d + 1)
      = C ^ 2 * ((1 + |e i|) ^ (2 * N + (d + 1)) * |F (e i / k)|) := by ring
    _ ≤ _ := by gcongr; exact h1 i

theorem summable_dens {β : ℕ → ℝ} (hβ : ∀ i x, ‖φ i x‖ ≤ β i) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : Summable fun i => a i * β i ^ 2) (x : Pos d) : Summable fun i => a i * ‖φ i x‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hβ i x) 2) (ha i)) hs

/-! ## 3. The cut-off -/

/-- The set `D + ℓℤ^d`. -/
def pset (ℓ : ℝ) (D : Set (Pos d)) : Set (Pos d) := {x | ∃ a : Fin d → ℤ, x + latticeVec ℓ a ∈ D}

theorem measurableSet_pset (ℓ : ℝ) {D : Set (Pos d)} (hD : MeasurableSet D) :
    MeasurableSet (pset ℓ D) := by
  have : pset ℓ D = ⋃ a : Fin d → ℤ, (fun x => x + latticeVec ℓ a) ⁻¹' D := by
    ext x; simp [pset]
  rw [this]
  exact .iUnion fun a => hD.preimage (measurable_add_const _)

theorem pset_add (ℓ : ℝ) (D : Set (Pos d)) (a : Fin d → ℤ) (x : Pos d) :
    x + latticeVec ℓ a ∈ pset ℓ D ↔ x ∈ pset ℓ D := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    change x + latt ℓ (a + b) ∈ D
    rw [map_add, ← add_assoc]
    exact hb
  · rintro ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    change x + latt ℓ a + latt ℓ (b - a) ∈ D
    rw [map_sub, add_assoc, add_sub_cancel]
    exact hb

theorem volume_pset (hℓ : 0 < ℓ) {D : Set (Pos d)} (hD : MeasurableSet D)
    (hDc : D ⊆ centredCell d ℓ) : volume (tcell d ℓ ∩ pset ℓ D) ≤ volume D := by
  classical
  have h1 := isTiling_statementCell (d := d) hℓ
  have h2 := isTiling_centredCell (d := d) hℓ
  have h3 := h1.setLIntegral_eq h2 (F := (pset ℓ D).indicator 1) fun a x => by
    have := pset_add ℓ D a x
    change (pset ℓ D).indicator 1 (x + latticeVec ℓ a) = _
    simp only [indicator_apply, this, Pi.one_apply]
  have hm := measurableSet_pset ℓ hD
  rw [setLIntegral_indicator hm, setLIntegral_indicator hm] at h3
  simp only [Pi.one_apply, setLIntegral_const, one_mul] at h3
  rw [inter_comm, h3]
  refine measure_mono fun x hx => ?_
  obtain ⟨⟨a, ha⟩, hx2⟩ := hx
  have h4 : a = 0 := (h2.existsUnique x).unique (hDc ha) (by simpa using hx2)
  have h5 : x + latt ℓ a ∈ D := ha
  rwa [h4, map_zero, add_zero] at h5

/-! ## 4. The coefficients of the kernel -/

/-- `⟨φ_i, F(K/k)(·,y)⟩ = F(e_i/k) conj φ_i(y)`. -/
theorem coef_kq (hE : Eig ℓ k u e φ) {β a : ℕ → ℝ} (hβ : ∀ i x, ‖φ i x‖ ≤ β i)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable fun i => a i * β i ^ 2)
    (hfin : volume (tcell d ℓ) < ⊤) (i : ℕ) (y : Pos d) :
    ∫ x in tcell d ℓ, conj (φ i x) * kq φ a x y = a i * conj (φ i y) := by
  have : IsFiniteMeasure (volume.restrict (tcell d ℓ)) := ⟨by simpa using hfin⟩
  have h1 := hasSum_cut (ν := volume.restrict (tcell d ℓ)) (fun i => (hE.smooth i).continuous) hβ
    ha hs i y
  refine h1.unique ?_
  simp_rw [hE.orth]
  convert hasSum_single i fun j hj => ?_ using 1
  · simp
  · simp [Ne.symm hj]

theorem volume_tcell_lt (d : ℕ) (ℓ : ℝ) : volume (tcell d ℓ) < ⊤ := by
  exact (Loc.isBounded_geomCell ℓ).measure_lt_top

/-- Parseval's identity for the restriction of a function to a set. -/
theorem hasSum_on (hE : Eig ℓ k u e φ) {S : Set (Pos d)} (hS : MeasurableSet S) {f : Pos d → ℂ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    HasSum (fun i => ‖∫ x in tcell d ℓ ∩ S, conj (φ i x) * f x‖ ^ 2)
      (∫ x in tcell d ℓ ∩ S, ‖f x‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (tcell d ℓ)) := ⟨by simpa using volume_tcell_lt d ℓ⟩
  have h1 := hE.complete (S.indicator f)
    ((MemLp.of_bound hf.aestronglyMeasurable C (.of_forall hC)).indicator hS.nullMeasurableSet)
  have h2 : ∀ i x, conj (φ i x) * S.indicator f x = S.indicator (fun x => conj (φ i x) * f x) x :=
    fun i x => by by_cases h : x ∈ S <;> simp [h]
  have h3 : ∀ x, ‖S.indicator f x‖ ^ 2 = S.indicator (fun x => ‖f x‖ ^ 2) x := fun x => by
    by_cases h : x ∈ S <;> simp [h]
  simp_rw [h2, h3, setIntegral_indicator hS] at h1
  exact h1

/-! ## 5. The reduction -/

/-- **Lemma 7 for one value of `h`**; `k` stands for `h`. -/
theorem reduction_eig (hd : 1 ≤ d) (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) {Q : ℝ → ℝ} (hQ0 : ∀ s, 0 ≤ Q s)
    (hQR : Rapid Q) {R : ℝ} (hDc : BR d (R + 1 / 2) ⊆ centredCell d ℓ) {y : ℕ → ℝ}
    (hy : ∀ i, |y i| ≤ Q (e i / k) ^ 4) {L G E : ℝ} (hL0 : 0 ≤ L) (hG0 : 0 ≤ G) (hE0 : 0 ≤ E)
    (hL : ∀ x ∈ BR d (R + 1 / 2), ∑' i, Q (e i / k) ^ 4 * ‖φ i x‖ ^ 2 ≤ L)
    (hG : ∀ x ∈ BR d R, ∑' i, Q (e i / k) ^ 6 * ‖φ i x‖ ^ 2 ≤ G)
    (hfar : ∀ y ∈ BR d R,
      ∫ x in tcell d ℓ ∩ {x | ∀ a : Fin d → ℤ, 1 / 16 ≤ ‖x - y - latticeVec ℓ a‖},
        ‖tker k e φ Q x y‖ ^ 2 ≤ E) (g : LR d R) :
    (∫ x in BR d R, g x * ∑' i, y i * ‖φ i x‖ ^ 2) ^ 2 ≤
      2 * (volume.real (BR d (R + 1 / 2)) * L) *
        (∫ x in BR d R, ∫ y in BR d R, g x * g y * ‖tker k e φ (fun s => Q s ^ 2) x y‖ ^ 2) +
      2 * (G * E) * (volume.real (BR d R) * ‖g‖ ^ 2) := by
  obtain ⟨β, hβ, hβs⟩ := exists_beta hE hd hℓ hk hu hup
  have hφ : ∀ i, Continuous (φ i) := fun i => (hE.smooth i).continuous
  set q : ℕ → ℝ := fun i => Q (e i / k) with hqdef
  have hq : ∀ i, 0 ≤ q i := fun i => hQ0 _
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, |Q s| ≤ M := by simpa using hQR 0
  have hs : Summable fun i => q i * β i ^ 2 := by simpa [q, abs_of_nonneg (hQ0 _)] using hβs Q hQR
  have hsn : ∀ n : ℕ, Summable fun i => q i ^ (n + 1) * β i ^ 2 := fun n => by
    simpa [q, abs_of_nonneg (hQ0 _)] using hβs _ (rapid_pow hQR n)
  set Dp := pset ℓ (BR d (R + 1 / 2)) with hDp
  have hDm : MeasurableSet Dp := measurableSet_pset ℓ measurableSet_ball
  have hTm : MeasurableSet (tcell d ℓ) := (isTiling_statementCell (d := d) hℓ).measurableSet
  have hvol := volume_pset hℓ measurableSet_ball hDc
  have hfin := volume_tcell_lt d ℓ
  have hT1 : IsFiniteMeasure (volume.restrict (tcell d ℓ)) := ⟨by simpa using hfin⟩
  have hT2 : IsFiniteMeasure (volume.restrict (tcell d ℓ ∩ Dp)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol.trans_lt measure_ball_lt_top⟩
  have hkc : Continuous fun p : Pos d × Pos d => kq φ q p.1 p.2 := continuous_kq hφ hβ hq hs
  have hkb := norm_kq_le hβ hq hs
  -- windows on the periodic set
  have hL' : ∀ x ∈ Dp, ∑' i, q i ^ 4 * ‖φ i x‖ ^ 2 ≤ L := fun x hx => by
    obtain ⟨a, ha⟩ := hx
    have h1 := hL _ ha
    simpa only [fun i => hE.per i a x] using h1
  have key := reduction_core (μ := volume.restrict (BR d R)) (ν := volume.restrict (tcell d ℓ ∩ Dp))
    hφ hβ hq (M := M) (fun i => (le_abs_self _).trans (hM _)) hs hy (integrable_LR g)
    (L := volume.real (BR d (R + 1 / 2)) * L) (G := G) (E := E) ?_ hG0 hE0 ?_ ?_ ?_
  · refine key.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (sq_integral_abs_le g) (by positivity)
  · -- Bessel's inequality
    intro i J
    have h1 := hasSum_on hE hDm (hφ i) (hβ i)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      (sum_le_hasSum J (fun j _ => sq_nonneg _) h1)
    rw [← RCLike.norm_conj, ← integral_conj]
    congr 2
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [mul_comm]
  · -- the window for `Q⁴`
    intro I
    have h1 : ∀ i, Integrable (fun x => q i ^ 4 * ‖φ i x‖ ^ 2) (volume.restrict (tcell d ℓ ∩ Dp)) :=
      fun i => .of_bound (Continuous.aestronglyMeasurable (by have := hφ i; fun_prop))
        (q i ^ 4 * β i ^ 2) (.of_forall fun x => by
          have := hq i; have := hβ i x
          rw [Real.norm_of_nonneg (by positivity)]; gcongr)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => h1 i]
    refine (setIntegral_mono_on (g := fun _ => L) (integrable_finsetSum _ fun i _ => h1 i)
      (integrable_const _) (hTm.inter hDm) fun x hx => ?_).trans ?_
    · exact ((summable_dens hβ (fun i => pow_nonneg (hq i) 4) (hsn 3) x).sum_le_tsum I
        fun i _ => mul_nonneg (pow_nonneg (hq i) 4) (sq_nonneg _)).trans (hL' x hx.2)
    · rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono measure_ball_lt_top.ne hvol) hL0
  · -- the window for `Q⁶`
    refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun x hx I => ?_)
    exact ((summable_dens hβ (fun i => pow_nonneg (hq i) 6) (hsn 5) x).sum_le_tsum I
      fun i _ => mul_nonneg (pow_nonneg (hq i) 6) (sq_nonneg _)).trans (hG x hx)
  · -- the kernel outside of the cut-off
    refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun y hy I => ?_)
    have hc : Continuous fun x => kq φ q x y := hkc.comp (by fun_prop : Continuous fun x => (x, y))
    have h1 := hasSum_on hE hDm.compl hc fun x => hkb x y
    have h2 : ∀ i, (q i : ℂ) * conj (φ i y) - ∫ x in tcell d ℓ ∩ Dp, conj (φ i x) * kq φ q x y =
        ∫ x in tcell d ℓ ∩ Dpᶜ, conj (φ i x) * kq φ q x y := fun i => by
      rw [← coef_kq hE hβ hq hs hfin i y, sub_eq_iff_eq_add, add_comm,
        ← sdiff_eq, integral_inter_add_sdiff hDm]
      refine Integrable.of_bound (C := β i * ∑' i, q i * β i ^ 2)
        (Continuous.aestronglyMeasurable (by have := hφ i; fun_prop)) (.of_forall fun x => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hβ i x) (hkb x y) (norm_nonneg _) ((norm_nonneg _).trans (hβ i x))
    simp_rw [h2]
    refine (sum_le_hasSum I (fun j _ => sq_nonneg _) h1).trans (le_trans ?_ (hfar y hy))
    refine setIntegral_mono_set ?_ (.of_forall fun x => sq_nonneg _) (.of_forall ?_)
    · refine IntegrableOn.mono_set (t := tcell d ℓ) ?_ inter_subset_left
      exact Integrable.of_bound (C := (∑' i, q i * β i ^ 2) ^ 2)
        (hc.norm.pow 2).aestronglyMeasurable
        (.of_forall fun x => by
          rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hkb x y) 2)
    · rintro x ⟨hx1, hx2⟩
      refine ⟨hx1, fun a => ?_⟩
      by_contra h3
      refine hx2 ⟨-a, ?_⟩
      change x + latt ℓ (-a) ∈ _
      rw [map_neg, ← sub_eq_add_neg, mem_ball_zero_iff]
      have h4 : ‖x - latt ℓ a‖ ≤ ‖x - y - latticeVec ℓ a‖ + ‖y‖ := by
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1
        change x - latt ℓ a = x - y - latt ℓ a + y
        abel
      have h5 : ‖y‖ < R := mem_ball_zero_iff.1 hy
      push Not at h3
      linarith

end C7

end NextOrder.OneTheorem.Upper
