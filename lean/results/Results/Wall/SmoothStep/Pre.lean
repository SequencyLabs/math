import Results.Wall.SmoothStep.Tools
import Results.Wall.SmoothStep.Scale

/-! Factorisation in `x`, transfer of `ten` to the other factor, and orthogonality. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- `lam2` does not depend on `x`. -/
theorem lam2_update (z : Pos (n + 2)) (x : E3) :
    lam2 ρ (Function.update z 0 x) = lam2 ρ z := by
  rw [lam2_eq, lam2_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [Function.update_of_ne (Fin.succ_ne_zero j)]

/-- `zet` does not depend on `x`. -/
theorem zet_update (I i : ℕ) (z : Pos (n + 2)) (x : E3) :
    zet ρ I i (Function.update z 0 x) = zet ρ I i z := by
  simp only [zet_eq, cut, lam2_update]

/-- The `(c, y)` derivatives of `zet` do not depend on `x`. -/
theorem pd_zet_update (hρ : 0 < ρ) (I i : ℕ) (z : Pos (n + 2)) (x : E3) (k : Fin (n + 1))
    (a : Fin 3) :
    pd (zet ρ I i) k.succ a (Function.update z 0 x) = pd (zet ρ I i) k.succ a z := by
  simp only [zet_eq, pd_cut_succ hρ flat_st, lam2_update,
    Function.update_of_ne (Fin.succ_ne_zero k)]

/-- The second derivatives of `zet` do not depend on `x`. -/
theorem lap_zet_update (hρ : 0 < ρ) (I i : ℕ) (z : Pos (n + 2)) (x : E3) :
    lap (zet ρ I i) (Function.update z 0 x) = lap (zet ρ I i) z := by
  simp only [lap, zet_eq, pd_pd_cut hρ flat_st, lam2_update,
    Function.update_of_ne (Fin.succ_ne_zero _)]

/-- The weak derivative of a `ten` is the `ten` of the weak derivative. -/
theorem uniq_g {χ θ : E3 → ℂ} (hχ : MemLp χ 2 volume) (hθ : MemLp θ 2 volume)
    {Y Y₀ : ZState r n} (h : ∀ l, Y.w l =ᵐ[volume] ten χ θ (Y₀.w l))
    (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n) :
    Y.g j a l =ᵐ[volume] ten χ θ (Y₀.g j a l) := by
  have h1 := ((tenZ χ θ hχ hθ Y₀).weak j a l).congr_ae (h l).symm (EventuallyEq.refl _ _)
  exact HasWeakPartial.ae_eq (Y.weak j a l) h1
    ((Y.g_memLp j a l).locallyIntegrable one_le_two)
    (((tenZ χ θ hχ hθ Y₀).g_memLp j a l).locallyIntegrable one_le_two)

/-- The form is linear in a real factor of the second argument, up to null sets. -/
theorem qf_smul_right (A : PairSys ρ R C₁ K₀ ε u) (w w' Y : ZState r n) (c : ℝ)
    (h : ∀ l, w'.w l =ᵐ[volume] fun z => (c : ℂ) * Y.w l z)
    (g : ∀ j a l, w'.g j a l =ᵐ[volume] fun z => (c : ℂ) * Y.g j a l z) :
    A.qf w w' = (c : ℂ) * A.qf w Y := by
  have hz : w'.toZL = (c : ℂ) • Y.toZL := by
    refine PiLp.ext fun l => Lp.ext ?_
    rw [PiLp.smul_apply]
    filter_upwards [toZL_ae w' l, toZL_ae Y l, Lp.coeFn_smul (c : ℂ) (Y.toZL l), h l]
      with z h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, h4, smul_eq_mul]
  have i1 : ∀ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n),
      ∫ z, conj (w.g j a l z) * w'.g j a l z = (c : ℂ) * ∫ z, conj (w.g j a l z) * Y.g j a l z := by
    intro j a l
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [g j a l] with z hz
    rw [hz]
    ring
  have i2 : ∀ l : Lab r n,
      ∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * w'.w l z)
        = (c : ℂ) * ∫ z, ((V0 A.mol A.E C₁ z : ℝ) : ℂ) * (conj (w.w l z) * Y.w l z) := by
    intro l
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h l] with z hz
    rw [hz]
    ring
  have i3 : ∀ (j : Fin (n + 1)) (a : Fin 3) (l : Lab r n),
      ((wt j.succ : ℝ) : ℂ) * ((c : ℂ) * ∫ z, conj (w.g j a l z) * Y.g j a l z)
        = (c : ℂ) * (((wt j.succ : ℝ) : ℂ) * ∫ z, conj (w.g j a l z) * Y.g j a l z) :=
    fun _ _ _ => by ring
  rw [qf_eq, qf_eq, hz, _root_.map_smul, inner_smul_right]
  simp only [i1, i2, i3, ← Finset.mul_sum]
  ring

/-- Only the values of `G` where `θ ≠ 0` enter `ten χ θ G`. -/
theorem ten_supp {χ θ : E3 → ℂ} {G H : Pos (n + 2) → ℂ} (z : Pos (n + 2))
    (h : ∀ x, θ x ≠ 0 → G (Function.update z 0 x) = H (Function.update z 0 x)) :
    ten χ θ G z = ten χ θ H z := by
  unfold ten xint
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : θ x = 0
  · simp [hx]
  · simp only [h x hx]

/-- `ix h (z 0) * G z` in place of `G`, when `θ` lives in `|x| < h`. -/
theorem ten_ix {χ θ : E3 → ℂ} {h : ℝ} (hθ : ∀ x, θ x ≠ 0 → ‖x‖ < h)
    (G : Pos (n + 2) → ℂ) (z : Pos (n + 2)) :
    ten χ θ (fun y => ((ix h (y 0) : ℝ) : ℂ) * G y) z = ten χ θ G z := by
  refine ten_supp z fun x hx => ?_
  rcases ix_cases h x with ⟨_, e⟩ | ⟨e, _⟩
  · simp [e]
  · exact absurd (hθ x hx) e

/-- Moving `ten` to the other factor of the pairing. -/
theorem pair_move {a b : E3 → ℂ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hb' : ∀ x, conj (b x) = b x) {F G : Pos (n + 2) → ℂ} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) :
    ∫ z, conj (ten a b F z) * G z = ∫ z, conj (F z) * ten b (fun x => conj (a x)) G z := by
  rw [adj1 hb (memLp_conj ha) hF hG]
  simp only [Complex.conj_conj, hb']

/-- The bound for `⟨ten a ee F, G⟩`. -/
theorem pair_bound {ι : Type*} [Fintype ι] {a : E3 → ℂ} (ha : MemLp a 2 volume) {h : ℝ}
    (h0 : 0 < h) {F G : ι → Pos (n + 2) → ℂ} (hF : ∀ i, MemLp (F i) 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume) {N T S : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hFN : ∑ i, ∫ z, ‖F i z‖ ^ 2 ≤ N ^ 2) (haT : ∫ x, ‖a x‖ ^ 2 ≤ T ^ 2)
    (hGS : ∑ i, ∫ z, ‖G i z‖ ^ 2 ≤ S ^ 2) :
    ‖∑ i, ∫ z, conj (ten a (bb h) (F i) z) * G i z‖ ≤ N * (T * S) := by
  have ha' := memLp_conj ha
  have e : ∀ i, ∫ z, conj (ten a (bb h) (F i) z) * G i z
      = ∫ z, conj (F i z) * ten (bb h) (fun x => conj (a x)) (G i) z := fun i =>
    pair_move ha (memLp_bb h) (conj_bb h) (hF i) (hG i)
  simp only [e]
  have hm : ∀ i, MemLp (ten (bb h) (fun x => conj (a x)) (G i)) 2 volume := fun i =>
    (ten_bound (memLp_bb h) ha' (hG i)).1
  have hb : ∑ i, ∫ z, ‖ten (bb h) (fun x => conj (a x)) (G i) z‖ ^ 2 ≤ (T * S) ^ 2 := by
    have h1 : ∀ i, ∫ z, ‖ten (bb h) (fun x => conj (a x)) (G i) z‖ ^ 2
        ≤ T ^ 2 * ∫ z, ‖G i z‖ ^ 2 := by
      intro i
      refine (ten_bound (memLp_bb h) ha' (hG i)).2.trans ?_
      simp only [sq_bb h0, one_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right haT (integral_nonneg fun z => sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, mul_pow]
    exact mul_le_mul_of_nonneg_left hGS (sq_nonneg _)
  have h2 := sum_cs1 F _ hF hm hFN hb
  rwa [Real.sqrt_sq hN, Real.sqrt_sq (mul_nonneg hT hS)] at h2

/-- A function orthogonal to the polynomials kills the polynomial part. -/
theorem ten_orth {a : E3 → ℂ} {h : ℝ} (ha : ∀ x, a x ≠ 0 → ‖x‖ < h) {d : ℕ}
    (horth : ∀ F, IsPoly d F → ∫ x, conj (a x) * F x = 0) (χ : E3 → ℂ)
    {Z p : Pos (n + 2) → ℂ} (hZ : ∀ z x, Z (Function.update z 0 x) = Z z)
    (hp : ∀ z, IsPoly d fun x => p (Function.update z 0 x)) (z : Pos (n + 2)) :
    ten χ (fun x => conj (a x)) (fun y => ((ix h (y 0) : ℝ) : ℂ) * (Z y * p y)) z = 0 := by
  rw [ten_ix (fun x hx => ha x (by simpa using hx))]
  unfold ten xint
  have e : (fun x => conj (a x) * (Z (Function.update z 0 x) * p (Function.update z 0 x)))
      = fun x => Z z * (conj (a x) * p (Function.update z 0 x)) := by
    funext x
    rw [hZ]
    ring
  rw [e, integral_const_mul, horth _ (hp z), mul_zero, mul_zero]

/-- The polynomial approximation, cut off by `zet`. -/
theorem rem_facts {I j : ℕ} (hρ : 0 < ρ) (hj : j ≤ I) {h κ : ℝ}
    (hu : ∀ l, MemLp (u l) 2 volume) {p : Lab r n → Pos (n + 2) → ℂ} (hp : ∀ l, Measurable (p l))
    (hpm : ∀ l, MemLp (p l) 2 (volume.restrict (quiet ρ h n)))
    (hmass : mass (fun l z => u l z - p l z) (quiet ρ h n) ≤ κ ^ 2) :
    (∀ l, MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I j z : ℂ) * (u l z - p l z))) 2 volume)
      ∧ ∑ l, ∫ z, ‖((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I j z : ℂ) * (u l z - p l z))‖ ^ 2
        ≤ κ ^ 2 := by
  obtain ⟨sZ, _, pZ⟩ := zet_props hρ hj n
  have hS : MeasurableSet (quiet ρ h n) := by
    have e : quiet ρ h n = {z | ‖z 0‖ < h} ∩ ({z | ‖z 1‖ < 13 / 5 * ρ}
        ∩ ⋂ a : Fin n, {z | 4 * ρ ≤ ‖spec z a‖}) := by
      ext z
      simp [quiet]
    have m : ∀ a : Fin n, Measurable fun z : Pos (n + 2) => ‖spec z a‖ := fun a =>
      (measurable_pi_apply a.succ.succ).norm
    rw [e]
    exact (measurableSet_lt (measurable_pi_apply 0).norm measurable_const).inter
      ((measurableSet_lt (measurable_pi_apply 1).norm measurable_const).inter
        (MeasurableSet.iInter fun a => measurableSet_le measurable_const (m a)))
  have key : ∀ l, MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I j z : ℂ) * (u l z - p l z)))
        2 volume
      ∧ ∫ z, ‖((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I j z : ℂ) * (u l z - p l z))‖ ^ 2
        ≤ ∫ z in quiet ρ h n, ‖u l z - p l z‖ ^ 2 := by
    intro l
    have hd : MemLp ((quiet ρ h n).indicator fun z => u l z - p l z) 2 volume := by
      rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
      exact ((hu l).restrict _).sub (hpm l)
    have hpt : ∀ z, ‖((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I j z : ℂ) * (u l z - p l z))‖
        ≤ ‖(quiet ρ h n).indicator (fun z => u l z - p l z) z‖ := by
      intro z
      by_cases hz : ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I j z : ℂ) * (u l z - p l z)) = 0
      · rw [hz, norm_zero]
        exact norm_nonneg _
      have h1 : ix h (z 0) ≠ 0 := fun e => hz (by simp [e])
      have h2 : zet ρ I j z ≠ 0 := fun e => hz (by simp [e])
      have h3 : ‖z 0‖ < h ∧ ix h (z 0) = 1 := by
        rcases ix_cases h (z 0) with e | ⟨_, e⟩
        · exact e
        · exact absurd e h1
      have h4 := (pZ z).2.2.2 h2
      have hq : z ∈ quiet ρ h n := ⟨h3.1, by linarith [h4.2.1], fun a => (h4.2.2 a).le⟩
      rw [Set.indicator_of_mem hq, h3.2, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pZ z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (pZ z).2.1
    have hm : AEStronglyMeasurable
        (fun z => ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I j z : ℂ) * (u l z - p l z))) volume := by
      have m1 : Measurable fun z : Pos (n + 2) => ((ix h (z 0) : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp ((measurable_ix h).comp (measurable_pi_apply 0))
      have m2 : Measurable fun z : Pos (n + 2) => ((zet ρ I j z : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp sZ.1.continuous.measurable
      exact m1.aestronglyMeasurable.mul (m2.aestronglyMeasurable.mul
        ((hu l).aestronglyMeasurable.sub (hp l).aestronglyMeasurable))
    have hmem := hd.of_le_mul (c := 1) hm (Eventually.of_forall fun z => by
      rw [one_mul]
      exact hpt z)
    refine ⟨hmem, ?_⟩
    rw [← integral_indicator hS]
    have hi : IntegrableOn (fun z => ‖u l z - p l z‖ ^ 2) (quiet ρ h n) volume :=
      sq_int (show MemLp (fun z => u l z - p l z) 2 (volume.restrict (quiet ρ h n)) from
        ((hu l).restrict _).sub (hpm l))
    refine integral_mono (sq_int hmem) (hi.integrable_indicator hS) fun z => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpt z) 2).trans (le_of_eq ?_)
    by_cases hz : z ∈ quiet ρ h n
    · simp only [Set.indicator_of_mem hz]
    · simp [hz]
  exact ⟨fun l => (key l).1, (Finset.sum_le_sum fun l _ => (key l).2).trans hmass⟩

end Results.Wall.SS
