import Results.Wall.Defs
import Results.Wall.Stability
import Results.Wall.TwoKin
import Results.Wall.TwoPair
import Results.Wall.TwoCharge
import Results.Wall.Locality
import Results.Wall.Filters
import Results.Wall.Forms
import Results.Wall.Smear
import Results.Wall.TwoSided.Cross

/-! Package A17: the energy changes only in second order under `e^{±tM}`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace TwoSidedAux

variable {n : ℕ}

/-- `Σ ∫ conj ∇Φ · ∇Ψ`. -/
def kc (Φ Ψ : H1State n) : ℂ :=
  ∑ s, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x

/-- On the diagonal `kc` is the kinetic energy. -/
theorem kc_self_re (Φ : H1State n) : (kc Φ Φ).re = Φ.kinetic := by
  unfold kc D69N.H1State.kinetic
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ x, starRingEnd ℂ (Φ.grad j a s x) * Φ.grad j a s x
      = ((‖Φ.grad j a s x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.conj_mul']; push_cast; ring
  simp only [h]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- The form of the molecular Hamiltonian, split into kinetic and potential parts. -/
theorem form_split (mol : Molecule) (Φ Ψ : H1State n) :
    (molHam mol n 0).form Φ Ψ = (1 / 2 : ℂ) * kc Φ Ψ + cr (coulomb mol n) Φ Ψ := by
  have h0 : (molHam mol n 0).B = 0 := rfl
  have hk : (∑ s, ∑ j, ∑ a, ∫ x, (((molHam mol n 0).α (x j) / 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x)) = (1 / 2 : ℂ) * kc Φ Ψ := by
    unfold kc
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [molHam]
    push_cast
    ring
  unfold Ham.form
  rw [hk, h0]
  simp only [zero_apply, inner_zero_right, add_zero]
  rfl

/-- The real part of the energy form. -/
theorem energyForm_re (mol : Molecule) (Φ Ψ : H1State n) :
    (energyForm (1 / 2) 1 n mol Φ.toForm Ψ.toForm).re
      = (1 / 2) * (kc Φ Ψ).re + (cr (coulomb mol n) Φ Ψ).re := by
  have h := molHam_form mol n 0 Φ Ψ
  rw [zero_apply, inner_zero_right, add_zero, form_split] at h
  rw [← h]
  simp [Complex.mul_re]

/-- The energy of a state. -/
theorem energy_split (mol : Molecule) (Φ : H1State n) :
    energy (1 / 2) 1 mol Φ = (1 / 2) * Φ.kinetic + (cr (coulomb mol n) Φ Φ).re := by
  have h := molHam_en mol n 0 Φ
  rw [zero_apply, inner_zero_right, Complex.zero_re, add_zero] at h
  rw [← h]
  unfold Ham.en
  rw [form_split, ← kc_self_re Φ]
  simp [Complex.mul_re]

/-- The energy is at least the ground state energy. -/
theorem le_energy (mol : Molecule) (Φ : H1State n) :
    E_hartree n mol * Φ.normSq ≤ energy (1 / 2) 1 mol Φ := by
  have h1 := (molHam_nice mol (n := n) (B := 0) (IsSelfAdjoint.zero _)).inf_le Φ
  rw [molHam_inf_zero, molHam_en, zero_apply, inner_zero_right, Complex.zero_re,
    add_zero] at h1
  exact h1

/-- The norm of a state is nonnegative. -/
theorem normSq_nonneg' (Φ : H1State n) : 0 ≤ Φ.normSq :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- The Coulomb potential is a weight. -/
theorem wt_coulomb (mol : Molecule) : Wt (coulomb mol n) := by
  obtain ⟨w₁, w₂, h1, h2, h⟩ := (molHam_nice mol (n := n) (B := 0) (IsSelfAdjoint.zero _)).split
  exact Wt.of_sub_formWeight h1 h2 h

/-- The short part of the repulsion is a weight. -/
theorem wt_vshort (σ : Smear) : Wt (vshort σ (n := n)) := by
  refine ⟨?_, fun Φ s => integrable_vshort σ Φ s⟩
  have hg : Measurable σ.g := (Smear.g_smooth σ).continuous.measurable
  have h0 : Measurable σ.g0 := (measurable_const.div measurable_norm).sub hg
  refine Measurable.aestronglyMeasurable ?_
  unfold vshort
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    h0.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))

/-- `𝔻` is bounded, hence a weight. -/
theorem wt_dd (σ : Smear) (mol : Molecule) : Wt (dd σ mol (n := n)) := by
  have hg : Continuous σ.g := (Smear.g_smooth σ).continuous
  have hb : ∀ y, |σ.g y| ≤ σ.g 0 := fun y => by
    rw [abs_of_nonneg (Smear.g_bounds σ y).1]; exact (Smear.g_bounds σ y).2
  have hnp : ∀ z, |npot σ.g mol z| ≤ ∑ m, (mol.charge m : ℝ) * σ.g 0 := fun z => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)
  refine Wt.of_bounded ?_ (C := (∑ _i : Fin n, ∑ _j : Fin n, σ.g 0)
    + 2 * (∑ _i : Fin n, ∑ m, (mol.charge m : ℝ) * σ.g 0)
    + |∑ l, (mol.charge l : ℝ) * npot σ.g mol (mol.pos l)|) fun x => ?_
  · refine Continuous.aestronglyMeasurable ?_
    unfold dd npot
    fun_prop
  · unfold dd
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) le_rfl)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hb _))
    · rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hnp _)) two_pos.le

/-- The expectation of the short repulsion is nonnegative. -/
theorem avg_vshort_nonneg (σ : Smear) (Φ : H1State n) : 0 ≤ avg (vshort σ) Φ.ψ := by
  refine Finset.sum_nonneg fun s _ => integral_nonneg_of_ae ?_
  have h : ∀ᵐ x : Pos n, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    rw [eventually_imp_distrib_left]
    exact ae_ne_pair
  filter_upwards [h] with x hx
  refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_) (sq_nonneg _)
  have hij : i ≠ j := (Finset.mem_filter.1 hj).2.ne
  have h1 := Smear.g_le σ (sub_ne_zero.2 (hx i j hij))
  unfold cou at h1
  unfold Smear.g0
  linarith

/-- The expectation of `𝔻` is nonnegative. -/
theorem avg_dd_nonneg (σ : Smear) (mol : Molecule) (Φ : H1State n) :
    0 ≤ avg (dd σ mol) Φ.ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun x =>
    mul_nonneg (dd_nonneg σ mol x) (sq_nonneg _)

/-- A sum of one-electron functions that vanish on the windows commutes with the site operators. -/
theorem commute_siteOp {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3)
    (w : Fin m → Fin k → ℝ) {h : E3 → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ y, |h y| ≤ C)
    (h0 : ∀ j, ∀ y ∈ win ρ (p j), h y = 0) :
    Commute (siteOp T p w n)
      (mulOp fun x : Pos n => ((∑ i, h (x i) : ℝ) : ℂ)) := by
  unfold siteOp
  refine Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun α _ => ?_
  refine Commute.smul_left ?_ _
  refine LocalIn.comm_mul (U := win ρ (p j)) measurableSet_ball (Test.op_local (T α) (p j))
    (C := ∑ _i : Fin n, C) ?_ (fun x => ?_) (fun π x => ?_) (fun x x' h1 h2 => ?_)
  · exact Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i))
  · rw [Complex.norm_real]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC _)
  · exact congrArg Complex.ofReal (Equiv.sum_comp π fun i => h (x i))
  · refine congrArg Complex.ofReal (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : x i ∈ win ρ (p j)
    · rw [h0 j _ hi, h0 j _ ((h1 i).1 hi)]
    · rw [h2 i hi]

/-- An operator that commutes with `M` has the same matrix element between `e^{tM}Φ` and
`e^{-tM}Ψ` as between `Φ` and `Ψ`. -/
theorem inner_exp_commute {M B : Sec n →L[ℂ] Sec n} (hM : IsSelfAdjoint M) (hc : Commute M B)
    (t : ℝ) (u v : Sec n) :
    inner ℂ (NormedSpace.exp ((t : ℂ) • M) u) (B (NormedSpace.exp (((-t : ℝ) : ℂ) • M) v))
      = inner ℂ u (B v) := by
  have h1 : Commute (NormedSpace.exp (((-t : ℝ) : ℂ) • M)) B := by
    let : NormedAlgebra ℚ (Sec n →L[ℂ] Sec n) :=
      NormedAlgebra.restrictScalars ℚ ℂ (Sec n →L[ℂ] Sec n)
    exact (hc.smul_left _).exp_left
  have h2 : B (NormedSpace.exp (((-t : ℝ) : ℂ) • M) v)
      = NormedSpace.exp (((-t : ℝ) : ℂ) • M) (B v) :=
    (congrArg (fun A : Sec n →L[ℂ] Sec n => A v) h1.eq).symm
  rw [h2]
  exact TwoKinAux.inner_exp hM t u (B v)

/-- The short part of the nuclear attraction does not see `e^{±tM}`. -/
theorem cr_nuc {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3)
    (w : Fin m → Fin k → ℝ) (σ : Smear) (mol : Molecule) (hση : σ.η ≤ ρ)
    (hfar : ∀ j l, 10 * ρ ≤ ‖mol.pos l - p j‖)
    (hF : Wt fun x : Pos n => ∑ i, npot σ.g0 mol (x i)) (t : ℝ) (Φ Φp Φm : H1State n)
    (hp : Φp.toL2 = expOp t (siteOp T p w) n Φ.toL2)
    (hm : Φm.toL2 = expOp (-t) (siteOp T p w) n Φ.toL2) :
    cr (fun x => ∑ i, npot σ.g0 mol (x i)) Φp Φm
      = cr (fun x => ∑ i, npot σ.g0 mol (x i)) Φ Φ := by
  have hg : Measurable σ.g := (Smear.g_smooth σ).continuous.measurable
  have h0 : Measurable σ.g0 := (measurable_const.div measurable_norm).sub hg
  have hfm : Measurable (npot σ.g0 mol) :=
    Finset.measurable_sum _ fun l _ => (h0.comp (measurable_id.sub_const _)).const_mul _
  -- a lower bound for the one-electron function
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, -B ≤ npot σ.g0 mol y := by
    refine ⟨∑ l, (mol.charge l : ℝ) * σ.g 0, Finset.sum_nonneg fun l _ =>
      mul_nonneg (Nat.cast_nonneg _) (Smear.g_bounds σ 0).1, fun y => ?_⟩
    unfold npot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := (Smear.g_bounds σ (y - mol.pos l)).2
    have h2 : (0 : ℝ) ≤ 1 / ‖y - mol.pos l‖ := by positivity
    unfold Smear.g0
    linarith
  -- truncation
  obtain ⟨h, hh⟩ : ∃ h : ℕ → E3 → ℝ, h = fun (K : ℕ) y => min (npot σ.g0 mol y) (K : ℝ) := ⟨_, rfl⟩
  have hhm : ∀ K, Measurable (h K) := fun K => by
    rw [hh]; exact hfm.min measurable_const
  have hhb : ∀ (K : ℕ) y, |h K y| ≤ B + K := fun K y => by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [hh, abs_le]
    refine ⟨le_min ?_ ?_, (min_le_right _ _).trans (by linarith)⟩
    · linarith [hB y]
    · linarith
  have hh0 : ∀ (K : ℕ) j, ∀ y ∈ win ρ (p j), h K y = 0 := by
    intro K j y hy
    have hz : npot σ.g0 mol y = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have h1 : σ.η ≤ ‖y - mol.pos l‖ := by
        have h2 : ‖y - p j‖ < 4 * ρ := mem_ball_iff_norm.1 hy
        have h3 := hfar j l
        have h4 : ‖mol.pos l - p j‖ ≤ ‖y - mol.pos l‖ + ‖y - p j‖ := by
          rw [norm_sub_rev y (mol.pos l)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans (le_refl _)
        have h5 : 0 ≤ ρ := σ.η0.le.trans hση
        linarith
      have h6 : σ.g0 (y - mol.pos l) = 0 := by
        unfold Smear.g0
        rw [Smear.g_eq σ h1, cou, sub_self]
      rw [h6, mul_zero]
    rw [hh]
    simp only [hz]
    exact min_eq_left (Nat.cast_nonneg K)
  have hGm : ∀ K, Measurable fun x : Pos n => ∑ i, h K (x i) := fun K =>
    Finset.measurable_sum _ fun i _ => (hhm K).comp (measurable_pi_apply i)
  have hGb : ∀ (K : ℕ) (x : Pos n), |∑ i, h K (x i)| ≤ ∑ _i : Fin n, (B + K) := fun K x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hhb K _)
  have hGw : ∀ K, Wt fun x : Pos n => ∑ i, h K (x i) := fun K =>
    Wt.of_bounded (hGm K).aestronglyMeasurable (hGb K)
  have heq : ∀ K, cr (fun x : Pos n => ∑ i, h K (x i)) Φp Φm
      = cr (fun x : Pos n => ∑ i, h K (x i)) Φ Φ := by
    intro K
    have hmul := (isMul_mulOp (n := n) (F := fun x => ((∑ i, h K (x i) : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp (hGm K)) (C := ∑ _i : Fin n, (B + K))
      (fun x => (Complex.norm_real _).trans_le (hGb K x))
      (fun π x => congrArg Complex.ofReal (Equiv.sum_comp π fun i => h K (x i)))).1
    rw [← inner_mul_eq_cr hmul, ← inner_mul_eq_cr hmul, hp, hm]
    exact inner_exp_commute (siteOp_sa T p w n)
      (commute_siteOp T p w (hhm K) (hhb K) (hh0 K)) t _ _
  -- dominating function
  have hdom : ∀ᵐ x : Pos n, ∀ i l, x i ≠ mol.pos l := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro l
    exact ae_ne_point i _
  have hle : ∀ K, ∀ᵐ x : Pos n, |∑ i, h K (x i)| ≤ |∑ i, npot σ.g0 mol (x i)| := by
    intro K
    filter_upwards [hdom] with x hx
    have hpos : ∀ i, 0 ≤ npot σ.g0 mol (x i) := by
      intro i
      refine Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) ?_
      have h1 := Smear.g_le σ (sub_ne_zero.2 (hx i l))
      unfold cou at h1
      unfold Smear.g0
      linarith
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hpos i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hh, abs_of_nonneg (le_min (hpos i) (Nat.cast_nonneg K))]
    exact min_le_left _ _
  have hlim : ∀ x : Pos n, Tendsto (fun K => ∑ i, h K (x i)) atTop
      (𝓝 (∑ i, npot σ.g0 mol (x i))) := by
    intro x
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K0, hK0⟩ := exists_nat_ge (npot σ.g0 mol (x i))
    filter_upwards [eventually_ge_atTop K0] with K hK
    rw [hh]
    exact (min_eq_left (hK0.trans (Nat.cast_le.2 hK))).symm
  have t1 := tendsto_cr hGw hF hle hlim Φp Φm
  have t2 := tendsto_cr hGw hF hle hlim Φ Φ
  simp only [heq] at t1
  exact tendsto_nhds_unique t1 t2

/-- The difference of the energies, with the parts that do not change removed. -/
theorem diff_eq {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3)
    (w : Fin m → Fin k → ℝ) (σ : Smear) (mol : Molecule)
    (hsep : ∀ l m, l ≠ m → σ.η ≤ ‖mol.pos l - mol.pos m‖) (hση : σ.η ≤ ρ)
    (hfar : ∀ j l, 10 * ρ ≤ ‖mol.pos l - p j‖) (t : ℝ) (Φ Φp Φm : H1State n)
    (hp : Φp.toL2 = expOp t (siteOp T p w) n Φ.toL2)
    (hm : Φm.toL2 = expOp (-t) (siteOp T p w) n Φ.toL2) :
    (energyForm (1 / 2) 1 n mol Φp.toForm Φm.toForm).re - energy (1 / 2) 1 mol Φ
      = (1 / 2) * ((kc Φp Φm).re - Φ.kinetic)
        + ((cr (vshort σ) Φp Φm).re - avg (vshort σ) Φ.ψ)
        + (1 / 2) * ((cr (dd σ mol) Φp Φm).re - avg (dd σ mol) Φ.ψ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = σ.g 0 / 2 * (n + ∑ m, (mol.charge m : ℝ) ^ 2) := ⟨_, rfl⟩
  have hF : (fun x : Pos n => ∑ i, npot σ.g0 mol (x i))
      = fun x => ((vshort σ x + (1 / 2) * dd σ mol x) - c * 1) - coulomb mol n x := by
    funext x
    rw [coulomb_eq σ mol hsep x, hc]
    ring
  have h1 : Wt fun _ : Pos n => (1 : ℝ) :=
    Wt.of_bounded aestronglyMeasurable_const (C := 1) fun _ => by simp
  have hV := wt_vshort (n := n) σ
  have hD := (wt_dd (n := n) σ mol).const_mul (1 / 2)
  have hC := wt_coulomb (n := n) mol
  have hFw : Wt fun x : Pos n => ∑ i, npot σ.g0 mol (x i) := by
    rw [hF]; exact ((hV.add hD).sub (h1.const_mul c)).sub hC
  have split : ∀ Ψ₁ Ψ₂ : H1State n, cr (coulomb mol n) Ψ₁ Ψ₂
      = cr (vshort σ) Ψ₁ Ψ₂ + (1 / 2 : ℂ) * cr (dd σ mol) Ψ₁ Ψ₂
        - (c : ℂ) * cr (fun _ => 1) Ψ₁ Ψ₂ - cr (fun x => ∑ i, npot σ.g0 mol (x i)) Ψ₁ Ψ₂ := by
    intro Ψ₁ Ψ₂
    have e : coulomb mol n = fun x => ((vshort σ x + (1 / 2) * dd σ mol x) - c * 1)
        - ∑ i, npot σ.g0 mol (x i) := by
      funext x
      have := congrFun hF x
      linarith
    rw [e, cr_sub ((hV.add hD).sub (h1.const_mul c)) hFw, cr_sub (hV.add hD) (h1.const_mul c),
      cr_add hV hD, cr_const_mul, cr_const_mul]
    push_cast
    ring
  have hN : cr (fun _ => 1) Φp Φm = cr (fun _ => 1) Φ Φ := by
    rw [← inner_eq_cr_one, ← inner_eq_cr_one, hp, hm]
    exact TwoKinAux.inner_exp (siteOp_sa T p w n) t _ _
  rw [energyForm_re, energy_split, split Φp Φm, split Φ Φ, hN,
    cr_nuc T p w σ mol hση hfar hFw t Φ Φp Φm hp hm, ← cr_self_re (vshort σ),
    ← cr_self_re (dd σ mol)]
  have half : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2) * z.re := fun z => by
    simp [Complex.mul_re]
  simp only [Complex.add_re, Complex.sub_re, half]
  ring

end TwoSidedAux

open TwoSidedAux

/-- `|Re ⟨e^{tM}Φ, H e^{-tM}Φ⟩ - ⟨Φ, HΦ⟩| ≤ C t² ⟨Φ, (H - E + N)Φ⟩`, uniformly in the molecule and
in the number of windows. -/
theorem two_sided (c : Cls) {ρ : ℝ} {k : ℕ} (T : Fin k → Test ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (mol : Molecule), c.Mem N mol → ∀ (m : ℕ) (p : Fin m → E3),
      (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) → (∀ j l, 10 * ρ ≤ ‖mol.pos l - p j‖) →
        ∀ w : Fin m → Fin k → ℝ, IsWeight w → ∀ (Φ : H1State N) (t : ℝ), |t| ≤ 1 →
          ∃ Φp Φm : H1State N, Φp.toL2 = expOp t (siteOp T p w) N Φ.toL2 ∧
            Φm.toL2 = expOp (-t) (siteOp T p w) N Φ.toL2 ∧
            |(energyForm (1 / 2) 1 N mol Φp.toForm Φm.toForm).re - energy (1 / 2) 1 mol Φ|
              ≤ C * t ^ 2 * (energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq
                + N * Φ.normSq) := by
  -- the right side is nonnegative, and the case `M = 0` is trivial
  have hB : ∀ (N : ℕ) (mol : Molecule) (Φ : H1State N),
      0 ≤ energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq + N * Φ.normSq := by
    intro N mol Φ
    have h1 := le_energy mol Φ
    have h2 : (0 : ℝ) ≤ N * Φ.normSq := mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg' Φ)
    linarith
  have triv : ∀ (C : ℝ), 0 ≤ C → ∀ (N : ℕ) (mol : Molecule) (m : ℕ) (p : Fin m → E3)
      (w : Fin m → Fin k → ℝ) (Φ : H1State N) (t : ℝ), siteOp T p w N = 0 →
      ∃ Φp Φm : H1State N, Φp.toL2 = expOp t (siteOp T p w) N Φ.toL2 ∧
        Φm.toL2 = expOp (-t) (siteOp T p w) N Φ.toL2 ∧
        |(energyForm (1 / 2) 1 N mol Φp.toForm Φm.toForm).re - energy (1 / 2) 1 mol Φ|
          ≤ C * t ^ 2 * (energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq
            + N * Φ.normSq) := by
    intro C hC N mol m p w Φ t h0
    have he : ∀ s : ℝ, Φ.toL2 = expOp s (siteOp T p w) N Φ.toL2 := fun s => by
      unfold expOp
      rw [h0, smul_zero, NormedSpace.exp_zero]
      rfl
    refine ⟨Φ, Φ, he t, he (-t), ?_⟩
    rw [energyForm_re, energy_split, kc_self_re, sub_self, abs_zero, ← energy_split]
    exact mul_nonneg (mul_nonneg hC (sq_nonneg _)) (hB N mol Φ)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨0, le_rfl, fun N mol _ m p _ _ w _ Φ t _ => ?_⟩
    refine triv 0 le_rfl N mol m p w Φ t ?_
    simp [siteOp]
  have hρ : 0 < ρ := Test.rho_pos (T ⟨0, hk⟩)
  obtain ⟨σ, hσ⟩ := exists_smear (η := min ρ (min (c.δ / 16) 1))
    (lt_min hρ (lt_min (by linarith [c.δ0]) one_pos)) ((min_le_right _ _).trans (min_le_right _ _))
  have hσρ : σ.η ≤ ρ := hσ ▸ min_le_left _ _
  have hσδ : σ.η ≤ c.δ / 16 := hσ ▸ (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨C1, hC1, h1⟩ := two_kin T
  obtain ⟨C2, hC2, h2⟩ := two_pair T σ
  obtain ⟨C3, hC3, h3⟩ := two_charge T σ hσρ
  obtain ⟨C4, hC4, h4⟩ := stability c σ hσδ
  refine ⟨(C1 + C2 + C3) * (C4 + 1), by positivity, fun N mol hmem m p hp hfar w hw Φ t ht => ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine triv _ (by positivity) 0 mol m p w Φ t ?_
    simp [siteOp, Test.op, filtT, filtS]
  obtain ⟨Φp, Φm, ep, em, hK⟩ := h1 m p hp w hw N Φ t ht
  refine ⟨Φp, Φm, ep, em, ?_⟩
  have hV := h2 m p hp w hw N Φ Φp Φm t ht ep em
  have hD := h3 mol m p hp w hw N Φ Φp Φm t ht ep em
  have hst := ((h4 N mol hN hmem).2 Φ).1
  have hsep : ∀ l l', l ≠ l' → σ.η ≤ ‖mol.pos l - mol.pos l'‖ := fun l l' hl =>
    (hσδ.trans (by linarith [c.δ0])).trans (hmem.separated l l' hl)
  rw [diff_eq T p w σ mol hsep hσρ hfar t Φ Φp Φm ep em]
  change |(kc Φp Φm).re - Φ.kinetic| ≤ C1 * t ^ 2 * (Φ.kinetic + N * Φ.normSq) at hK
  change |(cr (vshort σ) Φp Φm).re - avg (vshort σ) Φ.ψ|
    ≤ C2 * t ^ 2 * (avg (vshort σ) Φ.ψ + N * Φ.normSq) at hV
  change |(cr (dd σ mol) Φp Φm).re - avg (dd σ mol) Φ.ψ|
    ≤ C3 * t ^ 2 * (avg (dd σ mol) Φ.ψ + avg (vshort σ) Φ.ψ + N * Φ.normSq) at hD
  have hK0 : 0 ≤ Φ.kinetic := Φ.kinetic_nonneg
  have hV0 := avg_vshort_nonneg σ Φ
  have hD0 := avg_dd_nonneg σ mol Φ
  have hn : (0 : ℝ) ≤ N * Φ.normSq := mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg' Φ)
  have hE := le_energy mol Φ
  have hX : 0 ≤ energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq := sub_nonneg.2 hE
  generalize (kc Φp Φm).re - Φ.kinetic = dK at hK ⊢
  generalize (cr (vshort σ) Φp Φm).re - avg (vshort σ) Φ.ψ = dV at hV ⊢
  generalize (cr (dd σ mol) Φp Φm).re - avg (dd σ mol) Φ.ψ = dD at hD ⊢
  generalize avg (vshort σ) Φ.ψ = V at *
  generalize avg (dd σ mol) Φ.ψ = D at *
  generalize Φ.kinetic = K at *
  generalize (N : ℝ) * Φ.normSq = n' at *
  generalize energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq = X at *
  have hS : K + V + D + n' ≤ (C4 + 1) * (X + n') := by nlinarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have a1 : |dK| ≤ C1 * t ^ 2 * (K + V + D + n') :=
    hK.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC1 ht2))
  have a2 : |dV| ≤ C2 * t ^ 2 * (K + V + D + n') :=
    hV.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC2 ht2))
  have a3 : |dD| ≤ C3 * t ^ 2 * (K + V + D + n') :=
    hD.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC3 ht2))
  have a4 : |1 / 2 * dK + dV + 1 / 2 * dD| ≤ |dK| + |dV| + |dD| := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_nonneg dK, abs_nonneg dD]
  have a5 := mul_le_mul_of_nonneg_left hS (mul_nonneg (add_nonneg (add_nonneg hC1 hC2) hC3) ht2)
  nlinarith

end Results.Wall
