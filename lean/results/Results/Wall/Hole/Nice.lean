import Results.Wall.Smear

/-! Package A25, part 1: the admissible Hamiltonians are nice. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.Hole

/-- The kinetic part of the energy of a Hamiltonian with coefficient `α`. -/
def kin (α : E3 → ℝ) {n : ℕ} (Φ : H1State n) : ℝ :=
  ∑ s, ∑ j, ∑ a, ∫ x, α (x j) / 2 * ‖Φ.grad j a s x‖ ^ 2

/-- The energy as three real terms. -/
theorem en_eq {n : ℕ} (h : Ham n) (Φ : H1State n) :
    h.en Φ = kin h.α Φ + avg h.V Φ.ψ + (inner ℂ Φ.toL2 (h.B Φ.toL2) : ℂ).re := by
  have key : ∀ (c : ℝ) (z : ℂ), (c : ℂ) * (conj z * z) = ((c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro c z
    rw [Complex.conj_mul']
    push_cast
    ring
  unfold Ham.en Ham.form kin avg
  simp only [key, integral_complex_ofReal, Complex.add_re, Complex.re_sum, Complex.ofReal_re]

/-- A measurable function between `0` and a form weight is a form weight. -/
theorem isFormWeight_of_le {n : ℕ} {w v : Pos n → ℝ} (hv : IsFormWeight v) (hm : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (hle : ∀ x, w x ≤ v x) : IsFormWeight w := by
  have hi : ∀ (Φ : H1State n) (s : Spin n), Integrable fun x => w x * ‖Φ.ψ s x‖ ^ 2 := by
    intro Φ s
    refine (hv.integrable Φ s).mono' (hm.aestronglyMeasurable.mul
      ((Φ.ψ_memLp s).aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h0 x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)
  refine ⟨hm, h0, hi, ?_⟩
  obtain ⟨C, hC⟩ := hv.bound
  refine ⟨C, fun Φ => le_trans (Finset.sum_le_sum fun s _ => ?_) (hC Φ)⟩
  exact integral_mono (hi Φ s) (hv.integrable Φ s) fun x =>
    mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)

/-- A nonnegative bounded measurable function is a form weight. -/
theorem isFormWeight_bdd {n : ℕ} {w : Pos n → ℝ} {C : ℝ} (hm : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (hle : ∀ x, w x ≤ C) : IsFormWeight w :=
  isFormWeight_of_le (D69N.IsFormWeight.const ((h0 0).trans (hle 0))) hm h0 hle

/-- The attraction by the nuclei is the attraction weight of `D69N`. -/
theorem sum_npot_cou (mol : Molecule) {n : ℕ} (x : Pos n) :
    ∑ i, npot cou mol (x i) = D69N.attractionWeight mol n x := by
  simp only [npot, cou, D69N.attractionWeight]

/-- `npot σ.g` is nonnegative. -/
theorem npot_g_nonneg (σ : Smear) (mol : Molecule) (z : E3) : 0 ≤ npot σ.g mol z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (σ.g_bounds _).1

/-- The sum `Σ_i g(z - x_i)` is measurable in `x`. -/
theorem measurable_sum_g (σ : Smear) (z : E3) {n : ℕ} :
    Measurable fun x : Pos n => ∑ i, σ.g (z - x i) :=
  Finset.measurable_sum _ fun i _ =>
    σ.g_smooth.continuous.measurable.comp (measurable_const.sub (measurable_pi_apply i))

/-- `0 ≤ Σ_i g(z - x_i) ≤ n g(0)`. -/
theorem sum_g_bounds (σ : Smear) (z : E3) {n : ℕ} (x : Pos n) :
    0 ≤ ∑ i, σ.g (z - x i) ∧ ∑ i, σ.g (z - x i) ≤ n * σ.g 0 := by
  refine ⟨Finset.sum_nonneg fun i _ => (σ.g_bounds _).1, ?_⟩
  calc ∑ i, σ.g (z - x i) ≤ ∑ _i : Fin n, σ.g 0 :=
        Finset.sum_le_sum fun i _ => (σ.g_bounds _).2
    _ = n * σ.g 0 := by simp

/-- The term of the smeared extra charge. -/
def exv {P : Par} (A : Adm P) {n : ℕ} (x : Pos n) : ℝ :=
  A.extra.elim 0 fun e => ∑ i, P.σ.g (x i - e)

/-- The extra term is measurable, nonnegative and bounded. -/
theorem exv_props {P : Par} (A : Adm P) (n : ℕ) :
    Measurable (exv A (n := n)) ∧ (∀ x : Pos n, 0 ≤ exv A x) ∧
      ∀ x : Pos n, exv A x ≤ n * P.σ.g 0 := by
  have hb : 0 ≤ (n : ℝ) * P.σ.g 0 := mul_nonneg (Nat.cast_nonneg _) (P.σ.g_bounds 0).1
  unfold exv
  cases A.extra with
  | none => exact ⟨measurable_const, fun _ => le_rfl, fun _ => hb⟩
  | some e =>
    have e1 : ∀ x : Pos n, ∑ i, P.σ.g (x i - e) = ∑ i, P.σ.g (e - x i) := fun x =>
      Finset.sum_congr rfl fun i _ => by rw [← P.σ.g_neg, neg_sub]
    simp only [Option.elim_some, e1]
    exact ⟨measurable_sum_g _ _, fun x => (sum_g_bounds _ _ x).1,
      fun x => (sum_g_bounds _ _ x).2⟩

/-- The potential of an admissible Hamiltonian is a difference of two form weights. -/
theorem ham_split {P : Par} (A : Adm P) (n : ℕ) :
    ∃ w : Pos n → ℝ, IsFormWeight w ∧
      ∀ᵐ x, (A.ham n).V x = w x - D69N.attractionWeight A.mol n x := by
  set G' : Fin n → Fin n → Pos n → ℝ := fun i j x =>
    if x i = x j then 0 else A.G (x i) (x j) with hG'
  have hm : ∀ i j, Measurable (G' i j) := by
    intro i j
    refine Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
      measurable_const ?_
    have h := A.G_meas.comp (Measurable.prodMk (measurable_pi_apply (X := fun _ : Fin n => E3) i)
      (measurable_pi_apply (X := fun _ : Fin n => E3) j))
    exact h
  have h0 : ∀ i j x, 0 ≤ G' i j x := by
    intro i j x
    simp only [hG']
    split_ifs with h
    · exact le_rfl
    · exact (P.σ.g_bounds _).1.trans (A.G_ge _ _ h)
  have h1 : ∀ i j x, G' i j x ≤ 1 / ‖x i - x j‖ := by
    intro i j x
    simp only [hG']
    split_ifs with h
    · positivity
    · exact A.G_le _ _ h
  obtain ⟨hxm, hx0, hx1⟩ := exv_props A n
  refine ⟨fun x => (∑ i, ∑ j with i < j, G' i j x) + nuclearRepulsion A.mol + exv A x, ?_, ?_⟩
  · refine isFormWeight_of_le ((D69N.isFormWeight_repulsionWeight A.mol n).add
      (D69N.IsFormWeight.const (c := n * P.σ.g 0)
        (mul_nonneg (Nat.cast_nonneg _) (P.σ.g_bounds 0).1))) ?_ ?_ ?_
    · exact ((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hm i j).add
        measurable_const).add hxm
    · intro x
      exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
        fun j _ => h0 i j x) (D69N.nuclearRepulsion_nonneg _)) (hx0 x)
    · intro x
      refine add_le_add (add_le_add ?_ le_rfl) (hx1 x)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j x
  · filter_upwards [D69N.ae_coulomb_denominators_ne_zero A.mol n] with x hx
    have e : ∑ i, ∑ j with i < j, A.G (x i) (x j) = ∑ i, ∑ j with i < j, G' i j x := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_filter.1 hj).2.ne
      have : x i ≠ x j := fun h => hx.2 i j hij (by rw [h, sub_self, norm_zero])
      simp only [hG', ite_eq_right this]
    have e2 : (A.ham n).V x = -(∑ i, npot cou A.mol (x i))
        + (∑ i, ∑ j with i < j, A.G (x i) (x j)) + nuclearRepulsion A.mol + exv A x := rfl
    rw [e2, e, sum_npot_cou]
    ring

/-- `γ M` is self-adjoint. -/
theorem sa_B {P : Par} (A : Adm P) (n : ℕ) : IsSelfAdjoint ((A.γ : ℂ) • A.W.tot n) := by
  refine IsSelfAdjoint.smul (Complex.conj_ofReal _) ?_
  exact isSelfAdjoint_sum _ fun j _ => A.W.sa j n

/-- Gårding's inequality for a Hamiltonian whose potential is a form weight minus attraction. -/
theorem garding_of {n : ℕ} (h : Ham n) (hm : Measurable h.α) (h1 : ∀ x, 1 / 2 ≤ h.α x)
    (h2 : ∀ x, h.α x ≤ 1) (mol : Molecule) {w₁ w₂ : Pos n → ℝ} (hw₁ : IsFormWeight w₁)
    {c : ℝ} (hw₂ : ∀ x, w₂ x = D69N.attractionWeight mol n x + c)
    (hV : ∀ᵐ x, h.V x = w₁ x - w₂ x) :
    ∃ C : ℝ, ∀ Φ : H1State n, Φ.kinetic / 8 ≤ h.en Φ + C * Φ.normSq := by
  refine ⟨(n : ℝ) * (1 * (mol.totalCharge : ℝ)) ^ 2 / (4 * (1 / 8)) + c + ‖h.B‖, fun Φ => ?_⟩
  -- kinetic part
  have hk : Φ.kinetic / 4 ≤ kin h.α Φ := by
    unfold kin H1State.kinetic
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    have hi := Φ.integrable_grad_norm_sq j a s
    rw [← integral_div]
    refine integral_mono (hi.div_const 4) ?_ fun x => ?_
    · refine hi.bdd_mul (c := 1) ((hm.comp (measurable_pi_apply j)).div_const 2
        ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by linarith [h1 (x j)])]
      linarith [h2 (x j)]
    · have := mul_le_mul_of_nonneg_right (h1 (x j)) (sq_nonneg ‖Φ.grad j a s x‖)
      simp only
      linarith
  -- potential part
  have ha := D69N.isFormWeight_attractionWeight mol n
  have hp : -(∑ s, ∫ x, D69N.attractionWeight mol n x * ‖Φ.ψ s x‖ ^ 2) - c * Φ.normSq
      ≤ avg h.V Φ.ψ := by
    unfold avg H1State.normSq
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have i1 := hw₁.integrable Φ s
    have i2 := ha.integrable Φ s
    have i3 := (Φ.integrable_norm_sq s).const_mul c
    have i4 : Integrable fun x => h.V x * ‖Φ.ψ s x‖ ^ 2 := by
      refine ((i1.sub i2).sub i3).congr ?_
      filter_upwards [hV] with x hx
      simp only [Pi.sub_apply]
      rw [hx, hw₂]
      ring
    have i5 : Integrable fun x => -(D69N.attractionWeight mol n x * ‖Φ.ψ s x‖ ^ 2)
        - c * ‖Φ.ψ s x‖ ^ 2 := i2.neg.sub i3
    have i6 : Integrable fun x => -(D69N.attractionWeight mol n x * ‖Φ.ψ s x‖ ^ 2) := i2.neg
    rw [← integral_const_mul, ← integral_neg, ← integral_sub i6 i3]
    refine integral_mono_ae i5 i4 ?_
    filter_upwards [hV] with x hx
    rw [hx, hw₂]
    have := mul_nonneg (hw₁.nonneg x) (sq_nonneg ‖Φ.ψ s x‖)
    nlinarith
  -- attraction is small
  have hat : (∑ s, ∫ x, D69N.attractionWeight mol n x * ‖Φ.ψ s x‖ ^ 2)
      ≤ Φ.kinetic / 8
        + (n : ℝ) * (1 * (mol.totalCharge : ℝ)) ^ 2 / (4 * (1 / 8)) * Φ.normSq := by
    have e : (∑ s, ∫ x, D69N.attractionWeight mol n x * ‖Φ.ψ s x‖ ^ 2)
        = ∑ j, ∑ m : Fin mol.M, (mol.charge m : ℝ) * Φ.attraction j (mol.pos m) := by
      have hi : ∀ (j : Fin n) (m : Fin mol.M) (s : Spin n), Integrable fun x =>
          (mol.charge m : ℝ) * (1 / ‖x j - mol.pos m‖) * ‖Φ.ψ s x‖ ^ 2 := fun j m s =>
        ((D69N.isFormWeight_attraction j (mol.pos m)).const_mul
          (Nat.cast_nonneg _)).integrable Φ s
      have e1 : ∀ s, ∫ x, D69N.attractionWeight mol n x * ‖Φ.ψ s x‖ ^ 2
          = ∑ j, ∑ m : Fin mol.M, ∫ x, (mol.charge m : ℝ) * (1 / ‖x j - mol.pos m‖)
              * ‖Φ.ψ s x‖ ^ 2 := by
        intro s
        simp only [D69N.attractionWeight, Finset.sum_mul]
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun m _ => hi j m s]
        exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun m _ => hi j m s
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [H1State.attraction, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    have hj : ∀ j : Fin n, ∑ m : Fin mol.M, (mol.charge m : ℝ) * Φ.attraction j (mol.pos m)
        ≤ 1 / 8 * Φ.kineticOf j
          + (1 * (mol.totalCharge : ℝ)) ^ 2 / (4 * (1 / 8)) * Φ.normSq := by
      intro j
      have h3 := D69N.neg_sq_div_mul_le (κ := 1 / 8) (by norm_num) (mol.totalCharge : ℝ)
        (Real.sqrt Φ.normSq) (Real.sqrt (Φ.kineticOf j))
      rw [Real.sq_sqrt Φ.normSq_nonneg, Real.sq_sqrt (Φ.kineticOf_nonneg j)] at h3
      rw [one_mul]
      linarith [Φ.sum_charge_mul_attraction_le mol j]
    rw [e]
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Φ.kinetic_eq_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hB : |(inner ℂ Φ.toL2 (h.B Φ.toL2) : ℂ).re| ≤ ‖h.B‖ * Φ.normSq := by
    rw [← Φ.norm_toL2_sq]
    calc |(inner ℂ Φ.toL2 (h.B Φ.toL2) : ℂ).re|
        ≤ ‖(inner ℂ Φ.toL2 (h.B Φ.toL2) : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Φ.toL2‖ * ‖h.B Φ.toL2‖ := norm_inner_le_norm _ _
      _ ≤ ‖Φ.toL2‖ * (‖h.B‖ * ‖Φ.toL2‖) :=
          mul_le_mul_of_nonneg_left (h.B.le_opNorm _) (norm_nonneg _)
      _ = ‖h.B‖ * ‖Φ.toL2‖ ^ 2 := by ring
  have h5 := (abs_le.1 hB).1
  have h6 := Φ.kinetic_nonneg
  rw [en_eq]
  nlinarith

/-- The Hamiltonian `Ĥ_n^μ` is nice. -/
theorem ham_nice' {P : Par} (A : Adm P) (n : ℕ) : (A.ham n).Nice := by
  obtain ⟨w, hw, hV⟩ := ham_split A n
  refine ⟨A.α_smooth.continuous.measurable, A.α_ge, A.α_le,
    ⟨w, _, hw, D69N.isFormWeight_attractionWeight A.mol n, hV⟩, ?_, sa_B A n⟩
  exact garding_of (A.ham n) A.α_smooth.continuous.measurable A.α_ge A.α_le A.mol hw
    (c := 0) (fun x => (add_zero _).symm) hV

/-- The constant which `hamAt z` adds for the extra charge. -/
def exc {P : Par} (A : Adm P) (z : E3) : ℝ := A.extra.elim 0 fun e => P.σ.gg (z - e)

/-- The extra constant is nonnegative. -/
theorem exc_nonneg {P : Par} (A : Adm P) (z : E3) : 0 ≤ exc A z := by
  unfold exc
  cases A.extra with
  | none => exact le_rfl
  | some e => exact (P.σ.gg_bounds _).1

/-- The potential of `A_z`. -/
theorem hamAt_V {P : Par} (A : Adm P) (z : E3) (n : ℕ) (x : Pos n) :
    (A.hamAt z n).V x
      = (A.ham n).V x + (∑ i, P.σ.g (z - x i)) - npot P.σ.g A.mol z + exc A z := rfl

/-- The Hamiltonian `A_z` is nice. -/
theorem hamAt_nice' {P : Par} (A : Adm P) (z : E3) (n : ℕ) : (A.hamAt z n).Nice := by
  obtain ⟨w, hw, hV⟩ := ham_split A n
  have hw' : IsFormWeight fun x : Pos n => w x + (∑ i, P.σ.g (z - x i)) + exc A z :=
    (hw.add (isFormWeight_bdd (measurable_sum_g _ _) (fun x => (sum_g_bounds _ _ x).1)
      fun x => (sum_g_bounds _ _ x).2)).add (D69N.IsFormWeight.const (exc_nonneg A z))
  have hn := npot_g_nonneg P.σ A.mol z
  have hv : IsFormWeight fun x : Pos n =>
      D69N.attractionWeight A.mol n x + npot P.σ.g A.mol z :=
    (D69N.isFormWeight_attractionWeight A.mol n).add (D69N.IsFormWeight.const hn)
  have hV' : ∀ᵐ x, (A.hamAt z n).V x = (w x + (∑ i, P.σ.g (z - x i)) + exc A z)
      - (D69N.attractionWeight A.mol n x + npot P.σ.g A.mol z) := by
    filter_upwards [hV] with x hx
    rw [hamAt_V, hx]
    ring
  refine ⟨A.α_smooth.continuous.measurable, A.α_ge, A.α_le, ⟨_, _, hw', hv, hV'⟩, ?_, sa_B A n⟩
  exact garding_of (A.hamAt z n) A.α_smooth.continuous.measurable A.α_ge A.α_le A.mol hw'
    (fun _ => rfl) hV'

end Results.Wall.Hole
