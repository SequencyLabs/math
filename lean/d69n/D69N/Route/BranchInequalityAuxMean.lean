/-
D69N formalization, the route to `WitnessHartree`: node M5, first auxiliary file.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.CoulombWeak
public import D69N.Route.Statements

/-!
# Node M5, auxiliary file 1: means over a branch function

`mean J F = ∑_s ∫ F |J_s|²` is linear and monotone in `F` as long as all integrals converge.  The
predicate `MInt J F` says that they do.  It holds for bounded measurable `F` (`BM F`) and for the
Coulomb energies `coulOn Y S`, for every `J ∈ C_c^∞`.  Moreover:

* `mean_mono` compares two potentials almost everywhere on the support of `J`;
* `kinOn_univ` splits the kinetic form into the parts of the groups of a labelling;
* `excOn_nonneg`: the excited mass is nonnegative (Bessel's inequality in every fibre).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace D69N.M5

variable {n k r : ℕ}

/-! ## Integrability and linearity -/

/-- All integrals in `mean J F` converge. -/
def MInt (J : Wavefn n) (F : Pos n → ℝ) : Prop := ∀ s, Integrable fun x => F x * ‖J s x‖ ^ 2

/-- Bounded measurable functions. -/
def BM {α : Type} [MeasurableSpace α] (F : α → ℝ) : Prop := Measurable F ∧ ∃ M, ∀ x, |F x| ≤ M

theorem integrable_sq {f : Pos n → ℂ} (hf : MemLp f 2 volume) : Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

theorem nSq_nonneg (Ψ : Wavefn n) : 0 ≤ nSq Ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

theorem MInt.congr {J : Wavefn n} {F G : Pos n → ℝ} (h : MInt J F) (e : ∀ x, F x = G x) :
    MInt J G := by
  rwa [← funext e]

theorem MInt.add {J : Wavefn n} {F G : Pos n → ℝ} (hF : MInt J F) (hG : MInt J G) :
    MInt J fun x => F x + G x := fun s => by
  simp only [add_mul]
  exact (hF s).add (hG s)

theorem MInt.sub {J : Wavefn n} {F G : Pos n → ℝ} (hF : MInt J F) (hG : MInt J G) :
    MInt J fun x => F x - G x := fun s => by
  simp only [sub_mul]
  exact (hF s).sub (hG s)

theorem MInt.const_mul {J : Wavefn n} {F : Pos n → ℝ} (hF : MInt J F) (c : ℝ) :
    MInt J fun x => c * F x := fun s => by
  simpa only [mul_assoc] using (hF s).const_mul c

theorem MInt.sum {ι : Type} {J : Wavefn n} (t : Finset ι) {F : ι → Pos n → ℝ}
    (hF : ∀ i ∈ t, MInt J (F i)) : MInt J fun x => ∑ i ∈ t, F i x := fun s => by
  simpa only [Finset.sum_mul] using integrable_finsetSum t fun i hi => hF i hi s

theorem BM.mInt {J : Wavefn n} (hJ : Smooth J) {F : Pos n → ℝ} (hF : BM F) : MInt J F := fun s => by
  obtain ⟨hF, M, hM⟩ := hF
  exact (integrable_sq (hJ s).memLp_two).bdd_mul hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hM)

theorem mInt_const {J : Wavefn n} (hJ : Smooth J) (c : ℝ) : MInt J fun _ => c :=
  BM.mInt hJ ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem mean_add {J : Wavefn n} {F G : Pos n → ℝ} (hF : MInt J F) (hG : MInt J G) :
    mean J (fun x => F x + G x) = mean J F + mean J G := by
  simp only [mean, add_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_add (hF s) (hG s)

theorem mean_sub {J : Wavefn n} {F G : Pos n → ℝ} (hF : MInt J F) (hG : MInt J G) :
    mean J (fun x => F x - G x) = mean J F - mean J G := by
  simp only [mean, sub_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_sub (hF s) (hG s)

theorem mean_const_mul (J : Wavefn n) (F : Pos n → ℝ) (c : ℝ) :
    mean J (fun x => c * F x) = c * mean J F := by
  simp only [mean, mul_assoc, integral_const_mul, Finset.mul_sum]

theorem mean_const (J : Wavefn n) (c : ℝ) : mean J (fun _ => c) = c * nSq J := by
  simp only [mean, integral_const_mul, nSq, Finset.mul_sum]

theorem mean_sum {ι : Type} {J : Wavefn n} (t : Finset ι) {F : ι → Pos n → ℝ}
    (hF : ∀ i ∈ t, MInt J (F i)) : mean J (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, mean J (F i) := by
  simp only [mean, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => integral_finsetSum t fun i hi => hF i hi s

/-- Monotonicity: `F ≤ G` is needed almost everywhere on the support of `J` only. -/
theorem mean_mono {J : Wavefn n} {F G : Pos n → ℝ} (hF : MInt J F) (hG : MInt J G)
    (h : ∀ᵐ x, ∀ s, J s x ≠ 0 → F x ≤ G x) : mean J F ≤ mean J G := by
  refine Finset.sum_le_sum fun s _ => integral_mono_ae (hF s) (hG s) ?_
  filter_upwards [h] with x hx
  by_cases h0 : J s x = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_right (hx s h0) (by positivity)

theorem mean_nonneg {J : Wavefn n} {F : Pos n → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ mean J F :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun x => mul_nonneg (h x) (by positivity)

/-! ## Bounded measurable functions -/

section BM
variable {α : Type} [MeasurableSpace α]

theorem bm_const (c : ℝ) : BM fun _ : α => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BM.add {F G : α → ℝ} (hF : BM F) (hG : BM G) : BM fun x => F x + G x := by
  obtain ⟨h1, M, h2⟩ := hF
  obtain ⟨h3, M', h4⟩ := hG
  exact ⟨h1.add h3, M + M', fun x => (abs_add_le _ _).trans (add_le_add (h2 x) (h4 x))⟩

theorem BM.const_mul {F : α → ℝ} (hF : BM F) (c : ℝ) : BM fun x => c * F x := by
  obtain ⟨h1, M, h2⟩ := hF
  exact ⟨h1.const_mul c, |c| * M, fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2 x) (abs_nonneg c)⟩

theorem BM.sum {ι : Type} (t : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ t, BM (F i)) :
    BM fun x => ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using bm_const (α := α) 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem BM.comp {β : Type} [MeasurableSpace β] {F : α → ℝ} (hF : BM F) {p : β → α}
    (hp : Measurable p) : BM fun x => F (p x) := by
  obtain ⟨h1, M, h2⟩ := hF
  exact ⟨h1.comp hp, M, fun x => h2 _⟩

end BM

/-! ## Coulomb energies -/

theorem mInt_inv_sub {J : Wavefn n} (hJ : Smooth J) (j : Fin n) (a : E3) :
    MInt J fun x => 1 / ‖x j - a‖ := fun s => by
  have h := (coulomb_le_of_hasWeakPartial (J s) (partialDeriv (J s) j) j (hJ s).memLp_two
    (fun c => ((hJ s).partialDeriv j c).memLp_two)
    (fun c => hasWeakPartial_of_contDiff ((hJ s).1.of_le (by norm_cast)) j c) a).1
  simpa only [one_div_mul_eq_div] using h

theorem mInt_inv_pair {J : Wavefn n} (hJ : Smooth J) {j l : Fin n} (hjl : j ≠ l) :
    MInt J fun x => 1 / ‖x j - x l‖ := fun s => by
  have h := (coulomb_pair_le_of_hasWeakPartial (J s) (partialDeriv (J s) j) j l hjl
    (hJ s).memLp_two (fun c => ((hJ s).partialDeriv j c).memLp_two)
    (fun c => hasWeakPartial_of_contDiff ((hJ s).1.of_le (by norm_cast)) j c)).1
  simpa only [one_div_mul_eq_div] using h

/-- The Coulomb energy of a group is integrable against `|J|²`. -/
theorem mInt_coulOn {J : Wavefn n} (hJ : Smooth J) (Y : Finset E3) (S : Finset (Fin n)) :
    MInt J (coulOn Y S) := by
  have h1 : MInt J fun x => ∑ j ∈ S, ∑ a ∈ Y, 1 / ‖x j - a‖ :=
    MInt.sum S fun j _ => MInt.sum Y fun a _ => mInt_inv_sub hJ j a
  have h2 : MInt J fun x => ∑ j ∈ S, ∑ l ∈ S with j < l, 1 / ‖x j - x l‖ :=
    MInt.sum S fun j _ => MInt.sum _ fun l hl => mInt_inv_pair hJ (Finset.mem_filter.1 hl).2.ne
  exact (((h1.const_mul (-1)).add h2).add (mInt_const hJ (nucRep Y))).congr fun x => by
    rw [coulOn, neg_one_mul]

/-- Almost every configuration has distinct electrons. -/
theorem ae_injective (n : ℕ) : ∀ᵐ x : Pos n, Function.Injective x := by
  have h : ∀ j l : Fin n, ∀ᵐ x : Pos n, x j = x l → j = l := fun j l => by
    by_cases hjl : j = l
    · exact Filter.Eventually.of_forall fun _ _ => hjl
    · filter_upwards [compl_mem_ae_iff.2 (volume_electrons_coincide n hjl)] with x hx h
      exact absurd h hx
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (h j)] with x hx j l using hx j l

/-! ## Groups of a labelling -/

variable {m : ℕ}

/-- A sum over all electrons, sorted by label. -/
theorem sum_univ_eq (lab : Fin n → Option (Fin m)) (f : Fin n → ℝ) :
    ∑ j, f j = ∑ j ∈ grp lab none, f j + ∑ i, ∑ j ∈ grp lab (some i), f j := by
  rw [← Finset.sum_fiberwise Finset.univ lab f, Fintype.sum_option]
  rfl

/-- The electron number, sorted by label. -/
theorem card_eq (lab : Fin n → Option (Fin m)) :
    (n : ℝ) = (grp lab none).card + ∑ i, ((grp lab (some i)).card : ℝ) := by
  simpa using sum_univ_eq lab fun _ => 1

theorem kinOn_nonneg (S : Finset (Fin n)) (J : Wavefn n) : 0 ≤ kinOn S J :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity

/-- The kinetic form is the sum of the parts of the groups. -/
theorem kinOn_univ (lab : Fin n → Option (Fin m)) (J : Wavefn n) :
    kinOn Finset.univ J = kinOn (grp lab none) J + ∑ i, kinOn (grp lab (some i)) J := by
  have h : ∑ i, kinOn (grp lab (some i)) J = ∑ s, ∑ i, ∑ j ∈ grp lab (some i), ∑ a,
      ∫ x, ‖partialDeriv (J s) j a x‖ ^ 2 := Finset.sum_comm
  rw [h, kinOn, kinOn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => sum_univ_eq lab _

/-! ## Excited mass -/

theorem ovl_self (Ψ : Wavefn n) : ovl Ψ Ψ = (nSq Ψ : ℂ) := by
  simp only [ovl, nSq, Complex.conj_mul', Complex.ofReal_sum, ← integral_complex_ofReal]
  push_cast
  rfl

theorem frame_nSq {u : Fin r → Wavefn k} (hu : Frame u) (i : Fin r) : nSq (u i) = 1 := by
  have h := hu.2 i i
  rw [ite_eq_left rfl, ovl_self] at h
  exact_mod_cast h

/-- Bessel's inequality: `‖f‖² - ‖P f‖² ≥ 0`. -/
theorem defect_nonneg {u : Fin r → Wavefn k} (hu : Frame u) {f : Wavefn k} (hf : L2 f) :
    0 ≤ defect u f := by
  let T : (g : Wavefn k) → L2 g → PiLp 2 fun _ : Spin k => Lp ℂ 2 (volume : Measure (Pos k)) :=
    fun g hg => WithLp.toLp 2 fun s => (hg s).toLp (g s)
  have hin : ∀ g g' (hg : L2 g) (hg' : L2 g'), inner ℂ (T g hg) (T g' hg') = ovl g g' := by
    intro g g' hg hg'
    simp only [T, PiLp.inner_apply, ovl]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hg s).coeFn_toLp, (hg' s).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  have hns : ‖T f hf‖ ^ 2 = nSq f := by
    have h := hin f f hf hf
    rw [inner_self_eq_norm_sq_to_K, ovl_self] at h
    exact Complex.ofReal_injective (by rw [← h]; push_cast; rfl)
  have ho : Orthonormal ℂ fun i => T (u i) (hu.1 i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hin, hu.2 i j]
  have hb := ho.sum_inner_products_le (x := T f hf) (s := Finset.univ)
  simp only [hin, hns] at hb
  rw [defect]
  linarith

/-- The fibres of a function in `C_c^∞` are in `L²`. -/
theorem l2_fibre {S : Finset (Fin n)} (h : S.card = k) {J : Wavefn n} (hJ : Smooth J)
    (t' : {j // j ∉ S} → Fin 2) (z : {j // j ∉ S} → E3) : L2 (fibre S h J t' z) := by
  intro t
  have hg : Continuous fun y : Pos k => glue S h y z := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ S
    · simp only [glue_of_mem h _ _ hj]; fun_prop
    · simp only [glue_of_notMem h _ _ hj]; fun_prop
  have hc := hJ (glue S h t t')
  have hcont : Continuous (fibre S h J t' z t) := hc.1.continuous.comp hg
  obtain ⟨R, hR⟩ := hc.2.isCompact.isBounded.subset_closedBall 0
  refine hcont.memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Pos k) (max R 0)) fun y hy => ?_)
  by_contra hne
  apply hy
  have h1 := hR (subset_tsupport _ (show glue S h y z ∈ Function.support _ from hne))
  rw [mem_closedBall_zero_iff] at h1 ⊢
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
  have h2 := (norm_le_pi_norm (glue S h y z) (S.orderIsoOfFin h i : Fin n)).trans h1
  rw [glue_of_mem h _ _ (S.orderIsoOfFin h i).2] at h2
  have e : (S.orderIsoOfFin h).symm ⟨(S.orderIsoOfFin h i : Fin n), (S.orderIsoOfFin h i).2⟩ = i :=
    (S.orderIsoOfFin h).symm_apply_apply i
  rw [e] at h2
  exact h2.trans (le_max_left _ _)

/-- The excited mass of a group is nonnegative. -/
theorem excOn_nonneg {u : Fin r → Wavefn k} (hu : Frame u) {S : Finset (Fin n)} (h : S.card = k)
    {J : Wavefn n} (hJ : Smooth J) : 0 ≤ excOn u S h J :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => defect_nonneg hu (l2_fibre h hJ _ _)

end D69N.M5
