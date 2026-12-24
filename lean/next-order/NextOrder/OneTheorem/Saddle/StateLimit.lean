module

public import NextOrder.OneTheorem.Saddle.Minimise
public import NextOrder.OneTheorem.Stub.A2

/-!
# Compactness of ground states

Node N14 (Lemma 10) of `notes/onetheorem/PROOF.md`; `notes/onetheorem/LEAN-ROUTE.md`, Section 5, D1.

Let `U_n → u` uniformly, and let `γ_n` be ground states of `K_n = -k²Δ - U_n`.  Everything is
written in one eigenbasis `(e, φ)` of `K = -k²Δ - u`.  With `G_n = (⟨φ_i, γ_nφ_j⟩)`, `E` the ground
state energy and `T_n = Tr γ_n`,

  `∑_i (e_i G_n(i,i) - min(e_i,0)) = Tr Kγ_n - E ≤ sup|U_n-u| (T_n + Tr γ_0)`,

and all terms on the left are `≥ 0`.  Let `F ⊇ {e_i < 1}` be finite.  So `T_n - ∑_{i ∈ F} G_n(i,i)`
is at most the left side; this bounds `T_n` (`D1.near`), and then shows that `γ_n` is concentrated
on the span of `φ_i`, `i ∈ F` (`D1.approx`).  So the convergence of the numbers `G_n(i,j)`, along a
subsequence, is enough.  Neither a bound for the number of eigenvalues nor the convergence of the
single eigenfunctions of `K_n` is needed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian ComplexOrder

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ k : ℝ} {u u₂ : Pos d → ℝ} {e e₂ θ θ₂ : ℕ → ℝ} {φ φ₂ : ℕ → Pos d → ℂ}

namespace D1

/-! ## 1. Bounds for one state -/

theorem measurableSet_tcell (hℓ : 0 < ℓ) : MeasurableSet (tcell d ℓ) :=
  (isTiling_statementCell (d := d) hℓ).measurableSet

theorem abs_integral_rhoT_le (hE : Eig ℓ k u e φ) (hO : Occ e θ) (hℓ : 0 < ℓ) {g : Pos d → ℝ}
    (hg : Continuous g) {B : ℝ} (hB : ∀ x ∈ tcell d ℓ, |g x| ≤ B) :
    |∫ x in tcell d ℓ, g x * rhoT φ θ x| ≤ B * ∑' i, θ i := by
  obtain ⟨-, hc, -, h0, h1⟩ := hE.state_facts hO
  rw [← h1, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on (intC (by fun_prop) ℓ)
    (intC (by fun_prop) ℓ) (measurableSet_tcell hℓ) fun x hx => ?_)
  rw [abs_mul, abs_of_nonneg (h0 x)]
  exact mul_le_mul_of_nonneg_right (hB x hx) (h0 x)

/-- **A state of a neighbouring operator is almost a ground state of `K`.** -/
theorem near (hE : Eig ℓ k u e φ) (hO : Occ e θ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hO₂ : Occ e₂ θ₂)
    (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ))
    (hu₂ : ContDiff ℝ ∞ u₂) (hu₂p : Geom.Invariant u₂ (.periodic ℓ)) {J F : Finset ℕ}
    (hJ : ∀ l, l ∉ J → 0 < e₂ l) (hF : ∀ i, i ∉ F → 1 ≤ e i) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : ∀ x, |u₂ x - u x| ≤ ε) {T : ℝ} (hT : T = 2 * F.card + 2 * ∑' i, θ i) :
    0 ≤ ∑' i, θ₂ i ∧ ∑' i, θ₂ i ≤ T ∧
    (∀ i, |e i * gd ℓ φ φ₂ θ₂ J i - θ i * e i| ≤ ε * T) ∧
    ∑' i, θ₂ i - ∑ i ∈ F, gd ℓ φ φ₂ θ₂ J i ≤ ε * T ∧
    |∑' i, θ₂ i * e₂ i - ∑' i, θ i * e i| ≤ ε * T := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (h 0)
  have c1 := hu.continuous
  have c2 := hu₂.continuous
  obtain ⟨h1, h2⟩ := hasSum_gap hE hO hE₂ hO₂ hℓ hu hup c2 hJ
  have h3 := min_le hE₂ hO₂ hE hO hℓ hu₂ hu₂p c1
  have h4 := abs_le.1 (abs_integral_rhoT_le hE₂ hO₂ hℓ (g := fun x => u₂ x - u x) (c2.sub c1)
    fun x _ => h x)
  have h5 := abs_le.1 (abs_integral_rhoT_le hE hO hℓ (g := fun x => u x - u₂ x) (c1.sub c2)
    fun x _ => by rw [abs_sub_comm]; exact h x)
  have h6 := min_le hE hO hE₂ hO₂ hℓ hu hup c2
  have h7 : 0 ≤ ∑' i, θ₂ i := tsum_nonneg fun i => (hO₂.1 i).1
  have h8 : 0 ≤ ∑' i, θ i := tsum_nonneg fun i => (hO.1 i).1
  set S := ∑' i, θ₂ i * e₂ i + (∫ x in tcell d ℓ, (u₂ x - u x) * rhoT φ₂ θ₂ x) - ∑' i, θ i * e i
    with hS
  have h9 : S ≤ ε * (∑' i, θ₂ i + ∑' i, θ i) := by rw [hS]; linarith [h4.2, h5.2]
  have h10 : ∑' i, θ₂ i - ∑ i ∈ F, gd ℓ φ φ₂ θ₂ J i ≤ S := by
    have g1 := hasSum_trace hE hE₂ θ₂ J
    rw [← tsum_supp_one hO₂ hJ] at g1
    have g2 : HasSum (fun i => if i ∈ F then gd ℓ φ φ₂ θ₂ J i else 0)
        (∑ i ∈ F, gd ℓ φ φ₂ θ₂ J i) := by
      rw [Finset.sum_congr rfl fun i (hi : i ∈ F) =>
        (show gd ℓ φ φ₂ θ₂ J i = if i ∈ F then gd ℓ φ φ₂ θ₂ J i else 0 by simp [hi])]
      exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [hi]
    refine hasSum_le (fun i => ?_) (g1.sub g2) h1
    by_cases hi : i ∈ F
    · simpa [hi] using h2 i
    · have g3 := hF i hi
      have g4 := gd_nonneg (ℓ := ℓ) φ φ₂ (fun l => (hO₂.1 l).1) J i
      simp only [hi, ite_false, sub_zero, hO.2.2 i (by linarith), zero_mul]
      nlinarith
  have h11 : ∑ i ∈ F, gd ℓ φ φ₂ θ₂ J i ≤ F.card := by
    refine (Finset.sum_le_sum fun i _ => gd_le_one hE hE₂ hO₂.1 J i).trans ?_
    simp
  have h12 : ∑' i, θ₂ i + ∑' i, θ i ≤ T := by rw [hT]; nlinarith
  have h13 : S ≤ ε * T := h9.trans (mul_le_mul_of_nonneg_left h12 hε0)
  refine ⟨h7, by linarith, fun i => ?_, h10.trans h13, ?_⟩
  · rw [abs_of_nonneg (h2 i)]
    exact (le_hasSum h1 i fun j _ => h2 j).trans h13
  · have h14 := mul_le_mul_of_nonneg_left h12 hε0
    rw [mul_add] at h14
    have h15 := mul_nonneg hε0 h7
    have h16 := mul_nonneg hε0 h8
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-! ## 2. The density of a state that is concentrated on finitely many `φ_i` -/

theorem sq_diff_le (v p : ℂ) {η : ℝ} (hη : 0 < η) :
    |‖v‖ ^ 2 - ‖p‖ ^ 2| ≤ ‖v - p‖ ^ 2 / (2 * η) + η * (‖v‖ ^ 2 + ‖p‖ ^ 2) := by
  have h1 : |‖v‖ - ‖p‖| ≤ ‖v - p‖ := abs_norm_sub_norm_le v p
  have h2 : |‖v‖ ^ 2 - ‖p‖ ^ 2| ≤ ‖v - p‖ * (‖v‖ + ‖p‖) := by
    rw [show ‖v‖ ^ 2 - ‖p‖ ^ 2 = (‖v‖ - ‖p‖) * (‖v‖ + ‖p‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖p‖)]
    gcongr
  have h3 : ‖v - p‖ * (‖v‖ + ‖p‖) ≤ ‖v - p‖ ^ 2 / (2 * η) + η / 2 * (‖v‖ + ‖p‖) ^ 2 := by
    have h4 : 0 ≤ (‖v - p‖ - η * (‖v‖ + ‖p‖)) ^ 2 / (2 * η) := by positivity
    have h5 : (‖v - p‖ - η * (‖v‖ + ‖p‖)) ^ 2 / (2 * η) =
        ‖v - p‖ ^ 2 / (2 * η) + η / 2 * (‖v‖ + ‖p‖) ^ 2 - ‖v - p‖ * (‖v‖ + ‖p‖) := by
      field_simp; ring
    linarith
  nlinarith [sq_nonneg (‖v‖ - ‖p‖), mul_nonneg hη.le (sq_nonneg (‖v‖ - ‖p‖))]

/-- One eigenfunction: `∫ g|v|²` for `v` and its projection onto the span of the `φ_i`, `i ∈ F`. -/
theorem approx_one (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hℓ : 0 < ℓ) (F : Finset ℕ)
    {g : Pos d → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ x ∈ tcell d ℓ, |g x| ≤ B) {η : ℝ}
    (hη : 0 < η) (l : ℕ) :
    ‖((∫ x in tcell d ℓ, g x * ‖φ₂ l x‖ ^ 2 : ℝ) : ℂ) - ∑ i ∈ F, ∑ j ∈ F,
      ec ℓ φ (φ₂ l) i * conj (ec ℓ φ (φ₂ l) j) *
        ∫ x in tcell d ℓ, (g x : ℂ) * (φ i x * conj (φ j x))‖ ≤
    B * ((1 - ∑ i ∈ F, ‖ec ℓ φ (φ₂ l) i‖ ^ 2) / (2 * η) + 2 * η) := by
  have hφ : ∀ i, Continuous (φ i) := fun i => (hE.smooth i).continuous
  have hφ' : ∀ i, Continuous fun x => conj (φ i x) := fun i =>
    Complex.continuous_conj.comp (hφ i)
  have c1 := (hE₂.smooth l).continuous
  have c0 : Continuous fun x => ((g x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hg
  set a : ℕ → ℂ := ec ℓ φ (φ₂ l) with ha
  set p : Pos d → ℂ := fun x => ∑ i ∈ F, a i * φ i x with hp
  have c2 : Continuous p := continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i)
  have h1 : ((∫ x in tcell d ℓ, g x * ‖p x‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ F, ∑ j ∈ F,
      a i * conj (a j) * ∫ x in tcell d ℓ, (g x : ℂ) * (φ i x * conj (φ j x)) := by
    rw [← integral_complex_ofReal]
    have h2 : ∀ x, ((g x * ‖p x‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ F, ∑ j ∈ F,
        a i * conj (a j) * ((g x : ℂ) * (φ i x * conj (φ j x))) := fun x => by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hp, map_sum,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    simp only [h2]
    rw [integral_finsetSum _ fun i _ => intC (by fun_prop) ℓ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => intC (by fun_prop) ℓ]
    simp only [integral_const_mul]
  have hpc : ∀ i, ec ℓ φ p i = if i ∈ F then a i else 0 := fun i => by
    rw [hp, ec_sum hφ F hφ]
    simp only [ec_self hE, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have h2 : ∫ x in tcell d ℓ, ‖p x‖ ^ 2 = ∑ i ∈ F, ‖a i‖ ^ 2 := by
    refine (hasSum_sq hE c2).unique ?_
    rw [Finset.sum_congr rfl fun i (hi : i ∈ F) =>
      (show ‖a i‖ ^ 2 = ‖ec ℓ φ p i‖ ^ 2 by simp [hpc, hi])]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [hpc, hi]
  have h3 : HasSum (fun i => ‖a i‖ ^ 2) 1 := by
    have := hasSum_sq hE c1
    rwa [hE₂.integral_sq] at this
  have h4 : ∑ i ∈ F, ‖a i‖ ^ 2 ≤ 1 := sum_le_hasSum F (fun i _ => sq_nonneg _) h3
  have h5 : ∫ x in tcell d ℓ, ‖φ₂ l x - p x‖ ^ 2 = 1 - ∑ i ∈ F, ‖a i‖ ^ 2 := by
    have g1 : ∀ i, ec ℓ φ (fun x => φ₂ l x - p x) i = if i ∈ F then 0 else a i := fun i => by
      have : ec ℓ φ (fun x => φ₂ l x - p x) i = a i - ec ℓ φ p i := by
        simp only [ec, mul_sub]
        rw [integral_sub (int_ec hφ (memC c1 ℓ) i) (int_ec hφ (memC c2 ℓ) i)]
        rfl
      rw [this, hpc]
      split_ifs <;> simp
    have g2 := hasSum_sq hE (c1.sub c2)
    have g3 := hasSum_sq hE c2
    rw [h2] at g3
    refine g2.unique ?_
    convert h3.sub g3 using 1
    funext i
    simp only [Pi.sub_def, g1, hpc]
    split_ifs <;> simp
  have h6 : |(∫ x in tcell d ℓ, g x * ‖φ₂ l x‖ ^ 2) - ∫ x in tcell d ℓ, g x * ‖p x‖ ^ 2| ≤
      ∫ x in tcell d ℓ, B * (‖φ₂ l x - p x‖ ^ 2 / (2 * η) + η * (‖φ₂ l x‖ ^ 2 + ‖p x‖ ^ 2)) := by
    rw [← integral_sub (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ)]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on (intC (by fun_prop) ℓ)
      (intC (by fun_prop) ℓ) (measurableSet_tcell hℓ) fun x hx => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hB x hx) (sq_diff_le _ _ hη) (abs_nonneg _) ((abs_nonneg _).trans (hB x hx))
  have hB' : 0 ≤ B := by
    have : (0 : Pos d) ∈ tcell d ℓ := fun i => ⟨le_rfl, hℓ⟩
    exact (abs_nonneg _).trans (hB 0 this)
  rw [← h1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine h6.trans ?_
  rw [integral_const_mul, integral_add (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ),
    integral_div, integral_const_mul, integral_add (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ),
    h2, h5, hE₂.integral_sq]
  refine mul_le_mul_of_nonneg_left ?_ hB'
  nlinarith

/-- `∫ g dens γ` in terms of the finitely many matrix elements `⟨φ_i, γφ_j⟩`, `i, j ∈ F`. -/
theorem approx (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hO₂ : Occ e₂ θ₂) (hℓ : 0 < ℓ)
    {J : Finset ℕ} (hJ : ∀ l, l ∉ J → 0 < e₂ l) (F : Finset ℕ)
    {g : Pos d → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ x ∈ tcell d ℓ, |g x| ≤ B) {η : ℝ}
    (hη : 0 < η) :
    ‖((∫ x in tcell d ℓ, g x * rhoT φ₂ θ₂ x : ℝ) : ℂ) - ∑ i ∈ F, ∑ j ∈ F,
      gm ℓ φ φ₂ θ₂ J i j * ∫ x in tcell d ℓ, (g x : ℂ) * (φ i x * conj (φ j x))‖ ≤
    B * ((∑' i, θ₂ i - ∑ i ∈ F, gd ℓ φ φ₂ θ₂ J i) / (2 * η) + 2 * η * ∑' i, θ₂ i) := by
  set M : ℕ → ℕ → ℂ := fun i j => ∫ x in tcell d ℓ, (g x : ℂ) * (φ i x * conj (φ j x)) with hM
  have h1 : ∑ i ∈ F, ∑ j ∈ F, gm ℓ φ φ₂ θ₂ J i j * M i j = ∑ l ∈ J, (θ₂ l : ℂ) *
      ∑ i ∈ F, ∑ j ∈ F, ec ℓ φ (φ₂ l) i * conj (ec ℓ φ (φ₂ l) j) * M i j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gm, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  have h2 : B * ((∑' i, θ₂ i - ∑ i ∈ F, gd ℓ φ φ₂ θ₂ J i) / (2 * η) + 2 * η * ∑' i, θ₂ i) =
      ∑ l ∈ J, θ₂ l * (B * ((1 - ∑ i ∈ F, ‖ec ℓ φ (φ₂ l) i‖ ^ 2) / (2 * η) + 2 * η)) := by
    have h3 : ∑ i ∈ F, gd ℓ φ φ₂ θ₂ J i = ∑ l ∈ J, θ₂ l * ∑ i ∈ F, ‖ec ℓ φ (φ₂ l) i‖ ^ 2 := by
      simp only [gd, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h3, tsum_supp_one hO₂ hJ, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  change ‖_ - ∑ i ∈ F, ∑ j ∈ F, gm ℓ φ φ₂ θ₂ J i j * M i j‖ ≤ _
  rw [h1, h2, integral_rhoT hE₂ hO₂ hJ hg, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hO₂.1 l).1]
  exact mul_le_mul_of_nonneg_left (approx_one hE hE₂ hℓ F hg hB hη l) (hO₂.1 l).1

/-! ## 3. Limits of matrices -/

theorem psd_of_tendsto {G : ℕ → Matrix ℕ ℕ ℂ} {G' : Matrix ℕ ℕ ℂ} (h : ∀ n, (G n).PosSemidef)
    (hl : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (G' i j))) : G'.PosSemidef := by
  refine ⟨?_, fun c => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply]
    refine tendsto_nhds_unique ((hl j i).star) ?_
    simp only [(h _).1.apply]
    exact hl i j
  · refine ge_of_tendsto' (f := fun n => c.sum fun i ci => c.sum fun j cj => star ci * G n i j * cj)
      (x := atTop) ?_ fun n => (h n).2 c
    simp only [Finsupp.sum]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hl i j).const_mul _).mul_const _

end D1

/-- **Compactness.** If `U_n → u` uniformly and `γ_n` is a ground state for `U_n`, then a
subsequence converges to a ground state for `u`: the traces, the energies, and the integrals of the
densities against continuous functions. -/
theorem states_compact (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k) {U : ℕ → Pos d → ℝ} {u : Pos d → ℝ}
    (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hUp : ∀ n, Geom.Invariant (U n) (.periodic ℓ))
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ))
    (hlim : TendstoUniformly U u atTop) {e θ : ℕ → ℕ → ℝ} {φ : ℕ → ℕ → Pos d → ℂ}
    (hE : ∀ n, Eig ℓ k (U n) (e n) (φ n)) (hO : ∀ n, Occ (e n) (θ n)) :
    ∃ (ns : ℕ → ℕ) (e' θ' : ℕ → ℝ) (φ' : ℕ → Pos d → ℂ), StrictMono ns ∧ Eig ℓ k u e' φ' ∧
      Occ e' θ' ∧ Tendsto (fun j => ∑' i, θ (ns j) i) atTop (𝓝 (∑' i, θ' i)) ∧
      Tendsto (fun j => ∑' i, θ (ns j) i * e (ns j) i) atTop (𝓝 (∑' i, θ' i * e' i)) ∧
      ∀ g : Pos d → ℝ, Continuous g →
        Tendsto (fun j => ∫ x in tcell d ℓ, g x * rhoT (φ (ns j)) (θ (ns j)) x) atTop
          (𝓝 (∫ x in tcell d ℓ, g x * rhoT φ' θ' x)) := by
  -- the eigenbasis of the limit operator, and one ground state
  obtain ⟨e₀, φ₀, E₀⟩ := n3 d hd ℓ k hℓ hk u hu hup
  have hφ : ∀ i, Continuous (φ₀ i) := fun i => (E₀.smooth i).continuous
  have hφ' : ∀ i, Continuous fun x => conj (φ₀ i x) := fun i =>
    Complex.continuous_conj.comp (hφ i)
  obtain ⟨θ₀, O₀⟩ : ∃ θ₀, Occ e₀ θ₀ := ⟨fun i => if e₀ i < 0 then 1 else 0, fun i => by
    dsimp only; split_ifs <;> norm_num, fun i h => by simp [h], fun i h => by simp [h.le]⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, ∀ i, i ∉ F → 1 ≤ e₀ i := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (E₀.tendsto.eventually (eventually_ge_atTop 1))
    exact ⟨Finset.range N, fun i hi => hN i (by simpa using hi)⟩
  choose J hJ using fun n => D1.exists_supp (hE n)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * F.card + 2 * ∑' i, θ₀ i := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    have : 0 ≤ ∑' i, θ₀ i := tsum_nonneg fun i => (O₀.1 i).1
    rw [hT]; positivity
  -- the matrices of the states
  set Γ : ℕ → Matrix ℕ ℕ ℂ := fun n => D1.gm ℓ φ₀ (φ n) (θ n) (J n) with hΓ
  have p0 : ∀ n, (Γ n).PosSemidef := fun n => D1.gm_psd φ₀ (φ n) (fun l => ((hO n).1 l).1) _
  have p1 : ∀ n, (1 - Γ n).PosSemidef := fun n => D1.gm_le E₀ (hE n) (hO n).1 _
  have hb : ∀ n i j, ‖Γ n i j‖ ≤ 1 := fun n i j => by
    have h1 := D1.psd_apply_sq_le (p0 n) i j
    have h2 : ∀ i, (Γ n i i).re = D1.gd ℓ φ₀ (φ n) (θ n) (J n) i := fun i => by
      rw [hΓ]; simp only [D1.gm_diag, Complex.ofReal_re]
    rw [h2, h2] at h1
    have h3 := D1.gd_le_one E₀ (hE n) (hO n).1 (J n)
    have h4 := D1.gd_nonneg (ℓ := ℓ) φ₀ (φ n) (fun l => ((hO n).1 l).1) (J n)
    have h5 : ‖Γ n i j‖ ^ 2 ≤ 1 := by nlinarith [h3 i, h3 j, h4 i, h4 j]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
  obtain ⟨G, -, ns, hns, hG⟩ := (isCompact_univ_pi fun _ : ℕ => isCompact_univ_pi fun _ : ℕ =>
    isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n i j => Γ n i j)
    fun n i _ j _ => by simpa using hb n i j
  have hG' : ∀ i j, Tendsto (fun m => Γ (ns m) i j) atTop (𝓝 (G i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hG i) j
  have q0 : (Matrix.of G).PosSemidef := D1.psd_of_tendsto (fun m => p0 (ns m)) hG'
  have q1 : (1 - Matrix.of G).PosSemidef := D1.psd_of_tendsto (fun m => p1 (ns m)) fun i j => by
    simp only [Matrix.sub_apply]
    exact tendsto_const_nhds.sub (hG' i j)
  -- the operators are close to each other
  have hnear : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ m in atTop,
      0 ≤ ∑' i, θ (ns m) i ∧ ∑' i, θ (ns m) i ≤ T ∧
      (∀ i, |e₀ i * D1.gd ℓ φ₀ (φ (ns m)) (θ (ns m)) (J (ns m)) i - θ₀ i * e₀ i| ≤ ε * T) ∧
      ∑' i, θ (ns m) i - ∑ i ∈ F, D1.gd ℓ φ₀ (φ (ns m)) (θ (ns m)) (J (ns m)) i ≤ ε * T ∧
      |∑' i, θ (ns m) i * e (ns m) i - ∑' i, θ₀ i * e₀ i| ≤ ε * T := fun ε hε hε' => by
    filter_upwards [hns.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.1 hlim ε hε)]
      with m hm
    exact D1.near E₀ O₀ (hE _) (hO _) hℓ hu hup (hU _) (hUp _) (hJ _) hF hε'
      (fun x => by rw [abs_sub_comm]; exact (hm x).le) hT
  have hsmall : ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε * T < c := fun c hc => by
    refine ⟨min (1 / 2) (c / (T + 1)), by positivity, min_le_left _ _, ?_⟩
    calc min (1 / 2) (c / (T + 1)) * T ≤ c / (T + 1) * T :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hT0
      _ < c := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  -- the limit matrix belongs to a ground state
  have hdiag : ∀ i, (e₀ i : ℂ) * G i i = (θ₀ i * e₀ i : ℝ) := fun i => by
    refine tendsto_nhds_unique ((hG' i i).const_mul _) (Metric.tendsto_nhds.2 fun c hc => ?_)
    obtain ⟨ε, h1, h2, h3⟩ := hsmall c hc
    filter_upwards [hnear ε h1 h2] with m hm
    have h4 : Γ (ns m) i i = (D1.gd ℓ φ₀ (φ (ns m)) (θ (ns m)) (J (ns m)) i : ℂ) :=
      D1.gm_diag _ _ _ _ _
    rw [h4, ← Complex.ofReal_mul, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact (hm.2.2.1 i).trans_lt h3
  obtain ⟨φ', θ', E', O', h3, h4⟩ := D1.exists_state E₀ (F := F)
    (fun i hi => one_pos.trans_le (hF i hi)) q0 q1
    (fun i h => by
      have h1 := hdiag i
      rw [O₀.2.1 i h, one_mul] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.ne) (h1.trans (mul_one _).symm))
    (fun i h => by
      have h1 := hdiag i
      rw [O₀.2.2 i h, zero_mul, Complex.ofReal_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 h.ne'))
  -- the densities
  have hdens : ∀ g : Pos d → ℝ, Continuous g →
      Tendsto (fun m => ∫ x in tcell d ℓ, g x * rhoT (φ (ns m)) (θ (ns m)) x) atTop
        (𝓝 (∫ x in tcell d ℓ, g x * rhoT φ' θ' x)) := fun g hg => by
    have c0 : Continuous fun x => ((g x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hg
    set M : ℕ → ℕ → ℂ := fun i j => ∫ x in tcell d ℓ, (g x : ℂ) * (φ₀ i x * conj (φ₀ j x)) with hM
    have h5 : ((∫ x in tcell d ℓ, g x * rhoT φ' θ' x : ℝ) : ℂ) =
        ∑ i ∈ F, ∑ j ∈ F, G i j * M i j := by
      rw [← integral_complex_ofReal]
      have h6 : ∀ x, ((g x * rhoT φ' θ' x : ℝ) : ℂ) =
          ∑ i ∈ F, ∑ j ∈ F, G i j * ((g x : ℂ) * (φ₀ i x * conj (φ₀ j x))) := fun x => by
        rw [Complex.ofReal_mul, h3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.of_apply]; ring
      simp only [h6]
      rw [integral_finsetSum _ fun i _ => D1.intC (by fun_prop) ℓ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => D1.intC (by fun_prop) ℓ]
      simp only [integral_const_mul, hM]
    have h6 : Tendsto (fun m => ∑ i ∈ F, ∑ j ∈ F, Γ (ns m) i j * M i j) atTop
        (𝓝 (∑ i ∈ F, ∑ j ∈ F, G i j * M i j)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hG' i j).mul_const _
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Pos d) (d * |ℓ|)).exists_bound_of_continuousOn
      hg.continuousOn
    have hB' : ∀ x ∈ tcell d ℓ, |g x| ≤ B := fun x hx => hB x (D1.tcell_subset d ℓ hx)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0 fun i => ⟨le_rfl, hℓ⟩)
    refine Metric.tendsto_nhds.2 fun c hc => ?_
    obtain ⟨η, hη, h7⟩ : ∃ η : ℝ, 0 < η ∧ B * (2 * η * T) < c / 3 := by
      refine ⟨c / 3 / (2 * B * T + 1), by positivity, ?_⟩
      rw [show B * (2 * (c / 3 / (2 * B * T + 1)) * T) = c / 3 * (2 * B * T) / (2 * B * T + 1) by
        ring, div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨ε, e1, e2, e3⟩ := hsmall (2 * η * (c / 3) / (B + 1)) (by positivity)
    have h8 : B * (ε * T / (2 * η)) ≤ c / 3 := by
      have h9 : ε * T / (2 * η) ≤ c / 3 / (B + 1) := by
        rw [div_le_iff₀ (by positivity)]
        refine e3.le.trans (le_of_eq (by ring))
      refine (mul_le_mul_of_nonneg_left h9 hB0).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    filter_upwards [hnear ε e1 e2, Metric.tendsto_nhds.1 h6 (c / 3) (by positivity)] with m hm hm'
    have h9 := D1.approx E₀ (hE (ns m)) (hO (ns m)) hℓ (hJ (ns m)) F hg hB' hη
    rw [Complex.dist_eq, ← h5] at hm'
    have h10 : B * ((∑' i, θ (ns m) i - ∑ i ∈ F, D1.gd ℓ φ₀ (φ (ns m)) (θ (ns m)) (J (ns m)) i) /
        (2 * η) + 2 * η * ∑' i, θ (ns m) i) ≤ B * (ε * T / (2 * η)) + B * (2 * η * T) := by
      rw [← mul_add]
      have g1 := hm.2.2.2.1
      have g2 := hm.2.1
      gcongr
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ F, ∑ j ∈ F, Γ (ns m) i j * M i j) _
      _ < c := by linarith [h9.trans h10]
  refine ⟨ns, e₀, θ', φ', hns, E', O', ?_, ?_, hdens⟩
  · have h5 := hdens (fun _ => 1) continuous_const
    simp only [one_mul] at h5
    rw [(E'.state_facts O').2.2.2.2] at h5
    simpa only [((hE _).state_facts (hO _)).2.2.2.2] using h5
  · have h5 : ∑' i, θ' i * e₀ i = ∑' i, θ₀ i * e₀ i := tsum_congr fun i => by
      rcases lt_trichotomy (e₀ i) 0 with h | h | h
      · rw [O'.2.1 i h, O₀.2.1 i h]
      · rw [h, mul_zero, mul_zero]
      · rw [O'.2.2 i h, O₀.2.2 i h]
    rw [h5]
    refine Metric.tendsto_nhds.2 fun c hc => ?_
    obtain ⟨ε, h6, h7, h8⟩ := hsmall c hc
    filter_upwards [hnear ε h6 h7] with m hm
    exact hm.2.2.2.2.trans_lt h8

end NextOrder.OneTheorem.Upper
