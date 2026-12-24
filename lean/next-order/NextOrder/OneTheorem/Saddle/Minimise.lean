module

public import NextOrder.OneTheorem.Saddle.FiniteRank

/-!
# The variational principle for ground states, and convex combinations

Node N14 (Lemma 10) of `notes/onetheorem/PROOF.md`; `notes/onetheorem/LEAN-ROUTE.md`, Section 5, D1.

Let `(e, φ)` be an eigenbasis of `K = -k²Δ - u`, `(e₂, φ₂)` one of `K₂ = -k²Δ - u₂`, and `γ = ∑_l
θ₂(l) |φ₂_l⟩⟨φ₂_l|` a state of `K₂`.

* `D1.gm`: the matrix `⟨φ_i, γφ_j⟩`; `D1.gm_psd`, `D1.gm_le`: `0 ≤ γ ≤ 1`;
* `D1.hasSum_trace`, `D1.hasSum_energy`: `∑_i ⟨φ_i, γφ_i⟩ = Tr γ` and `∑_i e_i ⟨φ_i, γφ_i⟩ =
  Tr K₂γ + ∫(u₂-u) dens γ`;
* `D1.hasSum_gap`: the difference of this number and the ground state energy of `K` as a sum of
  numbers `≥ 0`;
* `states_min`, `states_convex`, `Eig.state_facts`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian ComplexOrder

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ℓ k : ℝ} {u u₂ : Pos d → ℝ} {e e₂ θ θ₂ : ℕ → ℝ} {φ φ₂ : ℕ → Pos d → ℂ}

namespace D1

/-! ## 1. Finite sums -/

theorem exists_supp (hE : Eig ℓ k u e φ) : ∃ J : Finset ℕ, ∀ i, i ∉ J → 0 < e i := by
  obtain ⟨N, hN⟩ := hE.exists_bound
  exact ⟨Finset.range N, fun i hi => hN i (by simpa using hi)⟩

theorem tsum_supp (hO : Occ e θ) {J : Finset ℕ} (hJ : ∀ i, i ∉ J → 0 < e i) (a : ℕ → ℝ) :
    ∑' i, θ i * a i = ∑ i ∈ J, θ i * a i :=
  tsum_eq_sum fun i hi => by rw [hO.2.2 i (hJ i hi), zero_mul]

theorem tsum_supp_one (hO : Occ e θ) {J : Finset ℕ} (hJ : ∀ i, i ∉ J → 0 < e i) :
    ∑' i, θ i = ∑ i ∈ J, θ i := by simpa using tsum_supp hO hJ fun _ => 1

theorem integral_rhoT (hE : Eig ℓ k u e φ) (hO : Occ e θ) {J : Finset ℕ}
    (hJ : ∀ i, i ∉ J → 0 < e i) {g : Pos d → ℝ} (hg : Continuous g) :
    ∫ x in tcell d ℓ, g x * rhoT φ θ x = ∑ l ∈ J, θ l * ∫ x in tcell d ℓ, g x * ‖φ l x‖ ^ 2 := by
  simp only [rhoT, tsum_supp hO hJ, Finset.mul_sum, mul_left_comm (g _)]
  have hc := hE.cont_sq
  rw [integral_finsetSum _ fun l _ => (intC (by fun_prop) ℓ)]
  simp only [integral_const_mul]

/-! ## 2. The matrix of a state in another basis -/

/-- The matrix `⟨φ_i, γφ_j⟩` of `γ = ∑_{l ∈ J} θ₂(l) |φ₂_l⟩⟨φ₂_l|`. -/
noncomputable def gm (ℓ : ℝ) (φ φ₂ : ℕ → Pos d → ℂ) (θ₂ : ℕ → ℝ) (J : Finset ℕ) :
    Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j => ∑ l ∈ J, θ₂ l * ec ℓ φ (φ₂ l) i * conj (ec ℓ φ (φ₂ l) j)

/-- The diagonal elements `⟨φ_i, γφ_i⟩`. -/
noncomputable def gd (ℓ : ℝ) (φ φ₂ : ℕ → Pos d → ℂ) (θ₂ : ℕ → ℝ) (J : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ l ∈ J, θ₂ l * ‖ec ℓ φ (φ₂ l) i‖ ^ 2

theorem gm_diag (φ φ₂ : ℕ → Pos d → ℂ) (θ₂ : ℕ → ℝ) (J : Finset ℕ) (i : ℕ) :
    gm ℓ φ φ₂ θ₂ J i i = (gd ℓ φ φ₂ θ₂ J i : ℂ) := by
  simp only [gm, gd, Matrix.of_apply, mul_assoc, Complex.mul_conj']
  push_cast; rfl

theorem gm_herm (φ φ₂ : ℕ → Pos d → ℂ) (θ₂ : ℕ → ℝ) (J : Finset ℕ) :
    (gm ℓ φ φ₂ θ₂ J).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gm, Matrix.of_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [RCLike.star_def, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem gm_form (φ φ₂ : ℕ → Pos d → ℂ) (θ₂ : ℕ → ℝ) (J s : Finset ℕ) (c : ℕ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, star (c i) * gm ℓ φ φ₂ θ₂ J i j * c j =
      ((∑ l ∈ J, θ₂ l * ‖∑ i ∈ s, conj (c i) * ec ℓ φ (φ₂ l) i‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ l, ((θ₂ l * ‖∑ i ∈ s, conj (c i) * ec ℓ φ (φ₂ l) i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s,
      ∑ j ∈ s, star (c i) * (θ₂ l * ec ℓ φ (φ₂ l) i * conj (ec ℓ φ (φ₂ l) j)) * c j := fun l => by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_conj, RCLike.star_def]
    ring
  rw [Complex.ofReal_sum]
  simp only [h1]
  rw [Finset.sum_comm (s := J)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gm, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]

theorem gm_psd (φ φ₂ : ℕ → Pos d → ℂ) (h : ∀ l, 0 ≤ θ₂ l) (J : Finset ℕ) :
    (gm ℓ φ φ₂ θ₂ J).PosSemidef := by
  refine ⟨gm_herm φ φ₂ θ₂ J, fun c => ?_⟩
  simp only [Finsupp.sum]
  rw [gm_form]
  exact Complex.zero_le_real.2 (Finset.sum_nonneg fun l _ => mul_nonneg (h l) (sq_nonneg _))

/-- Bessel's inequality for the vector `∑_{i ∈ s} c_i φ_i`. -/
theorem bessel (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (J s : Finset ℕ) (c : ℕ → ℂ) :
    ∑ l ∈ J, ‖∑ i ∈ s, conj (c i) * ec ℓ φ (φ₂ l) i‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have hφ : ∀ i, Continuous (φ i) := fun i => (hE.smooth i).continuous
  have hφ₂ : ∀ i, Continuous (φ₂ i) := fun i => (hE₂.smooth i).continuous
  have c1 : Continuous fun x => ∑ i ∈ s, c i * φ i x :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i)
  have h1 := hasSum_sq hE c1
  have h2 : HasSum (fun i => ‖ec ℓ φ (fun x => ∑ i ∈ s, c i * φ i x) i‖ ^ 2)
      (∑ i ∈ s, ‖c i‖ ^ 2) := by
    have h3 : ∀ i, ec ℓ φ (fun x => ∑ i ∈ s, c i * φ i x) i = if i ∈ s then c i else 0 :=
      fun i => by
        rw [ec_sum hφ s hφ]
        simp only [ec_self hE, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    simp only [h3]
    have h4 : ∑ i ∈ s, ‖c i‖ ^ 2 = ∑ i ∈ s, ‖if i ∈ s then c i else 0‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [h4]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [hi]
  rw [h2.unique h1]
  have h5 := hasSum_sq hE₂ c1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    (sum_le_hasSum J (fun l _ => sq_nonneg _) h5)
  rw [ec_sum hφ₂ s hφ, ← Complex.norm_conj, map_sum]
  simp only [map_mul, Complex.conj_conj, conj_ec]

theorem gm_le (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (h : ∀ l, 0 ≤ θ₂ l ∧ θ₂ l ≤ 1)
    (J : Finset ℕ) : (1 - gm ℓ φ φ₂ θ₂ J).PosSemidef := by
  refine ⟨Matrix.isHermitian_one.sub (gm_herm φ φ₂ θ₂ J), fun c => ?_⟩
  simp only [Finsupp.sum, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [gm_form]
  have h1 : ∑ i ∈ c.support, ∑ j ∈ c.support, star (c i) * (1 : Matrix ℕ ℕ ℂ) i j * c j =
      ((∑ i ∈ c.support, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      hi, ite_true, RCLike.star_def, Complex.conj_mul']
  rw [h1, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (bessel hE hE₂ J _ c)
  exact mul_le_of_le_one_left (sq_nonneg _) (h l).2

theorem gd_nonneg (φ φ₂ : ℕ → Pos d → ℂ) (h : ∀ l, 0 ≤ θ₂ l) (J : Finset ℕ) (i : ℕ) :
    0 ≤ gd ℓ φ φ₂ θ₂ J i :=
  Finset.sum_nonneg fun l _ => mul_nonneg (h l) (sq_nonneg _)

theorem gd_le_one (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (h : ∀ l, 0 ≤ θ₂ l ∧ θ₂ l ≤ 1)
    (J : Finset ℕ) (i : ℕ) : gd ℓ φ φ₂ θ₂ J i ≤ 1 := by
  have h1 := (gm_le hE hE₂ h J).diag_nonneg (i := i)
  rw [Matrix.sub_apply, Matrix.one_apply_eq, gm_diag, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.zero_le_real] at h1
  linarith

/-! ## 3. Trace and energy -/

theorem hasSum_trace (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (θ₂ : ℕ → ℝ) (J : Finset ℕ) :
    HasSum (gd ℓ φ φ₂ θ₂ J) (∑ l ∈ J, θ₂ l) := by
  refine hasSum_sum fun l _ => ?_
  have h1 := (hasSum_sq hE (hE₂.smooth l).continuous).mul_left (θ₂ l)
  rwa [hE₂.integral_sq, mul_one] at h1

/-- `⟨v, Kv⟩ = e₂ + ∫(u₂-u)|v|²` for an eigenfunction `v` of `K₂`. -/
theorem hasSum_form (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hℓ : 0 < ℓ)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) (hu₂ : Continuous u₂) (l : ℕ) :
    HasSum (fun i => e i * ‖ec ℓ φ (φ₂ l) i‖ ^ 2)
      (e₂ l + ∫ x in tcell d ℓ, (u₂ x - u x) * ‖φ₂ l x‖ ^ 2) := by
  have c1 := (hE₂.smooth l).continuous
  have c2 : Continuous fun x => ((u x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hu.continuous
  have c3 : Continuous fun x => ((u₂ x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hu₂
  have c4 := hu.continuous
  have h1 : ∀ x, Kop k u (φ₂ l) x = e₂ l * φ₂ l x + (u₂ x - u x) * φ₂ l x := fun x => by
    have := hE₂.eig l x
    rw [Kop]; linear_combination this
  have h2 : Kop k u (φ₂ l) = fun x => e₂ l * φ₂ l x + (u₂ x - u x) * φ₂ l x := funext h1
  have h3 := hE.hasSum_inner (memC c1 ℓ) (g := Kop k u (φ₂ l))
    (memC (by rw [h2]; fun_prop) ℓ)
  simp only [hE.ec_Kop hℓ hu hup ((hE₂.smooth l).of_le (by simp)) (hE₂.per l),
    mul_left_comm _ (e _ : ℂ), Complex.conj_mul'] at h3
  rw [← Complex.hasSum_ofReal]
  convert h3 using 1
  · funext i; push_cast; rfl
  have h4 : ∀ x, conj (φ₂ l x) * Kop k u (φ₂ l) x =
      ((e₂ l * ‖φ₂ l x‖ ^ 2 + (u₂ x - u x) * ‖φ₂ l x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [h1]; push_cast; rw [← Complex.conj_mul']; ring
  simp only [h4]
  rw [integral_complex_ofReal, integral_add (intC (by fun_prop) ℓ) (intC (by fun_prop) ℓ),
    integral_const_mul, hE₂.integral_sq, mul_one]

theorem hasSum_energy (hE : Eig ℓ k u e φ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hO₂ : Occ e₂ θ₂) (hℓ : 0 < ℓ)
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) (hu₂ : Continuous u₂)
    {J : Finset ℕ} (hJ : ∀ l, l ∉ J → 0 < e₂ l) :
    HasSum (fun i => e i * gd ℓ φ φ₂ θ₂ J i)
      (∑' i, θ₂ i * e₂ i + ∫ x in tcell d ℓ, (u₂ x - u x) * rhoT φ₂ θ₂ x) := by
  rw [integral_rhoT hE₂ hO₂ hJ (g := fun x => u₂ x - u x) (hu₂.sub hu.continuous),
    tsum_supp hO₂ hJ, ← Finset.sum_add_distrib]
  simp only [← mul_add, gd, Finset.mul_sum, mul_left_comm (e _)]
  exact hasSum_sum fun l _ => (hasSum_form hE hE₂ hℓ hu hup hu₂ l).mul_left _

/-- The difference of `Tr Kγ₂` and the energy of a ground state of `K`, as a sum of numbers `≥ 0`.
-/
theorem hasSum_gap (hE : Eig ℓ k u e φ) (hO : Occ e θ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hO₂ : Occ e₂ θ₂)
    (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ))
    (hu₂ : Continuous u₂) {J : Finset ℕ} (hJ : ∀ l, l ∉ J → 0 < e₂ l) :
    HasSum (fun i => e i * gd ℓ φ φ₂ θ₂ J i - θ i * e i)
      (∑' i, θ₂ i * e₂ i + (∫ x in tcell d ℓ, (u₂ x - u x) * rhoT φ₂ θ₂ x) - ∑' i, θ i * e i) ∧
    ∀ i, 0 ≤ e i * gd ℓ φ φ₂ θ₂ J i - θ i * e i := by
  refine ⟨(hasSum_energy hE hE₂ hO₂ hℓ hu hup hu₂ hJ).sub ?_, fun i => ?_⟩
  · obtain ⟨F, hF⟩ := exists_supp hE
    rw [tsum_supp hO hF]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by rw [hO.2.2 i (hF i hi), zero_mul]
  · have h0 := gd_nonneg (ℓ := ℓ) φ φ₂ (fun l => (hO₂.1 l).1) J i
    have h1 := gd_le_one hE hE₂ hO₂.1 J i
    rcases lt_trichotomy (e i) 0 with h | h | h
    · rw [hO.2.1 i h]; nlinarith
    · simp [h]
    · rw [hO.2.2 i h, zero_mul, sub_zero]; exact mul_nonneg h.le h0

/-- The variational principle. -/
theorem min_le (hE : Eig ℓ k u e φ) (hO : Occ e θ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hO₂ : Occ e₂ θ₂)
    (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ))
    (hu₂ : Continuous u₂) : ∑' i, θ i * e i ≤
      ∑' i, θ₂ i * e₂ i + ∫ x in tcell d ℓ, (u₂ x - u x) * rhoT φ₂ θ₂ x := by
  obtain ⟨J, hJ⟩ := exists_supp hE₂
  obtain ⟨h1, h2⟩ := hasSum_gap hE hO hE₂ hO₂ hℓ hu hup hu₂ hJ
  exact sub_nonneg.1 (h1.nonneg h2)

/-- **The case of equality.** The matrix of `γ₂` in the eigenbasis of `K` satisfies the hypotheses
of `exists_state`. -/
theorem of_eq (hE : Eig ℓ k u e φ) (hO : Occ e θ) (hE₂ : Eig ℓ k u₂ e₂ φ₂) (hO₂ : Occ e₂ θ₂)
    (hℓ : 0 < ℓ) (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ))
    (hu₂ : Continuous u₂) (heq : ∑' i, θ₂ i * e₂ i +
      ∫ x in tcell d ℓ, (u₂ x - u x) * rhoT φ₂ θ₂ x ≤ ∑' i, θ i * e i)
    {F : Finset ℕ} (hF : ∀ i, i ∉ F → 0 < e i) : ∃ G : Matrix ℕ ℕ ℂ, G.PosSemidef ∧
      (1 - G).PosSemidef ∧ (∀ i, e i < 0 → G i i = 1) ∧ (∀ i, 0 < e i → G i i = 0) ∧
      (∀ x, ((rhoT φ₂ θ₂ x : ℝ) : ℂ) = ∑ i ∈ F, ∑ j ∈ F, G i j * φ i x * conj (φ j x)) ∧
      ((∑' i, θ₂ i : ℝ) : ℂ) = ∑ i ∈ F, G i i := by
  obtain ⟨J, hJ⟩ := exists_supp hE₂
  have hφ : ∀ i, Continuous (φ i) := fun i => (hE.smooth i).continuous
  have hφ₂ : ∀ i, Continuous (φ₂ i) := fun i => (hE₂.smooth i).continuous
  obtain ⟨h1, h2⟩ := hasSum_gap hE hO hE₂ hO₂ hℓ hu hup hu₂ hJ
  have h3 := le_antisymm (sub_nonpos.2 heq) (h1.nonneg h2)
  rw [h3, hasSum_zero_iff_of_nonneg h2] at h1
  have h4 : ∀ i, e i * gd ℓ φ φ₂ θ₂ J i = θ i * e i := fun i => sub_eq_zero.1 (congrFun h1 i)
  have h5 : ∀ i, 0 < e i → gd ℓ φ φ₂ θ₂ J i = 0 := fun i h => by
    have := h4 i
    rw [hO.2.2 i h, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left h.ne'
  have h6 : ∀ l ∈ J, ∀ i, 0 < e i → θ₂ l = 0 ∨ ec ℓ φ (φ₂ l) i = 0 := fun l hl i h => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (hO₂.1 l).1 (sq_nonneg _)).1 (h5 i h) l hl
    simpa using this
  refine ⟨gm ℓ φ φ₂ θ₂ J, gm_psd φ φ₂ (fun l => (hO₂.1 l).1) J, gm_le hE hE₂ hO₂.1 J,
    fun i h => ?_, fun i h => ?_, fun x => ?_, ?_⟩
  · have := h4 i
    rw [hO.2.1 i h, one_mul] at this
    rw [gm_diag, mul_right_eq_self₀.1 this |>.resolve_right h.ne, Complex.ofReal_one]
  · rw [gm_diag, h5 i h, Complex.ofReal_zero]
  · have h7 : ∀ l ∈ J, ((θ₂ l * ‖φ₂ l x‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ F, ∑ j ∈ F,
        θ₂ l * ec ℓ φ (φ₂ l) i * conj (ec ℓ φ (φ₂ l) j) * φ i x * conj (φ j x) := fun l hl => by
      by_cases h0 : θ₂ l = 0
      · simp [h0]
      have h8 : φ₂ l x = ∑ i ∈ F, ec ℓ φ (φ₂ l) i * φ i x := by
        refine eq_of_ec hE hℓ (hφ₂ l) (hE₂.per l)
          (g := fun x => ∑ i ∈ F, ec ℓ φ (φ₂ l) i * φ i x)
          (continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i))
          (fun a x => by simp only [hE.per _ a x]) (fun i => ?_) x
        rw [ec_sum hφ F hφ]
        simp only [ec_self hE, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
        split_ifs with hi
        · rfl
        · exact (h6 l hl i (hF i hi)).resolve_left h0
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', h8, map_sum,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [rhoT, tsum_supp hO₂ hJ, Complex.ofReal_sum, Finset.sum_congr rfl h7, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gm, Matrix.of_apply, Finset.sum_mul]
  · simp only [gm_diag, ← Complex.ofReal_sum]
    rw [tsum_supp_one hO₂ hJ, (hasSum_trace hE hE₂ θ₂ J).unique
      (hasSum_sum_of_ne_finset_zero fun i hi => h5 i (hF i hi))]

end D1

/-! ## 4. The statements -/

set_option linter.unusedVariables false in
/-- **The variational principle with the case of equality.** `γ₁` is a ground state of `K₁`, `γ₂`
one of `K₂ = K₁ + u₁ - u₂`.  Then `Tr K₁γ₁ ≤ Tr K₁γ₂ = Tr K₂γ₂ + ∫(u₂-u₁) dens γ₂`; and if there is
equality, then `γ₂` is a ground state of `K₁` too: its density and its trace are those of a state
in an eigenbasis of `K₁`. -/
theorem states_min (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k) {u₁ u₂ : Pos d → ℝ}
    (h1 : ContDiff ℝ ∞ u₁) (h1p : Geom.Invariant u₁ (.periodic ℓ)) (h2 : ContDiff ℝ ∞ u₂)
    (h2p : Geom.Invariant u₂ (.periodic ℓ)) {e₁ e₂ θ₁ θ₂ : ℕ → ℝ} {φ₁ φ₂ : ℕ → Pos d → ℂ}
    (E₁ : Eig ℓ k u₁ e₁ φ₁) (O₁ : Occ e₁ θ₁) (E₂ : Eig ℓ k u₂ e₂ φ₂) (O₂ : Occ e₂ θ₂) :
    ∑' i, θ₁ i * e₁ i ≤
      ∑' i, θ₂ i * e₂ i + ∫ x in tcell d ℓ, (u₂ x - u₁ x) * rhoT φ₂ θ₂ x ∧
    (∑' i, θ₂ i * e₂ i + ∫ x in tcell d ℓ, (u₂ x - u₁ x) * rhoT φ₂ θ₂ x ≤ ∑' i, θ₁ i * e₁ i →
      ∃ e φ θ, Eig ℓ k u₁ e φ ∧ Occ e θ ∧ (∀ x, rhoT φ θ x = rhoT φ₂ θ₂ x) ∧
        ∑' i, θ i = ∑' i, θ₂ i) := by
  refine ⟨D1.min_le E₁ O₁ E₂ O₂ hℓ h1 h1p h2.continuous, fun heq => ?_⟩
  obtain ⟨F, hF⟩ := D1.exists_supp E₁
  obtain ⟨G, g0, g1, g2, g3, g4, g5⟩ := D1.of_eq E₁ O₁ E₂ O₂ hℓ h1 h1p h2.continuous heq hF
  obtain ⟨φ, θ, E, O, h3, h4⟩ := D1.exists_state E₁ hF g0 g1 g2 g3
  exact ⟨e₁, φ, θ, E, O, fun x => Complex.ofReal_injective ((h3 x).trans (g4 x).symm),
    Complex.ofReal_injective (h4.trans g5.symm)⟩

set_option linter.unusedVariables false in
/-- **Convex combinations** of ground states of the same operator. -/
theorem states_convex (hd : 1 ≤ d) (hℓ : 0 < ℓ) (hk : 0 < k) {u : Pos d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hup : Geom.Invariant u (.periodic ℓ)) {e₁ e₂ θ₁ θ₂ : ℕ → ℝ}
    {φ₁ φ₂ : ℕ → Pos d → ℂ} (E₁ : Eig ℓ k u e₁ φ₁) (O₁ : Occ e₁ θ₁) (E₂ : Eig ℓ k u e₂ φ₂)
    (O₂ : Occ e₂ θ₂) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ e φ θ, Eig ℓ k u e φ ∧ Occ e θ ∧
      (∀ x, rhoT φ θ x = s * rhoT φ₁ θ₁ x + (1 - s) * rhoT φ₂ θ₂ x) ∧
      ∑' i, θ i = s * ∑' i, θ₁ i + (1 - s) * ∑' i, θ₂ i := by
  obtain ⟨F, hF⟩ := D1.exists_supp E₁
  have h1 := D1.min_le E₂ O₂ E₁ O₁ hℓ hu hup hu.continuous
  have hs0 : (0 : ℂ) ≤ (s : ℂ) := Complex.zero_le_real.2 hs.1
  have hs1 : (0 : ℂ) ≤ ((1 - s : ℝ) : ℂ) := Complex.zero_le_real.2 (sub_nonneg.2 hs.2)
  obtain ⟨A, a0, a1, a2, a3, a4, a5⟩ := D1.of_eq E₁ O₁ E₁ O₁ hℓ hu hup hu.continuous
    (by simp) hF
  obtain ⟨B, b0, b1, b2, b3, b4, b5⟩ := D1.of_eq E₁ O₁ E₂ O₂ hℓ hu hup hu.continuous
    (by simpa using h1) hF
  obtain ⟨φ, θ, E, O, h3, h4⟩ := D1.exists_state E₁ hF (G := (s : ℂ) • A + ((1 - s : ℝ) : ℂ) • B)
    ((a0.smul hs0).add (b0.smul hs1))
    (by
      have : 1 - ((s : ℂ) • A + ((1 - s : ℝ) : ℂ) • B) =
          (s : ℂ) • (1 - A) + ((1 - s : ℝ) : ℂ) • (1 - B) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [this]
      exact (a1.smul hs0).add (b1.smul hs1))
    (fun i h => by simp [a2 i h, b2 i h]) (fun i h => by simp [a3 i h, b3 i h])
  refine ⟨e₁, φ, θ, E, O, fun x => Complex.ofReal_injective ?_, Complex.ofReal_injective ?_⟩
  · rw [h3 x, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, a4 x, b4 x,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [h4, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, a5, b5,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl

/-- The density of a ground state is continuous and periodic, its integral is the trace, and only
finitely many occupation numbers are not `0`. -/
theorem Eig.state_facts {u : Pos d → ℝ} {e θ : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} (hE : Eig ℓ k u e φ)
    (hO : Occ e θ) : {i | θ i ≠ 0}.Finite ∧ Continuous (rhoT φ θ) ∧
      Geom.Invariant (rhoT φ θ) (.periodic ℓ) ∧ (∀ x, 0 ≤ rhoT φ θ x) ∧
      ∫ x in tcell d ℓ, rhoT φ θ x = ∑' i, θ i := by
  obtain ⟨J, hJ⟩ := D1.exists_supp hE
  have hc := hE.cont_sq
  refine ⟨J.finite_toSet.subset fun i hi => ?_, ?_, fun a x => ?_, fun x => ?_, ?_⟩
  · by_contra h
    exact hi (hO.2.2 i (hJ i h))
  · have : rhoT φ θ = fun x => ∑ i ∈ J, θ i * ‖φ i x‖ ^ 2 := funext fun x => D1.tsum_supp hO hJ _
    rw [this]
    fun_prop
  · simp only [rhoT, hE.per _ a x]
  · exact tsum_nonneg fun i => mul_nonneg (hO.1 i).1 (sq_nonneg _)
  · have := D1.integral_rhoT hE hO hJ (g := fun _ => 1) continuous_const
    simp only [one_mul, hE.integral_sq, mul_one] at this
    rw [this, D1.tsum_supp_one hO hJ]

end NextOrder.OneTheorem.Upper
