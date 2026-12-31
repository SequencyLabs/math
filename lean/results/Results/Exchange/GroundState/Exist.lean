import Results.Exchange.GroundState.Form
import Results.Exchange.GroundState.Hydrogen

/-! Package B5: the ground space of `H₁` (Lemma 2: existence, simplicity, positivity, gap). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ScalarSpace
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.GS

variable {n : ℕ} {C : Fin n → E3} {a : ℝ}

/-- `u` solves the eigenvalue equation at `E1`. -/
def IsGS (C : Fin n → E3) (a : ℝ) (u : ScalarSpace n) : Prop :=
  ∀ v, h1Form C a v u = (E1 C a : ℂ) * inner ℂ (scalarIncl n v) (scalarIncl n u)

/-- The form of a multiple. -/
theorem h1Form_smul (c : ℂ) (u : ScalarSpace n) :
    (h1Form C a (c • u) (c • u)).re = ‖c‖ ^ 2 * (h1Form C a u u).re := by
  have h : h1Form C a (c • u) (c • u) = (conj c * c) * h1Form C a u u := by
    simp only [map_smulₛₗ, smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  rw [h, conj_mul_self_eq, Complex.re_ofReal_mul]

/-- The `L²` norm of a multiple. -/
theorem incl_smul_sq (c : ℂ) (u : ScalarSpace n) :
    ‖scalarIncl n (c • u)‖ ^ 2 = ‖c‖ ^ 2 * ‖scalarIncl n u‖ ^ 2 := by
  rw [map_smul, norm_smul, mul_pow]

/-- The set of which `E1` is the infimum is bounded below. -/
theorem bddBelow_E1 (ha : 1 ≤ a) :
    BddBelow {e | ∃ f : H1Fun n, True ∧ f.nSq = 1 ∧ sform (pot1 C a) f = e} := by
  obtain ⟨A, hA⟩ := sform_pot_ge n
  refine ⟨-A, fun e ⟨f, _, hf, he⟩ => ?_⟩
  have h1 := hA a ha C f
  have h2 := sform_pot_le_pot1 C a f
  have h3 : 0 ≤ ∑ j, ∑ b, ∫ x, ‖f.grad j b x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
      integral_nonneg fun x => sq_nonneg _
  rw [hf, mul_one] at h1
  linarith

/-- `E1 ‖u‖² ≤ a(u,u)`. -/
theorem E1_le (ha : 1 ≤ a) (u : ScalarSpace n) :
    E1 C a * ‖scalarIncl n u‖ ^ 2 ≤ (h1Form C a u u).re := by
  rcases eq_or_ne (scalarIncl n u) 0 with h0 | h0
  · have : u = 0 := scalarIncl_injective n (by rw [h0, map_zero])
    simp [this]
  have hN : 0 < ‖scalarIncl n u‖ := norm_pos_iff.2 h0
  have key : ∀ v : ScalarSpace n, ‖scalarIncl n v‖ ^ 2 = 1 → E1 C a ≤ (h1Form C a v v).re := by
    intro v hv
    obtain ⟨g, rfl⟩ := exists_h1Fun v
    rw [h1Form_self]
    exact csInf_le (bddBelow_E1 ha) ⟨g, trivial, by rw [← norm_incl_sq]; exact hv, rfl⟩
  have hc : ‖((‖scalarIncl n u‖⁻¹ : ℝ) : ℂ)‖ ^ 2 = (‖scalarIncl n u‖ ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow]
  have h := key (((‖scalarIncl n u‖⁻¹ : ℝ) : ℂ) • u) (by
    rw [incl_smul_sq, hc, inv_mul_cancel₀ (by positivity)])
  rw [h1Form_smul, hc, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  exact h

/-- A ground state attains `E1`. -/
theorem IsGS.form_self {u : ScalarSpace n} (h : IsGS C a u) :
    (h1Form C a u u).re = E1 C a * ‖scalarIncl n u‖ ^ 2 := by
  rw [h u, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  norm_cast

/-- The ground space is closed under multiples. -/
theorem IsGS.smul {u : ScalarSpace n} (h : IsGS C a u) (c : ℂ) : IsGS C a (c • u) := by
  intro v
  rw [map_smul, smul_eq_mul, h v, map_smul, inner_smul_right]
  ring

/-- The first argument: `a(u, v) = E ⟨u, v⟩`. -/
theorem IsGS.left {u : ScalarSpace n} (h : IsGS C a u) (v : ScalarSpace n) :
    h1Form C a u v = (E1 C a : ℂ) * inner ℂ (scalarIncl n u) (scalarIncl n v) := by
  rw [h1Form_conj, h v, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- `U` in `L²`. -/
theorem memLp_Uprod (C : Fin n → E3) : MemLp (fun x => (Uprod C x : ℂ)) 2 volume :=
  ((memLp_two_iff_integrable_sq (measurable_Uprod C).aestronglyMeasurable).2
    (integrable_Uprod_sq C)).ofReal

/-- The inner product with `U` as an integral. -/
theorem inner_Uprod (f : H1Fun n) :
    inner ℂ ((memLp_Uprod C).toLp _) (scalarIncl n f.toS) = ∫ x, (Uprod C x : ℂ) * f.ψ x := by
  rw [incl_toS, inner_toLp (memLp_Uprod C) f.ψ_memLp]
  simp only [Complex.conj_ofReal]

/-- What Lemma 1 gives, for one `a` and one placement. -/
structure Gapped (C : Fin n → E3) (a A : ℝ) : Prop where
  one_le : 1 ≤ a
  gap : ∀ u : ScalarSpace n, (E1 C a + 1 / 5) * ‖scalarIncl n u‖ ^ 2
    - A * ‖inner ℂ ((memLp_Uprod C).toLp _) (scalarIncl n u)‖ ^ 2 ≤ (h1Form C a u u).re
  trial : ∃ f : H1Fun n, f.nSq = 1

/-- Lemma 1 in the form used here. -/
theorem gapped (hn : n = 2 ∨ n = 3) : ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    Gapped C a A := by
  obtain ⟨A, hA⟩ := form_gap hn
  obtain ⟨_, ht⟩ := trial_energy hn
  refine ⟨A, ?_⟩
  filter_upwards [hA, ht, eventually_ge_atTop 1] with a h1 h2 h3 C hC
  refine ⟨h3, fun u => ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := exists_h1Fun u
    have h := (h1 C hC).2.1 f
    rw [norm_incl_sq, inner_Uprod, h1Form_self]
    linarith
  · obtain ⟨f, _, hf, _⟩ := h2 C hC
    exact ⟨f, hf⟩

/-- The overlap of a unit ground state with `U` does not vanish. -/
theorem overlap_ne {A : ℝ} (h : Gapped C a A) {u : ScalarSpace n} (hu : IsGS C a u)
    (h1 : ‖scalarIncl n u‖ = 1) :
    inner ℂ ((memLp_Uprod C).toLp _) (scalarIncl n u) ≠ 0 := by
  intro h0
  have h2 := h.gap u
  rw [h0, hu.form_self, h1, norm_zero] at h2
  norm_num at h2

/-- The spectral gap above a ground state is at least `1/5`. -/
theorem gap_orth {A : ℝ} (h : Gapped C a A) {u f : ScalarSpace n} (hu : IsGS C a u)
    (h1 : ‖scalarIncl n u‖ = 1) (horth : inner ℂ (scalarIncl n u) (scalarIncl n f) = 0) :
    (E1 C a + 1 / 5) * ‖scalarIncl n f‖ ^ 2 ≤ (h1Form C a f f).re := by
  set ξ := (memLp_Uprod C).toLp _ with hξ
  set α : ℂ := inner ℂ ξ (scalarIncl n f) with hα
  set β : ℂ := -inner ℂ ξ (scalarIncl n u) with hβ
  have hβ0 : β ≠ 0 := neg_ne_zero.2 (overlap_ne h hu h1)
  have hg := h.gap (α • u + β • f)
  have h0 : inner ℂ ξ (scalarIncl n (α • u + β • f)) = 0 := by
    rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right, ← hα]
    rw [show inner ℂ ξ (scalarIncl n u) = -β by rw [hβ, neg_neg]]
    ring
  have horth' : inner ℂ (scalarIncl n f) (scalarIncl n u) = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hn2 : ‖scalarIncl n (α • u + β • f)‖ ^ 2
      = ‖α‖ ^ 2 + ‖β‖ ^ 2 * ‖scalarIncl n f‖ ^ 2 := by
    rw [map_add, map_smul, map_smul, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (by
        rw [inner_smul_left, inner_smul_right, horth]; ring),
      norm_smul, norm_smul, h1]
    ring
  have hF : (h1Form C a (α • u + β • f) (α • u + β • f)).re
      = ‖α‖ ^ 2 * E1 C a + ‖β‖ ^ 2 * (h1Form C a f f).re := by
    have c1 : h1Form C a u f = 0 := by rw [hu.left, horth, mul_zero]
    have c2 : h1Form C a f u = 0 := by rw [hu f, horth', mul_zero]
    have e : h1Form C a (α • u + β • f) (α • u + β • f)
        = (conj α * α) * h1Form C a u u + (conj β * β) * h1Form C a f f := by
      simp only [map_add, map_smulₛₗ, add_apply, smul_apply, smul_eq_mul,
        RingHom.id_apply, c1, c2]
      ring
    rw [e, conj_mul_self_eq, conj_mul_self_eq, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hu.form_self, h1]
    ring
  rw [h0, hn2, hF, norm_zero] at hg
  have hβ2 : 0 < ‖β‖ ^ 2 := by positivity
  have : ‖β‖ ^ 2 * ((E1 C a + 1 / 5) * ‖scalarIncl n f‖ ^ 2)
      ≤ ‖β‖ ^ 2 * (h1Form C a f f).re := by
    nlinarith [sq_nonneg ‖α‖]
  exact le_of_mul_le_mul_left this hβ2

/-- `U` as an element of `L²`. -/
def xiU (C : Fin n → E3) : Lp ℂ 2 (volume : Measure (Pos n)) := (memLp_Uprod C).toLp _

/-- The abstract ground space theorem for the form of `H₁`, with one trial vector. -/
theorem abstract_min (C : Fin n → E3) (a E A : ℝ) (ξ : Lp ℂ 2 (volume : Measure (Pos n)))
    (hE : ∀ u : ScalarSpace n, E * ‖scalarIncl n u‖ ^ 2 ≤ (h1Form C a u u).re)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ u : ScalarSpace n,
      ‖scalarIncl n u‖ = 1 ∧ (h1Form C a u u).re ≤ E + ε)
    (hg : ∀ u : ScalarSpace n, (E + 1 / 5) * ‖scalarIncl n u‖ ^ 2
      - A * ‖inner ℂ ξ (scalarIncl n u)‖ ^ 2 ≤ (h1Form C a u u).re) :
    ∃ u₀ : ScalarSpace n, ‖scalarIncl n u₀‖ = 1 ∧
      (∀ v, h1Form C a u₀ v = (E : ℂ) * inner ℂ (scalarIncl n u₀) (scalarIncl n v)) ∧
      ∃ g : ℝ, 0 < g ∧ ∀ f, E * ‖scalarIncl n f‖ ^ 2 + g * (‖scalarIncl n f‖ ^ 2
        - ‖inner ℂ (scalarIncl n u₀) (scalarIncl n f)‖ ^ 2) ≤ (h1Form C a f f).re := by
  have F := F1_GroundSpace_holds
  unfold F1_GroundSpace at F
  have F1 := F (ScalarSpace n) (Lp ℂ 2 (volume : Measure (Pos n)))
  have F2 := F1 (scalarIncl n) (h1Form C a) E (1 / 5) A 1 (fun _ => ξ)
  have F3 := F2 (scalarIncl_injective n) (h1Form_conj C a) (h1Form_garding C a) (by norm_num) hE
    hinf (fun u => by
      rw [Fin.sum_univ_one]
      exact hg u)
  obtain ⟨q, hq, u, horth, heq, g, hg0, hgap⟩ := F3
  obtain rfl : q = 0 := by omega
  refine ⟨u 0, horth.1 0, heq 0, g, hg0, fun f => ?_⟩
  have h := hgap f
  rwa [Fin.sum_univ_one] at h

/-- `E1` is attained, and the ground state is simple. -/
theorem exists_min {A : ℝ} (h : Gapped C a A) : ∃ u₀ : ScalarSpace n, ‖scalarIncl n u₀‖ = 1 ∧
    IsGS C a u₀ ∧ ∀ u : ScalarSpace n,
      (h1Form C a u u).re = E1 C a * ‖scalarIncl n u‖ ^ 2 → ∃ z : ℂ, u = z • u₀ := by
  have hinf : ∀ ε : ℝ, 0 < ε → ∃ u : ScalarSpace n,
      ‖scalarIncl n u‖ = 1 ∧ (h1Form C a u u).re ≤ E1 C a + ε := by
    intro ε hε
    obtain ⟨f, hf⟩ := h.trial
    have hne : {e | ∃ f : H1Fun n, True ∧ f.nSq = 1 ∧ sform (pot1 C a) f = e}.Nonempty :=
      ⟨_, f, trivial, hf, rfl⟩
    obtain ⟨e, ⟨g, _, hg, hge⟩, he⟩ := Real.lt_sInf_add_pos hne hε
    refine ⟨g.toS, ?_, ?_⟩
    · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_incl_sq, hg, one_pow]
    · rw [h1Form_self, hge]
      exact he.le
  obtain ⟨u₀, h1, heq, g, hg, hgap⟩ := abstract_min C a (E1 C a) A (xiU C) (E1_le h.one_le)
    hinf h.gap
  have hu : IsGS C a u₀ := fun v => by
    rw [h1Form_conj, heq v, map_mul, Complex.conj_ofReal, inner_conj_symm]
  refine ⟨u₀, h1, hu, fun w hw => ?_⟩
  set c : ℂ := inner ℂ (scalarIncl n u₀) (scalarIncl n w) with hc
  have h2 := hgap w
  rw [hw, ← hc] at h2
  have h3 : ‖scalarIncl n w‖ ^ 2 - ‖c‖ ^ 2 ≤ 0 := by
    by_contra hlt
    have := mul_pos hg (not_le.1 hlt)
    linarith
  have h4 : ‖scalarIncl n w - c • scalarIncl n u₀‖ ^ 2 = ‖scalarIncl n w‖ ^ 2 - ‖c‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, h1, mul_one]
    have e : c * inner ℂ (scalarIncl n w) (scalarIncl n u₀) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (scalarIncl n w), ← hc, mul_comm, conj_mul_self_eq]
    rw [e]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have h5 : scalarIncl n w - c • scalarIncl n u₀ = 0 := by
    have := h4.le.trans h3
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  refine ⟨c, scalarIncl_injective n ?_⟩
  rw [map_smul]
  exact sub_eq_zero.1 h5

end Results.Exchange.GS
