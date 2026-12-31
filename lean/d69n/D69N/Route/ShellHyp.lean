/-
D69N formalization, the route to `WitnessHartree`: node S3 (`S3_ShellHyp`), the array theorem for
the cubical shells of polar clusters, from the node S2 (visible hypothesis).
-/
module

public import D69N.Route.ArrayLower
public import D69N.Route.BranchInequality
public import D69N.Route.CoreEnergy
public import D69N.Route.FieldTerms
public import D69N.Route.NeutralPairs
public import D69N.Route.ProductUpper
public import D69N.Route.ShellArray
public import D69N.Route.Wedge
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Node S3: the hypotheses of the array theorem, and near-minimisers

* `S3a_of` (input S2): for `b ≥ b₀` the arrays `shellArr σ p b P H j` satisfy `ArrayHyp` with
  any given smallness constant `C₁`, with `row = C (1 + log K)/d³` from S1 and the tilt
  `μ = 3/10 - (3/20) σ`.  The window: by S2, `μ - B_w(z)` is `μ + σ V profile` up to `1/100`, where
  `0 ≤ V profile ≤ 3/10`, so it lies in `[.14, .46]`.  The loss: `m ≤ C b⁴⁸`, `d = b⁸` and
  `log K ≤ C + 16 log b` give `C₁ m b⁴ row² ≤ C' b⁴ (1 + log b)² ≤ b⁵/2`, and
  `C₁ m C₀ e^{-b/C₀} ≤ 1/2`.
* `S3b_of` (input part (a); A1, A4, M6, M7 are proved): M7 bounds `E_S(Z)` above by
  `W + m η ≤ W + b⁵`.  M6 bounds the energy of every normalised antisymmetric `Ψ ∈ C_c^∞` of `Z`
  electrons below by `W - b⁵ + c₁ (𝒩(Ψ) + 𝓜(Ψ))`, and such states come arbitrarily close to
  `E_S(Z)` (A1).  So `|E_S(Z) - W| ≤ b⁵`, and energy `≤ E_S(Z) + 1` forces
  `c₁ (𝒩 + 𝓜) ≤ 2 b⁵ + 1`.
* `S3_ShellHyp_of`: both parts, from S2.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

namespace S3

/-- The profile has values in `[0, 1]`. -/
theorem profile_mem (K : ℕ) (ξ : E3) : 0 ≤ profile K ξ ∧ profile K ξ ≤ 1 := by
  rw [profile]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- `(a + 16 log x)² ≤ κ x` for all large `x`. -/
theorem log_sq_small (a κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in Filter.atTop, (a + 16 * Real.log x) ^ 2 ≤ κ * x := by
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left 512
  have h0 : (fun _ : ℝ => 2 * a ^ 2) =o[Filter.atTop] (id : ℝ → ℝ) :=
    Asymptotics.isLittleO_const_id_atTop _
  filter_upwards [(h2.add h0).bound hκ, Filter.eventually_ge_atTop 0] with x hx h
  rw [Real.norm_eq_abs, id, Real.norm_of_nonneg h] at hx
  have := le_abs_self (512 * Real.log x ^ 2 + 2 * a ^ 2)
  nlinarith [sq_nonneg (a - 16 * Real.log x)]

end S3

/-- **Node S3, part (a)**, from S2: for every constant `C₁` and all natural `b ≥ b₀` the
array `shellArr σ p b P H j` satisfies the hypotheses of M6 with the tilt `tilt σ`, and the loss
`C₁ m (b⁴ row² + η)` is at most `b⁵`. -/
theorem S3a_of (hS2 : S2_ShellPotential) : S3a_ShellHyp := by
  intro q p C₀ hs C₁
  obtain ⟨Cs, hCs, hsize⟩ := S1b_ShellArray_holds q p C₀ hs
  obtain ⟨b₂, hpot⟩ := hS2 q p C₀ hs (1 / 100) (by norm_num)
  have hC₀ := hs.pos
  obtain ⟨C, hC⟩ : ∃ C, C = max C₁ 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; exact le_max_right _ _
  have hCC : C₁ ≤ C := by rw [hC]; exact le_max_left _ _
  have hC0 : 0 < C := by linarith
  have ev1 := S3.log_sq_small (1 + Real.log Cs) (1 / (2 * C * (Cs ^ 3 + 1))) (by positivity)
  have ev2 : ∀ᶠ x : ℝ in Filter.atTop, x ^ 48 * Real.exp (-x / C₀) ≤ 1 / (2 * C * Cs * C₀) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 48).comp
      (Filter.tendsto_id.atTop_div_const hC₀)).const_mul (C₀ ^ 48)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iic_mem_nhds
      (show (0 : ℝ) < 1 / (2 * C * Cs * C₀) by positivity))] with x hx
    refine le_trans (le_of_eq ?_) hx
    simp only [Function.comp, id]
    rw [neg_div]
    field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (ev1.and ev2)
  obtain ⟨b₀, hb₀⟩ := exists_nat_ge (max (max (max x₀ Cs) (max b₂ 1)) (max C Cs))
  refine ⟨b₀, fun b hb P H hc w hw σ j hj => ?_⟩
  have hb' : max (max (max x₀ Cs) (max b₂ 1)) (max C Cs) ≤ (b : ℝ) :=
    hb₀.trans (by exact_mod_cast hb)
  simp only [max_le_iff] at hb'
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5, -⟩ := hb'
  obtain ⟨e1, e2⟩ := hx₀ b hb1
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨hK2, hKle, -, harr⟩ := hsize b hb2
  obtain ⟨hm, hok⟩ := harr P H hc σ j hj
  replace hpot := hpot b (by exact_mod_cast hb3) P H hc w hw σ j hj
  have hd : shD b = (b : ℝ) ^ 8 := rfl
  have hK1 : (1 : ℝ) ≤ shK p b := by exact_mod_cast (by omega : 1 ≤ shK p b)
  -- the logarithm
  obtain ⟨l, hl⟩ : ∃ l, l = 1 + Real.log (shK p b) := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by rw [hl]; linarith [Real.log_nonneg hK1]
  have hl2 : l ≤ 1 + Real.log Cs + 16 * Real.log b := by
    have := Real.log_le_log (by linarith) hKle
    rw [Real.log_mul hCs.ne' (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  have hl3 : 2 * C * (Cs ^ 3 + 1) * l ^ 2 ≤ b := by
    have h : l ^ 2 ≤ 1 / (2 * C * (Cs ^ 3 + 1)) * b :=
      (pow_le_pow_left₀ (by linarith) hl2 2).trans e1
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hl4 : 2 * C * Cs ^ 3 * l ^ 2 ≤ b := by
    nlinarith [mul_pos hC0 (pow_pos (by linarith : 0 < l) 2)]
  have hl5 : l ≤ b := by
    have h1 : 0 ≤ 2 * C * Cs ^ 3 * l ^ 2 := by positivity
    have h2 : l * 1 ≤ l * l := by gcongr
    have h3 : 1 * (l * l) ≤ C * (l * l) := by gcongr
    nlinarith
  rw [← hl] at hok
  refine ⟨_, fun χ hχ => ⟨hok, hw, hχ, hCC.trans hb5, ?_, ?_, by positivity, fun z => ?_⟩, ?_⟩
  · -- `C₁ b ≤ d`
    have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 8 := pow_le_pow_right₀ hb4 (by norm_num)
    rw [hd]
    nlinarith
  · -- `C₁ b² row ≤ 1`
    have h1 : C * (b : ℝ) ^ 2 * (Cs * l) ≤ b * (b : ℝ) ^ 2 * (b * b) := by gcongr
    have h2 : (b : ℝ) ^ 5 ≤ (b : ℝ) ^ (8 * 3) := pow_le_pow_right₀ hb4 (by norm_num)
    have h3 : C₁ * (b : ℝ) ^ 2 * (Cs * l) ≤ C * (b : ℝ) ^ 2 * (Cs * l) := by gcongr
    rw [hd, ← pow_mul, mul_div_assoc', div_le_one (by positivity)]
    calc _ ≤ _ := h3
      _ ≤ _ := h1
      _ = (b : ℝ) ^ 5 := by ring
      _ ≤ _ := h2
  · -- the window
    have h1 := abs_le.1 (hpot z)
    obtain ⟨p1, p2⟩ := S3.profile_mem (shK p b) ((shD b)⁻¹ • z)
    have v1 := shV_le hs.dip_ne (b := b) (by exact_mod_cast hb4)
    have v0 : 0 ≤ shV p b := by rw [shV]; positivity
    have h3 : 0 ≤ shV p b * profile (shK p b) ((shD b)⁻¹ • z) := mul_nonneg v0 p1
    have h4 : shV p b * profile (shK p b) ((shD b)⁻¹ • z) ≤ 3 / 10 := by nlinarith
    rw [hs.lo, hs.hi, tilt]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
  · -- the loss
    have hη : 0 ≤ C₀ * Real.exp (-(b : ℝ) / C₀) := by positivity
    calc _ ≤ C * (Cs * (b : ℝ) ^ 48) * ((b : ℝ) ^ 4 * (Cs * l / shD b ^ 3) ^ 2
            + C₀ * Real.exp (-(b : ℝ) / C₀)) := by gcongr
      _ = 2 * C * Cs ^ 3 * l ^ 2 * (b : ℝ) ^ 4 / 2
            + C * Cs * C₀ * ((b : ℝ) ^ 48 * Real.exp (-(b : ℝ) / C₀)) := by
          rw [hd]; field_simp
      _ ≤ b * (b : ℝ) ^ 4 / 2 + C * Cs * C₀ * (1 / (2 * C * Cs * C₀)) := by gcongr
      _ = (b : ℝ) ^ 5 / 2 + 1 / 2 := by field_simp
      _ ≤ (b : ℝ) ^ 5 := by linarith [one_le_pow₀ hb4 (n := 5)]

/-- **Node S3, part (b)**, from part (a): the energy of the array is `W` up to `b⁵`, and
every normalised antisymmetric `Ψ ∈ C_c^∞` of `Z` electrons with energy at most `E_S(Z) + 1` has
`𝒩(Ψ) + 𝓜(Ψ) ≤ C b⁵`. -/
theorem S3b_of (h3 : S3a_ShellHyp) : S3b_NearMinimisers := by
  intro q p C₀ hs
  obtain ⟨C, c₁, hC, hc, H⟩ :=
    M6_of (M5_BranchInequality_of M3_NeutralPairs_holds M4_FieldTerms_holds) q hs.ok
  obtain ⟨b₀, hb₀⟩ := h3 q p C₀ hs (max C 16)
  refine ⟨3 / c₁, by positivity, max b₀ 1, fun b hb P H' hcell w hw σ j hj χ hχ => ?_⟩
  obtain ⟨row, hrow, hΛ⟩ := hb₀ b ((le_max_left _ _).trans hb) P H' hcell w hw σ j hj
  have h := hrow χ hχ
  generalize shellArr σ p b P H' j = A at *
  generalize C₀ * Real.exp (-(b : ℝ) / C₀) = η at *
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right _ _).trans hb
  have hr := h.ok.row_nonneg
  have hA : ArrayHyp q C A b η (shD b) row (tilt σ) w χ :=
    { h with
      b_ge := (le_max_left _ _).trans h.b_ge
      d_ge := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans h.d_ge
      row_small := le_trans (by gcongr; exact le_max_left _ _) h.row_small }
  have hx : 0 ≤ (b : ℝ) ^ 4 * row ^ 2 + η := add_nonneg (by positivity) h.η_nonneg
  have hm : C * A.m * ((b : ℝ) ^ 4 * row ^ 2 + η) ≤ (b : ℝ) ^ 5 :=
    le_trans (by gcongr; exact le_max_left _ _) hΛ
  have hη : A.m * η ≤ (b : ℝ) ^ 5 := by
    have e1 : (A.m : ℝ) * η ≤ A.m * ((b : ℝ) ^ 4 * row ^ 2 + η) := by
      gcongr; nlinarith [sq_nonneg ((b : ℝ) ^ 2 * row)]
    have e2 : (1 : ℝ) * (A.m * ((b : ℝ) ^ 4 * row ^ 2 + η))
        ≤ max C 16 * (A.m * ((b : ℝ) ^ 4 * row ^ 2 + η)) := by
      gcongr; linarith [le_max_right C 16]
    linarith
  -- the lower bound of M6 for `Z` electrons
  have key : ∀ Ψ : Wavefn A.Ztot, Smooth Ψ → Antisymm Ψ → nSq Ψ = 1 →
      0 ≤ A.exc χ Ψ + A.mis χ Ψ ∧ A.W w - (b : ℝ) ^ 5 + c₁ * (A.exc χ Ψ + A.mis χ Ψ)
        ≤ formOn A.tot Finset.univ Ψ := fun Ψ hS ha hn => by
    have h' := H A b η (shD b) row (tilt σ) w χ hA A.Ztot Ψ hS ha
    rw [hn, sub_self, mul_zero, zero_mul, add_zero, mul_one] at h'
    have h4' := (A4_Localisation_holds.2 A.m q.A₀ b A.y χ hχ _ Ψ hS).2.2
    exact ⟨add_nonneg (S1.exc_nonneg h.ok fun lab => (h4' lab).1) (S1.mis_nonneg _ _ _),
      by linarith⟩
  -- the energy, from M7 and A1
  have h16 : 16 * (b : ℝ) ≤ shD b := le_trans (by gcongr; exact le_max_right _ _) h.d_ge
  obtain ⟨u1, u2⟩ := M7_ProductUpper_of A5_Wedge_holds q A b η (shD b) row w hs.ok h.ok
    (by linarith) h16 hw
  have hlow : A.W w - (b : ℝ) ^ 5 ≤ gsE A.Ztot A.tot := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨Ψ, hS, ha, hn, hE⟩ := A1_CoreEnergy_holds.2.2 A.Ztot A.tot ε hε
    obtain ⟨k1, k2⟩ := key Ψ hS ha hn
    have := mul_nonneg hc.le k1
    linarith
  -- near-minimisers
  refine ⟨u1, abs_le.2 ⟨by linarith, by linarith⟩, fun Ψ hS ha hn hE => ?_⟩
  obtain ⟨-, k2⟩ := key Ψ hS ha hn
  have hb5 : (1 : ℝ) ≤ (b : ℝ) ^ 5 := one_le_pow₀ hb1
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- **Node S3, the array theorem for the shells**, from S2: the hypotheses of the array theorem
hold, and near-minimisers have few excited or charged sites. -/
theorem S3_ShellHyp_of (hS2 : S2_ShellPotential) : S3_ShellHyp :=
  ⟨S3a_of hS2, S3b_of (S3a_of hS2)⟩

end D69N
