/-
D69N formalization, the route to `WitnessHartree`: node C4 of `BLUEPRINT.md`, the local equation for
two distant neutral clusters, from the node M2 (visible hypothesis).
-/
module

public import D69N.Route.ArrayLower
public import D69N.Route.BranchInequality
public import D69N.Route.FieldTerms
public import D69N.Route.LocalEquationAuxInter
public import D69N.Route.LocalEquationAuxMass
public import D69N.Route.NeutralPairs
public import D69N.Route.Tails

/-!
# Node C4: the local equation

Two good units `Y₁`, `Y₂` with `Z₁`, `Z₂` electrons are placed at distance `R = b⁸`, and `Φ` is a
normalised ground state of `Z = Z₁ + Z₂` electrons in the field of `Y = Y₁ ∪ (Y₂ + R e₃)`.  `C4_of`
states, with one constant `C` that does not depend on `b`, on the partition of unity or on `Φ`:

1. the cut-off interaction of the two clusters is at most `C (1 + S(x))² R⁻³`;
2. the pieces `Φ_lab` of `Φ` for the labellings that are not neutral have mass `≤ C e^{-b/C}`;
3. every neutral piece has the mass `1/binom(Z, Z₁)` up to `C e^{-b/C}`;
4. every spin component of a neutral piece solves the Schrödinger equation of the two clusters with
   their cut-off interaction, up to `C e^{-b/C}` in the dual of `H¹`.

## Proof

* By C1 and T1 the mass of `Φ` on the configurations in which some electron is at distance `> b/4`
  from both centres is `T ≤ C e^{-b/C}` (`C4.sum_far_le`).
* Part (i) of the file `LocalEquationAuxMass.lean` (A7, M7, M8) gives 2; part (iii) gives 3.
* Part (ii), here: the gradient of `Φ` on the ramps is controlled by A7 with a second cut-off, of
  radius `b/2` (`C4.grad_tail_le`), and the second identity of A7 gives 4 (`C4.piece_local`).
* `LocalEquationAuxInter.lean` (K1, K3) gives 1 and `V = V₁ + V₂ + 𝒱` on the support of a neutral
  piece.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N

namespace C4

variable {n N : ℕ}

/-- `P e^{-b/K} ≤ C e^{-b/C}` for `P ≤ C`, `K ≤ C`. -/
theorem const_exp_le {P K C b : ℝ} (hb : 0 ≤ b) (hK : 0 < K) (h1 : P ≤ C) (h2 : K ≤ C) :
    P * Real.exp (-b / K) ≤ C * Real.exp (-b / C) := by
  refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hK.le.trans h2)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hb hK h2

/-- The centres `0` and `R e₃` have distance `R`. -/
theorem sites2_sep {R r : ℝ} (h : r ≤ R) (i l : Fin 2) (hil : i ≠ l) :
    r ≤ ‖sites2 R i - sites2 R l‖ := by
  have h0 : r ≤ ‖ax R‖ := by
    rw [norm_ax]
    exact h.trans (le_abs_self R)
  fin_cases i <;> fin_cases l <;> simp_all [sites2]

/-- The mass of the configurations with electron `j` at distance `> ρ ≥ b/4` from both centres is at
most the mass of those with some electron at distance `> b/8` from all protons, if the protons are
within `b/8` of the centres. -/
theorem sum_far_le {Y₁ Y₂ : Finset E3} {R b ρ M : ℝ} (h₁ : ∀ a ∈ Y₁, ‖a‖ ≤ b / 8)
    (h₂ : ∀ a ∈ Y₂, ‖a‖ ≤ b / 8) (hρ : b / 4 ≤ ρ) {Φ : Wavefn n} (hΦ : L2 Φ)
    (h : ∑ s, ∫ x in {x : Pos n | ∃ j, ∀ y ∈ pairY Y₁ Y₂ R, b / 8 < ‖x j - y‖}, ‖Φ s x‖ ^ 2 ≤ M)
    (j : Fin n) : ∑ s, ∫ x in far (sites2 R) ρ j, ‖Φ s x‖ ^ 2 ≤ M := by
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) h
  refine setIntegral_mono_set (integrable_sq (hΦ s)).integrableOn
    (.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall fun x (hx : x ∈ far _ _ _) => ?_)
  refine ⟨j, fun a ha => ?_⟩
  rcases Finset.mem_union.1 ha with ha | ha
  · have h3 : ρ < ‖x j‖ := by simpa [sites2] using hx 0
    have h4 := norm_sub_norm_le (x j) a
    linarith [h₁ a ha]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    have h3 : ρ < ‖x j - ax R‖ := by simpa [sites2] using hx 1
    have h4 := norm_sub_norm_le (x j - ax R) c
    rw [sub_sub] at h4
    linarith [h₂ c hc]

/-- The form `bform V h f` depends only on the values of `V` where `f ≠ 0`. -/
theorem bform_congr {V V' : Pos N → ℝ} {f : H1Fun N} (h : ∀ x, f.ψ x ≠ 0 → V x = V' x)
    (g : H1Fun N) : bform V g f = bform V' g f := by
  have e : ∀ x, (V x : ℂ) * (conj (g.ψ x) * f.ψ x) = (V' x : ℂ) * (conj (g.ψ x) * f.ψ x) :=
    fun x => by
      by_cases hx : f.ψ x = 0
      · simp [hx]
      · rw [h x hx]
  simp only [bform, e]

/-- On the support of the piece `lab` every electron with label `i` is within `b` of the centre
`y_i`. -/
theorem norm_le_of_wt_ne_zero {m : ℕ} {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}
    (hχ : IsPartition A₀ b y χ) {lab : Fin n → Option (Fin m)} {x : Pos n}
    (hx : A4.wt χ lab x ≠ 0) (j : Fin n) (i : Fin m) (hj : lab j = some i) :
    ‖x j - y i‖ ≤ b := by
  by_contra hc
  refine hx (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [hj]
  exact hχ.supp i (x j) (not_le.1 hc).le

/-! ## Part (ii): the local equation -/

/-- **Part (ii) of C4** for fixed `b ≥ 2`: if the mass of the ground state on the configurations
with electron `j` at distance `> b/4` from both centres is at most `T`, for every `j`, then every
component of a neutral piece solves the equation of the two clusters up to `3 Z κ`,
`κ² = A₀ (1 + K) T`, `K = 8 (e₀ + Z³ + 3 A₁/2) + 2 A₁`, `e₀ ≥ |E_Y(Z)|`. -/
theorem piece_local {Y₁ Y₂ : Finset E3} {Z₁ Z₂ : ℕ} {R b A₀ A₁ e₀ T : ℝ} (hb : 2 ≤ b)
    (hY : Disjoint Y₁ (shiftY R Y₂)) (hc : (pairY Y₁ Y₂ R).card = Z₁ + Z₂)
    {χ χ' : Option (Fin 2) → E3 → ℝ} (hχ : IsPartition A₀ b (sites2 R) χ)
    (hχ' : IsPartition A₁ (b / 2) (sites2 R) χ') (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    {Φ : H1State (Z₁ + Z₂)}
    (hΦ : energy (1 / 2) 1 (ofFinset (pairY Y₁ Y₂ R)) Φ
      = gsE (Z₁ + Z₂) (pairY Y₁ Y₂ R) * Φ.normSq)
    (he : |gsE (Z₁ + Z₂) (pairY Y₁ Y₂ R)| ≤ e₀)
    (hT : ∀ j, ∑ s, ∫ x in far (sites2 R) (b / 4) j, ‖Φ.ψ s x‖ ^ 2 ≤ T)
    {lab : Fin (Z₁ + Z₂) → Option (Fin 2)} (hlab : NeutralLab Z₁ Z₂ lab) (s : Spin (Z₁ + Z₂)) :
    ∃ ψ : H1Fun (Z₁ + Z₂), (∀ x, ψ.ψ x = branch χ lab Φ.ψ s x) ∧
      ∀ h : H1Fun (Z₁ + Z₂), ‖bform (fun x => coulOn Y₁ (grp lab (some 0)) x
          + coulOn (shiftY R Y₂) (grp lab (some 1)) x + cutInt Y₁ Y₂ b R lab x
          - gsE (Z₁ + Z₂) (pairY Y₁ Y₂ R)) h ψ‖
        ≤ 3 * (Z₁ + Z₂ : ℕ) * Real.sqrt (A₀ * (1 + (8 * (e₀ + ((Z₁ + Z₂ : ℕ) : ℝ) ^ 3
          + 3 / 2 * A₁) + 2 * A₁)) * T) * h.h1N := by
  set E := gsE (Z₁ + Z₂) (pairY Y₁ Y₂ R) with hE
  set K := 8 * (e₀ + ((Z₁ + Z₂ : ℕ) : ℝ) ^ 3 + 3 / 2 * A₁) + 2 * A₁ with hK
  have he0 : 0 ≤ e₀ := (abs_nonneg _).trans he
  have hK0 : 0 ≤ K := by positivity
  have hb0 : 0 < b := by linarith
  have hm := isMult_wt hχ lab
  set f := A8.comp Φ s with hf
  have heq := A8.weakEq_comp (pairY Y₁ Y₂ R) Φ hΦ s
  -- the mass and the gradient of the component on the ramps
  have t1 : ∀ j, ∫ x in far (sites2 R) (b / 4) j, ‖f.ψ x‖ ^ 2 ≤ T := fun j =>
    (Finset.single_le_sum (f := fun s => ∫ x in far (sites2 R) (b / 4) j, ‖Φ.ψ s x‖ ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ s)).trans (hT j)
  have hτ0 : ∀ j, 0 ≤ ∫ x in far (sites2 R) (b / 4) j, ‖f.ψ x‖ ^ 2 := fun j =>
    integral_nonneg fun _ => sq_nonneg _
  have t2 : ∀ j, ∫ x in far (sites2 R) (b / 2) j, ‖f.ψ x‖ ^ 2 ≤ T := fun j => by
    refine le_trans ?_ (t1 j)
    refine setIntegral_mono_set (integrable_sq f.ψ_memLp).integrableOn
      (.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall fun x hx i => ?_)
    exact lt_trans (by linarith) (hx i)
  have hA₁' : A₁ / (b / 2) ^ 2 ≤ A₁ := div_le_self hA₁ (one_le_pow₀ (by linarith))
  have hA₁0 : 0 ≤ A₁ / (b / 2) ^ 2 := by positivity
  have t3 : ∀ j a, ∫ x in far (sites2 R) (b / 2) j, ‖f.grad j a x‖ ^ 2 ≤ K * T := fun j a => by
    refine (grad_tail_le hχ' heq j a).trans ?_
    rw [show b / 2 / 2 = b / 4 by ring, hc]
    refine mul_le_mul ?_ (t1 j) (hτ0 j) hK0
    have h3 : ((Z₁ + Z₂ : ℕ) : ℝ) * ((Z₁ + Z₂ : ℕ) : ℝ) ^ 2 = ((Z₁ + Z₂ : ℕ) : ℝ) ^ 3 := by ring
    rw [h3]
    linarith
  have hT0 : ∀ _j : Fin (Z₁ + Z₂), 0 ≤ T := fun j => (hτ0 j).trans (t1 j)
  have hA₀' : A₀ / b ^ 2 ≤ A₀ := div_le_self hA₀ (one_le_pow₀ (by linarith))
  have hκ : ∀ j : Fin (Z₁ + Z₂), Real.sqrt (A₀ * (1 + K) * T) ^ 2 = A₀ * T + A₀ * (K * T) :=
    fun j => by
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hA₀ (by linarith)) (hT0 j))]
      ring
  have hV : coulOn (pairY Y₁ Y₂ R) (Finset.univ : Finset (Fin (Z₁ + Z₂)))
      = labPot (fun _ => pairY Y₁ Y₂ R) (allPairs (Z₁ + Z₂)) (nucRep (pairY Y₁ Y₂ R)) :=
    funext (A8.coulOn_univ_eq_labPot _)
  rw [hV] at heq
  refine ⟨ResponseProps.mulR hm f, fun _ => rfl, fun h => ?_⟩
  have key := norm_bform_le heq hm (Real.sqrt_nonneg (A₀ * (1 + K) * T))
    (fun j a => by
      simp only [rd_wt hχ]
      rw [hκ j]
      refine (integral_dwt_le hχ lab j a f.ψ_memLp).trans ?_
      have h1 := mul_le_mul hA₀' (t2 j) (integral_nonneg fun _ => sq_nonneg _) hA₀
      have h2 : 0 ≤ A₀ * (K * T) := mul_nonneg hA₀ (mul_nonneg hK0 (hT0 j))
      linarith)
    (fun j a => by
      simp only [rd_wt hχ]
      rw [hκ j]
      refine (integral_dwt_le hχ lab j a (f.grad_memLp j a)).trans ?_
      have h1 := mul_le_mul hA₀' (t3 j a) (integral_nonneg fun _ => sq_nonneg _) hA₀
      have h2 : 0 ≤ A₀ * T := mul_nonneg hA₀ (hT0 j)
      linarith) h
  rw [← hV] at key
  rw [bform_congr fun x hx => ?_] at key
  · exact key
  · have hx' : A4.wt χ lab x ≠ 0 := fun h0 => hx (by simp [ResponseProps.mulR, h0])
    rw [coulOn_split hY hlab (norm_le_of_wt_ne_zero hχ hx')]

end C4

/-! ## The node -/

/-- **Node C4, the local equation**, from M2.  Let `Y₁`, `Y₂` be good units with `Z₁`, `Z₂`
electrons on a common window `[lo, hi]`, `0 < lo < hi`, and `A₀ > 0`.  There is `C` such that for
all natural `b ≥ C`, with `R = b⁸`, `Y = Y₁ ∪ (Y₂ + R e₃)`, `Z = Z₁ + Z₂`: the cut-off interaction
of the two units is at most `C (1 + S(x))² R⁻³` for neutral labellings; and for every partition of
unity with constant `A₀` at radius `b` and every normalised ground state `Φ` of `Y` with `Z`
electrons, the non-neutral pieces have total mass `≤ C e^{-b/C}`, every neutral piece has the mass
`1/binom(Z, Z₁)` up to `C e^{-b/C}`, and its spin components `ψ ∈ H¹` satisfy
`|½ ⟨∇h, ∇ψ⟩ + ⟨h, (V₁ + V₂ + 𝒱 - E_Y(Z)) ψ⟩| ≤ C e^{-b/C} ‖h‖_{H¹}` for all scalar `h ∈ H¹`. -/
theorem C4_of (h2 : M2_CellOfUnit) : C4_LocalEquation := by
  intro Y₁ Y₂ Z₁ Z₂ r₁ r₂ u₁ u₂ g₁ g₂ c₁ c₂ lo hi A₀ hU₁ hU₂ hlo hlt hA₀
  -- the charge margins of the two units
  have h1 : C1_UnionMargins := C1_of K1_KernelExists_holds h2
    (M6_of (M5_BranchInequality_of M3_NeutralPairs_holds M4_FieldTerms_holds))
    (M7_ProductUpper_of A5_Wedge_holds)
  -- the constants
  obtain ⟨K₁, hK₁, hint⟩ := C4.abs_cutInt_le Y₁ Y₂ hU₁.card_eq hU₂.card_eq
  obtain ⟨c₀, hc₀, hK⟩ := K1_KernelExists_holds
  obtain ⟨q, hq, rfl, rfl, rfl, rfl, D, hD, hcell⟩ :=
    exists_pairCells h2 hU₁ hU₂ hlo hlt.le hc₀ hA₀
  obtain ⟨C, c, hC, hc, hramp⟩ := C4.ramp_bound q hq
  have hC0 : 0 < C := by linarith
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (q.hi - q.lo) / 2 ∧ 2 * C * 2 * δ ≤ c / 2 := by
    refine ⟨min ((q.hi - q.lo) / 2) (c / (8 * C)), lt_min (by linarith) (by positivity),
      min_le_left _ _, ?_⟩
    have h3 := (le_div_iff₀ (by positivity)).1 (min_le_right ((q.hi - q.lo) / 2) (c / (8 * C)))
    linarith
  obtain ⟨b₁, harr⟩ := pairArr_hyp hq hD C hδ
  obtain ⟨γ, hγ, b₂, hmar⟩ := h1 Y₁ Y₂ Z₁ Z₂ r₁ r₂ u₁ u₂ g₁ g₂ c₁ c₂ q.lo q.hi
    ((q.hi - q.lo) / 2) hU₁ hU₂ hlo hlt (by linarith)
  have hZ : 0 < Z₁ + Z₂ := Nat.add_pos_left hU₁.pos _
  obtain ⟨CT, hCT, htail⟩ := T1_Tails_holds (Z₁ + Z₂) q.lo hZ hlo
  obtain ⟨⟨A₁, ζ, hA₁, hpart⟩, -⟩ := A4_Localisation_holds
  set e₀ := |gsE Z₁ Y₁| + |gsE Z₂ Y₂| + (q.hi - q.lo) / 2 with he₀
  have he₀0 : 0 ≤ e₀ := by
    have h3 := abs_nonneg (gsE Z₁ Y₁)
    have h4 := abs_nonneg (gsE Z₂ Y₂)
    linarith
  set K := 8 * (e₀ + ((Z₁ + Z₂ : ℕ) : ℝ) ^ 3 + 3 / 2 * A₁) + 2 * A₁ with hKdef
  have hK0 : 0 ≤ K := by positivity
  set n₀ : ℝ := Nat.cast (Finset.univ.filter fun lab : Fin (Z₁ + Z₂) → Option (Fin 2) =>
    ¬NeutralLab Z₁ Z₂ lab).card with hn₀
  set P₂ := n₀ * (3 * (Z₁ + Z₂ : ℕ) * q.A₀ * CT / c) with hP₂
  set P₄ := 3 * (Z₁ + Z₂ : ℕ) * Real.sqrt (q.A₀ * (1 + K) * CT) with hP₄
  obtain ⟨Q, hQ, q1, q2, q3, q4, q5, q6, q7⟩ : ∃ Q : ℝ, 0 < Q ∧ K₁ ≤ Q ∧ P₂ ≤ Q ∧ P₄ ≤ Q ∧
      16 * CT ≤ Q ∧ (b₁ : ℝ) ≤ Q ∧ (b₂ : ℝ) ≤ Q ∧ 2 ≤ Q := by
    have p2 : 0 ≤ P₂ := by positivity
    have p4 : 0 ≤ P₄ := by positivity
    have p5 : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg _
    have p6 : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg _
    refine ⟨K₁ + P₂ + P₄ + 16 * CT + b₁ + b₂ + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨Q, hQ, fun b hb => ⟨fun lab hlab x => ?_, fun χ hχ Φ hΦ => ?_⟩⟩
  · refine (hint b (q1.trans hb) lab hlab x).trans ?_
    gcongr
  -- the array of the two cells
  have hb2 : (2 : ℝ) ≤ b := q7.trans hb
  obtain ⟨hDb, hb0, h16, herr, harr⟩ := harr b (by exact_mod_cast q5.trans hb)
  obtain ⟨û₁, û₂, d₁, d₂⟩ := hcell b hDb
  obtain ⟨w, hw⟩ := hK ((b : ℝ) ^ 8 / 4) (by positivity)
  obtain ⟨-, hyp⟩ := harr Y₁ Y₂ Z₁ Z₂ r₁ r₂ û₁ û₂ _ _ d₁ d₂ w χ hw hχ
  have hyp := hyp ((q.lo + q.hi) / 2) ⟨by linarith, by linarith⟩
  have near₁ : ∀ a ∈ Y₁, ‖a‖ ≤ (b : ℝ) / 8 := fun a ha => by simpa using d₁.near a ha
  have near₂ : ∀ a ∈ Y₂, ‖a‖ ≤ (b : ℝ) / 8 := fun a ha => by simpa using d₂.near a ha
  -- energy and tails of the ground state
  obtain ⟨hcard, hener, hmar⟩ := hmar b (by exact_mod_cast q6.trans hb)
  have hgap : q.lo ≤ gsE (Z₁ + Z₂ - 1) (pairY Y₁ Y₂ ((b : ℝ) ^ 8))
      - gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) := by
    have h3 := hmar (Z₁ + Z₂ - 1) ((q.lo + q.hi) / 2) ⟨by linarith, by linarith⟩
    rw [Nat.cast_pred hZ, sub_sub_cancel_left, abs_neg, abs_one] at h3
    linarith
  have he : |gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8))| ≤ e₀ := by
    have h3 := abs_le.1 hener
    have h4 := abs_le.1 (le_refl |gsE Z₁ Y₁|)
    have h5 := abs_le.1 (le_refl |gsE Z₂ Y₂|)
    rw [abs_le]
    constructor <;> linarith
  have hmass := htail (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) hcard hgap Φ hΦ.1 hΦ.2 (b / 8) (by positivity)
  set T := CT * Real.exp (-((b : ℝ) / 8) / CT) with hTdef
  have hT0 : 0 < T := by positivity
  have hfar := fun {ρ : ℝ} (hρ : (b : ℝ) / 4 ≤ ρ) (j : Fin (Z₁ + Z₂)) =>
    C4.sum_far_le near₁ near₂ hρ Φ.ψ_memLp hmass j
  have hΦe : energy (1 / 2) 1 (ofFinset (pairY Y₁ Y₂ ((b : ℝ) ^ 8))) Φ
      = gsE (Z₁ + Z₂) (pairY Y₁ Y₂ ((b : ℝ) ^ 8)) * Φ.normSq := by rw [hΦ.1, mul_one, hΦ.2]
  -- part (i)
  have hsmall : ∑ lab with ¬NeutralLab Z₁ Z₂ lab, nSq (branch χ lab Φ.ψ)
      ≤ Q * Real.exp (-(b : ℝ) / Q) := by
    have h3 : ∀ lab ∈ Finset.univ.filter fun lab : Fin (Z₁ + Z₂) → Option (Fin 2) =>
        ¬NeutralLab Z₁ Z₂ lab, nSq (branch χ lab Φ.ψ) ≤ 3 * (Z₁ + Z₂ : ℕ) * q.A₀ * T / c := by
      intro lab hlab
      have h4 := hramp _ _ _ _ _ _ w χ hyp (Z₁ + Z₂) pairArr_Ztot Φ
        (by rw [pairArr_tot]; exact hΦe) lab
      have h5 := C4.nonneutral_le hχ (Finset.mem_filter.1 hlab).2 hc (by
        refine le_trans ?_ hδ2
        exact mul_le_mul_of_nonneg_left herr (by positivity)) h4 (hfar (by linarith))
      rw [le_div_iff₀ hc, mul_comm]
      refine h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        hT0.le)
      exact div_le_self hA₀.le (one_le_pow₀ (by linarith))
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul, ← hn₀]
    have h4 : n₀ * (3 * (Z₁ + Z₂ : ℕ) * q.A₀ * T / c) = P₂ * Real.exp (-(b : ℝ) / (8 * CT)) := by
      have h5 : -((b : ℝ) / 8) / CT = -(b : ℝ) / (8 * CT) := by field_simp
      rw [hP₂, hTdef, h5]
      ring
    rw [h4]
    exact C4.const_exp_le hb0.le (by positivity) q2 (by linarith)
  refine ⟨hsmall, fun lab hlab => ⟨C4.abs_choose_mul_sub_one_le hχ Φ.ψ_memLp
    (fun π _ s x => Φ.antisymm π s x) hΦ.1 hsmall hlab, fun s => ?_⟩⟩
  -- part (ii)
  have hsep := C4.sites2_sep (r := 4 * ((b : ℝ) / 2)) (R := (b : ℝ) ^ 8) (by linarith)
  obtain ⟨χ', hχ', -, -⟩ := hpart 2 (sites2 ((b : ℝ) ^ 8)) (b / 2) (by positivity) hsep
  obtain ⟨ψ, hψ, H⟩ := C4.piece_local hb2
    (C4.disjoint_pair (r := (b : ℝ) / 8) (by linarith) (by positivity) near₁ near₂) hcard hχ hχ'
    hA₀.le hA₁.le hΦe he (hfar le_rfl) hlab s
  refine ⟨ψ, hψ, fun h => (H h).trans (mul_le_mul_of_nonneg_right ?_ (C4.h1N_nonneg h))⟩
  have h4 : 3 * (Z₁ + Z₂ : ℕ) * Real.sqrt (q.A₀ * (1 + K) * T)
      = P₄ * Real.exp (-(b : ℝ) / (16 * CT)) := by
    have h5 : q.A₀ * (1 + K) * T
        = q.A₀ * (1 + K) * CT * Real.exp (-(b : ℝ) / (16 * CT)) ^ 2 := by
      rw [← Real.exp_natCast_mul, hTdef, ← mul_assoc]
      congr 2
      push_cast
      field_simp
      norm_num
    rw [h5, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le, hP₄]
    ring
  rw [h4]
  exact C4.const_exp_le hb0.le (by positivity) q3 q4

end D69N
