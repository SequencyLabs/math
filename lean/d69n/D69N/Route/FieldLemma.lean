/-
D69N formalization, node K2 (`K2_FieldLemma`): the energy form of a smeared Coulomb kernel on finite
charges, Cauchy-Schwarz, and the field lemma (a Schur test for the squared interactions of a family
of charges with one charge).  Proved here.
-/
module

public import D69N.Route.Statements
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# K2: the field lemma

`dForm w` is `D_w(σ, ρ) = ∑_{a,c} σ(a) ρ(c) w(a - c)` as a bilinear form on finite charges.
`K2.schur` is the abstract statement: for a positive semidefinite symmetric bilinear form `D` and
`|D(σ_i, σ_l)| ≤ A_{il}` with row sums at most `R`, one has `∑_i D(σ_i, ρ)² ≤ R D(ρ, ρ)`.  Its proof
is Cauchy-Schwarz for `ν = ∑_i D(σ_i, ρ) σ_i` and `ρ`, together with `D(ν, ν) ≤ R ∑_i D(σ_i, ρ)²`.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

/-- The potential as a linear function of the charge. -/
theorem pot_eq_linearCombination (w : E3 → ℝ) (ρ : Charge) (z : E3) :
    pot w ρ z = Finsupp.linearCombination ℝ (fun a => w (z - a)) ρ := by
  rw [Finsupp.linearCombination_apply]
  rfl

/-- `D_w` as a bilinear form on finite charges. -/
noncomputable def dForm (w : E3 → ℝ) : Charge →ₗ[ℝ] Charge →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a => Finsupp.linearCombination ℝ fun c => w (a - c)

theorem dForm_apply (w : E3 → ℝ) (σ ρ : Charge) : dForm w σ ρ = Dw w σ ρ := by
  rw [dForm, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, Dw, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, ← pot_eq_linearCombination, smul_eq_mul]

theorem Dw_eq_sum_sum (w : E3 → ℝ) (σ ρ : Charge) :
    Dw w σ ρ = ∑ a ∈ σ.support, ∑ c ∈ ρ.support, σ a * ρ c * w (a - c) := by
  simp only [Dw, pot, Finsupp.sum, Finset.mul_sum, mul_assoc]

/-- `D_w` is symmetric for an even kernel. -/
theorem Dw_comm {w : E3 → ℝ} (hw : ∀ x, w (-x) = w x) (σ ρ : Charge) :
    Dw w σ ρ = Dw w ρ σ := by
  rw [Dw_eq_sum_sum, Dw_eq_sum_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← hw (a - c), neg_sub, mul_comm (σ c)]

/-- `D_w(ρ, ρ) ≥ 0`. -/
theorem Dw_self_nonneg {c₀ s : ℝ} {w : E3 → ℝ} (hw : IsKernel c₀ s w) (ρ : Charge) :
    0 ≤ Dw w ρ ρ := by
  have h := hw.posDef ρ.support.card (fun i => ρ (ρ.support.equivFin.symm i))
    fun i => (ρ.support.equivFin.symm i : E3)
  rw [Dw_eq_sum_sum, ← Finset.sum_coe_sort ρ.support, ← ρ.support.equivFin.symm.sum_comp]
  simp only [← Finset.sum_coe_sort ρ.support fun c => _ * ρ c * _]
  simp only [← ρ.support.equivFin.symm.sum_comp fun c : ρ.support => _ * ρ c * _]
  exact h

/-- `|D_w(σ, ρ)| ≤ (c₀/s) |σ| |ρ|`. -/
theorem abs_Dw_le {c₀ s : ℝ} {w : E3 → ℝ} (hw : IsKernel c₀ s w) (σ ρ : Charge) :
    |Dw w σ ρ| ≤ c₀ / s * (absCharge σ * absCharge ρ) := by
  rw [Dw_eq_sum_sum, absCharge, absCharge, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hw.nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hw.le_const _) (by positivity)

namespace K2

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cauchy-Schwarz for a positive semidefinite symmetric bilinear form. -/
theorem cauchySchwarz (D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hs : ∀ x y, D x y = D y x) (hp : ∀ x, 0 ≤ D x x)
    (x y : E) : D x y ^ 2 ≤ D x x * D y y := by
  have h : ∀ t : ℝ, 0 ≤ D x x * (t * t) + 2 * D x y * t + D y y := fun t => by
    have h1 := hp (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs y x] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

/-- The field lemma for a positive semidefinite symmetric bilinear form: if
`|D(σ_i, σ_l)| ≤ A_{il}`, `A` symmetric with row sums at most `R`, then
`∑_i D(σ_i, ρ)² ≤ R D(ρ, ρ)`. -/
theorem schur (D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hs : ∀ x y, D x y = D y x) (hp : ∀ x, 0 ≤ D x x)
    (I : Finset ι) (σ : ι → E) (ρ : E) (A : ι → ι → ℝ) (R : ℝ)
    (hA : ∀ i ∈ I, ∀ l ∈ I, |D (σ i) (σ l)| ≤ A i l) (hAs : ∀ i ∈ I, ∀ l ∈ I, A i l = A l i)
    (hR0 : 0 ≤ R) (hR : ∀ i ∈ I, ∑ l ∈ I, A i l ≤ R) :
    ∑ i ∈ I, D (σ i) ρ ^ 2 ≤ R * D ρ ρ := by
  set S := ∑ i ∈ I, D (σ i) ρ ^ 2 with hS
  set τ : E := ∑ i ∈ I, D (σ i) ρ • σ i with hτ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : D τ ρ = S := by simp [hτ, hS, map_sum, LinearMap.sum_apply, sq]
  have h2 : D τ τ ≤ R * S := by
    have e : D τ τ = ∑ i ∈ I, ∑ l ∈ I, D (σ i) ρ * D (σ l) ρ * D (σ i) (σ l) := by
      simp only [hτ, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have b : ∀ i ∈ I, ∀ l ∈ I, D (σ i) ρ * D (σ l) ρ * D (σ i) (σ l)
        ≤ (D (σ i) ρ ^ 2 * A i l + D (σ l) ρ ^ 2 * A l i) / 2 := by
      intro i hi l hl
      have ha := hA i hi l hl
      have h3 : D (σ i) ρ * D (σ l) ρ * D (σ i) (σ l)
          ≤ |D (σ i) ρ| * |D (σ l) ρ| * A i l := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left ha (by positivity)
      have h4 : 0 ≤ A i l := (abs_nonneg _).trans ha
      rw [← hAs i hi l hl]
      nlinarith [mul_nonneg h4 (sq_nonneg (|D (σ i) ρ| - |D (σ l) ρ|)), sq_abs (D (σ i) ρ),
        sq_abs (D (σ l) ρ)]
    rw [e]
    calc _ ≤ ∑ i ∈ I, ∑ l ∈ I, (D (σ i) ρ ^ 2 * A i l + D (σ l) ρ ^ 2 * A l i) / 2 :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => b i hi l hl
      _ = ∑ i ∈ I, D (σ i) ρ ^ 2 * ∑ l ∈ I, A i l := by
          simp only [add_div, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun i l => D (σ l) ρ ^ 2 * A l i / 2),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ i ∈ I, D (σ i) ρ ^ 2 * R :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hR i hi) (sq_nonneg _)
      _ = R * S := by rw [← Finset.sum_mul, mul_comm]
  have h3 := cauchySchwarz D hs hp τ ρ
  rw [h1] at h3
  rcases eq_or_lt_of_le hS0 with h | h
  · rw [← h]
    exact mul_nonneg hR0 (hp ρ)
  · have h4 : S * S ≤ (R * D ρ ρ) * S := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (hp ρ)]
    exact le_of_mul_le_mul_right h4 h

end K2

/-- **K2, field lemma.**  For a kernel `w`, `D_w` is a symmetric positive semidefinite bilinear form
on finite charges, with `D_w(σ,ρ)² ≤ D_w(σ,σ) D_w(ρ,ρ)` and `|D_w(σ,ρ)| ≤ (c₀/s) |σ| |ρ|`; and if
`|D_w(σ_i,σ_l)| ≤ A_{il}`, `A` symmetric with row sums at most `R`, then
`∑_i D_w(σ_i,ρ)² ≤ R D_w(ρ,ρ)`. -/
theorem K2_FieldLemma_holds : K2_FieldLemma := by
  intro c₀ s w hw
  have hs : ∀ σ ρ : Charge, dForm w σ ρ = dForm w ρ σ := fun σ ρ => by
    rw [dForm_apply, dForm_apply, Dw_comm hw.even]
  have hp : ∀ ρ : Charge, 0 ≤ dForm w ρ ρ := fun ρ => by
    rw [dForm_apply]
    exact Dw_self_nonneg hw ρ
  refine ⟨⟨dForm w, dForm_apply w⟩, Dw_comm hw.even, Dw_self_nonneg hw, fun σ ρ => ?_,
    abs_Dw_le hw, fun ι I σ ρ A R hA hAs hR0 hR => ?_⟩
  · simpa only [dForm_apply] using K2.cauchySchwarz (dForm w) hs hp σ ρ
  · simpa only [dForm_apply] using K2.schur (dForm w) hs hp I σ ρ A R
      (by simpa only [dForm_apply] using hA) hAs hR0 hR

end D69N
