/-
D69N formalization, node K10 (`K10_MeanField`), auxiliary file: means over a normalised state, and
finite charges made of protons and electrons.  Proved here.
-/
module

public import D69N.Route.FieldLemma
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Means over a reference state and charges of a cell

* `K10.abs_mean_le`, `K10.exists_mean_le`: for a normalised state `v` that lives on a set `Ω` of
  configurations, `|⟨F⟩_v| ≤ sup_Ω |F|`, and there is a configuration `c ∈ Ω` with `⟨F⟩_v ≤ F(c)`.
* `K10.sum_chg`, `K10.neutralIn_chg`, `K10.absCharge_chg_le`: the charge
  `∑_{a ∈ Y} δ_a - ∑_{j ∈ S} δ_{x_j}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N.K10

variable {n k r : ℕ}

/-! ## Finite charges -/

/-- `∫ f d(chg Y S x) = ∑_{a ∈ Y} f(a) - ∑_{j ∈ S} f(x_j)`. -/
theorem sum_chg (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) (f : E3 → ℝ) :
    ((chg Y S x).sum fun a t => t * f a) = ∑ a ∈ Y, f a - ∑ j ∈ S, f (x j) := by
  have h : ∀ ρ : Charge, (ρ.sum fun a t => t * f a) = Finsupp.linearCombination ℝ f ρ :=
    fun ρ => by rw [Finsupp.linearCombination_apply]; rfl
  rw [h, chg, map_sub, map_sum, map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]

theorem pot_chg (w : E3 → ℝ) (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) (z : E3) :
    pot w (chg Y S x) z = ∑ a ∈ Y, w (z - a) - ∑ j ∈ S, w (z - x j) :=
  sum_chg Y S x fun a => w (z - a)

theorem Dw_chg (w : E3 → ℝ) (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) (ρ : Charge) :
    Dw w (chg Y S x) ρ = ∑ a ∈ Y, pot w ρ a - ∑ j ∈ S, pot w ρ (x j) :=
  sum_chg Y S x (pot w ρ)

theorem absCharge_nonneg (ρ : Charge) : 0 ≤ absCharge ρ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem absCharge_eq_sum {ρ : Charge} {T : Finset E3} (hT : ρ.support ⊆ T) :
    absCharge ρ = ∑ a ∈ T, |ρ a| :=
  Finsupp.sum_of_support_subset ρ hT _ fun _ _ => abs_zero

theorem absCharge_sub_le (σ ρ : Charge) : absCharge (σ - ρ) ≤ absCharge σ + absCharge ρ := by
  classical
  rw [absCharge_eq_sum (Finsupp.support_sub (f := σ) (g := ρ)),
    absCharge_eq_sum (Finset.subset_union_left (s₁ := σ.support) (s₂ := ρ.support)),
    absCharge_eq_sum (Finset.subset_union_right (s₁ := σ.support) (s₂ := ρ.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_sub (σ a) (ρ a)

theorem absCharge_add_le (σ ρ : Charge) : absCharge (σ + ρ) ≤ absCharge σ + absCharge ρ := by
  classical
  rw [absCharge_eq_sum (Finsupp.support_add (g₁ := σ) (g₂ := ρ)),
    absCharge_eq_sum (Finset.subset_union_left (s₁ := σ.support) (s₂ := ρ.support)),
    absCharge_eq_sum (Finset.subset_union_right (s₁ := σ.support) (s₂ := ρ.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_add_le (σ a) (ρ a)

theorem absCharge_sum_single_le {ι : Type*} (T : Finset ι) (p : ι → E3) :
    absCharge (∑ i ∈ T, Finsupp.single (p i) (1 : ℝ)) ≤ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [absCharge]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h : absCharge (Finsupp.single (p i) (1 : ℝ)) = 1 := by
      rw [absCharge, Finsupp.sum_single_index abs_zero, abs_one]
    push_cast
    linarith [absCharge_add_le (Finsupp.single (p i) (1 : ℝ)) (∑ i ∈ T, Finsupp.single (p i) 1)]

/-- `|chg Y S x| ≤ |Y| + |S|`. -/
theorem absCharge_chg_le (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) :
    absCharge (chg Y S x) ≤ Y.card + S.card :=
  (absCharge_sub_le _ _).trans
    (add_le_add (absCharge_sum_single_le Y fun a => a) (absCharge_sum_single_le S x))

/-- A group of `|Y|` electrons and the protons `Y`, all within `b` of `y`, form a neutral charge. -/
theorem neutralIn_chg {Y : Finset E3} {S : Finset (Fin n)} {x : Pos n} {y : E3} {b : ℝ}
    (h : S.card = Y.card) (hY : ∀ a ∈ Y, ‖a - y‖ ≤ b) (hx : ∀ j ∈ S, ‖x j - y‖ ≤ b) :
    NeutralIn y b (chg Y S x) := by
  classical
  refine ⟨?_, fun a ha => ?_⟩
  · have := sum_chg Y S x fun _ => 1
    simpa [h] using this
  · by_contra hc
    refine Finsupp.mem_support_iff.1 ha ?_
    rw [chg, sub_apply, sum_apply, sum_apply,
      Finset.sum_eq_zero fun p hp => Finsupp.single_eq_of_ne ?_,
      Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne ?_, sub_zero]
    · rintro rfl
      exact hc (hx j hj)
    · rintro rfl
      exact hc (hY _ hp)

/-- `|pot w ρ z| ≤ (c₀/s) |ρ|`. -/
theorem abs_pot_le {c₀ s : ℝ} {w : E3 → ℝ} (hw : IsKernel c₀ s w) (ρ : Charge) (z : E3) :
    |pot w ρ z| ≤ c₀ / s * absCharge ρ := by
  rw [pot, absCharge, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw.nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hw.le_const _) (abs_nonneg _)

/-! ## Means over a normalised state -/

/-- The elements of a frame are normalised. -/
theorem nSq_eq_one {u : Fin r → Wavefn k} (hu : Frame u) (i : Fin r) : nSq (u i) = 1 := by
  have h := hu.2 i i
  rw [ite_eq_left rfl] at h
  have h2 : ovl (u i) (u i) = (nSq (u i) : ℂ) := by
    simp only [ovl, nSq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  rw [h2] at h
  exact_mod_cast h

variable {v : Wavefn k}

theorem integrable_sq (hv : L2 v) (s : Spin k) : Integrable fun x => ‖v s x‖ ^ 2 :=
  (hv s).integrable_norm_pow (by norm_num)

/-- Bounded measurable functions are integrable against `|v_s|²`. -/
theorem integrable_mean (hv : L2 v) {F : Pos k → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) (s : Spin k) : Integrable fun x => F x * ‖v s x‖ ^ 2 :=
  (integrable_sq hv s).bdd_mul hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

theorem mean_const (h1 : nSq v = 1) (a : ℝ) : mean v (fun _ => a) = a := by
  unfold mean
  simp only [integral_const_mul]
  rw [← Finset.mul_sum]
  change a * nSq v = a
  rw [h1, mul_one]

theorem mean_sub {F G : Pos k → ℝ} (hF : ∀ s, Integrable fun x => F x * ‖v s x‖ ^ 2)
    (hG : ∀ s, Integrable fun x => G x * ‖v s x‖ ^ 2) :
    mean v (fun x => F x - G x) = mean v F - mean v G := by
  unfold mean
  simp only [sub_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_sub (hF s) (hG s)

theorem mean_sum {ι : Type*} (T : Finset ι) (t : ι → ℝ) {F : ι → Pos k → ℝ}
    (hF : ∀ i ∈ T, ∀ s, Integrable fun x => F i x * ‖v s x‖ ^ 2) :
    mean v (fun x => ∑ i ∈ T, t i * F i x) = ∑ i ∈ T, t i * mean v (F i) := by
  unfold mean
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    simp only [mul_assoc]
  · simp only [mul_assoc]
    exact (hF i hi s).const_mul _

/-- `|⟨F⟩_v| ≤ M` if `|F| ≤ M` on a set of configurations on which the normalised state `v`
lives. -/
theorem abs_mean_le (hv : L2 v) (h1 : nSq v = 1) {Ω : Set (Pos k)}
    (hΩ : ∀ s x, v s x ≠ 0 → x ∈ Ω) {F : Pos k → ℝ} {M : ℝ} (hM : ∀ x ∈ Ω, |F x| ≤ M) :
    |mean v F| ≤ M := by
  have h : ∀ s x, ‖F x * ‖v s x‖ ^ 2‖ ≤ M * ‖v s x‖ ^ 2 := fun s x => by
    rw [norm_mul, Real.norm_eq_abs, norm_pow, norm_norm]
    by_cases h0 : v s x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hM x (hΩ s x h0)) (by positivity)
  calc |mean v F| ≤ ∑ s, |∫ x, F x * ‖v s x‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, ∫ x, M * ‖v s x‖ ^ 2 := Finset.sum_le_sum fun s _ =>
        norm_integral_le_of_norm_le ((integrable_sq hv s).const_mul M)
          (Filter.Eventually.of_forall (h s))
    _ = M := mean_const h1 M

/-- The mean over a normalised state is at most the value at some configuration of a set on which
the state lives. -/
theorem exists_mean_le (hv : L2 v) (h1 : nSq v = 1) {Ω : Set (Pos k)}
    (hΩ : ∀ s x, v s x ≠ 0 → x ∈ Ω) {F : Pos k → ℝ}
    (hF : ∀ s, Integrable fun x => F x * ‖v s x‖ ^ 2) : ∃ c ∈ Ω, mean v F ≤ F c := by
  by_contra! hc
  have hi : ∀ s, Integrable fun x => (mean v F - F x) * ‖v s x‖ ^ 2 := fun s => by
    simp only [sub_mul]
    exact ((integrable_sq hv s).const_mul _).sub (hF s)
  have h0 : ∀ s x, 0 ≤ (mean v F - F x) * ‖v s x‖ ^ 2 := fun s x => by
    by_cases h : v s x = 0
    · simp [h]
    · exact mul_nonneg (sub_nonneg.2 (hc x (hΩ s x h)).le) (by positivity)
  have h2 : ∑ s, ∫ x, (mean v F - F x) * ‖v s x‖ ^ 2 = 0 := by
    have h := mean_sub (v := v) (F := fun _ => mean v F)
      (fun s => (integrable_sq hv s).const_mul _) hF
    rw [mean_const h1] at h
    exact h.trans (sub_self _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ => integral_nonneg (h0 s)] at h2
  refine zero_ne_one (α := ℝ) (Eq.trans (Eq.symm ?_) h1)
  refine Finset.sum_eq_zero fun s hs => ?_
  have h3 := (integral_eq_zero_iff_of_nonneg (h0 s) (hi s)).1 (h2 s hs)
  refine integral_eq_zero_of_ae (h3.mono fun x hx => ?_)
  by_cases h : v s x = 0
  · simp [h]
  · exact (mul_eq_zero.1 hx).resolve_left (sub_pos.2 (hc x (hΩ s x h))).ne'

end D69N.K10
