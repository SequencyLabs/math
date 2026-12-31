import Results.Wall.Defs

/-! The classical electrostatic energy of almost neutral sites is bounded. -/

set_option autoImplicit false

noncomputable section

namespace Results.Wall.UE

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- The number of electrons at the site `i`. -/
def occ (s : E → ι) (i : ι) : ℝ := ∑ e, if s e = i then 1 else 0

/-- A sum over the electrons as a sum over the sites. -/
theorem sum_site (s : E → ι) (g : ι → ℝ) : ∑ e, g (s e) = ∑ i, occ s i * g i := by
  simp only [occ, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The occupation numbers add up to the number of electrons. -/
theorem sum_occ (s : E → ι) : ∑ i, occ s i = Fintype.card E := by
  have h := sum_site s fun _ => 1
  simp only [mul_one] at h
  rw [← h]
  simp

/-- Repulsion of the electrons, minus attraction, plus repulsion of the nuclei: the interaction of
the net charges, which is small if the total net charge is bounded. -/
theorem electrostatic (s : E → ι) (Z : ι → ℝ) (D : ι → ι → ℝ) {δ Q : ℝ} (hδ : 0 < δ)
    (hD : ∀ i j, D i j = D j i) (hD0 : ∀ i j, 0 ≤ D i j) (hDδ : ∀ i j, D i j ≤ 1 / δ)
    (hQ : ∑ i, |Z i - occ s i| ≤ Q) :
    (∑ e, ∑ e', D (s e) (s e')) / 2 - (∑ e, ∑ i, Z i * D (s e) i)
      + (∑ i, ∑ j, Z i * Z j * D i j) / 2 ≤ Q ^ 2 / (2 * δ) := by
  set q : ι → ℝ := fun i => Z i - occ s i with hq
  have h1 : ∑ e, ∑ e', D (s e) (s e') = ∑ i, ∑ j, occ s i * occ s j * D i j := by
    rw [sum_site s fun i => ∑ e', D i (s e')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_site s (D i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ e, ∑ i, Z i * D (s e) i = ∑ i, ∑ j, occ s i * Z j * D i j := by
    rw [sum_site s fun i => ∑ j, Z j * D i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, ∑ j, occ s i * Z j * D i j = ∑ i, ∑ j, Z i * occ s j * D i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hD]; ring
  have h4 : ∑ i, ∑ j, q i * q j * D i j
      = (∑ i, ∑ j, occ s i * occ s j * D i j) - (∑ i, ∑ j, occ s i * Z j * D i j)
        - (∑ i, ∑ j, Z i * occ s j * D i j) + ∑ i, ∑ j, Z i * Z j * D i j := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [hq]; ring
  have h5 : ∑ i, ∑ j, q i * q j * D i j ≤ (∑ i, |q i|) * (∑ j, |q j|) * (1 / δ) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hD0 i j)]
    exact mul_le_mul_of_nonneg_left (hDδ i j) (by positivity)
  have h6 : (∑ i, |q i|) * (∑ j, |q j|) * (1 / δ) ≤ Q ^ 2 * (1 / δ) := by
    have h0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hQ 2) (by positivity)
  have e : Q ^ 2 / (2 * δ) = Q ^ 2 * (1 / δ) / 2 := by ring
  rw [h1, h2, e]
  linarith

/-- The sum over the pairs `l < m` is half the sum over all pairs. -/
theorem sum_lt_eq_half {m : ℕ} (g : Fin m → Fin m → ℝ) (hg : ∀ i j, g i j = g j i)
    (h0 : ∀ i, g i i = 0) : ∑ i, ∑ j with i < j, g i j = (∑ i, ∑ j, g i j) / 2 := by
  have h1 : ∑ i, ∑ j, g i j
      = (∑ i, ∑ j with i < j, g i j) + ∑ i, ∑ j with j < i, g i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [h0]
    · simp [h, h.not_gt]
  have h2 : ∑ i, ∑ j with j < i, g i j = ∑ i, ∑ j with i < j, g i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg]
  rw [h1, h2]
  ring

end Results.Wall.UE
