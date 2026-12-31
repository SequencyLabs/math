import Results.Wall.TwoPair.Field

/-! Package A15: the correction `a(y) a(x) ↦ (a + A_t)(y) (a + A_t)(x)` and its bounds. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3)

noncomputable section

namespace Results.Wall.TwoPairAux

open ConjFieldAux TwoKinAux

/-! ### Generic norm bounds -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Coefficients supported on one site at a time. -/
theorem norm_sites_le {J ι : Type*} [Fintype J] [Fintype ι] (c : J → ι → ℂ) (b : J → ι → H)
    (hd : ∀ j j' i i', c j i ≠ 0 → c j' i' ≠ 0 → j = j') (E B : J → ℝ)
    (hE : ∀ j, ∑ i, ‖c j i‖ ^ 2 ≤ E j) (hB : ∀ j, ∑ i, ‖b j i‖ ^ 2 ≤ B j) :
    ‖∑ j, ∑ i, c j i • b j i‖ ^ 2 ≤ ∑ j, E j * B j := by
  refine (norm_sites_sq_le c b hd).trans (Finset.sum_le_sum fun j _ => ?_)
  exact mul_le_mul (hE j) (hB j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hE j))

/-- `‖a + b‖² ≤ 2 (‖a‖² + ‖b‖²)`. -/
theorem norm_add_sq_le' (a b : H) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le

/-- Four terms. -/
theorem norm_add4_sq_le (a b c d : H) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 := norm_add_sq_le' (a + b) (c + d)
  have h2 := norm_add_sq_le' a b
  have h3 := norm_add_sq_le' c d
  rw [add_assoc (a + b)]
  linarith

end Generic

/-! ### The operators `B` -/

variable {ρ : ℝ} {k q m : ℕ} {T : Fin k → Test ρ} {e : Fin q → Orbital} {p : Fin m → E3}
  {w : Fin m → Fin k → ℝ}

/-- The annihilator of a mode has norm at most one. -/
theorem norm_ann_mode (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
    (j : Fin m) (i : Fin q) {n : ℕ} (v : Sec (n + 1)) :
    ‖ann (shiftOrb (p j) (e i)) v‖ ≤ ‖v‖ := by
  refine (norm_ann_apply_le _ v).trans_eq ?_
  rw [(orth_sites he hp).1 (j, i), one_mul]

/-- The number of occupied modes of a site is at most the number of modes. -/
theorem sum_ann_le (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) (j : Fin m)
    {n : ℕ} (v : Sec (n + 1)) :
    ∑ l, ‖ann (shiftOrb (p j) (e l)) v‖ ^ 2 ≤ q * ‖v‖ ^ 2 := by
  refine (Finset.sum_le_sum fun l _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_ann_mode he hp j l v) 2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `{a, B}` is small where `B` is, if `B` is controlled by the modes of its site. -/
theorem rop_apply_le (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
    (j : Fin m) (l : Fin q) {n : ℕ} (B : Sec (n + 2) →L[ℂ] Sec (n + 1))
    (B' : Sec (n + 1) →L[ℂ] Sec n) (κ : ℝ) (Ψ : Sec (n + 2))
    (hB : ‖B Ψ‖ ^ 2 ≤ κ * ∑ i, ‖ann (shiftOrb (p j) (e i)) Ψ‖ ^ 2)
    (hB' : ∀ v : Sec (n + 1), ‖B' v‖ ^ 2 ≤ κ * ∑ i, ‖ann (shiftOrb (p j) (e i)) v‖ ^ 2)
    (κ0 : 0 ≤ κ) :
    ‖ann (shiftOrb (p j) (e l)) (B Ψ) + B' (ann (shiftOrb (p j) (e l)) Ψ)‖ ^ 2
      ≤ 4 * (κ * ∑ i, ‖ann (shiftOrb (p j) (e i)) Ψ‖ ^ 2) := by
  have h1 : ‖ann (shiftOrb (p j) (e l)) (B Ψ)‖ ^ 2
      ≤ κ * ∑ i, ‖ann (shiftOrb (p j) (e i)) Ψ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_ann_mode he hp j l (B Ψ)) 2).trans hB
  have h2 : ‖B' (ann (shiftOrb (p j) (e l)) Ψ)‖ ^ 2
      ≤ κ * ∑ i, ‖ann (shiftOrb (p j) (e i)) Ψ‖ ^ 2 := by
    refine (hB' _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) κ0)
    rw [ann_ann, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ann_mode he hp j l _) 2
  have h := norm_add_sq_le' (ann (shiftOrb (p j) (e l)) (B Ψ))
    (B' (ann (shiftOrb (p j) (e l)) Ψ))
  linarith

/-! ### The correction -/

variable (p) in
/-- The values of the modes of all sites at one point, `f i z = e_i(z, σ)`. -/
def Coef (f : Fin q → E3 → ℂ) (j : Fin m) (i : Fin q) (z : E3) : ℂ := f i (z - p j)

/-- Two sites cannot both be seen from one point. -/
theorem coef_disj (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {f g : Fin q → E3 → ℂ}
    (hf : ∀ i x, f i x ≠ 0 → ‖x‖ < 4 * ρ) (hg : ∀ i x, g i x ≠ 0 → ‖x‖ < 4 * ρ) {z : E3}
    {j j' : Fin m} {i i' : Fin q} (h : Coef p f j i z ≠ 0) (h' : Coef p g j' i' z ≠ 0) :
    j = j' := by
  by_contra hne
  have a1 := hf i _ h
  have a2 := hg i' _ h'
  have a3 := hp j j' hne
  have a4 : ‖p j - p j'‖ ≤ ‖z - p j'‖ + ‖z - p j‖ := by
    have : p j - p j' = (z - p j') - (z - p j) := by abel
    rw [this]
    exact norm_sub_le _ _
  linarith [norm_nonneg (z - p j)]

/-- `Σ_i |e_i(z)|²`. -/
def dens (f : Fin q → E3 → ℂ) (z : E3) : ℝ := ∑ i, ‖f i z‖ ^ 2

theorem dens_nonneg (f : Fin q → E3 → ℂ) (z : E3) : 0 ≤ dens f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The densities of all sites together are bounded like one. -/
theorem sum_dens_le (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) {f : Fin q → E3 → ℂ}
    (hf : ∀ i x, f i x ≠ 0 → ‖x‖ < 4 * ρ) {M : ℝ} (M0 : 0 ≤ M) (hM : ∀ x, dens f x ≤ M)
    (z : E3) : ∑ j, dens f (z - p j) ≤ M := by
  by_cases h : ∀ j, dens f (z - p j) = 0
  · simpa only [h, Finset.sum_const_zero] using M0
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · exact hM _
    · intro j' _ hne
      by_contra hj'
      have ne : ∀ j, dens f (z - p j) ≠ 0 → ∃ i, Coef p f j i z ≠ 0 := by
        intro j hj
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
        exact ⟨i, fun c => hi (by simp only [Coef] at c; rw [c, norm_zero, zero_pow two_ne_zero])⟩
      obtain ⟨i, hi⟩ := ne j hj
      obtain ⟨i', hi'⟩ := ne j' hj'
      exact hne (coef_disj hp hf hf hi' hi)
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- `Σ_{ji} e_{ji}(z) B_{ji}(t) v`. -/
def uop (T : Fin k → Test ρ) (e : Fin q → Orbital) (p : Fin m → E3) (w : Fin m → Fin k → ℝ)
    (f : Fin q → E3 → ℂ) (t : ℝ) (z : E3) {n : ℕ} (v : Sec (n + 1)) : Sec n :=
  ∑ j, ∑ i, Coef p f j i z • rotB T e p w t j i n v

/-- `Σ_{jil} e_{ji}(x) e_{jl}(y) {a(e_{jl}), B_{ji}(t)} Ψ`. -/
def vop (T : Fin k → Test ρ) (e : Fin q → Orbital) (p : Fin m → E3) (w : Fin m → Fin k → ℝ)
    (f g : Fin q → E3 → ℂ) (t : ℝ) (x y : E3) {n : ℕ} (Ψ : Sec (n + 2)) : Sec n :=
  ∑ j, ∑ il : Fin q × Fin q, (Coef p f j il.1 x * Coef p g j il.2 y)
    • rop T e p w t j il.1 il.2 n Ψ

/-- The correction of `a(y) a(x) Ψ`; `f` and `g` are the spin components of the modes. -/
def corr (T : Fin k → Test ρ) (e : Fin q → Orbital) (p : Fin m → E3) (w : Fin m → Fin k → ℝ)
    (f g : Fin q → E3 → ℂ) (t : ℝ) (x y : E3) {n : ℕ} (Ψ : Sec (n + 2)) (vx vy : Sec (n + 1)) :
    Sec n :=
  -uop T e p w f t x vy + vop T e p w f g t x y Ψ + uop T e p w g t y vx
    + uop T e p w g t y (uop T e p w f t x Ψ)

section Bounds

variable (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) (hw : IsWeight w)
  {f g : Fin q → E3 → ℂ} (hf : ∀ i x, f i x ≠ 0 → ‖x‖ < 4 * ρ)
  (hg : ∀ i x, g i x ≠ 0 → ‖x‖ < 4 * ρ) {M : ℝ} (M0 : 0 ≤ M) (Mf : ∀ x, dens f x ≤ M)
  (Mg : ∀ x, dens g x ≤ M)

include hp hf in
/-- The bound of `Σ e_{ji}(z) β_{ji}`. -/
theorem coef_sum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : E3) (β : Fin m → Fin q → H) (B : Fin m → ℝ) (hB : ∀ j, ∑ i, ‖β j i‖ ^ 2 ≤ B j) :
    ‖∑ j, ∑ i, Coef p f j i z • β j i‖ ^ 2 ≤ ∑ j, dens f (z - p j) * B j :=
  norm_sites_le _ _ (fun _ _ _ _ h h' => coef_disj hp hf hf h h') _ _ (fun _ => le_rfl) hB

include hp hf M0 Mf in
/-- A uniform bound of `Σ e_{ji}(z) β_{ji}`. -/
theorem coef_sum_le' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : E3) (β : Fin m → Fin q → H) (B : ℝ) (B0 : 0 ≤ B) (hB : ∀ j i, ‖β j i‖ ^ 2 ≤ B) :
    ‖∑ j, ∑ i, Coef p f j i z • β j i‖ ^ 2 ≤ M * (q * B) := by
  refine (coef_sum_le hp hf z β (fun _ => q * B) fun j => ?_).trans ?_
  · refine (Finset.sum_le_sum fun i _ => hB j i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_dens_le hp hf M0 Mf z)
      (mul_nonneg (Nat.cast_nonneg _) B0)

include he hp hw hg M0 Mg in
/-- First order bound of `uop`. -/
theorem uop_le {t : ℝ} (ht : |t| ≤ 1) (z : E3) {n : ℕ} (v : Sec (n + 1)) :
    ‖uop T e p w g t z v‖ ^ 2 ≤ 400 * q ^ 2 * M * t ^ 2 * ‖v‖ ^ 2 := by
  refine (coef_sum_le' hp hg M0 Mg z _ ((20 * t) ^ 2 * (q * ‖v‖ ^ 2))
    (by positivity) fun j i => ?_).trans_eq (by ring)
  exact (rotB_le he hp hw ht v j i).1.trans
    (mul_le_mul_of_nonneg_left (sum_ann_le he hp j v) (sq_nonneg _))

include he hp hw hg M0 Mg in
/-- Second order bound of `uop`. -/
theorem uop_add_le {t : ℝ} (ht : |t| ≤ 1) (z : E3) {n : ℕ} (v : Sec (n + 1)) :
    ‖uop T e p w g t z v + uop T e p w g (-t) z v‖ ^ 2
      ≤ 1600 * q ^ 2 * M * t ^ 4 * ‖v‖ ^ 2 := by
  have h : uop T e p w g t z v + uop T e p w g (-t) z v
      = ∑ j, ∑ i, Coef p g j i z • (rotB T e p w t j i n v + rotB T e p w (-t) j i n v) := by
    simp only [uop, smul_add, Finset.sum_add_distrib]
  rw [h]
  refine (coef_sum_le' hp hg M0 Mg z _ ((40 * t ^ 2) ^ 2 * (q * ‖v‖ ^ 2))
    (by positivity) fun j i => ?_).trans_eq (by ring)
  exact (rotB_le he hp hw ht v j i).2.trans
    (mul_le_mul_of_nonneg_left (sum_ann_le he hp j v) (sq_nonneg _))

variable (e p) in
/-- `n_j(Ψ) = Σ_l ‖a(e_{jl})Ψ‖²`. -/
def occ (j : Fin m) {n : ℕ} (Ψ : Sec (n + 1)) : ℝ := ∑ l, ‖ann (shiftOrb (p j) (e l)) Ψ‖ ^ 2

theorem occ_nonneg (j : Fin m) {n : ℕ} (Ψ : Sec (n + 1)) : 0 ≤ occ e p j Ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

include he hp hw hf in
/-- `u = Σ e_{ji}(x) B_{ji} Ψ` is controlled by the occupation of the site of `x`. -/
theorem uop_occ_le {t : ℝ} (ht : |t| ≤ 1) (z : E3) {n : ℕ} (Ψ : Sec (n + 1)) :
    ‖uop T e p w f t z Ψ‖ ^ 2
      ≤ 400 * q * t ^ 2 * ∑ j, occ e p j Ψ * dens f (z - p j) := by
  refine (coef_sum_le hp hf z _ (fun j => q * ((20 * t) ^ 2 * occ e p j Ψ)) fun j => ?_).trans_eq
    ?_
  · refine (Finset.sum_le_sum fun i _ => (rotB_le he hp hw ht Ψ j i).1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

include hp hf hg M0 Mg in
/-- The bound of the double sum of the anticommutators. -/
theorem vop_sum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x y : E3) (β : Fin m → Fin q × Fin q → H) (B : Fin m → ℝ) (B0 : ∀ j, 0 ≤ B j)
    (hB : ∀ j il, ‖β j il‖ ^ 2 ≤ B j) :
    ‖∑ j, ∑ il : Fin q × Fin q, (Coef p f j il.1 x * Coef p g j il.2 y) • β j il‖ ^ 2
      ≤ q ^ 2 * M * ∑ j, B j * dens f (x - p j) := by
  refine (norm_sites_le _ β (fun j j' i i' h h' => coef_disj hp hf hf
    (left_ne_zero_of_mul h) (left_ne_zero_of_mul h')) (fun j => dens f (x - p j) * M)
    (fun j => q ^ 2 * B j) (fun j => ?_) (fun j => ?_)).trans_eq ?_
  · have h : ∑ il : Fin q × Fin q, ‖Coef p f j il.1 x * Coef p g j il.2 y‖ ^ 2
        = dens f (x - p j) * dens g (y - p j) := by
      simp only [dens, Coef, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]
    rw [h]
    exact mul_le_mul_of_nonneg_left (Mg _) (dens_nonneg _ _)
  · refine (Finset.sum_le_sum fun il _ => hB j il).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, sq]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

include he hp hw hf hg M0 Mg in
/-- First order bound of `vop`. -/
theorem vop_le {t : ℝ} (ht : |t| ≤ 1) (x y : E3) {n : ℕ} (Ψ : Sec (n + 2)) :
    ‖vop T e p w f g t x y Ψ‖ ^ 2
      ≤ 1600 * q ^ 2 * M * t ^ 2 * ∑ j, occ e p j Ψ * dens f (x - p j) := by
  refine (vop_sum_le hp hf hg M0 Mg x y _ (fun j => 4 * ((20 * t) ^ 2 * occ e p j Ψ))
    (fun j => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (occ_nonneg _ _)))
    fun j il => ?_).trans_eq ?_
  · exact rop_apply_le he hp j il.2 (rotB T e p w t j il.1 (n + 1)) (rotB T e p w t j il.1 n)
      _ Ψ (rotB_le he hp hw ht Ψ j il.1).1 (fun v => (rotB_le he hp hw ht v j il.1).1)
      (sq_nonneg _)
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

include he hp hw hf hg M0 Mg in
/-- Second order bound of `vop`. -/
theorem vop_add_le {t : ℝ} (ht : |t| ≤ 1) (x y : E3) {n : ℕ} (Ψ : Sec (n + 2)) :
    ‖vop T e p w f g t x y Ψ + vop T e p w f g (-t) x y Ψ‖ ^ 2
      ≤ 6400 * q ^ 2 * M * t ^ 4 * ∑ j, occ e p j Ψ * dens f (x - p j) := by
  have h : vop T e p w f g t x y Ψ + vop T e p w f g (-t) x y Ψ
      = ∑ j, ∑ il : Fin q × Fin q, (Coef p f j il.1 x * Coef p g j il.2 y)
          • (rop T e p w t j il.1 il.2 n Ψ + rop T e p w (-t) j il.1 il.2 n Ψ) := by
    simp only [vop, smul_add, Finset.sum_add_distrib]
  rw [h]
  refine (vop_sum_le hp hf hg M0 Mg x y _ (fun j => 4 * ((40 * t ^ 2) ^ 2 * occ e p j Ψ))
    (fun j => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (occ_nonneg _ _)))
    fun j il => ?_).trans_eq ?_
  · have h2 : rop T e p w t j il.1 il.2 n Ψ + rop T e p w (-t) j il.1 il.2 n Ψ
        = ann (shiftOrb (p j) (e il.2)) ((rotB T e p w t j il.1 (n + 1)
              + rotB T e p w (-t) j il.1 (n + 1)) Ψ)
          + (rotB T e p w t j il.1 n + rotB T e p w (-t) j il.1 n)
            (ann (shiftOrb (p j) (e il.2)) Ψ) := by
      simp only [rop, add_apply, ContinuousLinearMap.comp_apply, map_add]
      abel
    rw [h2]
    exact rop_apply_le he hp j il.2 _ _ _ Ψ (rotB_le he hp hw ht Ψ j il.1).2
      (fun v => (rotB_le he hp hw ht v j il.1).2) (sq_nonneg _)
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

include he hp hw hf hg M0 Mf Mg in
/-- The bounds of the correction: first order, and second order for the even part. -/
theorem corr_le {t : ℝ} (ht : |t| ≤ 1) (x y : E3) {n : ℕ} (Ψ : Sec (n + 2))
    (vx vy : Sec (n + 1)) :
    let Z := 25600 * q ^ 2 * (1 + 100 * q) * M *
      (‖vx‖ ^ 2 + ‖vy‖ ^ 2 + ∑ j, occ e p j Ψ * dens f (x - p j))
    ‖corr T e p w f g t x y Ψ vx vy‖ ^ 2 ≤ t ^ 2 * Z ∧
    ‖corr T e p w f g (-t) x y Ψ vx vy‖ ^ 2 ≤ t ^ 2 * Z ∧
    ‖corr T e p w f g t x y Ψ vx vy + corr T e p w f g (-t) x y Ψ vx vy‖ ^ 2 ≤ t ^ 4 * Z := by
  intro Z
  set S := ∑ j, occ e p j Ψ * dens f (x - p j) with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (occ_nonneg _ _) (dens_nonneg _ _)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  set P := (q : ℝ) ^ 2 * M with hP
  have P0 : 0 ≤ P := mul_nonneg (sq_nonneg _) M0
  have X0 : 0 ≤ ‖vx‖ ^ 2 := sq_nonneg _
  have Y0 : 0 ≤ ‖vy‖ ^ 2 := sq_nonneg _
  have t2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ht
  have hZ : Z = 25600 * (1 + 100 * q) * P * (‖vx‖ ^ 2 + ‖vy‖ ^ 2 + S) := by
    simp only [Z, ← hS, hP]
    ring
  have first : ∀ τ : ℝ, |τ| ≤ 1 → τ ^ 2 = t ^ 2 →
      ‖corr T e p w f g τ x y Ψ vx vy‖ ^ 2 ≤ t ^ 2 * Z := by
    intro τ hτ hτt
    have h1 := uop_le he hp hw hf M0 Mf hτ x vy
    have h2 := vop_le he hp hw hf hg M0 Mg hτ x y Ψ
    have h3 := uop_le he hp hw hg M0 Mg hτ y vx
    have h4 := uop_le he hp hw hg M0 Mg hτ y (uop T e p w f τ x Ψ)
    have h5 := uop_occ_le he hp hw hf hτ x Ψ
    rw [hτt] at h1 h2 h3 h4 h5
    have h6 : ‖uop T e p w g τ y (uop T e p w f τ x Ψ)‖ ^ 2
        ≤ 160000 * q * P * t ^ 2 * S := by
      have h7 : ‖uop T e p w f τ x Ψ‖ ^ 2 ≤ 400 * q * S :=
        h5.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (mul_nonneg (by norm_num) q0) t2) S0)
      refine h4.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_)
      rw [hP]
      ring
    have h := norm_add4_sq_le (-uop T e p w f τ x vy) (vop T e p w f g τ x y Ψ)
      (uop T e p w g τ y vx) (uop T e p w g τ y (uop T e p w f τ x Ψ))
    rw [norm_neg] at h
    refine h.trans ?_
    have hP1 : 400 * q ^ 2 * M * t ^ 2 * ‖vy‖ ^ 2 = 400 * P * t ^ 2 * ‖vy‖ ^ 2 := by
      rw [hP]; ring
    have hP2 : 1600 * q ^ 2 * M * t ^ 2 * S = 1600 * P * t ^ 2 * S := by rw [hP]; ring
    have hP3 : 400 * q ^ 2 * M * t ^ 2 * ‖vx‖ ^ 2 = 400 * P * t ^ 2 * ‖vx‖ ^ 2 := by
      rw [hP]; ring
    rw [hP1] at h1
    rw [hP2] at h2
    rw [hP3] at h3
    rw [hZ]
    have u0 : 0 ≤ P * t ^ 2 := mul_nonneg P0 (sq_nonneg _)
    nlinarith [mul_nonneg u0 X0, mul_nonneg u0 Y0, mul_nonneg u0 S0,
      mul_nonneg (mul_nonneg u0 X0) q0, mul_nonneg (mul_nonneg u0 Y0) q0,
      mul_nonneg (mul_nonneg u0 S0) q0]
  refine ⟨first t ht rfl, first (-t) (by rwa [abs_neg]) (neg_sq t), ?_⟩
  have h1 := uop_add_le he hp hw hf M0 Mf ht x vy
  have h2 := vop_add_le he hp hw hf hg M0 Mg ht x y Ψ
  have h3 := uop_add_le he hp hw hg M0 Mg ht y vx
  have h4 : ‖uop T e p w g t y (uop T e p w f t x Ψ)
        + uop T e p w g (-t) y (uop T e p w f (-t) x Ψ)‖ ^ 2
      ≤ 640000 * q * P * t ^ 4 * S := by
    have one : ∀ τ : ℝ, |τ| ≤ 1 → τ ^ 2 = t ^ 2 →
        ‖uop T e p w g τ y (uop T e p w f τ x Ψ)‖ ^ 2 ≤ 160000 * q * P * t ^ 4 * S := by
      intro τ hτ hτt
      have a := uop_le he hp hw hg M0 Mg hτ y (uop T e p w f τ x Ψ)
      have b := uop_occ_le he hp hw hf hτ x Ψ
      rw [hτt] at a b
      refine a.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
      rw [hP, ← hS]
      ring
    have a := one t ht rfl
    have b := one (-t) (by rwa [abs_neg]) (neg_sq t)
    refine (norm_add_sq_le' _ _).trans ?_
    linarith
  have e4 : corr T e p w f g t x y Ψ vx vy + corr T e p w f g (-t) x y Ψ vx vy
      = -(uop T e p w f t x vy + uop T e p w f (-t) x vy)
        + (vop T e p w f g t x y Ψ + vop T e p w f g (-t) x y Ψ)
        + (uop T e p w g t y vx + uop T e p w g (-t) y vx)
        + (uop T e p w g t y (uop T e p w f t x Ψ)
          + uop T e p w g (-t) y (uop T e p w f (-t) x Ψ)) := by
    simp only [corr]
    abel
  rw [e4]
  refine (norm_add4_sq_le _ _ _ _).trans ?_
  rw [norm_neg]
  have hP1 : 1600 * q ^ 2 * M * t ^ 4 * ‖vy‖ ^ 2 = 1600 * P * t ^ 4 * ‖vy‖ ^ 2 := by
    rw [hP]; ring
  have hP2 : 6400 * q ^ 2 * M * t ^ 4 * S = 6400 * P * t ^ 4 * S := by rw [hP]; ring
  have hP3 : 1600 * q ^ 2 * M * t ^ 4 * ‖vx‖ ^ 2 = 1600 * P * t ^ 4 * ‖vx‖ ^ 2 := by
    rw [hP]; ring
  rw [hP1] at h1
  rw [hP2] at h2
  rw [hP3] at h3
  rw [hZ]
  have u0 : 0 ≤ P * t ^ 4 := mul_nonneg P0 (by positivity)
  nlinarith [mul_nonneg u0 X0, mul_nonneg u0 Y0, mul_nonneg u0 S0,
    mul_nonneg (mul_nonneg u0 X0) q0, mul_nonneg (mul_nonneg u0 Y0) q0,
    mul_nonneg (mul_nonneg u0 S0) q0]

end Bounds

/-! ### The identity -/

/-- `a(y) a(x) e^{tM} Ψ = e^{tM} (a(y) a(x) Ψ + Y_t)`. -/
theorem two_fld_rot (he : IsBasis T e) (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
    (hw : IsWeight w) (t : ℝ) {n : ℕ} (Ψ : Sec (n + 2)) (σ τ : Fin 2) (f g : Fin q → E3 → ℂ)
    (hf : ∀ᵐ x : E3, ∀ j i, (shiftOrb (p j) (e i)) x σ = Coef p f j i x)
    (hg : ∀ᵐ y : E3, ∀ j i, (shiftOrb (p j) (e i)) y τ = Coef p g j i y) :
    ∀ᵐ x, ∀ᵐ y, fld (fld (expOp t (siteOp T p w) (n + 2) Ψ) x σ) y τ
      = expOp t (siteOp T p w) n (fld (fld Ψ x σ) y τ
          + corr T e p w f g t x y Ψ (fld Ψ x σ) (fld Ψ y τ)) := by
  filter_upwards [fld_rot he hp hw t Ψ σ, hf] with x hx hx'
  have hu : ∑ j, ∑ i, ((shiftOrb (p j) (e i)) x σ) • rotB T e p w t j i (n + 1) Ψ
      = uop T e p w f t x Ψ :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hx' j i]
  rw [hx, hu]
  set vx := fld Ψ x σ with hvx
  set u := uop T e p w f t x Ψ with hud
  have lin : ∀ᵐ y, fld (vx + u) y τ = fld vx y τ
      + ∑ il : Fin m × Fin q, Coef p f il.1 il.2 x
        • fld (rotB T e p w t il.1 il.2 (n + 1) Ψ) y τ := by
    have h := fld_add_sum vx (fun il : Fin m × Fin q => Coef p f il.1 il.2 x)
      (fun il => rotB T e p w t il.1 il.2 (n + 1) Ψ) τ
    have eu : u = ∑ il : Fin m × Fin q,
        Coef p f il.1 il.2 x • rotB T e p w t il.1 il.2 (n + 1) Ψ := by
      rw [Fintype.sum_prod_type]
      rfl
    rwa [← eu] at h
  have rb : ∀ᵐ y, ∀ j i, fld (rotB T e p w t j i (n + 1) Ψ) y τ
      = -rotB T e p w t j i n (fld Ψ y τ)
        + ∑ l, ((shiftOrb (p j) (e l)) y τ) • rop T e p w t j i l n Ψ :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => fld_rotB he hp hw t Ψ j i τ
  filter_upwards [fld_rot he hp hw t (vx + u) τ, lin, rb, hg] with y c1 c2 c3 c4
  rw [c1]
  refine congrArg _ ?_
  have hB : ∑ j, ∑ i, ((shiftOrb (p j) (e i)) y τ) • rotB T e p w t j i n (vx + u)
      = uop T e p w g t y vx + uop T e p w g t y u := by
    simp only [uop, c4, map_add, smul_add, Finset.sum_add_distrib]
  have hC : ∑ il : Fin m × Fin q, Coef p f il.1 il.2 x
        • fld (rotB T e p w t il.1 il.2 (n + 1) Ψ) y τ
      = -uop T e p w f t x (fld Ψ y τ) + vop T e p w f g t x y Ψ := by
    rw [Fintype.sum_prod_type, uop, vop, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c3, c4, smul_add, smul_neg, Finset.smul_sum, smul_smul]
  rw [hB, c2, hC]
  simp only [corr, ← hud]
  abel

end Results.Wall.TwoPairAux
