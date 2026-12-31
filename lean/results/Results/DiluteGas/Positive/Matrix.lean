import Mathlib.Analysis.Matrix.Spectrum

/-! The matrix inequality behind the positivity of `σ` (helpers of package C18). -/

set_option autoImplicit false

noncomputable section

namespace Results.DiluteGas.Positive

variable {N : ℕ}

/-- The three rotation generators `v ↦ e_k × v` of `ℝ³`. -/
def gen : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]],
    ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]]

/-- The rotation generator `k` applied to every particle. -/
def rot (k : Fin 3) (v : Fin N × Fin 3 → ℝ) (p : Fin N × Fin 3) : ℝ :=
  ∑ c, gen k p.2 c * v (p.1, c)

/-- The transpose of `rot k`. -/
def rotT (k : Fin 3) (w : Fin N × Fin 3 → ℝ) (p : Fin N × Fin 3) : ℝ :=
  ∑ a, gen k a p.2 * w (p.1, a)

/-- `rotT` is the adjoint of `rot`. -/
theorem sum_mul_rot (k : Fin 3) (v w : Fin N × Fin 3 → ℝ) :
    ∑ p, w p * rot k v p = ∑ p, rotT k w p * v p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rot, rotT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

/-- `∑_k R_k R_kᵗ = 2`. -/
theorem sum_rotT_sq (w : Fin N × Fin 3 → ℝ) :
    ∑ k, ∑ p, rotT k w p ^ 2 = 2 * ∑ p, w p ^ 2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rotT, gen, Fin.sum_univ_three]
  ring

/-- `∑_k R_kᵗ Y R_k = 1 - Y`, as quadratic forms. -/
theorem sum_quad_rot (Y : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)
    (h1 : ∀ i j a b, Y (i, a) (j, b) = Y (i, b) (j, a))
    (h2 : ∀ i j, ∑ a, Y (i, a) (j, a) = if i = j then 1 else 0) (v : Fin N × Fin 3 → ℝ) :
    ∑ k, ∑ p, ∑ q, rot k v p * Y p q * rot k v q
      = ∑ p, v p ^ 2 - ∑ p, ∑ q, v p * Y p q * v q := by
  have expand : ∀ f : Fin N × Fin 3 → Fin N × Fin 3 → ℝ,
      ∑ p, ∑ q, f p q = ∑ i, ∑ j, ∑ a, ∑ b, f (i, a) (j, b) := by
    intro f
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hsq : ∑ p, v p ^ 2 = ∑ i, ∑ j, if i = j then ∑ a, v (i, a) * v (j, a) else 0 := by
    simp [Fintype.sum_prod_type, sq]
  have hk : ∑ k, ∑ p, ∑ q, rot k v p * Y p q * rot k v q
      = ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, rot k v (i, a) * Y (i, a) (j, b) * rot k v (j, b) := by
    simp only [expand]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hk, hsq, expand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := h2 i j
  have e : (if i = j then ∑ a, v (i, a) * v (j, a) else 0)
      = (∑ a, Y (i, a) (j, a)) * ∑ a, v (i, a) * v (j, a) := by
    rw [h]; split_ifs <;> simp
  rw [e]
  simp [rot, gen, Fin.sum_univ_three]
  rw [h1 i j 1 0, h1 i j 2 0, h1 i j 2 1]
  ring

/-- The inequality `∑ √(μ₊) ≥ N - ∑ μ₋`, for a matrix given by an orthonormal eigenbasis. -/
theorem sqrt_sum_ge (Y : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)
    (μ : Fin N × Fin 3 → ℝ) (e : Fin N × Fin 3 → Fin N × Fin 3 → ℝ)
    (horth : ∀ m n, ∑ p, e m p * e n p = if m = n then 1 else 0)
    (hcomp : ∀ p q, ∑ m, e m p * e m q = if p = q then 1 else 0)
    (hdec : ∀ p q, Y p q = ∑ n, μ n * e n p * e n q)
    (h1 : ∀ i j a b, Y (i, a) (j, b) = Y (i, b) (j, a))
    (h2 : ∀ i j, ∑ a, Y (i, a) (j, a) = if i = j then 1 else 0) :
    (N : ℝ) - ∑ n, max (-μ n) 0 ≤ ∑ n, √(max (μ n) 0) := by
  have quad : ∀ v : Fin N × Fin 3 → ℝ,
      ∑ p, ∑ q, v p * Y p q * v q = ∑ n, μ n * (∑ p, e n p * v p) ^ 2 := by
    intro v
    have : ∀ n, μ n * (∑ p, e n p * v p) ^ 2
        = ∑ p, ∑ q, v p * (μ n * e n p * e n q) * v q := by
      intro n
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp only [this, hdec, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have parseval : ∀ v : Fin N × Fin 3 → ℝ, ∑ m, (∑ p, e m p * v p) ^ 2 = ∑ p, v p ^ 2 := by
    intro v
    have : ∀ m, (∑ p, e m p * v p) ^ 2 = ∑ p, ∑ q, (e m p * e m q) * (v p * v q) := by
      intro m
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcomp]
    simp [sq]
  have unit : ∀ m, ∑ p, e m p ^ 2 = 1 := fun m => by
    simpa [sq] using horth m m
  have diag : ∀ m, ∑ p, ∑ q, e m p * Y p q * e m q = μ m := by
    intro m
    rw [quad]
    simp [horth]
  have key : ∀ m, max (μ m - 1) 0
      ≤ ∑ k, ∑ n, max (-μ n) 0 * (∑ p, e n p * rot k (e m) p) ^ 2 := by
    intro m
    refine max_le ?_ (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (le_max_right _ _) (sq_nonneg _))
    have h := sum_quad_rot Y h1 h2 (e m)
    rw [unit, diag] at h
    have : ∀ k, -(∑ p, ∑ q, rot k (e m) p * Y p q * rot k (e m) q)
        ≤ ∑ n, max (-μ n) 0 * (∑ p, e n p * rot k (e m) p) ^ 2 := by
      intro k
      rw [quad, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h' := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => this k
    rw [Finset.sum_neg_distrib, h] at h'
    linarith
  have total : ∑ m, max (μ m - 1) 0 ≤ 2 * ∑ n, max (-μ n) 0 := by
    refine (Finset.sum_le_sum fun m _ => key m).trans (le_of_eq ?_)
    have hn : ∀ n, ∑ m, ∑ k, max (-μ n) 0 * (∑ p, e n p * rot k (e m) p) ^ 2
        = 2 * max (-μ n) 0 := by
      intro n
      have : ∀ k, ∑ m, (∑ p, e n p * rot k (e m) p) ^ 2 = ∑ p, rotT k (e n) p ^ 2 := by
        intro k
        rw [← parseval (rotT k (e n))]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sum_mul_rot]
        congr 1
        exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, this]
      rw [sum_rotT_sq, unit]
      ring
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun n (_ : n ∈ Finset.univ) => hn n]
    rw [Finset.sum_comm (f := fun n m => ∑ k, max (-μ n) 0 * (∑ p, e n p * rot k (e m) p) ^ 2)]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  have trace : ∑ n, μ n = N := by
    have a : ∑ p, Y p p = ∑ n, μ n := by
      simp only [hdec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, horth]
      simp
    have b : ∑ p, Y p p = N := by
      rw [Fintype.sum_prod_type]
      simp [h2]
    rw [← a, b]
  have low : ∀ t : ℝ, max t 0 - max (t - 1) 0 ≤ √(max t 0) := by
    intro t
    rcases le_total t 1 with ht | ht
    · rw [max_eq_right (sub_nonpos.2 ht), sub_zero]
      have h0 : 0 ≤ max t 0 := le_max_right _ _
      have hle : max t 0 ≤ 1 := max_le ht zero_le_one
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    · rw [max_eq_left (zero_le_one.trans ht), max_eq_left (sub_nonneg.2 ht)]
      have : (1 : ℝ) ≤ √t := Real.le_sqrt_of_sq_le (by simpa using ht)
      linarith
  have pos : ∑ n, max (μ n) 0 = ∑ n, μ n + ∑ n, max (-μ n) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases le_total (μ n) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => low (μ n)
  rw [Finset.sum_sub_distrib, pos, trace] at this
  linarith

/-- The same for the eigenvalues of `H = c Y`. -/
theorem sqrt_sum_eigenvalues_ge {H : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ}
    (hH : H.IsHermitian) {c : ℝ} (hc : c ≠ 0)
    (h1 : ∀ i j a b, H (i, a) (j, b) = H (i, b) (j, a))
    (h2 : ∀ i j, ∑ a, H (i, a) (j, a) = if i = j then c else 0) :
    (N : ℝ) - ∑ n, max (-(hH.eigenvalues n / c)) 0
      ≤ ∑ n, √(max (hH.eigenvalues n / c) 0) := by
  set U : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ := ↑hH.eigenvectorUnitary with hU
  have hs : star U = U.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have horth : ∀ m n, ∑ p, U p m * U p n = if m = n then 1 else 0 := by
    intro m n
    have h : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have := congrFun (congrFun h m) n
    rwa [hs, Matrix.mul_apply, Matrix.one_apply] at this
  have hcomp : ∀ p q, ∑ m, U p m * U q m = if p = q then 1 else 0 := by
    intro p q
    have h : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have := congrFun (congrFun h p) q
    rwa [hs, Matrix.mul_apply, Matrix.one_apply] at this
  have hdec : ∀ p q, H p q = ∑ n, hH.eigenvalues n * U p n * U q n := by
    intro p q
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hU, hs, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp [mul_comm]
  refine sqrt_sum_ge (c⁻¹ • H) (fun n => hH.eigenvalues n / c) (fun m p => U p m) horth hcomp
    (fun p q => ?_) (fun i j a b => ?_) (fun i j => ?_)
  · rw [Matrix.smul_apply, hdec, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · simp only [Matrix.smul_apply, h1 i j a b]
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, h2]
    split_ifs <;> simp [hc]

end Results.DiluteGas.Positive
