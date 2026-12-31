import Results.Exchange.Channels.Basic
import Results.Exchange.Calculus

/-! The summation over the channels and `(H - E) Y` as a sum (part of package B14). -/

set_option autoImplicit false

noncomputable section

open D69N

namespace Results.Exchange
namespace Chan

variable {n : ℕ}

/-- The summation of Proposition 10: the good channels pay for the bad ones.  `B` is the value of a
channel, `Q` its ratio `(H - E) Y_α / Y_α`, `g` the gain of a good channel. -/
theorem sum_channels {ι : Type*} [Fintype ι] (G : ι → Prop) (B Q g : ι → ℝ) {M Cm A N : ℝ}
    (hN : (Fintype.card ι : ℝ) ≤ N) (hB : ∀ α, 0 < B α) (hM : 0 < M) (hCm : 0 ≤ Cm)
    (hM1 : 4 * N * Cm ≤ M) (hM2 : 2 * N ≤ M)
    (hQ : ∀ α, -Cm ≤ Q α)
    (hg : ∀ α, G α → A / 2 ≤ g α ∧ g α ≤ 1 ∧ g α ≤ Q α) (hA : 0 ≤ A)
    (hbad : ∀ α, ¬ G α → ∃ β, G β ∧ M * B α ≤ g β * B β) :
    A / 4 * ∑ α, B α ≤ ∑ α, B α * Q α ∧
      ∀ α0, G α0 → 3 / 4 * g α0 * B α0 ≤ ∑ α, B α * Q α := by
  classical
  set S := Finset.univ.filter G with hS
  set T := Finset.univ.filter fun α => ¬ G α with hT
  have split : ∀ f : ι → ℝ, ∑ α, f α = (∑ α ∈ S, f α) + ∑ α ∈ T, f α := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ G f).symm
  have memS : ∀ α ∈ S, G α := fun α h => (Finset.mem_filter.1 h).2
  have memT : ∀ α ∈ T, ¬ G α := fun α h => (Finset.mem_filter.1 h).2
  have gpos : ∀ α ∈ S, 0 ≤ g α * B α := fun α h =>
    mul_nonneg (le_trans (by linarith) (hg α (memS α h)).1) (hB α).le
  set X := ∑ α ∈ S, g α * B α with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg gpos
  have TN : (T.card : ℝ) ≤ N := le_trans (by exact_mod_cast Finset.card_le_univ T) hN
  have N0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  have bad : M * ∑ α ∈ T, B α ≤ N * X := by
    rw [Finset.mul_sum]
    have each : ∀ α ∈ T, M * B α ≤ X := by
      intro α h
      obtain ⟨β, hβ, hle⟩ := hbad α (memT α h)
      have : β ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ⟩
      exact hle.trans (Finset.single_le_sum gpos this)
    have := Finset.sum_le_card_nsmul T _ X each
    rw [nsmul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right TN X0)
  set Y := ∑ α ∈ T, B α with hY
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun α _ => (hB α).le
  have CmY : Cm * Y ≤ X / 4 := by
    have h1 : Cm * (M * Y) ≤ Cm * (N * X) := mul_le_mul_of_nonneg_left bad hCm
    have h2 : 4 * N * Cm * X ≤ M * X := mul_le_mul_of_nonneg_right hM1 X0
    have h3 : M * (Cm * Y) ≤ M * (X / 4) := by nlinarith
    exact le_of_mul_le_mul_left h3 hM
  have main : 3 / 4 * X ≤ ∑ α, B α * Q α := by
    rw [split fun α => B α * Q α]
    have h1 : X ≤ ∑ α ∈ S, B α * Q α := by
      refine Finset.sum_le_sum fun α h => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hg α (memS α h)).2.2 (hB α).le
    have h2 : -(Cm * Y) ≤ ∑ α ∈ T, B α * Q α := by
      rw [hY, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun α _ => ?_
      have := mul_le_mul_of_nonneg_left (hQ α) (hB α).le
      linarith
    linarith
  constructor
  · set Z := ∑ α ∈ S, B α with hZ
    have Z0 : 0 ≤ Z := Finset.sum_nonneg fun α _ => (hB α).le
    have XZ : X ≤ Z := by
      refine Finset.sum_le_sum fun α h => ?_
      exact mul_le_of_le_one_left (hB α).le (hg α (memS α h)).2.1
    have AZ : A / 2 * Z ≤ X := by
      rw [hZ, Finset.mul_sum]
      exact Finset.sum_le_sum fun α h =>
        mul_le_mul_of_nonneg_right (hg α (memS α h)).1 (hB α).le
    have YZ : Y ≤ Z / 2 := by
      have h1 : 2 * N * Y ≤ M * Y := mul_le_mul_of_nonneg_right hM2 Y0
      have h2 : N * X ≤ N * Z := mul_le_mul_of_nonneg_left XZ N0
      rcases N0.eq_or_lt with h | h
      · have : M * Y ≤ 0 := by rw [← h, zero_mul] at bad; exact bad
        have : Y ≤ 0 := nonpos_of_mul_nonpos_right this hM
        linarith
      · have : N * (2 * Y) ≤ N * Z := by linarith
        have := le_of_mul_le_mul_left this h
        linarith
    rw [split B, ← hZ, ← hY]
    have := mul_le_mul_of_nonneg_left (show Z + Y ≤ 3 / 2 * Z by linarith)
      (show 0 ≤ A / 4 by linarith)
    linarith
  · intro α0 h0
    have : g α0 * B α0 ≤ X :=
      Finset.single_le_sum gpos (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    linarith

/-- The Laplacian of a finite sum of constant multiples. -/
theorem lapR_sum_mul {ι : Type*} [Fintype ι] (K : ι → ℝ) (f : ι → Pos n → ℝ) (x : Pos n)
    (hf : ∀ α, ContDiffAt ℝ 2 (f α) x) :
    lapR (fun y => ∑ α, K α * f α y) x = ∑ α, K α * lapR (f α) x := by
  have h : ∀ α, ContDiffAt ℝ 2 (fun y => K α * f α y) x := fun α => contDiffAt_const.mul (hf α)
  have e : iteratedFDeriv ℝ 2 (fun y => ∑ α, K α * f α y) x
      = ∑ α, K α • iteratedFDeriv ℝ 2 (f α) x := by
    rw [iteratedFDeriv_fun_sum_apply (fun α _ => h α)]
    exact Finset.sum_congr rfl fun α _ => iteratedFDeriv_const_smul_apply' (a := K α) (hf α)
  unfold lapR
  rw [e]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- `(H₁ - δ + n/2)` of a sum of products of one-electron functions. -/
theorem hcl_sum {ι : Type*} [Fintype ι] {C : Fin n → E3} (hC : Function.Injective C) (a δ : ℝ)
    {x : Pos n} (K : ι → ℝ) (g : ι → Fin n → E3 → ℝ)
    (hg : ∀ α i, ContDiffAt ℝ 2 (g α i) (x i)) :
    Hcl (pot1 C a) (fun y => ∑ α, K α * ∏ i, Real.exp (g α i (y i))) x
        - (δ - n / 2) * (∑ α, K α * ∏ i, Real.exp (g α i (x i)))
      = ∑ α, (K α * ∏ i, Real.exp (g α i (x i)))
        * (∑ i, rho C (g α i) (x i) + n * (n - 1) / (2 * a)
          + ∑ p ∈ allPairs n, 1 / ‖x p.1 - x p.2‖ + pen C a x - δ) := by
  have sm : ∀ α, ContDiffAt ℝ 2 (fun y : Pos n => ∏ i, Real.exp (g α i (y i))) x := by
    intro α
    refine contDiffAt_prod fun i _ => ?_
    have h1 : ContDiffAt ℝ 2 (fun y : Pos n => y i) x := by fun_prop
    exact Real.contDiff_exp.contDiffAt.comp x ((hg α i).comp x h1)
  have h := fun α => hcl_prod hC a (x := x) (g := g α) (hg α)
  unfold Hcl at h ⊢
  unfold pot1
  rw [lapR_sum_mul K (fun α y => ∏ i, Real.exp (g α i (y i))) x sm, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have := h α
  linear_combination (K α) * this

end Chan
end Results.Exchange
