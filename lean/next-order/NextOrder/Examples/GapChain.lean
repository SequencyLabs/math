module

public import NextOrder.Examples.Defs
public import NextOrder.Stub.X1

/-!
# From the sums over `k` to the decay of `∫ ω² e^{iξS}` (node X06, Theorem 9.1(b))

Let `λ` be the finite measure `ω ψ κ`, `e = (-1)^μ`, and let
`N_g(ξ) = ∑_{k ≥ 1} k⁻¹ ∫ e^k g(kS) e^{-ikξS} dλ → 0` (`ξ → ∞`) for all bounded Borel functions `g`
with compact support in `(0,∞)`.  Then `∫ ω² e^{iξS} dκ → 0` (`rajchman_of_gap`).  The steps:

1. Every `k ≥ 1` is `2^j l` with `l` odd, and `e^{2^j l} = e^{2^j}`.  Induction over the support of
   `g` removes all odd `l ≥ 3`: the part `dyadSum` of the powers of two tends to zero
   (`tendsto_dyadSum`).
2. Along an ultrafilter the functions `e^{irξS}` have weak limits `F r` in `L²(λ)`.  With the
   frequency `ξ₁ - ξ₂`, and first `ξ₁ → ∞`, then `ξ₂ → ∞`, a relation between the oscillating
   integrals becomes a relation between the masses `∫ m |F r|² dλ` (`sum_weak_eq_zero`).
3. For the shells `2^i c ≤ S < 2^{i+1} c` and `x i = ∫ |F (2^{-i})|² dλ` over the shell this says
   `∑_{j ≥ 1} 2^{-j} x (i - j) ≤ x i`.  As `x i = 0` for small `i` and `x i → 0` for `i → ∞`, all
   `x i` vanish (`chain_zero`), so `F 1 = 0`.
4. Hence `∫ e^{-iξS} dλ → 0`, and `raj_L1` with the density `ω/ψ` gives the claim.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate

namespace NextOrder.Ex

variable {Om : Type*} [MeasurableSpace Om]

/-- `∫ e^k g(kS) e^{-ikξS} dλ`; in the application `e = (-1)^μ`. -/
noncomputable def oscK (lam : Measure Om) (S e : Om → ℝ) (g : ℝ → ℂ) (k : ℕ) (ξ : ℝ) : ℂ :=
  ∫ z, (e z : ℂ) ^ k * g (k * S z) * cexp (-(I * (k * ξ) * S z)) ∂lam

/-- `∑_{j ≥ 0} 2^{-j} ∫ e^{2^j} g(2^j S) e^{-i 2^j ξ S} dλ`, the part of the powers of two. -/
noncomputable def dyadSum (lam : Measure Om) (S e : Om → ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∑' j : ℕ, (1 / 2 ^ j : ℂ) * oscK lam S e g (2 ^ j) ξ

variable {lam : Measure Om} {S e : Om → ℝ} {s₀ : ℝ}

theorem oscK_eq_zero (hS : ∀ᵐ z ∂lam, s₀ ≤ S z) {g : ℝ → ℂ} {k : ℕ}
    (hg : ∀ x, k * s₀ ≤ x → g x = 0) (ξ : ℝ) : oscK lam S e g k ξ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hS] with z hz
  rw [hg _ (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k))]
  simp

/-- An odd factor of `k` can be moved into the function `g` and the frequency. -/
theorem oscK_mul (he : ∀ z, e z = 1 ∨ e z = -1) (g : ℝ → ℂ) (j : ℕ) {l : ℕ} (hl : Odd l) (ξ : ℝ) :
    oscK lam S e g (j * l) ξ = oscK lam S e (fun x => g (l * x)) j (l * ξ) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h1 : (e z : ℂ) ^ l = e z := by
    rcases he z with h | h <;> simp [h, hl.neg_one_pow]
  simp only
  rw [mul_comm j l, pow_mul, h1]
  congr 2
  · congr 1; push_cast; ring
  · push_cast; ring

/-- Every `k ≥ 1` is `2^j (2m + 1)` in exactly one way. -/
theorem bijective_two_pow_mul_odd :
    Function.Bijective fun p : ℕ × ℕ => 2 ^ p.2 * (2 * p.1 + 1) - 1 := by
  have key : ∀ j j' m m' : ℕ, 2 ^ j * (2 * m + 1) = 2 ^ j' * (2 * m' + 1) → j' ≤ j := by
    intro j j' m m' h
    by_contra hj
    obtain ⟨k, rfl⟩ : ∃ k, j' = j + (k + 1) := ⟨j' - j - 1, by omega⟩
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rw [pow_succ', mul_assoc] at h2
    omega
  constructor
  · rintro ⟨m, j⟩ ⟨m', j'⟩ h
    simp only at h
    have p1 : 0 < 2 ^ j * (2 * m + 1) := by positivity
    have p2 : 0 < 2 ^ j' * (2 * m' + 1) := by positivity
    have h' : 2 ^ j * (2 * m + 1) = 2 ^ j' * (2 * m' + 1) := by omega
    obtain rfl : j = j' := le_antisymm (key _ _ _ _ h'.symm) (key _ _ _ _ h')
    have := Nat.eq_of_mul_eq_mul_left (by positivity) h'
    simp only [Prod.mk.injEq, and_true]
    omega
  · intro k
    obtain ⟨j, l, ⟨m, rfl⟩, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero k)
    exact ⟨⟨m, j⟩, by simp only; omega⟩

/-- Sorting the sum by the odd part of `k`: only finitely many odd parts occur. -/
theorem tsum_oscK_eq (he : ∀ z, e z = 1 ∨ e z = -1) (hs : 0 < s₀) (hS : ∀ᵐ z ∂lam, s₀ ≤ S z)
    {g : ℝ → ℂ} {b : ℝ} (hb : ∀ x, b < x → g x = 0) {M : ℕ} (hM : b < M * s₀) (ξ : ℝ) :
    ∑' k : ℕ, (1 / (k + 1 : ℂ)) * oscK lam S e g (k + 1) ξ =
      ∑ m ∈ Finset.range M, (1 / (2 * m + 1 : ℂ)) *
        dyadSum lam S e (fun x => g ((2 * m + 1 : ℕ) * x)) ((2 * m + 1 : ℕ) * ξ) := by
  let f : ℕ → ℂ := fun k => (1 / (k + 1 : ℂ)) * oscK lam S e g (k + 1) ξ
  have hz : ∀ k : ℕ, M ≤ k → oscK lam S e g k ξ = 0 := fun k hk =>
    oscK_eq_zero hS (fun x hx => hb x (lt_of_lt_of_le (lt_of_lt_of_le hM
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hs.le)) hx)) ξ
  have hf0 : ∀ k ∉ Finset.range M, f k = 0 := fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    simp only [f]
    rw [hz _ (by omega), mul_zero]
  have hf : Summable f := summable_of_ne_finset_zero (s := Finset.range M) hf0
  let q : ℕ × ℕ ≃ ℕ := Equiv.ofBijective _ bijective_two_pow_mul_odd
  have hq : ∀ m j : ℕ, f (q (m, j)) = (1 / (2 * m + 1 : ℂ)) * ((1 / 2 ^ j : ℂ) *
      oscK lam S e (fun x => g ((2 * m + 1 : ℕ) * x)) (2 ^ j) ((2 * m + 1 : ℕ) * ξ)) := by
    intro m j
    have h1 : q (m, j) + 1 = 2 ^ j * (2 * m + 1) := by
      have p1 : 0 < 2 ^ j * (2 * m + 1) := by positivity
      change 2 ^ j * (2 * m + 1) - 1 + 1 = _
      omega
    have h2 : ((q (m, j) : ℕ) : ℂ) + 1 = 2 ^ j * (2 * m + 1) := by exact_mod_cast h1
    simp only [f]
    rw [h1, h2, oscK_mul he g _ (l := 2 * m + 1) ⟨m, rfl⟩, ← mul_assoc]
    congr 1
    field_simp
  have hfq : Summable fun p : ℕ × ℕ => f (q p) := (Equiv.summable_iff q).2 hf
  calc ∑' k, f k = ∑' p, f (q p) := (Equiv.tsum_eq q f).symm
    _ = ∑' m, ∑' j, f (q (m, j)) := hfq.tsum_prod
    _ = ∑' m : ℕ, (1 / (2 * m + 1 : ℂ)) * dyadSum lam S e (fun x => g ((2 * m + 1 : ℕ) * x))
          ((2 * m + 1 : ℕ) * ξ) := by
        refine tsum_congr fun m => ?_
        simp_rw [hq, tsum_mul_left]
        rfl
    _ = _ := by
        refine tsum_eq_sum fun m hm => ?_
        rw [Finset.mem_range, not_lt] at hm
        have : ∀ j : ℕ, oscK lam S e (fun x => g ((2 * m + 1 : ℕ) * x)) (2 ^ j)
            ((2 * m + 1 : ℕ) * ξ) = 0 := fun j => by
          rw [← oscK_mul he g _ (l := 2 * m + 1) ⟨m, rfl⟩]
          refine hz _ (hm.trans ?_)
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          nlinarith
        simp only [dyadSum, this, mul_zero, tsum_zero]

/-- Admissible functions `g`: Borel, bounded, zero outside a compact subset of `(0,∞)`. -/
def IsAdmG (g : ℝ → ℂ) : Prop :=
  Measurable g ∧ (∃ C, ∀ x, ‖g x‖ ≤ C) ∧ ∃ a > 0, ∃ b, ∀ x, x ∉ Icc a b → g x = 0

theorem IsAdmG.comp_mul {g : ℝ → ℂ} (hg : IsAdmG g) {l : ℝ} (hl : 0 < l) :
    IsAdmG fun x => g (l * x) := by
  obtain ⟨h1, ⟨C, hC⟩, a, ha, b, hb⟩ := hg
  refine ⟨h1.comp (measurable_const_mul l), ⟨C, fun x => hC _⟩, a / l, div_pos ha hl, b / l,
    fun x hx => hb _ fun h => hx ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hl, mul_comm]; exact h.1
  · rw [le_div_iff₀ hl, mul_comm]; exact h.2

/-- Step 1 of Theorem 9.1(b): the part of the powers of two tends to zero.  Induction on `n`, for
all `g` that vanish on `[3^n s₀, ∞)`. -/
theorem tendsto_dyadSum (he : ∀ z, e z = 1 ∨ e z = -1) (hs : 0 < s₀)
    (hS : ∀ᵐ z ∂lam, s₀ ≤ S z)
    (hN : ∀ g, IsAdmG g → Tendsto (fun ξ : ℝ => ∑' k : ℕ, (1 / (k + 1 : ℂ)) *
      oscK lam S e g (k + 1) ξ) atTop (𝓝 0)) {g : ℝ → ℂ} (hg : IsAdmG g) :
    Tendsto (dyadSum lam S e g) atTop (𝓝 0) := by
  have key : ∀ n : ℕ, ∀ g, IsAdmG g → (∀ x, 3 ^ n * s₀ ≤ x → g x = 0) →
      Tendsto (dyadSum lam S e g) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero =>
      intro g _ hg0
      have : dyadSum lam S e g = fun _ => 0 := by
        funext ξ
        have : ∀ j : ℕ, oscK lam S e g (2 ^ j) ξ = 0 := fun j => by
          refine oscK_eq_zero hS (fun x hx => hg0 x (le_trans ?_ hx)) ξ
          rw [pow_zero]
          refine mul_le_mul_of_nonneg_right ?_ hs.le
          exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ j)
        simp [dyadSum, this]
      rw [this]
      exact tendsto_const_nhds
    | succ n ih =>
      intro g hg hg0
      obtain ⟨-, -, a, -, b, hb⟩ := id hg
      obtain ⟨M, hM⟩ := exists_nat_gt (b / s₀)
      rw [div_lt_iff₀ hs] at hM
      have hM' : b < (M + 1 : ℕ) * s₀ := by push_cast; nlinarith
      have h1 : ∀ ξ, dyadSum lam S e g ξ = ∑' k : ℕ, (1 / (k + 1 : ℂ)) *
          oscK lam S e g (k + 1) ξ - ∑ m ∈ Finset.range M, (1 / (2 * (m + 1 : ℕ) + 1 : ℂ)) *
            dyadSum lam S e (fun x => g ((2 * (m + 1) + 1 : ℕ) * x))
              ((2 * (m + 1) + 1 : ℕ) * ξ) := by
        intro ξ
        rw [tsum_oscK_eq he hs hS (b := b) (fun x hx => hb x fun h => absurd h.2 (not_le.2 hx)) hM',
          Finset.sum_range_succ']
        simp
      rw [funext h1, ← sub_zero (0 : ℂ)]
      refine (hN g hg).sub ?_
      have h0 : ∑ _m ∈ Finset.range M, (0 : ℂ) = 0 := Finset.sum_const_zero
      refine h0 ▸ tendsto_finsetSum _ fun m _ => ?_
      have hl : (0 : ℝ) < (2 * (m + 1) + 1 : ℕ) := by positivity
      have h3 : (3 : ℝ) ≤ (2 * (m + 1) + 1 : ℕ) := by push_cast; linarith [m.cast_nonneg (α := ℝ)]
      have h2 := ih _ (hg.comp_mul hl) fun x hx => hg0 _ (by
        have : 0 ≤ 3 ^ n * s₀ := by positivity
        rw [pow_succ]; nlinarith)
      simpa using (h2.comp (tendsto_id.const_mul_atTop hl)).const_mul
        (1 / (2 * (m + 1 : ℕ) + 1 : ℂ))
  obtain ⟨-, -, a, -, b, hb⟩ := id hg
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b / s₀) (by norm_num : (1 : ℝ) < 3)
  rw [div_lt_iff₀ hs] at hn
  exact key n g hg fun x hx => hb x fun h => absurd h.2 (not_le.2 (hn.trans_le hx))

/-! ### Two abstract tools -/

/-- Weak limits along an ultrafilter exist: no diagonal sequence and no separability. -/
theorem exists_weak_ulimit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : Type*} (U : Ultrafilter T) (E : T → H) (C : ℝ) (hE : ∀ x, ‖E x‖ ≤ C) :
    ∃ F : H, ∀ v, Tendsto (fun x => ⟪E x, v⟫_ℂ) U (𝓝 ⟪F, v⟫_ℂ) := by
  let D : T → WeakDual ℂ H := fun x => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (E x))
  have hK := WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) C
  have hmem : ((U.map D : Ultrafilter _) : Filter (WeakDual ℂ H)) ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) C) := by
    rw [le_principal_iff]
    refine Filter.mem_map.2 (Filter.univ_mem' fun x => ?_)
    simp only [D, Set.mem_preimage, mem_closedBall_zero_iff]
    simpa using hE x
  obtain ⟨F, -, hF⟩ := hK.ultrafilter_le_nhds _ hmem
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual F), fun v => ?_⟩
  have h1 : Tendsto (fun x => D x v) U (𝓝 (F v)) :=
    ((WeakDual.continuous_eval continuous_id v).tendsto F).comp hF
  simpa [D] using h1

/-- The chain argument.  If `x i ≥ 0` vanishes for small `i`, tends to zero for `i → ∞`, and
`∑_{j ≥ 1} 2^{-j} x (i - j) ≤ x i`, then `x = 0`: the sums `∑_{j ≥ 0} 2^{-j} x (i - j)` do not
decrease, and they are at most `2 x (i + 1)`. -/
theorem chain_zero (x : ℤ → ℝ) (hx : ∀ i, 0 ≤ x i) (N : ℤ) (h0 : ∀ i < N, x i = 0)
    (hrec : ∀ i, ∑ j ∈ Finset.range (i - N).toNat, (1 / 2 : ℝ) ^ (j + 1) * x (i - (j + 1)) ≤ x i)
    (hlim : Tendsto x atTop (𝓝 0)) : ∀ i, x i = 0 := by
  let U : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j * x (N + n - j)
  have hU : ∀ n, U (n + 1) = x (N + (n + 1 : ℕ)) + U n / 2 := by
    intro n
    simp only [U]
    rw [Finset.sum_range_succ', add_comm, Finset.sum_div]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      have : N + ((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = N + n - j := by push_cast; ring
      rw [this]; ring
  have hr : ∀ n : ℕ, U n / 2 ≤ x (N + (n + 1 : ℕ)) := by
    intro n
    have := hrec (N + (n + 1 : ℕ))
    have h1 : (N + ((n + 1 : ℕ) : ℤ) - N).toNat = n + 1 := by omega
    rw [h1] at this
    refine le_trans (le_of_eq ?_) this
    simp only [U]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : N + ((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1) = N + n - j := by push_cast; ring
    rw [this]; ring
  have hmono : Monotone U :=
    monotone_nat_of_le_succ fun n => by have := hU n; have := hr n; linarith
  have hUn : ∀ n, 0 ≤ U n := fun n =>
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hx _)
  have hle : ∀ n, U n ≤ 2 * x (N + (n + 1 : ℕ)) := fun n => by have := hr n; linarith
  have hz : ∀ n, U n = 0 := by
    intro n
    refine le_antisymm ?_ (hUn n)
    have ht : Tendsto (fun m : ℕ => 2 * x (N + (m + 1 : ℕ))) atTop (𝓝 (2 * 0)) := by
      refine (hlim.comp ?_).const_mul 2
      exact tendsto_atTop_add_const_left _ _
        ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at ht
    exact ge_of_tendsto ht (eventually_atTop.2 ⟨n, fun m hm => (hmono hm).trans (hle m)⟩)
  intro i
  rcases lt_or_ge i N with h | h
  · exact h0 i h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = N + n := ⟨(i - N).toNat, by omega⟩
    have h1 : x (N + n) ≤ U n := by
      have := Finset.single_le_sum (f := fun j : ℕ => (1 / 2 : ℝ) ^ j * x (N + n - j))
        (fun j _ => mul_nonneg (by positivity) (hx _)) (Finset.mem_range.2 (Nat.succ_pos n))
      simpa [U] using this
    exact le_antisymm (h1.trans (hz n).le) (hx _)

/-! ### The functions `e^{iξS}` in `L²(λ)` and their weak limits -/

/-- The scalar product in `L²` of the classes of two functions. -/
theorem inner_toLp_eq {f₁ f₂ : Om → ℂ} (h₁ : MemLp f₁ 2 lam) (h₂ : MemLp f₂ 2 lam) :
    ⟪h₁.toLp, h₂.toLp⟫_ℂ = ∫ z, f₂ z * conj (f₁ z) ∂lam := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z e1 e2
  rw [e1, e2, RCLike.inner_apply]

theorem inner_coe_toLp_eq (F : Lp ℂ 2 lam) {f : Om → ℂ} (h : MemLp f 2 lam) :
    ⟪F, h.toLp⟫_ℂ = ∫ z, f z * conj (F z) ∂lam := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with z e2
  rw [e2, RCLike.inner_apply]

/-- A function `m` with `|m| ≤ 1` maps `L²` into `L²`. -/
theorem memLp_ofReal_mul {m : Om → ℝ} (hm : Measurable m) (hm1 : ∀ z, |m z| ≤ 1) {f : Om → ℂ}
    (hf : MemLp f 2 lam) : MemLp (fun z => (m z : ℂ) * f z) 2 lam := by
  refine hf.of_le ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm1 z)

variable [IsFiniteMeasure lam]

/-- The weak limit `F` of `e^{irξS}` along `U`, multiplied by a bounded function: first `ξ₁`, then
`ξ₂` tends to infinity in `∫ m e^{-ir(ξ₁ - ξ₂)S} dλ`. -/
theorem tendsto_double_limit (hS : Measurable S) {U : Ultrafilter ℝ} {r : ℝ} {F : Lp ℂ 2 lam}
    (hF : ∀ v, Tendsto (fun ξ : ℝ => ⟪(memLp_osc lam hS.aemeasurable (r * ξ)).toLp, v⟫_ℂ) U
      (𝓝 ⟪F, v⟫_ℂ)) {m : Om → ℝ} (hm : Measurable m) (hm1 : ∀ z, |m z| ≤ 1) :
    ∃ B : ℝ → ℂ, (∀ ξ₂ : ℝ, Tendsto (fun ξ₁ : ℝ =>
        ∫ z, (m z : ℂ) * cexp (-(I * (r * (ξ₁ - ξ₂) : ℝ) * S z)) ∂lam) U (𝓝 (B ξ₂))) ∧
      Tendsto B U (𝓝 ((∫ z, m z * ‖F z‖ ^ 2 ∂lam : ℝ) : ℂ)) := by
  have hE := fun ξ : ℝ => memLp_osc lam hS.aemeasurable ξ
  have hFm : MemLp F 2 lam := Lp.memLp F
  refine ⟨fun ξ₂ => ⟪F, (memLp_ofReal_mul hm hm1 (hE (r * ξ₂))).toLp⟫_ℂ, fun ξ₂ => ?_, ?_⟩
  · refine (hF _).congr fun ξ₁ => ?_
    rw [inner_toLp_eq]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [conj_osc, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · have h1 := (Complex.continuous_conj.tendsto _).comp
      (hF (memLp_ofReal_mul hm hm1 hFm).toLp)
    have e1 : conj ⟪F, (memLp_ofReal_mul hm hm1 hFm).toLp⟫_ℂ =
        ((∫ z, m z * ‖F z‖ ^ 2 ∂lam : ℝ) : ℂ) := by
      rw [inner_coe_toLp_eq, ← integral_conj, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← ofReal_mul, conj_ofReal]
    rw [e1] at h1
    refine h1.congr fun ξ₂ => ?_
    simp only [Function.comp]
    rw [inner_toLp_eq, inner_coe_toLp_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [map_mul, conj_conj, conj_ofReal]
    ring

/-- A relation between finitely many oscillating integrals in the limit gives a relation between
the squares of the weak limits. -/
theorem sum_weak_eq_zero (hS : Measurable S) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    {F : ℝ → Lp ℂ 2 lam} (hF : ∀ r v, Tendsto (fun ξ : ℝ =>
      ⟪(memLp_osc lam hS.aemeasurable (r * ξ)).toLp, v⟫_ℂ) U (𝓝 ⟪F r, v⟫_ℂ))
    {ι : Type*} (J : Finset ι) (c : ι → ℂ) (r : ι → ℝ) {m : ι → Om → ℝ}
    (hm : ∀ j, Measurable (m j)) (hm1 : ∀ j z, |m j z| ≤ 1)
    (h : Tendsto (fun ξ : ℝ => ∑ j ∈ J, c j *
      ∫ z, (m j z : ℂ) * cexp (-(I * (r j * ξ : ℝ) * S z)) ∂lam) atTop (𝓝 0)) :
    ∑ j ∈ J, c j * ((∫ z, m j z * ‖F (r j) z‖ ^ 2 ∂lam : ℝ) : ℂ) = 0 := by
  choose B hB1 hB2 using fun j => tendsto_double_limit hS (hF (r j)) (hm j) (hm1 j)
  have h1 : ∀ ξ₂, ∑ j ∈ J, c j * B j ξ₂ = 0 := fun ξ₂ => by
    refine tendsto_nhds_unique (tendsto_finsetSum J fun j _ => (hB1 j ξ₂).const_mul (c j)) ?_
    exact (h.comp (tendsto_atTop_add_const_right atTop (-ξ₂) tendsto_id)).mono_left hU
  have h2 := tendsto_finsetSum J fun j _ => (hB2 j).const_mul (c j)
  simp_rw [h1] at h2
  exact (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- The weak limit of functions of modulus one has at most the mass of the measure. -/
theorem setIntegral_weak_le (hS : Measurable S) {U : Ultrafilter ℝ} {r : ℝ} {F : Lp ℂ 2 lam}
    (hF : ∀ v, Tendsto (fun ξ : ℝ => ⟪(memLp_osc lam hS.aemeasurable (r * ξ)).toLp, v⟫_ℂ) U
      (𝓝 ⟪F, v⟫_ℂ)) {A : Set Om} (hA : MeasurableSet A) :
    ∫ z in A, ‖F z‖ ^ 2 ∂lam ≤ lam.real A := by
  have hFm : MemLp F 2 lam := Lp.memLp F
  have hi : Integrable (fun z => ‖F z‖ ^ 2) lam := hFm.integrable_norm_pow (by norm_num)
  have hgm : MemLp (A.indicator F) 2 lam := hFm.indicator hA.nullMeasurableSet
  have h1 : ⟪F, hgm.toLp⟫_ℂ = ((∫ z in A, ‖F z‖ ^ 2 ∂lam : ℝ) : ℂ) := by
    rw [inner_coe_toLp_eq, ← integral_indicator hA, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases h : z ∈ A
    · simp [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [h]
  have h2 : ∀ ξ : ℝ, ‖⟪(memLp_osc lam hS.aemeasurable (r * ξ)).toLp, hgm.toLp⟫_ℂ‖ ≤
      (∫ z in A, ‖F z‖ ^ 2 ∂lam + lam.real A) / 2 := by
    intro ξ
    rw [inner_toLp_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have e1 : (∫ z in A, ‖F z‖ ^ 2 ∂lam + lam.real A) / 2 =
        ∫ z in A, (‖F z‖ ^ 2 + 1) / 2 ∂lam := by
      rw [integral_div, integral_add hi.integrableOn (integrable_const _)]
      simp
    rw [e1, ← integral_indicator hA]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
      (((hi.add (integrable_const 1)).div_const 2).indicator hA)
      (Eventually.of_forall fun z => ?_)
    simp only [norm_mul, conj_osc, norm_osc_neg, mul_one]
    by_cases h : z ∈ A
    · simp only [h, indicator_of_mem]
      nlinarith [sq_nonneg (‖F z‖ - 1)]
    · simp [h]
  have h3 := le_of_tendsto (hF hgm.toLp).norm (Eventually.of_forall h2)
  rw [h1, norm_real, Real.norm_eq_abs] at h3
  have := le_abs_self (∫ z in A, ‖F z‖ ^ 2 ∂lam)
  linarith

/-! ### The chain of the shells `2^i c ≤ S < 2^{i+1} c` -/

theorem tendsto_measureReal_le (hS : Measurable S) :
    Tendsto (fun t : ℝ => lam.real (S ⁻¹' Ici t)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := lam) (s := fun t : ℝ => S ⁻¹' Ici t)
    (fun t => (hS measurableSet_Ici).nullMeasurableSet)
    (fun a b hab => preimage_mono (Ici_subset_Ici.2 hab)) ⟨0, measure_ne_top _ _⟩
  have h0 : ⋂ t : ℝ, S ⁻¹' Ici t = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have := mem_iInter.1 hz (S z + 1)
    simp only [mem_preimage, mem_Ici] at this
    linarith
  rw [h0, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Step 4 of Theorem 9.1(b): the weak limit `F 1` of `e^{iξS}` vanishes on `{c ≤ S < 2c}`. -/
theorem setIntegral_weak_eq_zero (hS : Measurable S) (he : ∀ z, e z = 1 ∨ e z = -1)
    (hem : Measurable e) (hSs : ∀ᵐ z ∂lam, s₀ ≤ S z)
    (hD : ∀ g, IsAdmG g → Tendsto (dyadSum lam S e g) atTop (𝓝 0))
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    {F : ℝ → Lp ℂ 2 lam} (hF : ∀ r v, Tendsto (fun ξ : ℝ =>
      ⟪(memLp_osc lam hS.aemeasurable (r * ξ)).toLp, v⟫_ℂ) U (𝓝 ⟪F r, v⟫_ℂ))
    {c : ℝ} (hc : 0 < c) {N : ℤ} (hNc : (2 : ℝ) ^ N * c ≤ s₀) :
    ∫ z in S ⁻¹' Ico c (2 * c), ‖F 1 z‖ ^ 2 ∂lam = 0 := by
  let A : ℤ → Set Om := fun i => S ⁻¹' Ico ((2 : ℝ) ^ i * c) ((2 : ℝ) ^ (i + 1) * c)
  have hA : ∀ i, MeasurableSet (A i) := fun i => hS measurableSet_Ico
  let x : ℤ → ℝ := fun i => ∫ z in A i, ‖F ((2 : ℝ) ^ (-i)) z‖ ^ 2 ∂lam
  have hx : ∀ i, 0 ≤ x i := fun i => integral_nonneg fun z => by positivity
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hx0 : ∀ i < N, x i = 0 := by
    intro i hi
    have : lam (A i) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hSs)
      have h1 : (2 : ℝ) ^ (i + 1) * c ≤ 2 ^ N * c :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ h2.le (by omega)) hc.le
      exact not_le.2 (hz.2.trans_le (h1.trans hNc))
    exact setIntegral_measure_zero _ this
  have hxl : Tendsto x atTop (𝓝 0) := by
    have hp : Tendsto (fun i : ℤ => (2 : ℝ) ^ i * c) atTop atTop := by
      refine Tendsto.atTop_mul_const hc ?_
      refine tendsto_atTop_atTop.2 fun b => ?_
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b h2
      refine ⟨n, fun i hi => hn.le.trans ?_⟩
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ h2.le hi
    refine squeeze_zero hx (fun i => ?_) ((tendsto_measureReal_le (lam := lam) hS).comp hp)
    exact (setIntegral_weak_le hS (hF _) (hA i)).trans
      (measureReal_mono (preimage_mono fun t ht => ht.1))
  have hrec : ∀ i, ∑ j ∈ Finset.range (i - N).toNat,
      (1 / 2 : ℝ) ^ (j + 1) * x (i - (j + 1)) ≤ x i := by
    intro i
    let g : ℝ → ℂ :=
      (Ico ((2 : ℝ) ^ i * c) ((2 : ℝ) ^ (i + 1) * c)).indicator fun _ => (1 : ℂ)
    have hg : IsAdmG g := by
      refine ⟨measurable_const.indicator measurableSet_Ico, ⟨1, fun t => ?_⟩,
        (2 : ℝ) ^ i * c, by positivity, (2 : ℝ) ^ (i + 1) * c, fun t ht => ?_⟩
      · exact (norm_indicator_le_norm_self _ _).trans (by simp)
      · exact indicator_of_notMem (fun h => ht (Ico_subset_Icc_self h)) _
    let m : ℕ → Om → ℝ := fun j z => e z ^ 2 ^ j * (A (i - j)).indicator (fun _ => 1) z
    have hgA : ∀ (j : ℕ) z, g ((2 ^ j : ℕ) * S z) =
        (((A (i - j)).indicator (fun _ => 1) z : ℝ) : ℂ) := by
      intro j z
      have p1 : (0 : ℝ) < 2 ^ j := by positivity
      have e1 : (2 : ℝ) ^ i = 2 ^ j * 2 ^ (i - j) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring
      have e2 : (2 : ℝ) ^ (i + 1) = 2 ^ j * 2 ^ (i - j + 1) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring
      have : ((2 ^ j : ℕ) * S z ∈ Ico ((2 : ℝ) ^ i * c) ((2 : ℝ) ^ (i + 1) * c)) ↔
          z ∈ A (i - j) := by
        simp only [A, mem_preimage, mem_Ico]
        rw [e1, e2, mul_assoc, mul_assoc]
        push_cast
        rw [mul_le_mul_iff_right₀ p1, mul_lt_mul_iff_right₀ p1]
      by_cases h : z ∈ A (i - j)
      · simp only [g, indicator_of_mem (this.2 h), indicator_of_mem h, ofReal_one]
      · simp only [g, indicator_of_notMem (mt this.1 h), indicator_of_notMem h, ofReal_zero]
    have hm : ∀ j, Measurable (m j) := fun j =>
      (hem.pow_const _).mul (measurable_const.indicator (hA _))
    have hea : ∀ z, |e z| = 1 := fun z => by rcases he z with h | h <;> simp [h]
    have hm1 : ∀ j z, |m j z| ≤ 1 := fun j z => by
      simp only [m, abs_mul, abs_pow, hea, one_pow, one_mul]
      by_cases h : z ∈ A (i - j) <;> simp [h]
    have hsum : ∀ ξ, dyadSum lam S e g ξ =
        ∑ j ∈ Finset.range ((i - N).toNat + 1), (1 / 2 ^ j : ℂ) * oscK lam S e g (2 ^ j) ξ := by
      intro ξ
      refine tsum_eq_sum fun j hj => ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [oscK_eq_zero hSs (fun t ht => ?_), mul_zero]
      refine indicator_of_notMem (fun h : t ∈ Ico _ _ => absurd h.2 (not_lt.2 (le_trans ?_ ht))) _
      calc (2 : ℝ) ^ (i + 1) * c ≤ 2 ^ ((j : ℤ) + N) * c :=
            mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ h2.le (by omega)) hc.le
        _ = 2 ^ j * (2 ^ N * c) := by rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
        _ ≤ (2 ^ j : ℕ) * s₀ := by
            push_cast
            exact mul_le_mul_of_nonneg_left hNc (by positivity)
    have hrel := sum_weak_eq_zero hS hU hF (Finset.range ((i - N).toNat + 1))
      (fun j => (1 / 2 ^ j : ℂ)) (fun j => (2 : ℝ) ^ ((j : ℤ) - i)) hm hm1 (by
        have h1 := (hD g hg).comp
          (tendsto_id.const_mul_atTop (zpow_pos (zero_lt_two (α := ℝ)) (-i)))
        refine h1.congr fun ξ => ?_
        simp only [Function.comp, id]
        rw [hsum]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [hgA]
        simp only [m]
        have e1 : (2 : ℝ) ^ ((j : ℤ) - i) = 2 ^ j * 2 ^ (-i) := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; rfl
        rw [e1]
        push_cast
        ring_nf)
    have hrel' : ∑ j ∈ Finset.range ((i - N).toNat + 1), (1 / 2 ^ j : ℝ) *
        ∫ z, m j z * ‖F ((2 : ℝ) ^ ((j : ℤ) - i)) z‖ ^ 2 ∂lam = 0 := by
      rw [← ofReal_eq_zero, ofReal_sum, ← hrel]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ofReal_mul]
      norm_num
    rw [Finset.sum_range_succ'] at hrel'
    have e1 : ∀ j : ℕ, ∫ z, m (j + 1) z * ‖F ((2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - i)) z‖ ^ 2 ∂lam =
        x (i - (j + 1)) := by
      intro j
      simp only [x]
      rw [← integral_indicator (hA _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have h3 : e z ^ 2 ^ (j + 1) = 1 := by
        rcases he z with h | h
        · simp [h]
        · rw [h, pow_succ', pow_mul]; simp
      have h4 : ((j + 1 : ℕ) : ℤ) - i = -(i - (j + 1)) := by push_cast; ring
      simp only [m, h3, h4, one_mul]
      push_cast
      by_cases h : z ∈ A (i - (j + 1)) <;> simp [h]
    have e2 : -(∫ z, m 0 z * ‖F ((2 : ℝ) ^ (((0 : ℕ) : ℤ) - i)) z‖ ^ 2 ∂lam) ≤ x i := by
      simp only [x]
      rw [← integral_neg, ← integral_indicator (hA _)]
      have hi : Integrable (fun z => ‖F ((2 : ℝ) ^ (-i)) z‖ ^ 2) lam :=
        (Lp.memLp _).integrable_norm_pow (by norm_num)
      have h4 : ((0 : ℕ) : ℤ) - i = -i := by simp
      rw [h4]
      refine integral_mono (hi.bdd_mul (c := 1) (hm 0).aestronglyMeasurable
        (Eventually.of_forall fun z => hm1 0 z)).neg (hi.indicator (hA i)) fun z => ?_
      simp only [m, pow_zero, pow_one, Nat.cast_zero, sub_zero]
      by_cases h : z ∈ A i
      · have := (abs_le.1 (hea z).le).1
        simp only [h, indicator_of_mem, mul_one]
        nlinarith [sq_nonneg ‖F ((2 : ℝ) ^ (-i)) z‖]
      · simp [h]
    have e3 : ∑ j ∈ Finset.range (i - N).toNat, (1 / 2 : ℝ) ^ (j + 1) * x (i - (j + 1)) =
        ∑ j ∈ Finset.range (i - N).toNat, (1 / 2 ^ (j + 1) : ℝ) *
          ∫ z, m (j + 1) z * ‖F ((2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - i)) z‖ ^ 2 ∂lam :=
      Finset.sum_congr rfl fun j _ => by rw [e1, one_div_pow]
    rw [pow_zero, div_one, one_mul, add_eq_zero_iff_eq_neg] at hrel'
    rw [e3, hrel']
    exact e2
  have h1 := chain_zero x hx N hx0 hrec hxl 0
  simpa [x, A] using h1

/-- Theorem 9.1(b) for the finite measure `λ`: if all the sums over `k` tend to zero, then `S` has a
Rajchman distribution under `λ`. -/
theorem tendsto_osc_of_sums (hS : Measurable S) (he : ∀ z, e z = 1 ∨ e z = -1)
    (hem : Measurable e) (hs : 0 < s₀) (hSs : ∀ᵐ z ∂lam, s₀ ≤ S z)
    (hN : ∀ g, IsAdmG g → Tendsto (fun ξ : ℝ => ∑' k : ℕ, (1 / (k + 1 : ℂ)) *
      oscK lam S e g (k + 1) ξ) atTop (𝓝 0)) :
    Tendsto (fun ξ : ℝ => ∫ z, cexp (-(I * ξ * S z)) ∂lam) atTop (𝓝 0) := by
  have hD : ∀ g, IsAdmG g → Tendsto (dyadSum lam S e g) atTop (𝓝 0) :=
    fun g hg => tendsto_dyadSum he hs hSs hN hg
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hbd : ∀ t : ℝ, ‖(memLp_osc lam hS.aemeasurable t).toLp‖ ≤
      ENNReal.toReal (lam Set.univ ^ (1 / 2 : ℝ)) := by
    intro t
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (by simp) ?_
    exact (eLpNorm_le_of_ae_bound (C := 1) (memLp_osc lam hS.aemeasurable t).aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_osc t _).le)).trans (by simp)
  choose F hF using fun r : ℝ => exists_weak_ulimit U
    (fun ξ : ℝ => (memLp_osc lam hS.aemeasurable (r * ξ)).toLp) _ fun ξ => hbd (r * ξ)
  have hz : ∀ n : ℕ, ∀ᵐ z ∂lam, z ∈ S ⁻¹' Ico (2 ^ n * s₀) (2 * (2 ^ n * s₀)) → F 1 z = 0 := by
    intro n
    have h1 := setIntegral_weak_eq_zero hS he hem hSs hD hU hF
      (c := 2 ^ n * s₀) (by positivity) (N := -n) (by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)])
    have hi : Integrable (fun z => ‖F 1 z‖ ^ 2) lam :=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
      hi.integrableOn] at h1
    filter_upwards [(ae_restrict_iff' (hS measurableSet_Ico)).1 h1] with z h2 h3
    simpa using h2 h3
  have hF0 : ∀ᵐ z ∂lam, F 1 z = 0 := by
    filter_upwards [ae_all_iff.2 hz, hSs] with z h1 h2
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hs).2 h2) one_lt_two
    rw [le_div_iff₀ hs] at hn1
    rw [div_lt_iff₀ hs, pow_succ', mul_assoc] at hn2
    exact h1 n ⟨hn1, hn2⟩
  have h1m : MemLp (fun _ : Om => (1 : ℂ)) 2 lam := memLp_const 1
  have h3 := hF 1 h1m.toLp
  have h4 : ⟪F 1, h1m.toLp⟫_ℂ = 0 := by
    rw [inner_coe_toLp_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF0] with z h
    simp [h]
  rw [h4] at h3
  refine h3.congr fun ξ => ?_
  rw [inner_toLp_eq]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [conj_osc, one_mul, one_mul]

/-! ### The theorem -/

/-- X06, Theorem 9.1(b), abstract.  If for some direction `ψ > 0` the sums
`∑_{k ≥ 1} k⁻¹ ∫ (-1)^{kμ} g(kS) e^{-ikξS} ω ψ dκ` tend to zero for all bounded Borel functions `g`
with compact support in `(0,∞)`, then `∫ ω² e^{iξS} dκ → 0`. -/
theorem rajchman_of_gap {Om : Type*} [MeasurableSpace Om] {κ : Measure Om} [SFinite κ]
    {om S mu ψ : Om → ℝ} {s₀ : ℝ}
    (h : PhaseData κ om S mu s₀) (hψ : MemLp ψ 2 κ) (hψm : Measurable ψ)
    (hψ0 : ∀ᵐ z ∂κ, 0 < ψ z) (hN : ∀ g : ℝ → ℂ, Measurable g → (∃ C, ∀ x, ‖g x‖ ≤ C) →
      (∃ a > 0, ∃ b, ∀ x, x ∉ Icc a b → g x = 0) → Tendsto (Ng κ om S mu ψ g) atTop (𝓝 0)) :
    Tendsto (fun ξ : ℝ => ∫ z, (om z ^ 2 : ℂ) * cexp (I * ξ * S z) ∂κ) atTop (𝓝 0) := by
  let w : Om → ℝ≥0 := fun z => (om z * ψ z).toNNReal
  have hwm : Measurable w := (h.om_meas.mul hψm).real_toNNReal
  have hom : MemLp om 2 κ := (memLp_two_iff_integrable_sq h.om_meas.aestronglyMeasurable).2 h.om_sq
  have hint : Integrable (fun z => om z * ψ z) κ := hom.integrable_mul hψ
  have hfin : IsFiniteMeasure (κ.withDensity fun z => w z) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  have hw : ∀ᵐ z ∂κ, (w z : ℝ) = om z * ψ z := by
    filter_upwards [h.om_pos, hψ0] with z h1 h2
    exact Real.coe_toNNReal _ (mul_pos h1 h2).le
  have hac : κ.withDensity (fun z => w z) ≪ κ := withDensity_absolutelyContinuous _ _
  have hI : ∀ G : Om → ℂ, ∫ z, G z ∂κ.withDensity (fun z => w z) =
      ∫ z, (om z * ψ z : ℂ) * G z ∂κ := fun G => by
    rw [integral_withDensity_eq_integral_smul hwm]
    refine integral_congr_ae ?_
    filter_upwards [hw] with z hz
    rw [NNReal.smul_def, hz, Complex.real_smul, ofReal_mul]
  let e : Om → ℝ := fun z => if mu z = 1 then -1 else 1
  have he : ∀ z, e z = 1 ∨ e z = -1 := fun z => by
    by_cases h1 : mu z = 1 <;> simp [e, h1]
  have hem : Measurable e :=
    Measurable.ite (h.mu_meas (measurableSet_singleton 1)) measurable_const measurable_const
  have hlam := tendsto_osc_of_sums (lam := κ.withDensity fun z => w z) h.S_meas he hem h.s₀_pos
    (hac.ae_le h.S_ge) fun g hg => (hN g hg.1 hg.2.1 hg.2.2).congr fun ξ => by
      refine tsum_congr fun k => ?_
      congr 1
      rw [oscK, hI]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have h1 : (e z : ℂ) ^ (k + 1) = (-1) ^ ((k + 1) * (if mu z = 1 then 1 else 0)) := by
        by_cases h1 : mu z = 1 <;> simp [e, h1]
      simp only
      rw [h1]
      push_cast
      ring
  have hb : Integrable (fun z => (om z / ψ z : ℂ)) (κ.withDensity fun z => w z) := by
    rw [integrable_withDensity_iff_integrable_smul hwm]
    have h5 : Integrable (fun z => ((om z ^ 2 : ℝ) : ℂ)) κ := h.om_sq.ofReal
    refine h5.congr ?_
    filter_upwards [hw, hψ0] with z hz h1
    have : (ψ z : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
    rw [NNReal.smul_def, hz, Complex.real_smul]
    push_cast
    field_simp
  refine (raj_L1 _ h.S_meas.aemeasurable ((tendsto_osc_one_neg_iff _ S atTop).1 hlam) hb).congr
    fun ξ => ?_
  rw [hI]
  refine integral_congr_ae ?_
  filter_upwards [hψ0] with z h1
  have : (ψ z : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  field_simp

end NextOrder.Ex
