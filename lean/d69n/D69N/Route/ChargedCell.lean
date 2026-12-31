/-
D69N formalization, the route to `WitnessHartree`: node M1, the charged cell.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.BranchInequalityAuxMean
public import D69N.Route.CoreEnergy

/-!
# Node M1: a charged cell

Let `Y` be a set of `Z` protons with charge margins `c > 0` on the window `[lo, hi]`.  For `k ≠ Z`
electrons in the ball `B(0, b)` the energy exceeds `E_Y(Z)` by half the margin and by a reserve
`τ [(1+k)²/b + (1+k)]` (`M1_ChargedCell_holds`).

## Method

For `f ∈ C_c^∞` antisymmetric with electrons in `B(0, b)`:

1. `form_Y(f) ≥ E_Y(k) ‖f‖² ≥ (E_Y(Z) + c |k-Z| - t (k-Z)) ‖f‖²` (node A1 and the margin);
2. `form_Y(f) ≥ (-k Z²/2 + k (k-1)/(4b)) ‖f‖²` (`M1.formOn_ge_of_ball`): each electron costs at most
   `Z²/2` (completion of the square), and two electrons in the ball are at distance at most `2b`.

Take `1 - ε` times the first and `ε` times the second bound.  Since `1 + k ≤ (Z+2) |k-Z|`, the loss
of order `ε` is at most a quarter of the margin; the term `ε k (k-1)/(4b)` pays `τ (1+k)²/b` up to
terms linear in `1 + k` (`M1.reserve`).  This works for `b₀ = 1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace M1

variable {k : ℕ}

/-! ## The electron repulsion in a ball -/

/-- There are `k (k-1)/2` pairs of electrons. -/
theorem sum_pairs_const (k : ℕ) (a : ℝ) :
    ∑ i : Fin k, ∑ j with i < j, a = (k : ℝ) * (k - 1) / 2 * a := by
  have h : ∀ i : Fin k, ∑ j with i ≠ j, a = ((k : ℝ) - 1) * a := fun i => by
    have h1 : ∑ j with i ≠ j, a = ∑ _j : Fin k, a - a := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.filter_ne]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [sum_lt_eq_sum_ne_div_two (fun _ _ => a) fun _ _ => rfl, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The repulsion of `k` distinct electrons in a ball of radius `b` is at least `k (k-1)/(4b)`. -/
theorem repulsion_ge {b : ℝ} {x : Pos k} (hx : ∀ j, x j ∈ Metric.closedBall (0 : E3) b)
    (hinj : Function.Injective x) :
    (k : ℝ) * (k - 1) / (4 * b) ≤ ∑ j, ∑ l with j < l, 1 / ‖x j - x l‖ := by
  calc (k : ℝ) * (k - 1) / (4 * b) = ∑ j : Fin k, ∑ l with j < l, 1 / (2 * b) := by
        rw [sum_pairs_const]
        ring
    _ ≤ ∑ j, ∑ l with j < l, 1 / ‖x j - x l‖ := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l hl => ?_
        have hjl : x j ≠ x l := hinj.ne (Finset.mem_filter.1 hl).2.ne
        refine one_div_le_one_div_of_le (norm_pos_iff.2 (sub_ne_zero.2 hjl)) ?_
        have h1 := mem_closedBall_zero_iff.1 (hx j)
        have h2 := mem_closedBall_zero_iff.1 (hx l)
        linarith [norm_sub_le (x j) (x l)]

/-- The repulsion of the protons is nonnegative. -/
theorem nucRep_nonneg (Y : Finset E3) : 0 ≤ nucRep Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) two_pos.le

/-! ## The one-electron part -/

/-- `½ ‖∇_j f‖² - ⟨∑_{a ∈ Y} 1/|x_j - a|⟩ ≥ -½ |Y|² ‖f‖²` for every state. -/
theorem kineticOf_sub_attraction_ge (Y : Finset E3) (Φ : H1State k) (j : Fin k) :
    -((Y.card : ℝ) ^ 2 / 2) * Φ.normSq
      ≤ 1 / 2 * Φ.kineticOf j - ∑ a ∈ Y, Φ.attraction j a := by
  have h1 := neg_sq_div_mul_le one_half_pos (Y.card : ℝ) (Real.sqrt Φ.normSq)
    (Real.sqrt (Φ.kineticOf j))
  rw [Real.sq_sqrt Φ.normSq_nonneg, Real.sq_sqrt (Φ.kineticOf_nonneg j)] at h1
  have h2 : ∑ a ∈ Y, Φ.attraction j a
      ≤ (Y.card : ℝ) * (Real.sqrt Φ.normSq * Real.sqrt (Φ.kineticOf j)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul Y _ _ fun a _ => Φ.attraction_le j a
  have h3 : (4 : ℝ) * (1 / 2) = 2 := by norm_num
  rw [h3] at h1
  linarith

/-! ## The energy bound that keeps the repulsion -/

/-- **Energy of `k` electrons in a ball.**  For `f ∈ C_c^∞` antisymmetric with all electrons in the
ball `B(0, b)`: `form_Y(f) ≥ (-k |Y|²/2 + k (k-1)/(4b)) ‖f‖²`. -/
theorem formOn_ge_of_ball (Y : Finset E3) {b : ℝ} {f : Wavefn k} (hf : Smooth f)
    (ha : Antisymm f) (hs : SuppIn (Metric.closedBall 0 b) Finset.univ f) :
    (-(k * (Y.card : ℝ) ^ 2 / 2) + (k : ℝ) * (k - 1) / (4 * b)) * nSq f
      ≤ formOn Y Finset.univ f := by
  set Φ : H1State k := H1State.ofTestFunction f hf (antisymm_iff_forall_perm.1 ha) with hΦ
  have hA : M5.MInt f fun x => ∑ j, ∑ a ∈ Y, 1 / ‖x j - a‖ :=
    M5.MInt.sum _ fun j _ => M5.MInt.sum Y fun a _ => M5.mInt_inv_sub hf j a
  have hR : M5.MInt f fun x => ∑ j, ∑ l with j < l, 1 / ‖x j - x l‖ :=
    M5.MInt.sum _ fun j _ => M5.MInt.sum _ fun l hl =>
      M5.mInt_inv_pair hf (Finset.mem_filter.1 hl).2.ne
  have hC := M5.mInt_const hf ((k : ℝ) * (k - 1) / (4 * b))
  -- the potential energy: attraction and at least the repulsion in the ball
  have h1 : (k : ℝ) * (k - 1) / (4 * b) * nSq f - ∑ j, ∑ a ∈ Y, Φ.attraction j a
      ≤ mean f (coulOn Y Finset.univ) := by
    have hatt : mean f (fun x => ∑ j, ∑ a ∈ Y, 1 / ‖x j - a‖) = ∑ j, ∑ a ∈ Y, Φ.attraction j a := by
      rw [M5.mean_sum _ fun j _ => M5.MInt.sum Y fun a _ => M5.mInt_inv_sub hf j a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [M5.mean_sum _ fun a _ => M5.mInt_inv_sub hf j a]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mean, H1State.attraction, one_div_mul_eq_div]
      rfl
    rw [← hatt, ← M5.mean_const, ← M5.mean_sub hC hA]
    refine M5.mean_mono (hC.sub hA) (M5.mInt_coulOn hf Y _) ?_
    filter_upwards [M5.ae_injective k] with x hx s h0
    have h2 := repulsion_ge (fun j => hs s x h0 j (Finset.mem_univ j)) hx
    rw [coulOn]
    linarith [nucRep_nonneg Y]
  -- the kinetic energy, electron by electron
  have hkin : kinOn Finset.univ f = ∑ j, Φ.kineticOf j := Φ.kinetic_eq_sum
  have h2 : -(k * (Y.card : ℝ) ^ 2 / 2) * nSq f
      ≤ ∑ j, (1 / 2 * Φ.kineticOf j - ∑ a ∈ Y, Φ.attraction j a) := by
    calc -(k * (Y.card : ℝ) ^ 2 / 2) * nSq f
        = ∑ _j : Fin k, -((Y.card : ℝ) ^ 2 / 2) * Φ.normSq := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← nSq_state]
          change _ = (k : ℝ) * (-((Y.card : ℝ) ^ 2 / 2) * nSq f)
          ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => kineticOf_sub_attraction_ge Y Φ j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hkin] at h2
  rw [formOn]
  linarith

/-! ## The scalar inequality -/

/-- `|k - Z| ≥ 1` and `1 + k ≤ (Z + 2) |k - Z|` for natural numbers `k ≠ Z`. -/
theorem one_add_le {k Z : ℕ} (h : k ≠ Z) :
    1 ≤ |(k : ℝ) - Z| ∧ 1 + (k : ℝ) ≤ (Z + 2) * |(k : ℝ) - Z| := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases h.lt_or_gt with h | h
  · have h1 : (k : ℝ) + 1 ≤ Z := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith, by nlinarith⟩
  · have h1 : (Z : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by nlinarith⟩

/-- The reserve: `τ (K²/b + K)` with `K = 1 + k` is at most `ε k (k-1)/(4b) + c u/4`, if
`τ ≤ ε/4`, `16 τ (Z+2) ≤ c`, `b ≥ 1` and `K ≤ (Z+2) u`. -/
theorem reserve {k : ℕ} {Z τ ε c b u : ℝ} (hτ : 0 ≤ τ) (h1 : τ ≤ ε / 4)
    (h2 : 16 * (τ * (Z + 2)) ≤ c) (hb : 1 ≤ b) (hu : 0 ≤ u) (hk : 1 + (k : ℝ) ≤ (Z + 2) * u) :
    τ * ((1 + (k : ℝ)) ^ 2 / b + (1 + k)) ≤ ε * ((k : ℝ) * (k - 1) / (4 * b)) + c * u / 4 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkk : 0 ≤ (k : ℝ) * (k - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg hk0 (by linarith)
  -- `(1+k)² ≤ k (k-1) + 3 (1+k)`, divided by `b ≥ 1`
  have h3 : (1 + (k : ℝ)) ^ 2 / b ≤ (k : ℝ) * (k - 1) / b + 3 * (1 + k) := by
    have h4 : (1 + (k : ℝ)) ^ 2 / b ≤ ((k : ℝ) * (k - 1) + 3 * (1 + k)) / b :=
      div_le_div_of_nonneg_right (by nlinarith) hb0.le
    have h5 : 3 * (1 + (k : ℝ)) / b ≤ 3 * (1 + k) := div_le_self (by positivity) hb
    rw [add_div] at h4
    linarith
  have h6 : τ * ((k : ℝ) * (k - 1) / b) ≤ ε / 4 * ((k : ℝ) * (k - 1) / b) :=
    mul_le_mul_of_nonneg_right h1 (div_nonneg hkk hb0.le)
  have h7 : ε / 4 * ((k : ℝ) * (k - 1) / b) = ε * ((k : ℝ) * (k - 1) / (4 * b)) := by
    field_simp
  have h8 := mul_le_mul_of_nonneg_left h3 hτ
  have h9 := mul_le_mul_of_nonneg_left hk hτ
  have h10 := mul_le_mul_of_nonneg_right h2 hu
  nlinarith

/-- The convex combination of the two lower bounds.  `u = |k - Z|`, `A = E + c u - t (k - Z)` is the
first bound, `-k Z²/2 + R` the second one, `T` bounds the tilts. -/
theorem combine {k Z E c t T ε R r F N : ℝ} (hN : 0 ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : ε * (|E| + c + T + (Z + 2) * Z ^ 2 / 2) ≤ c / 4) (ht : |t| ≤ T)
    (hu : 1 ≤ |k - Z|) (hk : k ≤ (Z + 2) * |k - Z|) (hr : r ≤ ε * R + c * |k - Z| / 4)
    (h1 : (E + c * |k - Z| - t * (k - Z)) * N ≤ F) (h2 : (-(k * Z ^ 2 / 2) + R) * N ≤ F) :
    (E + c / 2 * |k - Z| + r) * N ≤ F + t * (k - Z) * N := by
  have h3 : ((1 - ε) * (E + c * |k - Z| - t * (k - Z)) + ε * (-(k * Z ^ 2 / 2) + R)) * N ≤ F := by
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hε1)
    have h5 := mul_le_mul_of_nonneg_left h2 hε0
    linarith
  have h6 : E ≤ |E| * |k - Z| :=
    (le_abs_self E).trans (le_mul_of_one_le_right (abs_nonneg E) hu)
  have h7 : -(t * (k - Z)) ≤ T * |k - Z| :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  have h8 : k * Z ^ 2 / 2 ≤ (Z + 2) * Z ^ 2 / 2 * |k - Z| := by
    have := mul_le_mul_of_nonneg_right hk (sq_nonneg Z)
    linarith
  have h9 : ε * (E + c * |k - Z| - t * (k - Z) + k * Z ^ 2 / 2) ≤ c / 4 * |k - Z| := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε0)
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hε (abs_nonneg (k - Z))))
    linarith
  have h10 : E + c / 2 * |k - Z| + r - t * (k - Z)
      ≤ (1 - ε) * (E + c * |k - Z| - t * (k - Z)) + ε * (-(k * Z ^ 2 / 2) + R) := by
    linarith
  linarith [mul_le_mul_of_nonneg_right h10 hN]

end M1

/-! ## The node -/

/-- **Node M1, a charged cell.**  Let `Y` consist of `Z` protons and let `c > 0` satisfy
`c |k-Z| ≤ E_Y(k) - E_Y(Z) + t (k-Z)` for all `k` and all `t ∈ [lo, hi]`.  Then there are `τ > 0`
and `b₀` such that for all `b ≥ b₀`, `k ≠ Z`, `t ∈ [lo, hi]` and antisymmetric `f ∈ C_c^∞` of `k`
electrons in the ball `B(0, b)`:
`(E_Y(Z) + ½ c |k-Z| + τ [(1+k)²/b + (1+k)]) ‖f‖² ≤ form_Y(f) + t (k-Z) ‖f‖²`. -/
theorem M1_ChargedCell_holds : M1_ChargedCell := by
  intro Y Z c lo hi hY hc hm
  have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ,
      K₀ = |gsE Z Y| + c + (|lo| + |hi|) + ((Z : ℝ) + 2) * (Z : ℝ) ^ 2 / 2 := ⟨_, rfl⟩
  have hcK : c ≤ K₀ := by
    have : 0 ≤ ((Z : ℝ) + 2) * (Z : ℝ) ^ 2 / 2 := by positivity
    linarith [abs_nonneg (gsE Z Y), abs_nonneg lo, abs_nonneg hi]
  have hK : 0 < K₀ := hc.trans_le hcK
  have hε : 0 < c / (4 * K₀) := by positivity
  have hε1 : c / (4 * K₀) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hεK : c / (4 * K₀) * K₀ = c / 4 := by field_simp
  have hτ : 0 < min (c / (4 * K₀) / 4) (c / (16 * ((Z : ℝ) + 2))) :=
    lt_min (by positivity) (by positivity)
  have hτ2 : 16 * (min (c / (4 * K₀) / 4) (c / (16 * ((Z : ℝ) + 2))) * ((Z : ℝ) + 2)) ≤ c := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * ((Z : ℝ) + 2))).1
      (min_le_right (c / (4 * K₀) / 4) (c / (16 * ((Z : ℝ) + 2))))
    linarith
  refine ⟨_, hτ, 1, fun b hb k hk t ht f hf ha hs => ?_⟩
  obtain ⟨hu, hk1⟩ := M1.one_add_le hk
  have hN : 0 ≤ nSq f := M5.nSq_nonneg f
  have h1 : (gsE Z Y + c * |(k : ℝ) - Z| - t * ((k : ℝ) - Z)) * nSq f ≤ formOn Y Finset.univ f :=
    (mul_le_mul_of_nonneg_right (by linarith [hm k t ht]) hN).trans (gsE_mul_nSq_le_formOn Y hf ha)
  have h2 := M1.formOn_ge_of_ball Y hf ha hs
  rw [hY] at h2
  have htT : |t| ≤ |lo| + |hi| := by
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [ht.1, neg_abs_le lo, abs_nonneg hi]
    · linarith [ht.2, le_abs_self hi, abs_nonneg lo]
  exact M1.combine hN hε.le hε1 (by rw [← hK₀, hεK]) htT hu (by linarith)
    (M1.reserve hτ.le (min_le_left _ _) hτ2 hb (abs_nonneg _) hk1) h1 h2

end D69N
