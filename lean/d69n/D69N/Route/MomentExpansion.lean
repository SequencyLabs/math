/-
D69N formalization, the route to `WitnessHartree`: node C6a, the expansion of the localised piece of
the ground state of the stretched dimer, from the nodes C1, C4, K5, K8 (visible hypotheses).
-/
module

public import D69N.Route.MomentExpansionAux
public import D69N.Route.MomentExpansionAuxForm
public import D69N.Route.MomentExpansionAuxInter

/-!
# Node C6a: `ψ = κ p + ξ`, `ξ = -κ (L⁻³ w_W + L⁻⁴ (w_U - w_U^*)) + O(L⁻⁵)`

The dimer `D = {0, L e₃}`, `L = b⁸`, has the ground state `f`; `ψ(X, Y)` is its piece with electron
`1` near `0` and electron `2` near `L e₃`, in relative coordinates.  `p = φ ⊗ φ`,
`T = h_X + h_Y + 1`, `𝒱 = dimInt b L`, `δ = E_D(2) + 1`.

## Proof

* The local equation `|T(h, ψ) + ⟨h, (𝒱 - δ) ψ⟩| ≤ ε_b ‖h‖_{H¹}` and `‖ψ‖ = 1 + ε_b`:
  `MomentExpansionAux.lean` (C4, H9, A6).
* `|𝒱| ≤ C b² L⁻³`, `‖𝒱 p‖ ≤ C L⁻³`, `‖𝒱 p - (L⁻³ dd + L⁻⁴ dq) p‖ ≤ C L⁻⁵` (K5) and
  `|⟨p, 𝒱 p⟩| ≤ C e^{-b}` (K8): `MomentExpansionAuxInter.lean`.
* `|δ| ≤ 1/100` for large `b` (C1); so the second-order formula F2 applies with the gap `⅜` of `T`:
  `MomentExpansionAuxForm.lean`.
* `C6a.numerics_one`: `‖ξ‖ ≤ C L⁻³`, `||κ|² - 1| ≤ C L⁻⁶`, `|δ| ≤ C L⁻⁶`.  `C6a.numerics_two`:
  `‖ξ + κ w‖ ≤ C L⁻⁵` for the response `w` to `𝒱 p - ⟨p, 𝒱 p⟩ p`, since `b² ≤ L`.
* `C6a.lead_response`: `w₀ = L⁻³ w_W + L⁻⁴ (w_U - w_U^*)` is the response to
  `(L⁻³ dd + L⁻⁴ dq) p` (Q1, A6, F7), and `‖w - w₀‖ ≤ C L⁻⁵`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

namespace C6a

open PairGap ResponseProps

/-! ## The response to the leading terms -/

theorem ovlGs_comb (a b : ℂ) (f g : H1Fun 2) :
    ovlGs (H1Fun.comb a b f g).ψ = a * ovlGs f.ψ + b * ovlGs g.ψ := by
  have h : ∀ f : H1Fun 2, ovlGs f.ψ
      = inner ℂ (scalarIncl 2 pairFun.toS) (scalarIncl 2 f.toS) := fun f =>
    (inner_pairFun f.ψ_memLp).symm
  rw [h, h, h, toS_comb, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
    inner_smul_right]

/-- `T (a f + b g) = a G + b G'`, and `a f + b g ⟂ p`. -/
theorem isResponse_comb {f g : H1Fun 2} {G G' : Pos 2 → ℂ} (a b : ℂ) (hG : MemLp G 2 volume)
    (hG' : MemLp G' 2 volume) (hf : IsResponse G f) (hg : IsResponse G' g) :
    IsResponse (fun x => a * G x + b * G' x) (H1Fun.comb a b f g) := by
  refine ⟨by rw [ovlGs_comb, hf.1, hg.1]; ring, ?_⟩
  have h1 := hf.2
  have h2 := hg.2
  rw [pairPot_eq_labPot] at h1 h2 ⊢
  exact weakEq_comb a b hG hG' h1 h2

/-- The exchange of the two electrons. -/
theorem swap_apply (x : Pos 2) :
    (x ∘ Equiv.swap 0 1) 0 = x 1 ∧ (x ∘ Equiv.swap 0 1) 1 = x 0 := by
  simp

/-- `w_U^*(X, Y) = w_U(Y, X)` is the response to `qd(Y, X) p`. -/
theorem exists_swap : ∃ g : H1Fun 2, (∀ x, g.ψ x = w_U.ψ (x ∘ Equiv.swap 0 1)) ∧
    IsResponse (timesGs fun X Y => qd Y X) g := by
  obtain ⟨hI, hf⟩ := A6_TransportEach_holds 2 (fun _ => LinearIsometryEquiv.refl ℝ E3)
    (fun _ => 0) (Equiv.swap 0 1)
  obtain ⟨g, h1, -, -, -, h2⟩ := hf w_U
  obtain ⟨h3, h4⟩ := Q1_Response_holds.2.2.1.2.1.1
  have h5 := h2 _ _ h4
  simp only [pull_refl] at hI h1 h5
  have hp : ∀ x : Pos 2, pairGs (x ∘ Equiv.swap 0 1) = pairGs x := fun x => by
    rw [pairGs, pairGs, (swap_apply x).1, (swap_apply x).2, mul_comm]
  have hV : ∀ x : Pos 2, pairPot (x ∘ Equiv.swap 0 1) = pairPot x := fun x => by
    rw [pairPot, pairPot, (swap_apply x).1, (swap_apply x).2]
    ring
  refine ⟨g, h1, ?_, ?_⟩
  · have h6 := hI fun x => (pairGs x : ℂ) * w_U.ψ x
    simp only [hp, ← h1] at h6
    exact h6.trans h3
  · have h7 : (fun x : Pos 2 => timesGs qd (x ∘ Equiv.swap 0 1))
        = timesGs fun X Y => qd Y X := by
      funext x
      rw [timesGs, timesGs, hp, (swap_apply x).1, (swap_apply x).2]
    rwa [h7, funext hV] at h5

/-- `w₀ = L⁻³ w_W + L⁻⁴ (w_U - w_U^*)` is in `H¹`, orthogonal to `p`, and
`T w₀ = (L⁻³ dd + L⁻⁴ dq) p`. -/
theorem lead_response (L : ℝ) : ∃ w₀ : H1Fun 2,
    (∀ x, w₀.ψ x = ((1 / L ^ 3 : ℝ) : ℂ) * w_W.ψ x
      + ((1 / L ^ 4 : ℝ) : ℂ) * (w_U.ψ x - w_U.ψ (x ∘ Equiv.swap 0 1))) ∧
    IsResponse (timesGs (lead L)) w₀ := by
  obtain ⟨g, h1, h2⟩ := exists_swap
  have mW := polyBdd_dd.memLp
  have mU := polyBdd_qd.memLp
  have mS : MemLp (timesGs fun X Y => qd Y X) 2 volume := by
    obtain ⟨m, C, k, h⟩ := polyBdd_qd
    have h3 : PolyBdd fun X Y => qd Y X :=
      ⟨m.comp measurable_swap, C, k, fun X Y => (h Y X).trans (le_of_eq (by ring))⟩
    exact h3.memLp
  have r1 := isResponse_comb 1 (-1) mU mS Q1_Response_holds.2.2.1.2.1.1 h2
  have r2 := isResponse_comb ((1 / L ^ 3 : ℝ) : ℂ) ((1 / L ^ 4 : ℝ) : ℂ) mW
    ((mU.const_mul 1).add (mS.const_mul (-1))) Q1_Response_holds.2.2.1.1.1 r1
  refine ⟨H1Fun.comb ((1 / L ^ 3 : ℝ) : ℂ) ((1 / L ^ 4 : ℝ) : ℂ) w_W (H1Fun.comb 1 (-1) w_U g),
    fun x => ?_, ?_⟩
  · change _ * w_W.ψ x + _ * (1 * w_U.ψ x + -1 * g.ψ x) = _
    rw [h1]
    ring
  · convert r2 using 1
    funext x
    simp only [timesGs, lead, dq, Pi.add_apply]
    push_cast
    ring

/-! ## The energy, exponentials, powers -/

/-- `|E_D(2) + 1| ≤ 1/100` for the dimer at large distance (C1 for two hydrogen units). -/
theorem energy_near (h1 : C1_UnionMargins) : ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b →
    |gsE 2 (dimer ((b : ℝ) ^ 8)) + 1| ≤ 1 / 100 := by
  obtain ⟨u, g, c, hU, -⟩ := H9_HydrogenUnit_holds
  obtain ⟨_, -, b₁, h⟩ := h1 {0} {0} 1 1 1 1 u u g g c c _ _ (1 / 100) hU hU (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨b₁, fun b hb => ?_⟩
  obtain ⟨-, h2, -⟩ := h b hb
  rw [pairY_dimer, gsE_one_singleton] at h2
  refine le_of_eq_of_le (congrArg _ ?_) h2
  change _ = gsE 2 (dimer ((b : ℝ) ^ 8)) - -(1 / 2) - -(1 / 2)
  ring

/-- `P e^{-b/K} ≤ C L⁻⁶` for `L = b⁸`. -/
theorem exp_le_pow {P K : ℝ} (hP : 0 < P) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b →
    P * Real.exp (-b / K) ≤ C / (b ^ 8) ^ 6 := by
  refine ⟨P * (Nat.factorial 48 * K ^ 48), by positivity, fun b hb => ?_⟩
  have h := Real.pow_div_factorial_le_exp (b / K) (by positivity) 48
  rw [← pow_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hP.le
  rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_of_eq_of_le ?_ h
  rw [div_pow, inv_div, div_div, mul_comm (K ^ 48)]

/-- **First step**: `‖ξ‖ ≤ C L⁻³`, `||κ|² - 1| ≤ C L⁻⁶`, `|δ| ≤ C L⁻⁶`, from F2 (a), (b). -/
theorem numerics_one {Ci Ce Cn Cp : ℝ} (hCi : 0 < Ci) (hCe : 0 < Ce) (hCp : 1 ≤ Cp)
    {L β k ε x X δ a n : ℝ} (hL : 1 ≤ L) (hβ : β ≤ Ci / L ^ 3) (hk0 : 0 ≤ k)
    (hε : ε ≤ Ce / L ^ 6) (hx0 : 0 ≤ x) (hn : |n - 1| ≤ ε)
    (hn2 : n = k ^ 2 + x ^ 2) (hx : x ≤ Cp * (β * k + ε)) (hX : X ≤ Cp * (β * k + ε))
    (hδ : k * |δ - a| ≤ β * x + Cp * ε) (ha : |a| ≤ Cn / L ^ 6)
    (hbig : 2 * (Ce + (Cp * (2 * Ci + Ce)) ^ 2) ≤ L) :
    k ≤ 2 ∧ x ≤ Cp * (2 * Ci + Ce) / L ^ 3 ∧ X ≤ Cp * (2 * Ci + Ce) / L ^ 3 ∧
    |k ^ 2 - 1| ≤ (Ce + (Cp * (2 * Ci + Ce)) ^ 2) / L ^ 6 ∧
    |δ| ≤ (2 * (Ci * (Cp * (2 * Ci + Ce)) + Cp * Ce) + Cn) / L ^ 6 := by
  set A := Cp * (2 * Ci + Ce) with hA
  have hL0 : 0 < L := by linarith
  have hA0 : 0 < A := by positivity
  have hL6 : L ≤ L ^ 6 := le_self_pow₀ hL (by norm_num)
  have hs : (Ce + A ^ 2) / L ^ 6 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs1 : Ce / L ^ 6 ≤ (Ce + A ^ 2) / L ^ 6 := by
    gcongr
    linarith [sq_nonneg A]
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  have hk2 : k ≤ 2 := by nlinarith [sq_nonneg x]
  have hε3 : ε ≤ Ce / L ^ 3 := hε.trans
    (div_le_div_of_nonneg_left hCe.le (by positivity) (pow_le_pow_right₀ hL (by norm_num)))
  have hs2 : Cp * (β * k + ε) ≤ A / L ^ 3 := by
    have h1 : β * k ≤ Ci / L ^ 3 * 2 := mul_le_mul hβ hk2 hk0 (by positivity)
    calc Cp * (β * k + ε) ≤ Cp * (Ci / L ^ 3 * 2 + Ce / L ^ 3) := by gcongr
      _ = _ := by rw [hA]; ring
  have hx3 := hx.trans hs2
  have hx6 : x ^ 2 ≤ A ^ 2 / L ^ 6 := by
    refine (pow_le_pow_left₀ hx0 hx3 2).trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul]
  have hκ : |k ^ 2 - 1| ≤ (Ce + A ^ 2) / L ^ 6 := by
    rw [add_div, abs_le]
    constructor <;> linarith [sq_nonneg x]
  refine ⟨hk2, hx3, hX.trans hs2, hκ, ?_⟩
  have hk : 1 / 2 ≤ k := by
    by_contra hc
    have h1 := (abs_le.1 hκ).1
    nlinarith
  have h2 : β * x ≤ Ci * A / L ^ 6 := by
    refine (mul_le_mul hβ hx3 hx0 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h3 : Cp * ε ≤ Cp * Ce / L ^ 6 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hε (by linarith)
  have h4 : |δ - a| ≤ 2 * (Ci * A / L ^ 6 + Cp * Ce / L ^ 6) := by
    nlinarith [abs_nonneg (δ - a)]
  have h5 : |δ| ≤ |δ - a| + |a| := by
    have := abs_add_le (δ - a) a
    rwa [sub_add_cancel] at this
  calc |δ| ≤ 2 * (Ci * A / L ^ 6 + Cp * Ce / L ^ 6) + Cn / L ^ 6 := by linarith
    _ = _ := by ring

/-- **Second step**: the right-hand side of F2 (c) is `O(L⁻⁵)`, since `b² ≤ L`. -/
theorem numerics_two {Ci Ce Cp A D : ℝ} (hCi : 0 < Ci) (hCe : 0 < Ce) (hCp : 1 ≤ Cp) (hA : 0 < A)
    {L b ε x δ : ℝ} (hL : 1 ≤ L) (hbL : b ^ 2 ≤ L) (hε : ε ≤ Ce / L ^ 6) (hx0 : 0 ≤ x)
    (hx : x ≤ A / L ^ 3) (hδ : |δ| ≤ D / L ^ 6) :
    Cp * ((Ci * b ^ 2 / L ^ 3 + |δ|) * x + ε) ≤ Cp * ((Ci + D) * A + Ce) / L ^ 5 := by
  have hL0 : 0 < L := by linarith
  have hD : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans hδ
    rwa [le_div_iff₀ (by positivity), zero_mul] at h1
  have h1 : Ci * b ^ 2 / L ^ 3 ≤ Ci / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Ci * b ^ 2 * L ^ 2 ≤ Ci * L * L ^ 2 := by gcongr
      _ = _ := by ring
  have h2 : |δ| ≤ D / L ^ 2 := hδ.trans
    (div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_right₀ hL (by norm_num)))
  have h3 : ε ≤ Ce / L ^ 5 := hε.trans
    (div_le_div_of_nonneg_left hCe.le (by positivity) (pow_le_pow_right₀ hL (by norm_num)))
  have h4 : (Ci * b ^ 2 / L ^ 3 + |δ|) * x ≤ (Ci / L ^ 2 + D / L ^ 2) * (A / L ^ 3) :=
    mul_le_mul (by linarith) hx hx0 (by positivity)
  calc Cp * ((Ci * b ^ 2 / L ^ 3 + |δ|) * x + ε)
      ≤ Cp * ((Ci / L ^ 2 + D / L ^ 2) * (A / L ^ 3) + Ce / L ^ 5) := by gcongr
    _ = _ := by field_simp

/-- `m p` in `L²`. -/
theorem mulOp_pairFun {m : Pos 2 → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ x, |m x| ≤ M)
    (h : MemLp (fun x => ((m x * pairGs x : ℝ) : ℂ)) 2 volume) :
    mulOp hm hM (scalarIncl 2 pairFun.toS) = h.toLp _ := by
  rw [ScalarSpace.incl_toS, mulOp_toLp]
  refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
  simp only [pairFun_ψ, Complex.ofReal_mul]

end C6a

open C6a PairGap in
/-- **C6a, expansion of the localised piece of the stretched dimer**, from C1, C4, K5, K8.  For
`A₀ > 0` there is `C`, depending on `A₀` only, such that for all natural `b ≥ C`, `L = b⁸`, every
dimer unit at distance `L` with ground state `f` and every partition of unity `χ` with constant `A₀`
at radius `b`, the piece `ψ(X, Y) = √2 χ₀(X) χ₁(L e₃ + Y) f(X, L e₃ + Y)` is in `H¹`, and
`ψ = κ p + ξ` with `ξ ⟂ p = φ ⊗ φ`.  With `T = h_X + h_Y + 1`, `δ = E_D(2) + 1` and `𝒱` the
interaction of the two atoms, cut off at radius `b`:

1. `|T(h, ψ) + ⟨h, (𝒱 - δ) ψ⟩| ≤ C e^{-b/C} ‖h‖_{H¹}` for all `h ∈ H¹`;
2. `||κ|² - 1| ≤ C L⁻⁶`, `|δ| ≤ C L⁻⁶`, `‖ξ‖_{H¹} ≤ C L⁻³`;
3. `‖ξ + κ (L⁻³ w_W + L⁻⁴ (w_U - w_U^*))‖_{H¹} ≤ C L⁻⁵`, where `w_W`, `w_U ⟂ p` solve
   `T w_W = dd p`, `T w_U = qd p`, and `w_U^*(X, Y) = w_U(Y, X)`. -/
theorem C6a_of (h1 : C1_UnionMargins) (h4 : C4_LocalEquation) (h5 : K5_Multipole)
    (h8 : K8_NewtonHydrogen) : C6a_MomentExpansion := by
  intro A₀ hA₀
  obtain ⟨Ca, hCa, HA⟩ := local_of_C4 h4 A₀ hA₀
  obtain ⟨Ce, hCe, HE⟩ := exp_le_pow hCa hCa
  obtain ⟨Ci, hCi, HI⟩ := exists_norms h5
  obtain ⟨Ck, hCk, HK⟩ := newton h8
  obtain ⟨Cn, hCn, HN⟩ := exp_le_pow hCk one_pos
  obtain ⟨Cp, hCp, HP⟩ := perturb
  obtain ⟨Cr, hCr, HR⟩ := exists_response
  obtain ⟨b₁, HB⟩ := energy_near h1
  have hCp0 : 0 < Cp := by linarith
  -- the constants of the four estimates
  obtain ⟨A, hA⟩ : ∃ A, A = Cp * (2 * Ci + Ce) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Ce + A ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (Ci * A + Cp * Ce) + Cn := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Cp * ((Ci + D) * A + Ce) + 2 * (Cr * (Ci + Cn)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  have hG0 : 0 < G := by rw [hG]; positivity
  refine ⟨Ca + b₁ + 100 * Ci + 2 * F + A + D + G + 3, by positivity, ?_⟩
  intro b hb g c u f χ hu hχ
  obtain ⟨C, hC⟩ : ∃ C, C = Ca + b₁ + 100 * Ci + 2 * F + A + D + G + 3 := ⟨_, rfl⟩
  rw [← hC] at hb ⊢
  have hb₁ : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg _
  have cA : Ca ≤ C := by linarith
  have c1 : (b₁ : ℝ) ≤ b := by linarith
  have c2 : (3 : ℝ) ≤ b := by linarith
  have c3 : 100 * Ci ≤ b := by linarith
  have c4 : 2 * F ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨ψ, p1, p2, p3⟩ := HA b (cA.trans hb) g c u f χ hu hχ
  have hδ1 := HB b (by exact_mod_cast c1)
  have hε := HE b hb0
  have hKn := HN b hb0
  rw [div_one] at hKn
  obtain ⟨L, hL⟩ : ∃ L, L = (b : ℝ) ^ 8 := ⟨_, rfl⟩
  obtain ⟨I1, m1, m2, I2, I3⟩ := HI b L (by linarith) hL
  rw [← hL] at p1 p2 p3 hδ1 hε hKn ⊢
  have hbL : (b : ℝ) ≤ L := by
    rw [hL]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have hbL2 : (b : ℝ) ^ 2 ≤ L := by
    rw [hL]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3bL : 3 * (b : ℝ) ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have HK := (HK b L (by linarith) h3bL).trans hKn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = gsE 2 (dimer L) + 1 := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = Ca * Real.exp (-(b : ℝ) / Ca) := ⟨_, rfl⟩
  rw [← hδ] at p2 hδ1 ⊢
  rw [← hεdef] at p2 p3 hε
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hM : Ci * (b : ℝ) ^ 2 / L ^ 3 + |δ| ≤ 3 / 64 := by
    have h2 : Ci * (b : ℝ) ^ 2 / L ^ 3 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h3 : (b : ℝ) * b ^ 2 ≤ L ^ 3 := by
        calc (b : ℝ) * b ^ 2 = b ^ 3 := by ring
          _ ≤ L ^ 3 := pow_le_pow_left₀ hb0.le hbL 3
      nlinarith [mul_le_mul_of_nonneg_right c3 (sq_nonneg (b : ℝ))]
    linarith
  -- the second-order formula
  obtain ⟨ξ, x1, x2, x3, x4, x5, x6, x7⟩ :=
    HP (dimInt b L) (measurable_dimInt b L) _ I1 δ ε ψ hM hε0 p2
  have e1 := mulOp_pairFun (measurable_dimInt b L) I1 m1
  rw [e1] at x4 x5 x6
  have hn : |ψ.nSq - 1| ≤ ε := by
    simpa only [H1Fun.nSq, p1] using p3
  obtain ⟨n1, n2, n3, n4, n5⟩ := numerics_one hCi hCe hCp hL1 I2 (norm_nonneg _)
    hε (norm_nonneg _) hn x3 x5 x4 x6 HK (by rw [← hA, ← hF]; linarith)
  rw [← hA] at n2 n3 n4 n5
  rw [← hF] at n4
  rw [← hD] at n5
  -- the responses
  obtain ⟨w₀, w1, w2⟩ := lead_response L
  obtain ⟨w, r1, r2, r3⟩ := HR (dimInt b L) (measurable_dimInt b L) _ I1 _ m2 w₀ w2
  have hc := (x7 w r1 r2).trans (numerics_two hCi hCe hCp hA0 hL1 hbL2 hε (norm_nonneg _) n2 n5)
  rw [e1] at r3
  have hr : ‖w - w₀.toS‖ ≤ Cr * (Ci + Cn) / L ^ 5 := by
    have h2 : Cn / L ^ 6 ≤ Cn / L ^ 5 :=
      div_le_div_of_nonneg_left hCn.le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
    refine r3.trans ?_
    calc Cr * (_ + |meanGs (dimInt b L)|) ≤ Cr * (Ci / L ^ 5 + Cn / L ^ 5) :=
          mul_le_mul_of_nonneg_left (add_le_add I3 (HK.trans h2)) hCr.le
      _ = _ := by ring
  have hρ : (H1Fun.comb 1 (ovlGs ψ.ψ) ξ w₀).h1N ≤ G / L ^ 5 := by
    have h2 : (H1Fun.comb 1 (ovlGs ψ.ψ) ξ w₀).toS
        = (ξ.toS + ovlGs ψ.ψ • w) - ovlGs ψ.ψ • (w - w₀.toS) := by
      rw [toS_comb, one_smul, smul_sub]
      abel
    rw [h1N_eq, h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    calc _ ≤ Cp * ((Ci + D) * A + Ce) / L ^ 5 + 2 * (Cr * (Ci + Cn) / L ^ 5) :=
          add_le_add hc (mul_le_mul n1 hr (norm_nonneg _) (by norm_num))
      _ = _ := by rw [hG]; ring
  refine ⟨ψ, ξ, H1Fun.comb 1 (ovlGs ψ.ψ) ξ w₀, ovlGs ψ.ψ, p1, x1, x2, fun h => ?_, ?_, ?_, ?_,
    fun x => ?_, ?_⟩
  · refine (p2 h).trans (mul_le_mul_of_nonneg_right ?_ (h1N_nonneg h))
    rw [hεdef]
    refine mul_le_mul cA (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hb0.le hCa cA
  · exact n4.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · exact n5.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · rw [h1N_eq]
    exact n3.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · change 1 * ξ.ψ x + ovlGs ψ.ψ * w₀.ψ x = _
    rw [one_mul, w1]
  · exact hρ.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end D69N
