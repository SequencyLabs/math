/-
D69N formalization, the route to `WitnessHartree`: node C6b, the moment law of the stretched dimer.
The nodes C5, C6a, K8 are hypotheses of the theorem; everything else is proved.
-/
module

public import D69N.Route.Localisation
public import D69N.Route.MomentLawAuxExpand
public import D69N.Route.Multipole

/-!
# Node C6b: the quadrupole moment of two hydrogen atoms at distance `L` is `C_Q L⁻⁶`

`q(L)` is the axial quadrupole moment of the ground state of two protons at distance `L = b⁸` with
two electrons.  `C6b_of`: `L⁶ q(L) → C_Q = 2 (S_z - S_T)`.

## Method

1. By C5, `q(L) = 2 L ⟨X₃⟩ - 2 ⟨𝒯(X)⟩` in the localised piece `ψ`, up to `O(e^{-b/C})`.
2. By C6a, `ψ = κ p + ξ` with `ξ = -κ (L⁻³ w_W + L⁻⁴ (w_U - w_U^*)) + O(L⁻⁵)`, and `ψ` satisfies the
   local equation.  Tested with the solutions `k_z`, `k_T` of `T k = X₃ p`, `T k = 𝒯(X) p` it gives
   the overlaps `⟨X₃ p, ξ⟩`, `⟨𝒯(X) p, ξ⟩` to order `L⁻⁸` (`C6b.first_moment`).  The first-order
   terms `⟨k, 𝒱 p⟩` are exponentially small by Newton's theorem (`C6b.newton`), and `𝒱` is expanded
   by K5.  Together this is `C6b.expansion`, with error `O(b² L⁻⁸)`.
3. In `⟨X₃⟩` the order `L⁻⁶` vanishes, since its integrand is odd in `X` (`C6b.cA_z`).  In the order
   `L⁻⁷` the terms with `qd(Y,X)`, `w_U(Y,X)` are odd in `Y` and vanish; what remains tends to `S_z`
   (`C6b.tendsto_cB_z`).  The coefficient of `L⁻⁶` in `⟨𝒯(X)⟩` tends to `S_T` (`C6b.tendsto_cA_T`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate Topology

namespace D69N

namespace C6b

open ResponseProps

/-- The factor `(1 + |X|/2) X₃` of `k_z`. -/
noncomputable def Kz (X : E3) : ℝ := (1 + ‖X‖ / 2) * X 2

/-- The factor `(½ + |X|/3) 𝒯(X)` of `k_T`. -/
noncomputable def KT (X : E3) : ℝ := (1 / 2 + ‖X‖ / 3) * quad X

/-- The third coordinate. -/
def Oz (X : E3) : ℝ := X 2

theorem exists_obs_z : ∃ k, Obs Oz Kz k := obs_z

theorem exists_obs_T : ∃ k, Obs quad KT k := obs_T

theorem negAt_zero_zero (x : Pos 2) : negAt 0 x 0 = -x 0 := by simp [negAt]

theorem negAt_zero_one (x : Pos 2) : negAt 0 x 1 = x 1 := by simp [negAt]

theorem negAt_one_zero (x : Pos 2) : negAt 1 x 0 = x 0 := by simp [negAt]

theorem negAt_one_one (x : Pos 2) : negAt 1 x 1 = -x 1 := by simp [negAt]

/-! ## The limits of the coefficients -/

/-- The order `L⁻⁶` of the moment of `X₃` vanishes: the integrand is odd in `X`. -/
theorem cA_z (b : ℝ) : cA Oz Kz b = 0 := by
  refine integral_odd 0 ?_
  filter_upwards [rW_odd 0] with x hx
  simp only [ind_negAt, fA, ddk, kr, pairGs_negAt, hx, negAt_zero_zero, negAt_zero_one, Oz, Kz,
    (dd_qd_neg (x 0) (x 1)).1, norm_neg, PiLp.neg_apply]
  ring

/-- `S_z` as an integral of real functions. -/
theorem S_z_real : S_z = ∫ x : Pos 2, 2 * (ddk Kz x * rU x)
    + 2 * (qd (x 0) (x 1) * kr Kz x * rW x) + 2 * (Oz (x 0) * rW x * rU x) := by
  obtain ⟨k, hO⟩ := exists_obs_z
  have mq : MemLp (fun x : Pos 2 => qd (x 0) (x 1) * kr Kz x) 2 volume :=
    (memLp_poly (polyBdd_mul' polyBdd_qd hO.polyK)).ae_eq (.of_forall fun x => by
      simp only [kr]
      ring)
  have j := (((Int.of ((memLp_ddk hO).integrable_mul memLp_rU)).mul 2).add
    ((Int.of (mq.integrable_mul memLp_rW)).mul 2)).add
    ((Int.of (hO.memLp_rW.integrable_mul memLp_rU)).mul 2)
  rw [CertPos.S_z_eq w_W_eq w_U_eq]
  exact j.2.symm

/-- The order `L⁻⁷` of the moment of `X₃`: the terms with `qd(Y,X)` and `w_U(Y,X)` are odd in `Y`,
and the rest tends to `S_z`. -/
theorem tendsto_cB_z : Filter.Tendsto (fun b : ℕ => cB Oz Kz b) Filter.atTop (𝓝 S_z) := by
  obtain ⟨k, hO⟩ := exists_obs_z
  have mq : MemLp (fun x : Pos 2 => qd (x 0) (x 1) * kr Kz x) 2 volume :=
    (memLp_poly (polyBdd_mul' polyBdd_qd hO.polyK)).ae_eq (.of_forall fun x => by
      simp only [kr]
      ring)
  have mq' : MemLp (fun x : Pos 2 => qd (x 1) (x 0) * kr Kz x) 2 volume :=
    (memLp_poly (polyBdd_mul' polyBdd_qd_swap hO.polyK)).ae_eq (.of_forall fun x => by
      simp only [kr]
      ring)
  have mU' := memLp_swap memLp_rU
  have i1 : Integrable fun x : Pos 2 => 2 * (ddk Kz x * rU x)
      + 2 * (qd (x 0) (x 1) * kr Kz x * rW x) + 2 * (Oz (x 0) * rW x * rU x) :=
    ((((memLp_ddk hO).integrable_mul memLp_rU).const_mul 2).add
      ((mq.integrable_mul memLp_rW).const_mul 2)).add
      ((hO.memLp_rW.integrable_mul memLp_rU).const_mul 2)
  have i2 : Integrable fun x : Pos 2 => 2 * (ddk Kz x * rU (x ∘ Equiv.swap 0 1))
      + 2 * (qd (x 1) (x 0) * kr Kz x * rW x)
      + 2 * (Oz (x 0) * rW x * rU (x ∘ Equiv.swap 0 1)) :=
    ((((memLp_ddk hO).integrable_mul mU').const_mul 2).add
      ((mq'.integrable_mul memLp_rW).const_mul 2)).add
      ((hO.memLp_rW.integrable_mul mU').const_mul 2)
  have z : ∀ b : ℝ, ∫ x : Pos 2, ind b x * (2 * (ddk Kz x * rU (x ∘ Equiv.swap 0 1))
      + 2 * (qd (x 1) (x 0) * kr Kz x * rW x)
      + 2 * (Oz (x 0) * rW x * rU (x ∘ Equiv.swap 0 1))) = 0 := fun b => by
    refine integral_odd 1 ?_
    filter_upwards [rW_odd 1, rU_swap_even] with x hx hx'
    simp only [ind_negAt, ddk, kr, pairGs_negAt, hx, hx', negAt_one_zero, negAt_one_one,
      (dd_qd_neg (x 0) (x 1)).2.1, (dd_qd_neg (x 1) (x 0)).2.2.1]
    ring
  rw [S_z_real]
  refine (tendsto_ind i1).congr fun b => ?_
  have j := (Int.of (integrable_ind i1 b)).sub ⟨integrable_ind i2 b, z b⟩
  refine ((j.congr (.of_forall fun x => ?_) (sub_zero _)).2).symm
  simp only [fB, dqk, dq, rD]
  ring

/-- `S_T` as an integral of real functions. -/
theorem S_T_real : S_T = ∫ x : Pos 2, fA quad KT x := by
  obtain ⟨k, hO⟩ := exists_obs_T
  have j := ((Int.of ((memLp_ddk hO).integrable_mul memLp_rW)).mul 2).add
    (Int.of (hO.memLp_rW.integrable_mul memLp_rW))
  rw [CertPos.S_T_eq w_W_eq]
  exact j.2.symm

/-- The coefficient of `L⁻⁶` in the moment of `𝒯(X)` tends to `S_T`. -/
theorem tendsto_cA_T : Filter.Tendsto (fun b : ℕ => cA quad KT b) Filter.atTop (𝓝 S_T) := by
  obtain ⟨k, hO⟩ := exists_obs_T
  rw [S_T_real]
  exact tendsto_ind (integrable_fA hO)

/-- `L⁶ (2 L ⟨X₃⟩ - 2 ⟨𝒯(X)⟩) / |κ|²` without the errors of `C6b.expansion`, `L = b⁸`. -/
noncomputable def main (b : ℕ) : ℝ :=
  2 * cB Oz Kz b + 2 * cC Oz Kz b * (1 / (b : ℝ) ^ 8) - 2 * cA quad KT b
    - 2 * cB quad KT b * (1 / (b : ℝ) ^ 8) - 2 * cC quad KT b * (1 / (b : ℝ) ^ 8) ^ 2

theorem tendsto_one_div_pow {n : ℕ} (hn : n ≠ 0) :
    Filter.Tendsto (fun b : ℕ => 1 / (b : ℝ) ^ n) Filter.atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop hn).comp tendsto_natCast_atTop_atTop)

theorem tendsto_main : Filter.Tendsto main Filter.atTop (𝓝 C_Q) := by
  obtain ⟨k, hO⟩ := exists_obs_z
  obtain ⟨k', hO'⟩ := exists_obs_T
  have h0 := tendsto_one_div_pow (n := 8) (by norm_num)
  have h := ((((tendsto_cB_z.const_mul 2).add
    (((tendsto_ind (integrable_fC hO)).const_mul 2).mul h0)).sub (tendsto_cA_T.const_mul 2)).sub
    (((tendsto_ind (integrable_fB hO')).const_mul 2).mul h0)).sub
    (((tendsto_ind (integrable_fC hO')).const_mul 2).mul (h0.pow 2))
  have e : C_Q = 2 * S_z + (2 * ∫ x, fC Oz Kz x) * 0 - 2 * S_T - (2 * ∫ x, fB quad KT x) * 0
      - (2 * ∫ x, fC quad KT x) * 0 ^ 2 := by
    rw [C_Q]
    ring
  rw [e]
  exact h

/-! ## The localised piece of the dimer -/

/-- The localised piece vanishes outside the balls. -/
theorem dimPiece_eq_zero {A₀ b L : ℝ} {χ : Option (Fin 2) → E3 → ℝ}
    (h : IsPartition A₀ b (sites2 L) χ) (f : H1Fun 2) (x : Pos 2)
    (hx : ¬(‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b)) : dimPiece χ L f x = 0 := by
  have h1 : χ (some 0) (x 0) * χ (some 1) (ax L + x 1) = 0 := by
    rcases not_and_or.1 hx with h1 | h1
    · rw [h.supp 0 (x 0) (by simpa [sites2] using (not_le.1 h1).le), zero_mul]
    · rw [h.supp 1 (ax L + x 1) (by simpa [sites2] using (not_le.1 h1).le), mul_zero]
  rw [dimPiece, h1]
  simp

/-- The final algebra: the expansions of the two moments give the quadrupole moment. -/
theorem final_bound {L E η ε₁ q Iz IT κ₂ Bz Cz AT BT CT S c₀ c₁ c₂ : ℝ} (hL : 1 ≤ L)
    (hη : E * L ^ 7 = η) (hE : 0 ≤ E) (h1 : |q - 2 * L * Iz + 2 * IT| ≤ ε₁ * E)
    (h2 : |Iz - κ₂ * (0 / L ^ 6 + Bz / L ^ 7 + Cz / L ^ 8)| ≤ c₁ * E)
    (h3 : |IT - κ₂ * (AT / L ^ 6 + BT / L ^ 7 + CT / L ^ 8)| ≤ c₂ * E)
    (h4 : |κ₂ - 1| ≤ c₀) (hε : 0 ≤ ε₁) (hc₂ : 0 ≤ c₂)
    (hS : S = 2 * Bz + 2 * Cz * (1 / L) - 2 * AT - 2 * BT * (1 / L) - 2 * CT * (1 / L) ^ 2)
    (Q : ℝ) : |L ^ 6 * q - Q| ≤ |S - Q| + c₀ * |S| + (ε₁ + 2 * c₁ + 2 * c₂) * η := by
  have hL0 : 0 < L := by linarith
  have e : L ^ 6 * q - Q = L ^ 6 * (q - 2 * L * Iz + 2 * IT)
      + 2 * L ^ 7 * (Iz - κ₂ * (0 / L ^ 6 + Bz / L ^ 7 + Cz / L ^ 8))
      - 2 * L ^ 6 * (IT - κ₂ * (AT / L ^ 6 + BT / L ^ 7 + CT / L ^ 8))
      + ((S - Q) + (κ₂ - 1) * S) := by
    rw [hS]
    field_simp
    ring
  have h6 : E * L ^ 6 ≤ η := by
    rw [← hη]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) hE
  have g1 : |L ^ 6 * (q - 2 * L * Iz + 2 * IT)| ≤ ε₁ * η := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L ^ 6)]
    calc _ ≤ L ^ 6 * (ε₁ * E) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε₁ * (E * L ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 hε
  have g2 : |2 * L ^ 7 * (Iz - κ₂ * (0 / L ^ 6 + Bz / L ^ 7 + Cz / L ^ 8))| ≤ 2 * c₁ * η := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * L ^ 7)]
    calc _ ≤ 2 * L ^ 7 * (c₁ * E) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [← hη]; ring
  have g3 : |2 * L ^ 6 * (IT - κ₂ * (AT / L ^ 6 + BT / L ^ 7 + CT / L ^ 8))| ≤ 2 * c₂ * η := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * L ^ 6)]
    calc _ ≤ 2 * L ^ 6 * (c₂ * E) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * c₂ * (E * L ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  have g4 : |(κ₂ - 1) * S| ≤ c₀ * |S| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg S)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have g5 := abs_add_le (S - Q) ((κ₂ - 1) * S)
  have g6 := abs_sub (L ^ 6 * (q - 2 * L * Iz + 2 * IT)
      + 2 * L ^ 7 * (Iz - κ₂ * (0 / L ^ 6 + Bz / L ^ 7 + Cz / L ^ 8)))
    (2 * L ^ 6 * (IT - κ₂ * (AT / L ^ 6 + BT / L ^ 7 + CT / L ^ 8)))
  have g7 := abs_add_le (L ^ 6 * (q - 2 * L * Iz + 2 * IT))
    (2 * L ^ 7 * (Iz - κ₂ * (0 / L ^ 6 + Bz / L ^ 7 + Cz / L ^ 8)))
  linarith

/-- The bound for `|L⁶ q(L) - C_Q|` with an error that depends on `b` only. -/
theorem quantitative (h5 : C5_MomentReduction) (h6 : C6a_MomentExpansion)
    (hN : K8_NewtonHydrogen) : ∃ C₀ C₁ : ℝ, ∃ b₁ : ℕ, ∀ b : ℕ, b₁ ≤ b →
      ∀ (g c : ℝ) (u : Fin 1 → H1State 2) (f : H1Fun 2), IsDimerUnit ((b : ℝ) ^ 8) g c u f →
      |((b : ℝ) ^ 8) ^ 6 * qDim ((b : ℝ) ^ 8) (u 0).ψ - C_Q|
        ≤ |main b - C_Q| + C₀ * (1 / (b : ℝ) ^ 48) * |main b| + C₁ * (1 / (b : ℝ) ^ 6) := by
  obtain ⟨A₀, ζ, hA₀, hcut⟩ := exists_isTwoCut A4_Localisation_holds
  obtain ⟨D, hD, h5⟩ := h5 A₀ hA₀
  obtain ⟨C₀, hC₀, h6⟩ := h6 A₀ hA₀
  obtain ⟨k, hO⟩ := exists_obs_z
  obtain ⟨k', hO'⟩ := exists_obs_T
  obtain ⟨c₁, -, e1⟩ := expansion K5_Multipole_holds hN hO hC₀
  obtain ⟨c₂, hc₂, e2⟩ := expansion K5_Multipole_holds hN hO' hC₀
  obtain ⟨M, hM, hexp⟩ := exp_small hD
  obtain ⟨b₁, hb₁⟩ := exists_nat_ge (max (max D C₀) (max (max c₁ c₂) 2))
  refine ⟨C₀, D * M + 2 * c₁ + 2 * c₂, b₁, fun b hb g c u f hu => ?_⟩
  have hb' : max (max D C₀) (max (max c₁ c₂) 2) ≤ (b : ℝ) := hb₁.trans (by exact_mod_cast hb)
  simp only [max_le_iff] at hb'
  obtain ⟨⟨bD, bC⟩, ⟨bc1, bc2⟩, b2⟩ := hb'
  have hb0 : (0 : ℝ) < b := by linarith
  have b1 : (1 : ℝ) ≤ b := by linarith
  obtain ⟨hL1, hbL8, -, -⟩ := scale_facts b2
  obtain ⟨χ, hχ⟩ := hcut b ((b : ℝ) ^ 8) hb0 (by linarith)
  have q1 := (h5 b bD g c u f ζ χ hu hχ).2
  obtain ⟨ψ, ξ, ρ, κ, hψ, dec, -, eqn, kap, del, xi, rhoe, rho⟩ := h6 b bC g c u f χ hu hχ.part
  have loc : Loc C₀ b ψ ξ ρ κ (gsE 2 (dimer ((b : ℝ) ^ 8)) + 1) :=
    ⟨fun x hx => by rw [hψ]; exact dimPiece_eq_zero hχ.part f x hx, dec, eqn, kap, del, xi, rhoe,
      rho⟩
  have q2 := e1 b bc1 ψ ξ ρ κ _ loc
  have q3 := e2 b bc2 ψ ξ ρ κ _ loc
  simp only [hψ] at q2 q3
  rw [cA_z] at q2
  have q4 : D * Real.exp (-(b : ℝ) / D) ≤ D * M * ((b : ℝ) ^ 2 / ((b : ℝ) ^ 8) ^ 8) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp b b1) hD.le
  have q := final_bound (η := 1 / (b : ℝ) ^ 6) (S := main b) hL1
    (by field_simp) (by positivity) (q1.trans q4) q2 q3 kap (by positivity) hc₂.le rfl C_Q
  refine q.trans (le_of_eq ?_)
  rw [← pow_mul]
  ring

end C6b

/-- **C6b, the moment law of the stretched dimer.**  Let `q(L)` be the axial quadrupole moment,
about the midpoint, of the ground state of two electrons in the field of two protons at distance
`L`.  Then `L⁶ q(L) → C_Q` along `L = b⁸`, `b → ∞`: for every `ε > 0` there is `b₀` such that
`|L⁶ q(L) - C_Q| ≤ ε` for all natural `b ≥ b₀` and every dimer unit at distance `L = b⁸`.

The reduction to one atom (C5), the expansion of the localised piece (C6a) and Newton's theorem for
hydrogen (K8) are hypotheses. -/
theorem C6b_of (h5 : C5_MomentReduction) (h6 : C6a_MomentExpansion) (hN : K8_NewtonHydrogen) :
    C6b_MomentLaw := by
  intro ε hε
  obtain ⟨C₀, C₁, b₁, h⟩ := C6b.quantitative h5 h6 hN
  have t0 := C6b.tendsto_main
  have t1 : Filter.Tendsto (fun b : ℕ => |C6b.main b - C_Q|
      + C₀ * (1 / (b : ℝ) ^ 48) * |C6b.main b| + C₁ * (1 / (b : ℝ) ^ 6)) Filter.atTop (𝓝 0) := by
    have h1 := ((t0.sub_const C_Q).abs.add
      (((C6b.tendsto_one_div_pow (n := 48) (by norm_num)).const_mul C₀).mul t0.abs)).add
      ((C6b.tendsto_one_div_pow (n := 6) (by norm_num)).const_mul C₁)
    convert h1 using 2
    simp
  obtain ⟨b₂, hb₂⟩ := Filter.eventually_atTop.1 (t1.eventually_le_const hε)
  exact ⟨max b₁ b₂, fun b hb g c u f hu => (h b ((le_max_left _ _).trans hb) g c u f hu).trans
    (hb₂ b ((le_max_right _ _).trans hb))⟩

end D69N
