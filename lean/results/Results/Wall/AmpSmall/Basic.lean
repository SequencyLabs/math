import Results.Wall.Defs

/-! Helpers for package A54: translated orbitals, supports, polynomials, small cubes. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.AmpSmallAux

/-- The translated orbital as a function. -/
lemma shift_ae (p : E3) (φ : Orbital) : ∀ᵐ x, shiftOrb p φ x = φ (x - p) :=
  Lp.coeFn_compMeasurePreserving φ (measurePreserving_sub_right volume p)

/-- Translation preserves the norm. -/
lemma norm_shift (p : E3) (φ : Orbital) : ‖shiftOrb p φ‖ = ‖φ‖ :=
  Lp.norm_compMeasurePreserving φ (measurePreserving_sub_right volume p)

/-- Translation preserves inner products. -/
lemma inner_shift (p : E3) (φ χ : Orbital) :
    (inner ℂ (shiftOrb p φ) (shiftOrb p χ) : ℂ) = inner ℂ φ χ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E3 => x - p)
    (measurePreserving_sub_right volume p)).inner_map_map φ χ

/-- Translation by zero. -/
lemma shift_zero (φ : Orbital) : shiftOrb 0 φ = φ := by
  refine Lp.ext ?_
  filter_upwards [shift_ae 0 φ] with x hx
  rw [hx, sub_zero]

/-- A larger set of support. -/
lemma suppIn_mono {U V : Set E3} (h : U ⊆ V) {f : Orbital} (hf : SuppIn U f) : SuppIn V f := by
  filter_upwards [hf] with x hx hV
  exact hx fun hU => hV (h hU)

/-- The support of a multiple. -/
lemma suppIn_smul {U : Set E3} {f : Orbital} (hf : SuppIn U f) (c : ℂ) : SuppIn U (c • f) := by
  filter_upwards [hf, Lp.coeFn_smul c f] with x hx h hU
  rw [h, Pi.smul_apply, hx hU, smul_zero]

/-- The support of a difference. -/
lemma suppIn_sub {U : Set E3} {f g : Orbital} (hf : SuppIn U f) (hg : SuppIn U g) :
    SuppIn U (f - g) := by
  filter_upwards [hf, hg, Lp.coeFn_sub f g] with x h1 h2 h hU
  rw [h, Pi.sub_apply, h1 hU, h2 hU, sub_zero]

/-- The support of a translate. -/
lemma suppIn_shift {z : E3} {r : ℝ} {f : Orbital} (hf : SuppIn (Metric.ball z r) f) (p : E3) :
    SuppIn (Metric.ball (z + p) r) (shiftOrb p f) := by
  have hq := (measurePreserving_sub_right (volume : Measure E3) p).quasiMeasurePreserving
  filter_upwards [shift_ae p f, hq.ae hf] with x h1 h2 h3
  rw [h1]
  refine h2 fun h => h3 ?_
  rw [Metric.mem_ball, dist_eq_norm] at h ⊢
  rwa [show x - (z + p) = x - p - z by abel]

/-- Orbitals with disjoint supports are orthogonal. -/
lemma inner_disjoint {U V : Set E3} (h : Disjoint U V) {f g : Orbital} (hf : SuppIn U f)
    (hg : SuppIn V g) : (inner ℂ f g : ℂ) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  by_cases hx : x ∈ U
  · rw [h2 (Set.disjoint_left.1 h hx), inner_zero_right, Pi.zero_apply]
  · rw [h1 hx, inner_zero_left, Pi.zero_apply]

/-- A cube of side `h` lies in the ball of radius `h` about a point of the cube. -/
lemma exists_centre {h : ℝ} (hh : 0 < h) (q : E3) :
    ∃ z ∈ cell h q, cell h q ⊆ Metric.ball z h := by
  refine ⟨WithLp.toLp 2 fun a => q a + h / 2, fun a => ?_, fun y hy => ?_⟩
  · simp only
    constructor <;> linarith
  · have key : ∀ a, (y a - (q a + h / 2)) ^ 2 ≤ (h / 2) ^ 2 := fun a => by
      obtain ⟨h1, h2⟩ := hy a
      exact sq_le_sq' (by linarith) (by linarith)
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hh.le ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    nlinarith [key 0, key 1, key 2]

/-- A translate of a polynomial of degree less than `d` is one. -/
lemma isPoly_shift {d : ℕ} {F : E3 → ℂ} (hF : IsPoly d F) (a : E3) :
    IsPoly d fun x => F (x + a) := by
  obtain ⟨p, hp, hF⟩ := hF
  let τ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i : ℂ)
  have hev : ∀ (v : Fin 3 → ℂ) (r : MvPolynomial (Fin 3) ℂ),
      MvPolynomial.eval v (τ r) = MvPolynomial.eval (fun i => v i + (a i : ℂ)) r := by
    intro v r
    induction r using MvPolynomial.induction_on with
    | C c => simp [τ]
    | add r s hr hs => simp only [map_add, hr, hs]
    | mul_X r i hr =>
      rw [map_mul, map_mul, map_mul, hr]
      simp [τ]
  refine ⟨τ p, lt_of_le_of_lt ?_ hp, fun x => ?_⟩
  · conv_lhs => rw [p.as_sum, map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun e he => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h0 : ∀ c : ℂ, (τ (MvPolynomial.C c)).totalDegree = 0 := fun c => by simp [τ]
    rw [h0, zero_add]
    refine le_trans ?_ (MvPolynomial.le_totalDegree he)
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) (Finset.sum_le_sum fun i _ => ?_)
    simp only [map_pow]
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    refine le_trans (Nat.mul_le_mul_left _ (?_ : _ ≤ 1)) (mul_one _).le
    have h1 : τ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (a i : ℂ) := by simp [τ]
    rw [h1]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X _).le
    · rw [MvPolynomial.totalDegree_C]
      exact zero_le_one
  · show F (x + a) = _
    rw [hF, hev]
    simp

/-- `f` is orthogonal to the polynomials of degree less than `m`, in each spin component. -/
def PolyOrth (m : ℕ) (f : Orbital) : Prop :=
  ∀ F : E3 → ℂ, IsPoly m F → ∀ s, ∫ x, starRingEnd ℂ ((f x) s) * F x = 0

/-- Multiples keep the orthogonality. -/
lemma polyOrth_smul {m : ℕ} {f : Orbital} (hf : PolyOrth m f) (c : ℂ) : PolyOrth m (c • f) := by
  intro F hF s
  have h : (fun x => starRingEnd ℂ (((c • f : Orbital) x) s) * F x)
      =ᵐ[volume] fun x => starRingEnd ℂ c * (starRingEnd ℂ ((f x) s) * F x) := by
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  rw [integral_congr_ae h, integral_const_mul, hf F hF s, mul_zero]

/-- Translates keep the orthogonality. -/
lemma polyOrth_shift {m : ℕ} {f : Orbital} (hf : PolyOrth m f) (p : E3) :
    PolyOrth m (shiftOrb p f) := by
  intro F hF s
  have h : (fun x => starRingEnd ℂ ((shiftOrb p f x) s) * F x)
      =ᵐ[volume] fun x => starRingEnd ℂ ((f (x - p)) s) * F x := by
    filter_upwards [shift_ae p f] with x hx
    rw [hx]
  rw [integral_congr_ae h,
    ← integral_add_right_eq_self (fun x => starRingEnd ℂ ((f (x - p)) s) * F x) p]
  simp only [add_sub_cancel_right]
  exact hf _ (isPoly_shift hF p) s

/-- `h log(1/h)^k` tends to zero. -/
lemma tendsto_mul_log (k : ℕ) :
    Tendsto (fun h : ℝ => h * Real.log (1 / h) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, one_mul, add_zero, one_div, div_inv_eq_mul]
  rw [mul_comm]

/-- All smallness conditions on the side of the cube. -/
lemma exists_small {ρ ε₀ h₀ C : ℝ} (hρ : 0 < ρ) (hε : 0 < ε₀) (hh : 0 < h₀) (A : ℕ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ →
      h ≤ h₀ ∧ h ≤ ρ / 4 ∧ 1 ≤ Real.log (1 / h) ∧ ε₀ / ρ ≤ Real.log (1 / h) ∧
        h * Real.log (1 / h) ^ 3 ≤ ε₀ / 64 ∧
        C * (h * Real.log (1 / h) ^ (3 * A)) * (2 / ε₀) ^ A ≤ 1 / 100 := by
  have hlog : Tendsto (fun h : ℝ => Real.log (1 / h)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h5 : Tendsto (fun h : ℝ => C * (h * Real.log (1 / h) ^ (3 * A)) * (2 / ε₀) ^ A)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_mul_log (3 * A)).const_mul C).mul_const ((2 / ε₀) ^ A)
  have key : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ h₀ ∧ h ≤ ρ / 4 ∧ 1 ≤ Real.log (1 / h) ∧
      ε₀ / ρ ≤ Real.log (1 / h) ∧ h * Real.log (1 / h) ^ 3 ≤ ε₀ / 64 ∧
        C * (h * Real.log (1 / h) ^ (3 * A)) * (2 / ε₀) ^ A ≤ 1 / 100 := by
    filter_upwards [hid.eventually_le_const hh,
      hid.eventually_le_const (show (0 : ℝ) < ρ / 4 by linarith),
      hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (ε₀ / ρ),
      (tendsto_mul_log 3).eventually_le_const (show (0 : ℝ) < ε₀ / 64 by linarith),
      h5.eventually_le_const (show (0 : ℝ) < 1 / 100 by norm_num)] with h a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  obtain ⟨h₁, h₁0, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  exact ⟨h₁, h₁0, fun h h0 h1 => hs ⟨h0, h1⟩⟩

end Results.Wall.AmpSmallAux
