/-
D69N formalization, the route to `WitnessHartree`: tools for node C6b, the moment law of the
stretched dimer (`D69N/Route/MomentLaw.lean`).  Everything in this file is proved; nothing is
assumed.
-/
module

public import D69N.Route.CertPositive
public import D69N.Route.ResponseProps
public import D69N.Route.StatementsStage2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Tools for the moment law

* `C6b.nrm f`: the norm of `f` in `L²((ℝ³)²)`, with the Cauchy–Schwarz inequality
  (`C6b.abs_integral_mul_le`), the triangle inequality and monotonicity.
* `C6b.Int f c`: `f` is integrable and `∫ f = c`; it makes linear combinations of integrals easy.
* `C6b.ind b`: the indicator function of the configurations with both electrons in the ball of
  radius `b`; `∫ ind_b F → ∫ F` for `b → ∞` (`C6b.tendsto_ind`).
* `C6b.integral_odd`: integrals of functions that are odd in one variable vanish;
  `C6b.integral_quad_zero`: the average of `𝒯(X)` over rotations of `X` vanishes.
* `C6b.Obs O K k`: an observable `O(X)` with the solution `k = K(X) p` of `T k = O p`; the two
  examples are `C6b.obs_z` (`O = X₃`, `k = k_z`) and `C6b.obs_T` (`O = 𝒯(X)`, `k = k_T`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate Topology

namespace D69N

namespace C6b

open ResponseProps

/-! ## The norm of `L²` -/

/-- The norm of `f` in `L²((ℝ³)²)`; `0` if `f` is not in `L²`. -/
noncomputable def nrm {E : Type} [NormedAddCommGroup E] (f : Pos 2 → E) : ℝ := lpNorm f 2 volume

theorem nrm_nonneg {E : Type} [NormedAddCommGroup E] (f : Pos 2 → E) : 0 ≤ nrm f := lpNorm_nonneg

theorem nrm_sq {f : Pos 2 → ℂ} (hf : MemLp f 2 volume) : nrm f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  toReal_eLpNorm_two_sq hf

/-- Cauchy–Schwarz: `|∫ f g| ≤ ‖f‖ ‖g‖`. -/
theorem abs_integral_mul_le {f g : Pos 2 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ nrm f * nrm g := by
  have h : ∫ x, f x * g x = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  rw [h]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [Lp.norm_toLp, Lp.norm_toLp]
  rfl

theorem nrm_mono {E : Type} [NormedAddCommGroup E] {f : Pos 2 → E} {g : Pos 2 → ℝ}
    (hg : MemLp g 2 volume) (h : ∀ x, ‖f x‖ ≤ g x) : nrm f ≤ nrm g :=
  lpNorm_mono_real hg h

theorem nrm_add_le {f g : Pos 2 → ℝ} (hf : MemLp f 2 volume) :
    nrm (fun x => f x + g x) ≤ nrm f + nrm g :=
  lpNorm_add_le hf (by norm_num)

theorem nrm_const_mul (c : ℝ) (f : Pos 2 → ℝ) : nrm (fun x => c * f x) = |c| * nrm f := by
  have h := lpNorm_const_smul (p := 2) c f (volume : Measure (Pos 2))
  exact h

theorem nrm_norm {f : Pos 2 → ℂ} (hf : MemLp f 2 volume) : nrm (fun x => ‖f x‖) = nrm f :=
  lpNorm_norm hf.aestronglyMeasurable 2

/-- `‖f‖ ≤ ‖f‖_{H¹}`. -/
theorem nrm_le_h1N (f : H1Fun 2) : nrm f.ψ ≤ f.h1N := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [nrm_sq f.ψ_memLp]
  have h : 0 ≤ ∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  exact le_add_of_nonneg_right h

/-! ## Values of integrals -/

/-- `f` is integrable and `∫ f = c`. -/
def Int (f : Pos 2 → ℝ) (c : ℝ) : Prop := Integrable f ∧ ∫ x, f x = c

theorem Int.of {f : Pos 2 → ℝ} (h : Integrable f) : Int f (∫ x, f x) := ⟨h, rfl⟩

theorem Int.add {f g : Pos 2 → ℝ} {c d : ℝ} (h : Int f c) (h' : Int g d) :
    Int (fun x => f x + g x) (c + d) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩

theorem Int.sub {f g : Pos 2 → ℝ} {c d : ℝ} (h : Int f c) (h' : Int g d) :
    Int (fun x => f x - g x) (c - d) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩

theorem Int.mul {f : Pos 2 → ℝ} {c : ℝ} (a : ℝ) (h : Int f c) :
    Int (fun x => a * f x) (a * c) :=
  ⟨h.1.const_mul a, by rw [integral_const_mul, h.2]⟩

theorem Int.congr {f g : Pos 2 → ℝ} {c d : ℝ} (h : Int f c) (e : ∀ᵐ x, f x = g x) (e' : c = d) :
    Int g d :=
  ⟨h.1.congr e, by rw [← integral_congr_ae e, h.2, e']⟩

/-! ## The balls -/

/-- The indicator function of `{|X| ≤ b, |Y| ≤ b}`. -/
noncomputable def ind (b : ℝ) (x : Pos 2) : ℝ := if ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b then 1 else 0

theorem ind_cases (b : ℝ) (x : Pos 2) :
    (ind b x = 1 ∧ ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b) ∨ (ind b x = 0 ∧ ¬(‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b)) := by
  unfold ind
  split_ifs with h
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, h⟩

theorem ind_nonneg (b : ℝ) (x : Pos 2) : 0 ≤ ind b x := by
  rcases ind_cases b x with h | h <;> rw [h.1]
  exact zero_le_one

theorem ind_le_one (b : ℝ) (x : Pos 2) : ind b x ≤ 1 := by
  rcases ind_cases b x with h | h <;> rw [h.1]
  exact zero_le_one

theorem measurable_ind (b : ℝ) : Measurable (ind b) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le (measurable_pi_apply 0).norm measurable_const).inter
    (measurableSet_le (measurable_pi_apply 1).norm measurable_const)

theorem ind_negAt (b : ℝ) (i : Fin 2) (x : Pos 2) : ind b (negAt i x) = ind b x := by
  simp only [ind, norm_negAt]

theorem abs_ind_mul_le (b : ℝ) (x : Pos 2) (t : ℝ) : |ind b x * t| ≤ |t| := by
  rw [abs_mul, abs_of_nonneg (ind_nonneg b x)]
  exact mul_le_of_le_one_left (abs_nonneg t) (ind_le_one b x)

theorem integrable_ind {F : Pos 2 → ℝ} (hF : Integrable F) (b : ℝ) :
    Integrable fun x => ind b x * F x :=
  hF.mono ((measurable_ind b).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_ind_mul_le b x (F x))

theorem memLp_ind {F : Pos 2 → ℝ} (hF : MemLp F 2 volume) (b : ℝ) :
    MemLp (fun x => ind b x * F x) 2 volume :=
  hF.of_le ((measurable_ind b).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_ind_mul_le b x (F x))

theorem nrm_ind_le {F : Pos 2 → ℝ} (hF : MemLp F 2 volume) (b : ℝ) :
    nrm (fun x => ind b x * F x) ≤ nrm F := by
  have h : nrm (fun x => |F x|) = nrm F := lpNorm_fun_abs hF.aestronglyMeasurable 2
  rw [← h]
  exact nrm_mono hF.abs fun x => abs_ind_mul_le b x (F x)

/-- `∫_{|X|, |Y| ≤ b} F → ∫ F`. -/
theorem tendsto_ind {F : Pos 2 → ℝ} (hF : Integrable F) :
    Filter.Tendsto (fun b : ℕ => ∫ x, ind b x * F x) Filter.atTop (𝓝 (∫ x, F x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |F x|)
    (fun b => (integrable_ind hF b).aestronglyMeasurable) hF.abs
    (fun b => .of_forall fun x => abs_ind_mul_le b x (F x)) (.of_forall fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (max ‖x 0‖ ‖x 1‖)
  filter_upwards [Filter.eventually_ge_atTop m] with b hb
  have h1 : max ‖x 0‖ ‖x 1‖ ≤ (b : ℝ) := hm.trans (by exact_mod_cast hb)
  rw [ind, ite_eq_left ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩, one_mul]

/-! ## Symmetries -/

theorem integral_comp_negAt_real (i : Fin 2) (F : Pos 2 → ℝ) :
    ∫ x, F (negAt i x) = ∫ x, F x := by
  have h := integral_comp_negAt i fun x => (F x : ℂ)
  simp only [integral_complex_ofReal] at h
  exact_mod_cast h

/-- The integral of a function that is odd in one of the two variables is `0`. -/
theorem integral_odd (i : Fin 2) {F : Pos 2 → ℝ} (h : ∀ᵐ x, F (negAt i x) = -F x) :
    ∫ x, F x = 0 := by
  have h1 := integral_comp_negAt_real i F
  rw [integral_congr_ae h, integral_neg] at h1
  linarith

/-- The cyclic permutation of the coordinates of `ℝ³`. -/
noncomputable def cyc : Isom3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)

theorem quad_cyc (z : E3) : quad z + quad (cyc z) + quad (cyc (cyc z)) = 0 := by
  have h : ∀ (z : E3) (i : Fin 3), cyc z i = z ((finRotate 3).symm i) := fun z i => rfl
  have h0 : (finRotate 3).symm 0 = 2 := by decide
  have h1 : (finRotate 3).symm 1 = 0 := by decide
  have h2 : (finRotate 3).symm 2 = 1 := by decide
  simp only [quad, h, h0, h1, h2]
  ring

/-- The configuration in which the coordinates of the first electron are permuted cyclically. -/
noncomputable def cycX (x : Pos 2) : Pos 2 := ![cyc (x 0), x 1]

theorem integral_comp_cycX (F : Pos 2 → ℝ) : ∫ x, F (cycX x) = ∫ x, F x := by
  have h := (A6_TransportEach_holds 2 ![cyc.symm, LinearIsometryEquiv.refl ℝ E3] (fun _ => 0) 1).1
    fun x => (F x : ℂ)
  have e : ∀ x : Pos 2, pull ![cyc.symm, LinearIsometryEquiv.refl ℝ E3] (fun _ => 0) 1 x
      = cycX x := fun x => by
    funext j
    fin_cases j
    · simp [pull, cycX]
    · simp [pull, cycX]
      rfl
  simp only [e, integral_complex_ofReal] at h
  exact_mod_cast h

/-- `∫ 𝒯(X) F(X,Y) = 0` if `F` is invariant under permutations of the coordinates of `X`. -/
theorem integral_quad_zero {F : Pos 2 → ℝ} (hi : Integrable fun x : Pos 2 => quad (x 0) * F x)
    (h : ∀ x, F (cycX x) = F x) : ∫ x : Pos 2, quad (x 0) * F x = 0 := by
  have h1 := integral_comp_cycX fun x => quad (x 0) * F x
  have h2 := integral_comp_cycX fun x => quad (cyc (x 0)) * F x
  have c0 : ∀ x : Pos 2, cycX x 0 = cyc (x 0) := fun x => rfl
  simp only [h, c0] at h1 h2
  have e : ∀ x : Pos 2, quad (cyc (cyc (x 0))) * F x
      = -(quad (x 0) * F x) - quad (cyc (x 0)) * F x := fun x => by
    have := quad_cyc (x 0)
    rw [show quad (cyc (cyc (x 0))) = -quad (x 0) - quad (cyc (x 0)) by linarith]
    ring
  have m : MeasurePreserving cycX (volume : Measure (Pos 2)) volume := by
    have hc : Measurable cycX := by
      refine measurable_pi_iff.2 fun j => ?_
      fin_cases j
      · exact cyc.continuous.measurable.comp (measurable_pi_apply 0)
      · exact measurable_pi_apply 1
    have hm := volume_preserving_pi (fun j : Fin 2 =>
      (![cyc, LinearIsometryEquiv.refl ℝ E3] : Fin 2 → Isom3) j |>.measurePreserving)
    convert hm using 1
    funext x j
    fin_cases j <;> rfl
  have hi1 : Integrable fun x : Pos 2 => quad (cyc (x 0)) * F x := by
    have := m.integrable_comp_of_integrable hi
    simpa only [Function.comp_def, h, c0] using this
  simp only [e] at h2
  rw [integral_sub (f := fun x : Pos 2 => -(quad (x 0) * F x)) hi.neg hi1, integral_neg] at h2
  linarith

/-! ## Polynomials times the ground state, as real functions -/

theorem measurable_X : Measurable fun x : Pos 2 => x 0 := measurable_pi_apply 0

theorem measurable_Y : Measurable fun x : Pos 2 => x 1 := measurable_pi_apply 1

/-- `Q p ∈ L²` for polynomially bounded `Q`. -/
theorem memLp_poly {Q : E3 → E3 → ℝ} (h : PolyBdd Q) :
    MemLp (fun x : Pos 2 => Q (x 0) (x 1) * pairGs x) 2 volume := h.memLp.re

theorem polyBdd_mul' {P Q : E3 → E3 → ℝ} (hP : PolyBdd P) (hQ : PolyBdd Q) :
    PolyBdd fun X Y => P X Y * Q X Y := by
  obtain ⟨m, C, k, h⟩ := hP
  obtain ⟨m', C', k', h'⟩ := hQ
  refine ⟨m.mul m', C * C', k + k', fun X Y => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (h X Y) (h' X Y) (abs_nonneg _) ((abs_nonneg _).trans (h X Y))).trans
    (le_of_eq ?_)
  rw [pow_add, pow_add]
  ring

theorem polyBdd_one : PolyBdd fun _ _ => 1 := ⟨measurable_const, 1, 0, fun X Y => by simp⟩

/-- A function of `X` alone with `|K| ≤ C (1 + |X|)^k`. -/
theorem polyBdd_left {K : E3 → ℝ} (hK : Measurable K) {C : ℝ} {k : ℕ}
    (h : ∀ z, |K z| ≤ C * (1 + ‖z‖) ^ k) : PolyBdd fun X _ => K X := by
  refine ⟨hK.comp measurable_fst, C, k, fun X Y => (h X).trans ?_⟩
  have h0 : 0 ≤ C * (1 + ‖X‖) ^ k := (abs_nonneg _).trans (h X)
  have h1 : 1 ≤ (1 + ‖Y‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg Y])
  rw [← mul_assoc]
  exact le_mul_of_one_le_right h0 h1

/-- The antisymmetric part `qd(X,Y) - qd(Y,X)` of the quadrupole–dipole term. -/
noncomputable def dq (X Y : E3) : ℝ := qd X Y - qd Y X

theorem polyBdd_qd_swap : PolyBdd fun X Y => qd Y X := by
  obtain ⟨m, C, k, h⟩ := polyBdd_qd
  exact ⟨m.comp measurable_swap, C, k, fun X Y => (h Y X).trans (le_of_eq (by ring))⟩

theorem polyBdd_dq : PolyBdd dq := by
  refine ⟨measurable_qd.sub (measurable_qd.comp measurable_swap), 24, 2, fun X Y => ?_⟩
  have h1 := abs_qd_le X Y
  have h2 := abs_qd_le Y X
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  have h3 : ‖X‖ ^ 2 * ‖Y‖ ≤ (1 + ‖X‖) ^ 2 * (1 + ‖Y‖) ^ 2 := by
    refine mul_le_mul (pow_le_pow_left₀ hX (by linarith) 2) ?_ hY (by positivity)
    nlinarith
  have h4 : ‖Y‖ ^ 2 * ‖X‖ ≤ (1 + ‖X‖) ^ 2 * (1 + ‖Y‖) ^ 2 := by
    rw [mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_left₀ hY (by linarith) 2) (by positivity) (by positivity)
    nlinarith
  rw [dq]
  refine (abs_sub _ _).trans ?_
  linarith

theorem polyBdd_quartic : PolyBdd fun X Y => (‖X‖ + ‖Y‖) ^ 4 := by
  refine ⟨by fun_prop, 1, 4, fun X Y => ?_⟩
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  rw [abs_of_nonneg (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4

/-! ## Observables and their responses -/

/-- `(α + β |X|) H(X) p` solves `T k = H(X) p` for `H` harmonic of degree `l`, `l α = (l + 1) β`,
`(l + 1) β = 1`. -/
theorem exists_solution {l : ℕ} {H : E3 → ℝ} (hD : HarmData l H) {C : ℝ}
    (hH : ∀ z, |H z| ≤ C * (‖z‖ * (1 + ‖z‖))) {α β : ℝ} (h1 : l * α = 1) (h2 : (l + 1) * β = 1) :
    ∃ k : H1Fun 2,
      (∀ x, k.ψ x = (((α + β * ‖x 0‖) * H (x 0) * pairGs x : ℝ) : ℂ)) ∧
      WeakEq pairPot k fun x => ((H (x 0) * pairGs x : ℝ) : ℂ) := by
  obtain ⟨f, hf, ef⟩ := H6_of_harm hD α β
  have ef' : WeakEq (labPot (fun _ => {0}) ∅ (1 / 2)) f
      fun x => ((Gr H l α β (x 0) : ℝ) : ℂ) := by
    rw [funext HydrogenGap.labPot_atom]
    exact ef
  have w := weakEq_tens PairGap.blocks (memLp_Gr hD hH α β) (MemLp.zero' (p := 2)) ef'
    PairGap.weakEq_hydFun
  simp only [PairGap.labPot_add_labPot] at w
  rw [← pairPot_eq_labPot] at w
  have b0 : ∀ x : Pos 2, resL PairGap.blocks x 0 = x 0 := fun _ => rfl
  have b1 : ∀ x : Pos 2, resR PairGap.blocks x 0 = x 1 := fun _ => rfl
  refine ⟨H1Fun.tens PairGap.blocks f HydrogenGap.hydFun, fun x => ?_, ?_⟩
  · change f.ψ _ * HydrogenGap.hydFun.ψ _ = _
    rw [hf, HydrogenGap.hydFun_ψ, resp, b0, b1, pairGs, ← Complex.ofReal_mul]
    congr 1
    ring
  · convert w using 1
    funext x
    simp only [tens, mul_zero, add_zero, HydrogenGap.hydFun_ψ, b0, b1, Gr, h1, h2, pairGs,
      ← Complex.ofReal_mul]
    congr 1
    ring

/-- An observable `O(X)` of the first electron, at most quadratic, with average `0`, and the
solution `k = K(X) p`, `k ⟂ p`, of `T k = O p`. -/
structure Obs (O K : E3 → ℝ) (k : H1Fun 2) : Prop where
  /-- `O` is measurable. -/
  measO : Measurable O
  /-- `O` is at most quadratic. -/
  leO : ∀ z, |O z| ≤ 1 + ‖z‖ ^ 2
  /-- `K` is polynomially bounded. -/
  polyK : PolyBdd fun X _ => K X
  /-- `k = K(X) p`. -/
  eqK : ∀ x, k.ψ x = ((K (x 0) * pairGs x : ℝ) : ℂ)
  /-- `T k = O p`. -/
  eqn : WeakEq pairPot k fun x => ((O (x 0) * pairGs x : ℝ) : ℂ)
  /-- `⟨p, O p⟩ = 0`. -/
  zeroO : ∫ x : Pos 2, O (x 0) * pairGs x ^ 2 = 0
  /-- `⟨p, O p⟩ = 0`, restricted to the balls. -/
  zeroB : ∀ b : ℝ, ∫ x : Pos 2, ind b x * (O (x 0) * pairGs x ^ 2) = 0
  /-- `⟨p, k⟩ = 0`. -/
  zeroK : ∫ x : Pos 2, K (x 0) * pairGs x ^ 2 = 0

theorem Obs.polyO {O K : E3 → ℝ} {k : H1Fun 2} (h : Obs O K k) : PolyBdd fun X _ => O X := by
  refine polyBdd_left h.measO (C := 1) (k := 2) fun z => (h.leO z).trans ?_
  nlinarith [norm_nonneg z]

theorem integrable_poly {Q : E3 → E3 → ℝ} (h : PolyBdd Q) :
    Integrable fun x : Pos 2 => Q (x 0) (x 1) * pairGs x ^ 2 := by
  refine ((memLp_poly h).integrable_mul (memLp_poly polyBdd_one)).congr (.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  ring

/-- `X₃` with `k_z = (1 + |X|/2) X₃ p`. -/
theorem obs_z : ∃ k, Obs (fun X => X 2) (fun X => (1 + ‖X‖ / 2) * X 2) k := by
  obtain ⟨k, h1, h2⟩ := exists_solution (harmData_coord 2) (coord_bound 2) (α := 1) (β := 1 / 2)
    (by norm_num) (by norm_num)
  have o : ∀ x : Pos 2, negAt 0 x 0 = -x 0 := fun x => by simp [negAt]
  refine ⟨k, measurable_coord 2, fun z => ?_, ?_, fun x => ?_, h2, ?_, fun b => ?_, ?_⟩
  · have h3 := abs_coord_le z 2
    nlinarith [sq_nonneg (‖z‖ - 1)]
  · refine polyBdd_left (by have := measurable_coord 2; fun_prop) (C := 1) (k := 2) fun z => ?_
    have h3 := abs_coord_le z 2
    have h4 := norm_nonneg z
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + ‖z‖ / 2)]
  · rw [h1]
    congr 1
    ring
  · exact integral_odd 0 (.of_forall fun x => by
      rw [o, pairGs_negAt, PiLp.neg_apply]
      ring)
  · exact integral_odd 0 (.of_forall fun x => by
      rw [o, pairGs_negAt, PiLp.neg_apply, ind_negAt]
      ring)
  · exact integral_odd 0 (.of_forall fun x => by
      rw [o, pairGs_negAt, PiLp.neg_apply, norm_neg]
      ring)

/-- `𝒯(X)` with `k_T = (½ + |X|/3) 𝒯(X) p`. -/
theorem obs_T : ∃ k, Obs quad (fun X => (1 / 2 + ‖X‖ / 3) * quad X) k := by
  obtain ⟨k, h1, h2⟩ := exists_solution harmData_quadrupole quad_bound (α := 1 / 2) (β := 1 / 3)
    (by norm_num) (by norm_num)
  have n0 : ∀ x : Pos 2, ‖cycX x 0‖ = ‖x 0‖ := fun x => cyc.norm_map (x 0)
  have n1 : ∀ x : Pos 2, cycX x 1 = x 1 := fun x => rfl
  have pq : PolyBdd fun X _ => quad X :=
    polyBdd_left measurable_quad (C := 1) (k := 2) fun z => (CertPos.abs_quad_le z).trans (by
      nlinarith [norm_nonneg z])
  have pk : PolyBdd fun X _ => (1 / 2 + ‖X‖ / 3) * quad X := by
    refine polyBdd_left (by have := measurable_quad; fun_prop) (C := 1) (k := 3) fun z => ?_
    have h3 := CertPos.abs_quad_le z
    have h4 := norm_nonneg z
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / 2 + ‖z‖ / 3),
      pow_nonneg h4 3, pow_nonneg h4 2]
  have g : ∀ x : Pos 2, pairGs (cycX x) = pairGs x := fun x => by
    simp only [pairGs, hyd, n0, n1]
  refine ⟨k, measurable_quad, fun z => ?_, pk, fun x => ?_, h2, ?_, fun b => ?_, ?_⟩
  · linarith [CertPos.abs_quad_le z]
  · rw [h1]
    congr 1
    ring
  · exact integral_quad_zero (integrable_poly pq) fun x => by rw [g]
  · have h3 := integral_quad_zero (F := fun x => ind b x * pairGs x ^ 2)
      ((integrable_ind (integrable_poly pq) b).congr (.of_forall fun x => by ring)) fun x => by
        simp only [g, ind, n0, n1]
    rw [← h3]
    exact integral_congr_ae (.of_forall fun x => by ring)
  · have h3 := integral_quad_zero (F := fun x => (1 / 2 + ‖x 0‖ / 3) * pairGs x ^ 2)
      ((integrable_poly pk).congr (.of_forall fun x => by ring)) fun x => by
        simp only [g, n0]
    rw [← h3]
    exact integral_congr_ae (.of_forall fun x => by ring)

end C6b

end D69N
