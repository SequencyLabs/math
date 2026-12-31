/-
D69N formalization, the route to `WitnessHartree`: node C4, auxiliary file: the ramps of a partition
of unity, and the tails of the gradient of an eigenfunction.  Everything here is proved.
-/
module

public import D69N.Route.Commutator
public import D69N.Route.ComponentEquation
public import D69N.Route.Localisation
public import D69N.Route.StatementsStage2

/-!
# Node C4: ramps and gradient tails

Let `y_i` be finitely many centres and `far y ρ j` the set of configurations in which electron `j`
is at distance `> ρ` from all of them.

* `C4.integral_dwt_le`: for a partition of unity of radius `b` the derivative of the weight
  `∏_l χ_{lab l}(x_l)` in the coordinates of electron `j` lives on `far y (b/2) j` and is at most
  `√A₀/b`.
* `C4.grad_tail_le`: if `(-½Δ + V) f = e f`, `V = coulOn Y`, then
  `∫_{far y β j} |∂_{ja} f|² ≤ K ∫_{far y (β/2) j} |f|²`, with `K` depending on `|e|`, the number of
  electrons, the number of protons and the constant of a partition of unity of radius `β`.  This is
  the first identity of A7 with the cut-off `χ_none(x_j)`.
* `C4.norm_bform_le`: if the mass of `f` and of `∇f` on the ramps of `G` is at most `κ²`, then
  `|½ ⟨∇h, ∇(G f)⟩ + ⟨h, (V - e) G f⟩| ≤ 3 N κ ‖h‖_{H¹}` for all `h ∈ H¹`.  This is the second
  identity of A7 and the density of test functions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace D69N.C4

variable {n m N : ℕ}

/-! ## Configurations with an electron far from all centres -/

/-- The configurations in which electron `j` is at distance `> ρ` from all centres `y_i`. -/
def far (y : Fin m → E3) (ρ : ℝ) (j : Fin n) : Set (Pos n) := {x | ∀ i, ρ < ‖x j - y i‖}

theorem measurableSet_far (y : Fin m → E3) (ρ : ℝ) (j : Fin n) : MeasurableSet (far y ρ j) := by
  have h : far y ρ j = ⋂ i, {x : Pos n | ρ < ‖x j - y i‖} := by
    ext x
    simp [far]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)

theorem integrable_sq {f : Pos n → ℂ} (hf : MemLp f 2 volume) : Integrable fun x => ‖f x‖ ^ 2 :=
  ((memLp_two_iff f).1 hf).2

/-- A weight that is at most `K` and vanishes outside `far y ρ j`. -/
theorem integral_le_far {y : Fin m → E3} {ρ K : ℝ} {j : Fin n} {W : Pos n → ℝ} {f : Pos n → ℂ}
    (hf : MemLp f 2 volume) (h0 : ∀ x, 0 ≤ W x) (hK : ∀ x, W x ≤ K)
    (hz : ∀ x i, ‖x j - y i‖ ≤ ρ → W x = 0) :
    ∫ x, W x * ‖f x‖ ^ 2 ≤ K * ∫ x in far y ρ j, ‖f x‖ ^ 2 := by
  rw [← integral_const_mul, ← integral_indicator (measurableSet_far y ρ j)]
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (h0 x) (sq_nonneg _))
    (((integrable_sq hf).const_mul K).indicator (measurableSet_far y ρ j)) (.of_forall fun x => ?_)
  by_cases hx : x ∈ far y ρ j
  · simp only [Set.indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)
  · simp only [Set.indicator_of_notMem hx]
    simp only [far, Set.mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨i, hi⟩ := hx
    rw [hz x i hi, zero_mul]

/-! ## The weights of a partition of unity -/

section Partition
variable {A₀ b : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}

theorem abs_le_one (hχ : IsPartition A₀ b y χ) (o : Option (Fin m)) (z : E3) : |χ o z| ≤ 1 := by
  refine (sq_le_one_iff_abs_le_one _).1 ?_
  rw [← hχ.sum_sq z]
  exact Finset.single_le_sum (f := fun o => χ o z ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ o)

/-- `∑_o (∂_a χ_o)² ≤ A₀/b²`. -/
theorem sum_apply_sq_le (hχ : IsPartition A₀ b y χ) (z : E3) (a : Fin 3) :
    ∑ o, fderiv ℝ (χ o) z (EuclideanSpace.single a 1) ^ 2 ≤ A₀ / b ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun o _ => ?_) (hχ.grad_le z)
  rw [← A4.sum_apply_sq (fderiv ℝ (χ o) z)]
  exact Finset.single_le_sum
    (f := fun a => fderiv ℝ (χ o) z (EuclideanSpace.single a 1) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem fderiv_sq_le (hχ : IsPartition A₀ b y χ) (o : Option (Fin m)) (z : E3) (a : Fin 3) :
    fderiv ℝ (χ o) z (EuclideanSpace.single a 1) ^ 2 ≤ A₀ / b ^ 2 :=
  (Finset.single_le_sum (f := fun o => fderiv ℝ (χ o) z (EuclideanSpace.single a 1) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ o)).trans (sum_apply_sq_le hχ z a)

theorem const_nonneg (hχ : IsPartition A₀ b y χ) : 0 ≤ A₀ / b ^ 2 :=
  (sq_nonneg _).trans (fderiv_sq_le hχ none 0 0)

theorem dwt_sq_le (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) (x : Pos n) : A4.dwt χ lab j a x ^ 2 ≤ A₀ / b ^ 2 := by
  refine le_trans ?_ (sum_apply_sq_le hχ (x j) a)
  rw [← A4.sum_dwt_sq hχ j a x]
  exact Finset.single_le_sum (f := fun lab => A4.dwt χ lab j a x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ lab)

theorem dwt_eq_zero (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) {x : Pos n} {i : Fin m} (h : ‖x j - y i‖ ≤ b / 2) : A4.dwt χ lab j a x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [ite_true]
  rw [hχ.grad_zero i (x j) h (lab j), zero_apply]

/-- `∫ (∂_{ja} X_lab)² |f|² ≤ (A₀/b²) ∫_{far y (b/2) j} |f|²`. -/
theorem integral_dwt_le (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n)
    (a : Fin 3) {f : Pos n → ℂ} (hf : MemLp f 2 volume) :
    ∫ x, A4.dwt χ lab j a x ^ 2 * ‖f x‖ ^ 2
      ≤ A₀ / b ^ 2 * ∫ x in far y (b / 2) j, ‖f x‖ ^ 2 :=
  integral_le_far hf (fun _ => sq_nonneg _) (dwt_sq_le hχ lab j a) fun x i h => by
    rw [dwt_eq_zero hχ lab j a h, zero_pow two_ne_zero]

theorem rd_wt (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) (j : Fin n) (a : Fin 3)
    (x : Pos n) : ResponseProps.rd (A4.wt χ lab) j a x = A4.dwt χ lab j a x := by
  have h := A4.partialDeriv_wt hχ.smooth lab j a x
  rw [ResponseProps.partialDeriv_ofReal
    ((A4.contDiff_wt hχ.smooth lab).differentiable (by simp))] at h
  exact_mod_cast h

/-- The weight of a labelling is smooth and bounded, with bounded derivatives. -/
theorem isMult_wt (hχ : IsPartition A₀ b y χ) (lab : Fin n → Option (Fin m)) :
    ResponseProps.IsMult (A4.wt χ lab) where
  smooth := A4.contDiff_wt hχ.smooth lab
  bdd := ⟨1, fun x => by
    rw [A4.wt, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => abs_le_one hχ _ _⟩
  bdd' := ⟨Real.sqrt (A₀ / b ^ 2), fun j a x => by
    rw [rd_wt hχ]
    exact Real.abs_le_sqrt (dwt_sq_le hχ lab j a x)⟩

/-! ## The cut-off of one electron -/

/-- `χ_none(x_j)`: `1` if electron `j` is far from all centres, `0` if it is near a centre. -/
noncomputable def cutG (χ : Option (Fin m) → E3 → ℝ) (j : Fin n) (x : Pos n) : ℝ := χ none (x j)

theorem rd_cutG (hχ : IsPartition A₀ b y χ) (j l : Fin n) (a : Fin 3) (x : Pos n) :
    ResponseProps.rd (cutG χ j) l a x
      = if l = j then fderiv ℝ (χ none) (x j) (EuclideanSpace.single a 1) else 0 := by
  have h : HasFDerivAt (cutG χ j)
      ((fderiv ℝ (χ none) (x j)).comp (ContinuousLinearMap.proj j)) x :=
    (((hχ.smooth none).differentiable (by simp) (x j)).hasFDerivAt).comp x (hasFDerivAt_apply j x)
  rw [ResponseProps.rd, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  split_ifs with hl
  · rw [hl, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (Ne.symm hl), map_zero]

theorem isMult_cutG (hχ : IsPartition A₀ b y χ) (j : Fin n) :
    ResponseProps.IsMult (cutG χ j) where
  smooth := (hχ.smooth none).comp (contDiff_apply ℝ (fun _ : Fin n => E3) j)
  bdd := ⟨1, fun x => abs_le_one hχ none (x j)⟩
  bdd' := ⟨Real.sqrt (A₀ / b ^ 2), fun l a x => by
    rw [rd_cutG hχ]
    split_ifs
    · exact Real.abs_le_sqrt (fderiv_sq_le hχ none (x j) a)
    · rw [abs_zero]
      exact Real.sqrt_nonneg _⟩

theorem none_eq_zero (hχ : IsPartition A₀ b y χ) {z : E3} {i : Fin m} (h : ‖z - y i‖ ≤ b / 2) :
    χ none z = 0 := by
  have h1 := hχ.sum_sq z
  rw [Fintype.sum_option] at h1
  have h2 : (1 : ℝ) ≤ ∑ i, χ (some i) z ^ 2 := by
    have h3 := Finset.single_le_sum (f := fun i => χ (some i) z ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    simpa only [hχ.one i z h, one_pow] using h3
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))

theorem none_sq_eq_one (hχ : IsPartition A₀ b y χ) {z : E3} (h : ∀ i, b < ‖z - y i‖) :
    χ none z ^ 2 = 1 := by
  have h1 := hχ.sum_sq z
  rw [Fintype.sum_option, Finset.sum_eq_zero fun i _ => ?_, add_zero] at h1
  · exact h1
  · rw [hχ.supp i z (h i).le, zero_pow two_ne_zero]

end Partition

/-! ## Tails of the gradient -/

/-- Lower bound of the form: `¼ ‖∇f‖² - (∑_j |C_j|²) ‖f‖² ≤ sform V f` for `V = labPot C R c` with
`c ≥ 0`. -/
theorem sform_ge (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) {c : ℝ} (hc : 0 ≤ c)
    (f : H1Fun N) : 1 / 4 * ScalarSpace.kin f - (∑ j, ((C j).card : ℝ) ^ 2) * f.nSq
      ≤ sform (labPot C R c) f := by
  have hr := (ScalarSpace.isWeight_repul R).integrable f
  have hq := (ScalarSpace.isWeight_attr C).integrable f
  have hrq : Integrable fun x => ScalarSpace.repul R x * ‖f.ψ x‖ ^ 2
    - ScalarSpace.attr C x * ‖f.ψ x‖ ^ 2 := hr.sub hq
  have h0 : 0 ≤ ∫ x, ScalarSpace.repul R x * ‖f.ψ x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg ((ScalarSpace.isWeight_repul R).nonneg x) (sq_nonneg _)
  have h1 := ScalarSpace.integral_attr_le C f
  have h2 : 0 ≤ c * f.nSq := mul_nonneg hc (ScalarSpace.nSq_nonneg f)
  have e : ∀ x, labPot C R c x * ‖f.ψ x‖ ^ 2 = ScalarSpace.repul R x * ‖f.ψ x‖ ^ 2
      - ScalarSpace.attr C x * ‖f.ψ x‖ ^ 2 + c * ‖f.ψ x‖ ^ 2 := fun x => by
    simp only [labPot, ScalarSpace.repul, ScalarSpace.attr]
    ring
  have h3 : sform (labPot C R c) f = 1 / 2 * ScalarSpace.kin f
      + ((∫ x, ScalarSpace.repul R x * ‖f.ψ x‖ ^ 2)
      - (∫ x, ScalarSpace.attr C x * ‖f.ψ x‖ ^ 2) + c * f.nSq) := by
    simp only [sform, e]
    rw [integral_add hrq ((integrable_sq f.ψ_memLp).const_mul c), integral_sub hr hq,
      integral_const_mul]
    rfl
  rw [h3]
  linarith [ScalarSpace.kin_nonneg f]

theorem nucRep_nonneg (Y : Finset E3) : 0 ≤ nucRep Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    zero_le_two

/-- `‖u‖² ≤ 2 ‖u + v‖² + 2 ‖v‖²`. -/
theorem norm_sq_le_two (u v : ℂ) : ‖u‖ ^ 2 ≤ 2 * ‖u + v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by simpa using norm_sub_le (u + v) v
  nlinarith [norm_nonneg u, sq_nonneg (‖u + v‖ - ‖v‖)]

/-- **Tails of the gradient.**  Let `(-½Δ + V) f = e f`, `V = coulOn Y`, and `χ` a partition of
unity of radius `β` for the centres `y`, with constant `A₁`.  Then, with `B = A₁/β²`,
`∫_{far y β j} |∂_{ja} f|² ≤ (8 (|e| + N |Y|² + 3B/2) + 2B) ∫_{far y (β/2) j} |f|²`. -/
theorem grad_tail_le {A₁ β : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}
    (hχ : IsPartition A₁ β y χ) {Y : Finset E3} {e : ℝ} {f : H1Fun N}
    (hf : WeakEq (coulOn Y Finset.univ) f fun x => (e : ℂ) * f.ψ x) (j : Fin N) (a : Fin 3) :
    ∫ x in far y β j, ‖f.grad j a x‖ ^ 2
      ≤ (8 * (|e| + N * (Y.card : ℝ) ^ 2 + 3 / 2 * (A₁ / β ^ 2)) + 2 * (A₁ / β ^ 2))
        * ∫ x in far y (β / 2) j, ‖f.ψ x‖ ^ 2 := by
  have hV : coulOn Y (Finset.univ : Finset (Fin N))
      = labPot (fun _ => Y) (allPairs N) (nucRep Y) := funext (A8.coulOn_univ_eq_labPot Y)
  rw [hV] at hf
  set B := A₁ / β ^ 2 with hB
  have hB0 : 0 ≤ B := const_nonneg hχ
  set τ := ∫ x in far y (β / 2) j, ‖f.ψ x‖ ^ 2 with hτ
  have hτ0 : 0 ≤ τ := integral_nonneg fun _ => sq_nonneg _
  have hm := isMult_cutG hχ j
  set g := ResponseProps.mulR hm f with hg
  -- the mass of `g`
  have hgn : g.nSq ≤ τ := by
    rw [hg, ResponseProps.nSq_mulR, ← one_mul τ]
    refine integral_le_far f.ψ_memLp (fun _ => sq_nonneg _)
      (fun x => (sq_le_one_iff_abs_le_one _).2 (abs_le_one hχ none (x j))) fun x i h => ?_
    rw [cutG, none_eq_zero hχ h, zero_pow two_ne_zero]
  have hd : ∀ (l : Fin N) (c : Fin 3), ∫ x, ResponseProps.rd (cutG χ j) l c x ^ 2 * ‖f.ψ x‖ ^ 2
      ≤ if l = j then B * τ else 0 := fun l c => by
    simp only [rd_cutG hχ]
    split_ifs with hl
    · refine integral_le_far f.ψ_memLp (fun _ => sq_nonneg _)
        (fun x => fderiv_sq_le hχ none (x j) c) fun x i h => ?_
      rw [hχ.grad_zero i (x j) h none, zero_apply, zero_pow two_ne_zero]
    · simp
  -- the energy of `g`
  have hE : sform (labPot (fun _ => Y) (allPairs N) (nucRep Y)) g
      ≤ e * g.nSq + 3 / 2 * (B * τ) := by
    have h1 := A7_first hf hm.smooth (g := g) ⟨max hm.bdd.choose hm.bdd'.choose, fun x =>
      ⟨(hm.bdd.choose_spec x).trans (le_max_left _ _), fun l c => by
        rw [ResponseProps.partialDeriv_ofReal (hm.smooth.differentiable (by simp)),
          Complex.norm_real]
        exact (hm.bdd'.choose_spec l c x).trans (le_max_right _ _)⟩⟩ .rfl
    simp only [ResponseProps.partialDeriv_ofReal (hm.smooth.differentiable (by simp)),
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have h2 : ∑ l, ∑ c, ∫ x, ResponseProps.rd (cutG χ j) l c x ^ 2 * ‖f.ψ x‖ ^ 2
        ≤ ∑ l : Fin N, ∑ _c : Fin 3, if l = j then B * τ else 0 :=
      Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun c _ => hd l c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    push_cast at h2
    linarith
  have hk : ScalarSpace.kin g ≤ 4 * (|e| + N * (Y.card : ℝ) ^ 2 + 3 / 2 * B) * τ := by
    have h1 := sform_ge (fun _ => Y) (allPairs N) (nucRep_nonneg Y) g
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : e * g.nSq ≤ |e| * τ :=
      (mul_le_mul_of_nonneg_right (le_abs_self e) (ScalarSpace.nSq_nonneg g)).trans
        (mul_le_mul_of_nonneg_left hgn (abs_nonneg e))
    have h3 : (N * (Y.card : ℝ) ^ 2) * g.nSq ≤ (N * (Y.card : ℝ) ^ 2) * τ :=
      mul_le_mul_of_nonneg_left hgn (by positivity)
    linarith
  have hk2 : ∫ x, ‖g.grad j a x‖ ^ 2 ≤ ScalarSpace.kin g := by
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => ScalarSpace.kinOf_nonneg g l)
      (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun a => ∫ x, ‖g.grad j a x‖ ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)
  -- the gradient of `f` on the set where the cut-off is `±1`
  have h3 := hd j a
  rw [ite_eq_left rfl] at h3
  have i1 := (integrable_sq (g.grad_memLp j a)).const_mul 2
  have i2 : Integrable fun x => 2 * (ResponseProps.rd (cutG χ j) j a x ^ 2 * ‖f.ψ x‖ ^ 2) := by
    refine Integrable.const_mul ?_ 2
    have h4 := integrable_sq (ResponseProps.memLp_bdd_mul (hm.continuous_rd j a)
      (hm.bdd'.imp fun _ h => h j a) f.ψ_memLp)
    simpa only [ResponseProps.norm_ofReal_mul_sq] using h4
  have h4 : ∫ x in far y β j, ‖f.grad j a x‖ ^ 2
      ≤ ∫ x, 2 * ‖g.grad j a x‖ ^ 2
        + 2 * (ResponseProps.rd (cutG χ j) j a x ^ 2 * ‖f.ψ x‖ ^ 2) := by
    rw [← integral_indicator (measurableSet_far y β j)]
    refine integral_mono_of_nonneg (.of_forall fun x => Set.indicator_nonneg
      (fun _ _ => sq_nonneg _) x) (i1.add i2) (.of_forall fun x => ?_)
    by_cases hx : x ∈ far y β j
    · simp only [Set.indicator_of_mem hx]
      have h5 := norm_sq_le_two ((cutG χ j x : ℂ) * f.grad j a x)
        ((ResponseProps.rd (cutG χ j) j a x : ℂ) * f.ψ x)
      rw [ResponseProps.norm_ofReal_mul_sq, ResponseProps.norm_ofReal_mul_sq, cutG,
        none_sq_eq_one hχ hx, one_mul] at h5
      exact h5
    · simp only [Set.indicator_of_notMem hx]
      positivity
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at h4
  linarith

/-! ## The local equation in the weak form -/

/-- The Cauchy–Schwarz inequality for `∫ conj(u) v`. -/
theorem norm_integral_conj_mul_le {u v : Pos N → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (h1 : ∫ x, ‖u x‖ ^ 2 ≤ S ^ 2)
    (h2 : ∫ x, ‖v x‖ ^ 2 ≤ T ^ 2) : ‖∫ x, conj (u x) * v x‖ ≤ S * T := by
  rw [← inner_toLp hu hv]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hS)
  · exact le_of_sq_le_sq (by rwa [norm_toLp_sq]) hS
  · exact le_of_sq_le_sq (by rwa [norm_toLp_sq]) hT

/-- `‖f‖_{H¹}` is the norm of the Hilbert space. -/
theorem norm_toS (f : H1Fun N) : ‖f.toS‖ = f.h1N := by
  rw [H1Fun.h1N, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by
    exact add_nonneg (ScalarSpace.nSq_nonneg f) (ScalarSpace.kin_nonneg f)) (norm_nonneg _), ← sq,
    ScalarSpace.norm_toS_sq]
  rfl

theorem h1N_nonneg (f : H1Fun N) : 0 ≤ f.h1N := Real.sqrt_nonneg _

theorem h1N_sq (f : H1Fun N) : f.h1N ^ 2 = f.nSq + ScalarSpace.kin f := by
  rw [← norm_toS, ScalarSpace.norm_toS_sq]

theorem nSq_le_h1N_sq (f : H1Fun N) : ∫ x, ‖f.ψ x‖ ^ 2 ≤ f.h1N ^ 2 := by
  rw [h1N_sq]
  exact le_add_of_nonneg_right (ScalarSpace.kin_nonneg f)

theorem grad_le_h1N_sq (f : H1Fun N) (j : Fin N) (a : Fin 3) :
    ∫ x, ‖f.grad j a x‖ ^ 2 ≤ f.h1N ^ 2 := by
  rw [h1N_sq]
  refine le_trans ?_ (le_add_of_nonneg_left (ScalarSpace.nSq_nonneg f))
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => ScalarSpace.kinOf_nonneg f l)
    (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun a => ∫ x, ‖f.grad j a x‖ ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)

/-- **The equation of a localised piece.**  Let `(-½Δ + V) f = e f` weakly, `V = labPot C R c`, and
`G` a bounded smooth multiplier.  If `∫ |∂_{ja}G|² |f|² ≤ κ²` and `∫ |∂_{ja}G|² |∂_{ja}f|² ≤ κ²` for
all `j`, `a`, then `|½ ⟨∇h, ∇(Gf)⟩ + ⟨h, (V - e) Gf⟩| ≤ 3 N κ ‖h‖_{H¹}` for all `h ∈ H¹`. -/
theorem norm_bform_le {C : Fin N → Finset E3} {R : Finset (Fin N × Fin N)} {c e κ : ℝ}
    {f : H1Fun N} (hf : WeakEq (labPot C R c) f fun x => (e : ℂ) * f.ψ x) {G : Pos N → ℝ}
    (hG : ResponseProps.IsMult G) (hκ : 0 ≤ κ)
    (h1 : ∀ j a, ∫ x, ResponseProps.rd G j a x ^ 2 * ‖f.ψ x‖ ^ 2 ≤ κ ^ 2)
    (h2 : ∀ j a, ∫ x, ResponseProps.rd G j a x ^ 2 * ‖f.grad j a x‖ ^ 2 ≤ κ ^ 2) (h : H1Fun N) :
    ‖bform (fun x => labPot C R c x - e) h (ResponseProps.mulR hG f)‖ ≤ 3 * N * κ * h.h1N := by
  set g := ResponseProps.mulR hG f with hg
  have hV : (fun x => labPot C R c x - e) = labPot C R (c - e) := by
    funext x
    simp only [labPot]
    ring
  have hb : ∀ h : H1Fun N, bform (fun x => labPot C R c x - e) h g
      = ScalarSpace.labForm C R (c - e) h.toS g.toS := fun h => by
    rw [ScalarSpace.labForm_toS, hV]
    rfl
  -- test functions
  have key : ∀ φ : H1Fun N, IsTestFunction φ.ψ → (∀ j a, φ.grad j a = partialDeriv φ.ψ j a) →
      ‖bform (fun x => labPot C R c x - e) φ g‖ ≤ 3 * N * κ * φ.h1N := fun φ hφ hgr => by
    have h3 := A7_second hf hG.smooth (g := g) .rfl hφ
    have hd := hG.smooth.differentiable (by simp)
    simp only [ResponseProps.partialDeriv_ofReal hd] at h3
    have hφ0 := h1N_nonneg φ
    have h4 : ∀ j a, ‖∫ x, (conj (partialDeriv φ.ψ j a x) * f.ψ x - conj (φ.ψ x) * f.grad j a x)
        * (ResponseProps.rd G j a x : ℂ)‖ ≤ 2 * (φ.h1N * κ) := fun j a => by
      have m1 := ResponseProps.memLp_bdd_mul (hG.continuous_rd j a)
        (hG.bdd'.imp fun _ h => h j a) f.ψ_memLp
      have m2 := ResponseProps.memLp_bdd_mul (hG.continuous_rd j a)
        (hG.bdd'.imp fun _ h => h j a) (f.grad_memLp j a)
      have e1 : ∀ x, (conj (partialDeriv φ.ψ j a x) * f.ψ x - conj (φ.ψ x) * f.grad j a x)
          * (ResponseProps.rd G j a x : ℂ)
          = conj (φ.grad j a x) * ((ResponseProps.rd G j a x : ℂ) * f.ψ x)
            - conj (φ.ψ x) * ((ResponseProps.rd G j a x : ℂ) * f.grad j a x) := fun x => by
        rw [hgr]
        ring
      simp only [e1]
      rw [integral_sub (integrable_conj_mul (φ.grad_memLp j a) m1)
        (integrable_conj_mul φ.ψ_memLp m2), two_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine norm_integral_conj_mul_le (φ.grad_memLp j a) m1 hφ0 hκ (grad_le_h1N_sq φ j a) ?_
        simpa only [ResponseProps.norm_ofReal_mul_sq] using h1 j a
      · refine norm_integral_conj_mul_le φ.ψ_memLp m2 hφ0 hκ (nSq_le_h1N_sq φ) ?_
        simpa only [ResponseProps.norm_ofReal_mul_sq] using h2 j a
    have h5 : bform (fun x => labPot C R c x - e) φ g = 1 / 2 * ∑ j, ∑ a, ∫ x,
        (conj (partialDeriv φ.ψ j a x) * f.ψ x - conj (φ.ψ x) * f.grad j a x)
        * (ResponseProps.rd G j a x : ℂ) := by
      rw [← h3]
      simp only [bform, hgr]
    rw [h5, norm_mul]
    have h6 : ‖∑ j, ∑ a, ∫ x, (conj (partialDeriv φ.ψ j a x) * f.ψ x
        - conj (φ.ψ x) * f.grad j a x) * (ResponseProps.rd G j a x : ℂ)‖
        ≤ ∑ _j : Fin N, ∑ _a : Fin 3, 2 * (φ.h1N * κ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a _ => h4 j a))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    push_cast at h6
    have h7 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h7]
    linarith
  -- all functions, by density
  have hcl : IsClosed {u : ScalarSpace N | ‖ScalarSpace.labForm C R (c - e) u g.toS‖
      ≤ 3 * N * κ * ‖u‖} := by
    refine isClosed_le ?_ (continuous_const.mul continuous_norm)
    exact (((ScalarSpace.labForm C R (c - e)).continuous).clm_apply continuous_const).norm
  have hall := (dense_testFunctions_scalarSpace N).induction (P := fun u : ScalarSpace N =>
    ‖ScalarSpace.labForm C R (c - e) u g.toS‖ ≤ 3 * N * κ * ‖u‖) (fun u hu => by
      obtain ⟨φ, hφ, hgr, rfl⟩ := hu
      rw [← hb, norm_toS]
      exact key φ hφ hgr) hcl h.toS
  rwa [← hb, norm_toS] at hall

end D69N.C4
