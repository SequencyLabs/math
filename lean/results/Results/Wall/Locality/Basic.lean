import Results.Wall.Fields

/-! Package A3: the algebraic closure properties of `LocalIn`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall

/-- The identity is local. -/
theorem LocalIn.one (U : Set E3) : LocalIn U (fun _ => 1) := by
  intro n f _
  constructor <;> refine ContinuousLinearMap.ext fun x => ?_ <;> rfl

/-- Sums of local operators are local. -/
theorem LocalIn.add {U : Set E3} {M M' : Op} (h : LocalIn U M) (h' : LocalIn U M') :
    LocalIn U (fun n => M n + M' n) := by
  intro n f hf
  obtain ⟨h1, h2⟩ := h n f hf
  obtain ⟨h1', h2'⟩ := h' n f hf
  constructor
  · rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, h1, h1']
  · rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, h2, h2']

/-- Multiples of local operators are local. -/
theorem LocalIn.smul {U : Set E3} {M : Op} (h : LocalIn U M) (c : ℂ) :
    LocalIn U (fun n => c • M n) := by
  intro n f hf
  obtain ⟨h1, h2⟩ := h n f hf
  constructor
  · rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h1]
  · rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h2]

/-- Products of local operators are local. -/
theorem LocalIn.mul {U : Set E3} {M M' : Op} (h : LocalIn U M) (h' : LocalIn U M') :
    LocalIn U (fun n => M n * M' n) := by
  intro n f hf
  obtain ⟨h1, h2⟩ := h n f hf
  obtain ⟨h1', h2'⟩ := h' n f hf
  constructor
  · refine ContinuousLinearMap.ext fun x => ?_
    have e1 := DFunLike.congr_fun h1 (M' (n + 1) x)
    have e2 := DFunLike.congr_fun h1' x
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    show ann f (M (n + 1) (M' (n + 1) x)) = M n (M' n (ann f x))
    rw [e1, e2]
  · refine ContinuousLinearMap.ext fun x => ?_
    have e1 := DFunLike.congr_fun h2' x
    have e2 := DFunLike.congr_fun h2 (M' n x)
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    show M (n + 1) (M' (n + 1) (cre f x)) = cre f (M n (M' n x))
    rw [e1, e2]

namespace Loc

/-- A linear map that intertwines two bounded operators intertwines their exponentials. -/
theorem comp_exp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F) (h : T ∘L A = B ∘L T) :
    T ∘L NormedSpace.exp A = NormedSpace.exp B ∘L T := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hp : ∀ (k : ℕ) (y : E), T ((A ^ k) y) = (B ^ k) (T y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      have e := DFunLike.congr_fun h y
      simp only [ContinuousLinearMap.comp_apply] at e
      rw [pow_succ, pow_succ]
      show T ((A ^ k) (A y)) = (B ^ k) (B (T y))
      rw [ih (A y), e]
  have hA := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    (ContinuousLinearMap.apply ℂ E x)).mapL T
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ F (T x))
  have e : (fun k : ℕ => T ((ContinuousLinearMap.apply ℂ E x) (((k.factorial : ℂ))⁻¹ • A ^ k)))
      = fun k : ℕ => (ContinuousLinearMap.apply ℂ F (T x)) (((k.factorial : ℂ))⁻¹ • B ^ k) := by
    funext k
    simp only [ContinuousLinearMap.apply_apply, map_smul, hp]
  rw [e] at hA
  exact hA.unique hB

end Loc

/-- The exponential of a local operator is local. -/
theorem LocalIn.exp {U : Set E3} {M : Op} (h : LocalIn U M) (t : ℝ) : LocalIn U (expOp t M) := by
  intro n f hf
  obtain ⟨h1, h2⟩ := LocalIn.smul h (t : ℂ) n f hf
  exact ⟨Loc.comp_exp (ann f) _ _ h1, (Loc.comp_exp (cre f) _ _ h2.symm).symm⟩

/-- A local operator is local in every larger region. -/
theorem LocalIn.mono {U U' : Set E3} {M : Op} (h : LocalIn U M) (hU : U ⊆ U') :
    LocalIn U' M := by
  intro n f hf
  refine h n f ?_
  filter_upwards [hf] with x hx hxU
  exact hx fun k => k (hU (not_not.1 hxU))

/-- The adjoint of a local operator is local. -/
theorem LocalIn.adj {U : Set E3} {M : Op} (h : LocalIn U M) :
    LocalIn U (fun n => ContinuousLinearMap.adjoint (M n)) := by
  intro n f hf
  obtain ⟨h1, h2⟩ := h n f hf
  have e1 := congrArg ContinuousLinearMap.adjoint h1
  have e2 := congrArg ContinuousLinearMap.adjoint h2
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at e1 e2
  simp only [cre, ContinuousLinearMap.adjoint_adjoint] at e2
  exact ⟨e2, e1⟩

end Results.Wall
