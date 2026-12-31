import Results.Wall.UltraProd.Remainder

/-! Package A46: limits of Hilbert spaces along an ultrafilter.

The limit space is the completion of the space of bounded sequences with the inner product
`lim_𝒰 ⟨x_k, y_k⟩`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace UltraProdAux

variable (H : ℕ → Type) [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]

/-- The bounded sequences. -/
def bdd : Submodule ℂ (∀ k, H k) where
  carrier := {x | ∃ C, ∀ k, ‖x k‖ ≤ C}
  zero_mem' := ⟨0, fun k => by simp⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun k => (norm_add_le _ _).trans (add_le_add (hC k) (hD k))⟩
  smul_mem' := by
    rintro c x ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun k => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg c)

/-- The bounded sequences as a type of their own, without the product topology. -/
def BSeq : Type := bdd H

instance : AddCommGroup (BSeq H) := inferInstanceAs (AddCommGroup (bdd H))

instance : Module ℂ (BSeq H) := inferInstanceAs (Module ℂ (bdd H))

variable {H} (𝒰 : Ultrafilter ℕ)

/-- The limit of the inner products along the ultrafilter. -/
def lin (x y : BSeq H) : ℂ := limUnder (𝒰 : Filter ℕ) fun k => inner ℂ (x.1 k) (y.1 k)

/-- The inner products of two bounded sequences converge along an ultrafilter. -/
lemma tendsto_lin (x y : BSeq H) :
    Tendsto (fun k => (inner ℂ (x.1 k) (y.1 k) : ℂ)) 𝒰 (𝓝 (lin 𝒰 x y)) := by
  obtain ⟨C, hC⟩ := x.2
  obtain ⟨D, hD⟩ := y.2
  have hmem : ∀ k, (inner ℂ (x.1 k) (y.1 k) : ℂ) ∈ Metric.closedBall 0 (C * D) := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC k) (hD k) (norm_nonneg _)
      ((norm_nonneg _).trans (hC k)))
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (C * D)).ultrafilter_le_nhds
    (𝒰.map fun k => (inner ℂ (x.1 k) (y.1 k) : ℂ))
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Eventually.of_forall hmem)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

/-- The semidefinite inner product on the bounded sequences. -/
@[instance_reducible]
def core : PreInnerProductSpace.Core ℂ (BSeq H) where
  inner := lin 𝒰
  conj_inner_symm x y := by
    change conj (lin 𝒰 y x) = lin 𝒰 x y
    refine tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (tendsto_lin 𝒰 y x))
      ((tendsto_lin 𝒰 x y).congr fun k => ?_)
    exact (inner_conj_symm _ _).symm
  re_inner_nonneg x := by
    change 0 ≤ (lin 𝒰 x x).re
    exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (tendsto_lin 𝒰 x x))
      fun k => inner_self_nonneg (𝕜 := ℂ)
  add_left x y z := by
    change lin 𝒰 (x + y) z = lin 𝒰 x z + lin 𝒰 y z
    refine tendsto_nhds_unique (tendsto_lin 𝒰 (x + y) z)
      (((tendsto_lin 𝒰 x z).add (tendsto_lin 𝒰 y z)).congr fun k => ?_)
    exact (inner_add_left _ _ _).symm
  smul_left x y c := by
    change lin 𝒰 (c • x) y = conj c * lin 𝒰 x y
    refine tendsto_nhds_unique (tendsto_lin 𝒰 (c • x) y)
      (((tendsto_lin 𝒰 x y).const_mul (conj c)).congr fun k => ?_)
    exact (inner_smul_left _ _ _).symm

/-- A limit space of the bounded sequences exists, with a linear map `j` into it. -/
lemma exists_space : ∃ (𝒦 : Type) (_ : NormedAddCommGroup 𝒦) (_ : InnerProductSpace ℂ 𝒦)
    (_ : CompleteSpace 𝒦) (j : BSeq H →ₗ[ℂ] 𝒦),
    ∀ x y : BSeq H,
      Tendsto (fun k => (inner ℂ (x.1 k) (y.1 k) : ℂ)) 𝒰 (𝓝 (inner ℂ (j x) (j y))) := by
  let c : PreInnerProductSpace.Core ℂ (BSeq H) := core 𝒰
  let : SeminormedAddCommGroup (BSeq H) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (BSeq H) := InnerProductSpace.ofCore c
  refine ⟨UniformSpace.Completion (BSeq H), inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := BSeq H)).toLinearMap, fun x y => ?_⟩
  have e : inner ℂ (x : UniformSpace.Completion (BSeq H)) (y : UniformSpace.Completion (BSeq H))
      = lin 𝒰 x y := UniformSpace.Completion.inner_coe x y
  change Tendsto _ _ (𝓝 (inner ℂ (x : UniformSpace.Completion (BSeq H))
    (y : UniformSpace.Completion (BSeq H))))
  rw [e]
  exact tendsto_lin 𝒰 x y

end UltraProdAux

open UltraProdAux in
theorem ultraproduct (𝒰 : Ultrafilter ℕ) (H : ℕ → Type) [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)] :
    ∃ (𝒦 : Type) (_ : NormedAddCommGroup 𝒦) (_ : InnerProductSpace ℂ 𝒦) (_ : CompleteSpace 𝒦)
      (cl : (∀ k, H k) → 𝒦),
      (∀ x y : ∀ k, H k, (∃ C, ∀ k, ‖x k‖ ≤ C) → (∃ C, ∀ k, ‖y k‖ ≤ C) → ∀ c : ℂ,
        cl (c • x + y) = c • cl x + cl y) ∧
      (∀ x y : ∀ k, H k, (∃ C, ∀ k, ‖x k‖ ≤ C) → (∃ C, ∀ k, ‖y k‖ ≤ C) →
        Tendsto (fun k => (inner ℂ (x k) (y k) : ℂ)) 𝒰 (𝓝 (inner ℂ (cl x) (cl y)))) ∧
      ∀ (C r : ℝ) (Φ : ∀ k, ℂ → H k), 0 ≤ C →
        (∀ k, DifferentiableOn ℂ (Φ k) (Metric.ball 0 r)) →
        (∀ k, ∀ t ∈ Metric.ball (0 : ℂ) r, ‖Φ k t‖ ≤ C) →
          DifferentiableOn ℂ (fun t => cl fun k => Φ k t) (Metric.ball 0 r) := by
  classical
  obtain ⟨𝒦, i1, i2, i3, j, hj⟩ := exists_space (H := H) 𝒰
  let mk : ∀ x : ∀ k, H k, x ∈ bdd H → BSeq H := fun x h => ⟨x, h⟩
  let cl : (∀ k, H k) → 𝒦 := fun x => if h : x ∈ bdd H then j (mk x h) else 0
  have hcl : ∀ (x : ∀ k, H k) (h : x ∈ bdd H), cl x = j (mk x h) := fun x h => by
    simp only [cl, h, ↓reduceDIte]
  refine ⟨𝒦, i1, i2, i3, cl, ?_, ?_, ?_⟩
  · intro x y hx hy c
    have hx' : x ∈ bdd H := hx
    have hy' : y ∈ bdd H := hy
    rw [hcl x hx', hcl y hy', hcl _ ((bdd H).add_mem ((bdd H).smul_mem c hx') hy'),
      ← map_smul, ← map_add]
    rfl
  · intro x y hx hy
    rw [hcl x hx, hcl y hy]
    exact hj (mk x hx) (mk y hy)
  · intro C r Φ hC0 hdiff hbound t ht
    have htr : ‖t‖ < r := mem_ball_zero_iff.1 ht
    set ρ := (r - ‖t‖) / 3 with hρdef
    have hρ : 0 < ρ := by rw [hρdef]; linarith
    have h3 : ‖t‖ + 3 * ρ ≤ r := by rw [hρdef]; linarith
    have hrem : ∀ (k : ℕ) (h : ℂ), ‖h‖ ≤ ρ → ‖deriv (Φ k) t‖ ≤ C / ρ ∧
        ‖Φ k (t + h) - Φ k t - h • deriv (Φ k) t‖ ≤ 2 * C / ρ ^ 2 * ‖h‖ ^ 2 :=
      fun k h hh => norm_remainder_le hρ h3 (hdiff k) (hbound k) hh
    have hnorm : ∀ (v : BSeq H) (B : ℝ), 0 ≤ B → (∀ k, ‖v.1 k‖ ≤ B) → ‖j v‖ ≤ B := by
      intro v B hB hv
      have h1 := (Complex.continuous_re.tendsto _).comp (hj v v)
      have h2 : (inner ℂ (j v) (j v) : ℂ).re ≤ B ^ 2 := by
        refine le_of_tendsto' h1 fun k => ?_
        have e : (inner ℂ (v.1 k) (v.1 k) : ℂ).re = ‖v.1 k‖ ^ 2 :=
          inner_self_eq_norm_sq (𝕜 := ℂ) _
        rw [Function.comp_apply, e]
        exact pow_le_pow_left₀ (norm_nonneg _) (hv k) 2
      have e : (inner ℂ (j v) (j v) : ℂ).re = ‖j v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [e] at h2
      exact le_of_pow_le_pow_left₀ two_ne_zero hB h2
    have hΦ : ∀ s ∈ Metric.ball (0 : ℂ) r, (fun k => Φ k s) ∈ bdd H :=
      fun s hs => ⟨C, fun k => hbound k s hs⟩
    have hd : (fun k => deriv (Φ k) t) ∈ bdd H :=
      ⟨C / ρ, fun k => (hrem k 0 (by rw [norm_zero]; exact hρ.le)).1⟩
    have key : HasDerivAt (fun s => cl fun k => Φ k s) (j (mk _ hd)) t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hbig : (fun h : ℂ => (cl fun k => Φ k (t + h)) - (cl fun k => Φ k t)
          - h • j (mk _ hd)) =O[𝓝 0] fun h : ℂ => ‖h‖ ^ 2 := by
        refine Asymptotics.IsBigO.of_bound (2 * C / ρ ^ 2) ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with h hh
        rw [mem_ball_zero_iff] at hh
        have hth : t + h ∈ Metric.ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff]
          exact (norm_add_le _ _).trans_lt (by linarith)
        rw [hcl _ (hΦ _ hth), hcl _ (hΦ t ht), ← map_smul, ← map_sub, ← map_sub,
          norm_pow, norm_norm]
        exact hnorm _ _ (by positivity) fun k => (hrem k h hh.le).2
      exact hbig.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    exact key.differentiableAt.differentiableWithinAt

end Results.Wall
