import Results.Wall.Fields.Field

/-! Package A1: multiplication by a bounded symmetric function on `L²_a`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal
open D69N (E3 Pos Spin AntisymL2 L2Spin measurePreserving_comp_perm)

noncomputable section

namespace Results.Wall.FieldsAux

variable {n : ℕ} {F : Pos n → ℂ} {C : ℝ}

/-- The product is square integrable. -/
theorem memLp_mulF (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C) (a : Sec n) (s : Spin n) :
    MemLp (fun x => F x * ((a : L2Spin n) s : Pos n → ℂ) x) 2 volume := by
  refine (Lp.memLp ((a : L2Spin n) s)).of_le_mul (c := C)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The product, componentwise. -/
def mulS (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C) (a : Sec n) : L2Spin n :=
  WithLp.toLp 2 fun s => (memLp_mulF hm hC a s).toLp _

/-- The product as a function. -/
theorem mulS_ae (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C) (a : Sec n) (s : Spin n) :
    (mulS hm hC a s : Pos n → ℂ)
      =ᵐ[volume] fun x => F x * ((a : L2Spin n) s : Pos n → ℂ) x :=
  (memLp_mulF hm hC a s).coeFn_toLp

/-- The product is antisymmetric. -/
theorem mulS_mem (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) (a : Sec n) :
    mulS hm hC a ∈ AntisymL2 n := fun π s => by
  filter_upwards [mulS_ae hm hC a s,
    (measurePreserving_comp_perm π).quasiMeasurePreserving.ae (mulS_ae hm hC a (s ∘ π)),
    a.2 π s] with x h1 h2 h3
  rw [h1, h2, h3, hs]
  ring

/-- The product is additive. -/
theorem mulS_add (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C) (a b : Sec n) :
    mulS hm hC (a + b) = mulS hm hC a + mulS hm hC b := by
  refine PiLp.ext fun s => Lp.ext ?_
  rw [PiLp.add_apply]
  filter_upwards [mulS_ae hm hC (a + b) s, mulS_ae hm hC a s, mulS_ae hm hC b s,
    Lp.coeFn_add (mulS hm hC a s) (mulS hm hC b s),
    Lp.coeFn_add ((a : L2Spin n) s) ((b : L2Spin n) s)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, Submodule.coe_add, PiLp.add_apply, h5, Pi.add_apply, mul_add]

/-- The product is homogeneous. -/
theorem mulS_smul (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C) (c : ℂ) (a : Sec n) :
    mulS hm hC (c • a) = c • mulS hm hC a := by
  refine PiLp.ext fun s => Lp.ext ?_
  rw [PiLp.smul_apply]
  filter_upwards [mulS_ae hm hC (c • a) s, mulS_ae hm hC a s,
    Lp.coeFn_smul c (mulS hm hC a s), Lp.coeFn_smul c ((a : L2Spin n) s)] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, Submodule.coe_smul, PiLp.smul_apply, h4, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The norm bound of the product. -/
theorem norm_mulS_le (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C) (a : Sec n) :
    ‖mulS hm hC a‖ ≤ max C 0 * ‖a‖ := by
  have h : ∀ s, ‖mulS hm hC a s‖ ≤ max C 0 * ‖(a : L2Spin n) s‖ := fun s => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mulS_ae hm hC a s] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (norm_nonneg _)
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h0 (norm_nonneg _))).1 ?_
  rw [mul_pow, show ‖a‖ = ‖(a : L2Spin n)‖ from rfl, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h s) 2

/-- Multiplication by `F` as a bounded operator. -/
def mulB (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) : Sec n →L[ℂ] Sec n :=
  LinearMap.mkContinuous
    { toFun := fun a => (⟨mulS hm hC a, mulS_mem hm hC hs a⟩ : Sec n)
      map_add' := fun a b => Subtype.ext (mulS_add hm hC a b)
      map_smul' := fun c a => Subtype.ext (mulS_smul hm hC c a) }
    (max C 0) fun a => norm_mulS_le hm hC a

/-- `mulB` is multiplication by `F`. -/
theorem isMul_mulB (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) : IsMul F (mulB hm hC hs) :=
  fun a s => mulS_ae hm hC a s

/-- Multiplication by `F` is unique. -/
theorem isMul_unique {A B : Sec n →L[ℂ] Sec n} (hA : IsMul F A) (hB : IsMul F B) : A = B := by
  refine ContinuousLinearMap.ext fun a => Subtype.ext (PiLp.ext fun s => Lp.ext ?_)
  exact (hA a s).trans (hB a s).symm

/-- `mulOp` is `mulB`. -/
theorem mulOp_eq (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) :
    (mulOp F : Sec n →L[ℂ] Sec n) = mulB hm hC hs := by
  have hex : ∃ A : Sec n →L[ℂ] Sec n, IsMul F A := ⟨_, isMul_mulB hm hC hs⟩
  have h : (mulOp F : Sec n →L[ℂ] Sec n) = hex.choose := by
    unfold mulOp
    exact dite_eq_left hex
  rw [h]
  exact isMul_unique hex.choose_spec (isMul_mulB hm hC hs)

/-- The norm bound of `mulB`. -/
theorem norm_mulB_le (hm : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C)
    (hs : ∀ (π : Equiv.Perm (Fin n)) x, F (x ∘ π) = F x) : ‖mulB hm hC hs‖ ≤ max C 0 :=
  LinearMap.mkContinuous_norm_le _ (le_max_right _ _) _

end Results.Wall.FieldsAux
