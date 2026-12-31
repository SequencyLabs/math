import Results.DiluteGas.Defs

/-! First and second derivative of `confined` at distinct points (package C8). -/

set_option autoImplicit false

open D69N (E3 Pos)
open scoped Topology

noncomputable section

namespace Results.DiluteGas

/-- The linear map `y ↦ y_i - y_j`. -/
def diffL {N : ℕ} (i j : Fin N) : Pos N →L[ℝ] E3 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j

@[simp] theorem diffL_apply {N : ℕ} (i j : Fin N) (y : Pos N) : diffL i j y = y i - y j := rfl

/-- Derivative of the norm away from the origin. -/
theorem hasFDerivAt_norm_E3 {v : E3} (hv : v ≠ 0) :
    HasFDerivAt (fun u : E3 => ‖u‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have h := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext w
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp
  field_simp

/-- Derivative of `1/‖u‖^n` away from the origin. -/
theorem hasFDerivAt_inv_norm_pow {v : E3} (hv : v ≠ 0) (n : ℕ) :
    HasFDerivAt (fun u : E3 => (‖u‖ ^ n)⁻¹) ((-(n : ℝ) / ‖v‖ ^ (n + 2)) • innerSL ℝ v) v := by
  have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h := (hasDerivAt_inv (pow_ne_zero n h0)).comp_hasFDerivAt v
    ((hasFDerivAt_norm_E3 hv).pow n)
  refine h.congr_fderiv ?_
  ext w
  cases n with
  | zero => simp
  | succ m =>
    simp
    field_simp
    ring

/-- First derivative of one pair term, applied to `k`. -/
def pair1 (v k : E3) : ℝ := -(inner ℝ v k / ‖v‖ ^ 3)

/-- Second derivative of one pair term, applied to `h` and `k`. -/
def pair2 (v h k : E3) : ℝ :=
  3 * inner ℝ v h * inner ℝ v k / ‖v‖ ^ 5 - inner ℝ h k / ‖v‖ ^ 3

/-- Derivative of `1/‖u‖`. -/
theorem hasFDerivAt_one_div_norm {v : E3} (hv : v ≠ 0) :
    HasFDerivAt (fun u : E3 => 1 / ‖u‖) ((-1 / ‖v‖ ^ 3) • innerSL ℝ v) v := by
  have h := hasFDerivAt_inv_norm_pow hv 1
  simpa [one_div] using h

/-- Derivative of `pair1 · k`. -/
theorem hasFDerivAt_pair1 {v : E3} (hv : v ≠ 0) (k : E3) :
    HasFDerivAt (fun u : E3 => pair1 u k)
      ((3 * inner ℝ v k / ‖v‖ ^ 5) • innerSL ℝ v - (1 / ‖v‖ ^ 3) • innerSL ℝ k) v := by
  have hin : HasFDerivAt (fun u : E3 => inner ℝ k u) (innerSL ℝ k) v :=
    (innerSL ℝ k).hasFDerivAt
  have h := (hin.mul (hasFDerivAt_inv_norm_pow hv 3)).neg
  have e : (fun u : E3 => pair1 u k) = fun u => -(inner ℝ k u * (‖u‖ ^ 3)⁻¹) := by
    funext u; rw [pair1, real_inner_comm, div_eq_mul_inv]
  rw [e]
  refine h.congr_fderiv ?_
  ext w
  simp [real_inner_comm k v]
  ring

/-- The gradient of `confined` at `y`, applied to `k`. -/
def grad1 {N : ℕ} (y k : Pos N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N with i < j, pair1 (y i - y j) (k i - k j))
    + 2 * Real.pi / 3 * ∑ i, 2 * inner ℝ (y i) (k i)

/-- The second derivative of `confined` at `x`, applied to `h` and `k`. -/
def grad2 {N : ℕ} (x h k : Pos N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N with i < j, pair2 (x i - x j) (h i - h j) (k i - k j))
    + 2 * Real.pi / 3 * ∑ i, 2 * inner ℝ (h i) (k i)

/-- Derivative of `confined` at distinct points. -/
theorem fderiv_confined {N : ℕ} {y : Pos N} (hy : Function.Injective y) (k : Pos N) :
    fderiv ℝ (confined N) y k = grad1 y k := by
  have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.filter fun j => i < j,
      HasFDerivAt (fun z : Pos N => 1 / ‖z i - z j‖)
        (((-1 / ‖y i - y j‖ ^ 3) • innerSL ℝ (y i - y j)).comp (diffL i j)) y := by
    intro i j hj
    have hij : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne (Finset.mem_filter.1 hj).2.ne)
    exact (hasFDerivAt_one_div_norm (v := diffL i j y) (by simpa using hij)).comp y
      (diffL i j).hasFDerivAt
  have hsq : ∀ i : Fin N, HasFDerivAt (fun z : Pos N => ‖z i‖ ^ 2)
      ((2 • innerSL ℝ (y i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i)) y := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i).hasFDerivAt
      (x := y)).norm_sq
  have h : HasFDerivAt (confined N) _ y :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => HasFDerivAt.fun_sum (hpair i)).add
      ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hsq i).const_mul (2 * Real.pi / 3))
  rw [h.fderiv]
  simp only [grad1, pair1, add_apply, smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply, diffL_apply,
    innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, nsmul_eq_mul, Nat.cast_ofNat]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Distinct points stay distinct nearby. -/
theorem eventually_injective {N : ℕ} {x : Pos N} (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, Function.Injective y := by
  have h : ∀ i j : Fin N, ∀ᶠ y : Pos N in 𝓝 x, i ≠ j → y i ≠ y j := by
    intro i j
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    have hc : Continuous fun y : Pos N => y i - y j := by fun_prop
    have h0 : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij)
    filter_upwards [hc.continuousAt.eventually_ne h0] with y hy _
    exact sub_ne_zero.1 hy
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with y hy
  intro i j hij
  by_contra hne
  exact hy i j hne hij

/-- Second derivative of `confined` at distinct points. -/
theorem fderiv_fderiv_confined {N : ℕ} {x : Pos N} (hx : Function.Injective x) (h k : Pos N) :
    fderiv ℝ (fun y => fderiv ℝ (confined N) y k) x h = grad2 x h k := by
  have e : (fun y => fderiv ℝ (confined N) y k) =ᶠ[𝓝 x] fun y => grad1 y k := by
    filter_upwards [eventually_injective hx] with y hy
    exact fderiv_confined hy k
  rw [e.fderiv_eq]
  have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.filter fun j => i < j,
      HasFDerivAt (fun z : Pos N => pair1 (z i - z j) (k i - k j))
        (((3 * inner ℝ (x i - x j) (k i - k j) / ‖x i - x j‖ ^ 5) • innerSL ℝ (x i - x j)
          - (1 / ‖x i - x j‖ ^ 3) • innerSL ℝ (k i - k j)).comp (diffL i j)) x := by
    intro i j hj
    have hij : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne (Finset.mem_filter.1 hj).2.ne)
    exact (hasFDerivAt_pair1 (v := diffL i j x) (by simpa using hij) (k i - k j)).comp x
      (diffL i j).hasFDerivAt
  have hlin : ∀ i : Fin N, HasFDerivAt (fun z : Pos N => 2 * inner ℝ (z i) (k i))
      ((2 : ℝ) • (innerSL ℝ (k i)).comp (ContinuousLinearMap.proj i)) x := by
    intro i
    have h1 := ((innerSL ℝ (k i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i)).hasFDerivAt (x := x)
    have e1 : (fun z : Pos N => 2 * inner ℝ (z i) (k i))
        = fun z => 2 * ((innerSL ℝ (k i)).comp (ContinuousLinearMap.proj i)) z := by
      funext z
      simp [real_inner_comm]
    rw [e1]
    exact h1.const_mul 2
  have hD : HasFDerivAt (fun y => grad1 y k) _ x :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => HasFDerivAt.fun_sum (hpair i)).add
      ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hlin i).const_mul (2 * Real.pi / 3))
  rw [hD.fderiv]
  simp only [grad2, pair2, add_apply, smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply, diffL_apply,
    sub_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (h i - h j) (k i - k j)]
    ring
  · exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [real_inner_comm])

end Results.DiluteGas
