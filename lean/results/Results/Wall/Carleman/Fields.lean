import Results.Wall.Carleman.Smooth
import Results.Wall.Weights

/-! The smooth global versions of the functions of `(x, c, y)` that occur (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Carl

variable {n : ℕ} {ρ : ℝ}

/-! ### One-particle functions -/

/-- `1 - χ₀`. -/
def psi0 (ρ : ℝ) (c : E3) : ℝ := 1 - chi0 ρ c

/-- The cutoff `chi` is smooth. -/
theorem chi_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (chi ρ) := by
  unfold chi
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- The cutoff `psi0` is smooth. -/
theorem psi0_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (psi0 ρ) := by
  unfold psi0 chi0
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))

/-- `chi` vanishes near the origin. -/
theorem chi_zero (hρ : 0 < ρ) {y : E3} (h : 6 * ρ ≤ ‖y‖) : chi ρ y = 0 := by
  unfold chi
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  nlinarith

/-- `psi0` vanishes near the origin. -/
theorem psi0_zero (hρ : 0 < ρ) {c : E3} (h : 2 * ρ ≤ ‖c‖) : psi0 ρ c = 0 := by
  unfold psi0 chi0
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The derivative part of `chi` has compact support. -/
theorem chi_compact (hρ : 0 < ρ) : HasCompactSupport (chi ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (6 * ρ))
    fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (chi_zero hρ (le_of_not_ge h))

/-- The derivative part of `psi0` has compact support. -/
theorem psi0_compact (hρ : 0 < ρ) : HasCompactSupport (psi0 ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * ρ))
    fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (psi0_zero hρ (le_of_not_ge h))

/-- The gradient of a function on `ℝ³`. -/
def grad3 (f : E3 → ℝ) (y : E3) : E3 :=
  WithLp.toLp 2 fun a => fderiv ℝ f y (EuclideanSpace.single a 1)

/-- The gradient of a smooth function on `E3` is smooth. -/
theorem grad3_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (grad3 f) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right le_rfl
  have h2 : ContDiff ℝ ∞ fun y => fun a : Fin 3 => fderiv ℝ f y (EuclideanSpace.single a 1) :=
    contDiff_pi.2 fun a => h.clm_apply contDiff_const
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp h2

/-- The gradient of a compactly supported function has compact support. -/
theorem grad3_compact {f : E3 → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (grad3 f) := by
  refine (hf.fderiv (𝕜 := ℝ)).mono' fun y hy => subset_tsupport _ fun h => hy ?_
  unfold grad3
  rw [h]
  ext a
  simp

/-- The gradient of `χ` vanishes where `χ` does. -/
theorem grad3_chi_zero (hρ : 0 < ρ) {y : E3} (h : 6 * ρ ≤ ‖y‖) : grad3 (chi ρ) y = 0 := by
  have hmin : IsLocalMin (chi ρ) y := Eventually.of_forall fun x => by
    rw [chi_zero hρ h]
    exact Real.smoothTransition.nonneg _
  unfold grad3
  rw [hmin.fderiv_eq_zero]
  ext a
  simp

/-! ### The gradient of `ℓ` -/

/-- `A ∇_j ℓ` for the particle `j.succ`: `j = 0` is `c`. -/
def gl (ρ : ℝ) (j : Fin (n + 1)) (z : Pos (n + 2)) : E3 :=
  Fin.cases (motive := fun _ => E3) ((1 / 4 : ℝ) • grad3 (psi0 ρ) (z 1))
    (fun a => (1 / 2 : ℝ) • -grad3 (chi ρ) (spec z a)) j

/-- The `c`-component of the gradient of `ℓ`. -/
theorem gl_zero (z : Pos (n + 2)) : gl ρ 0 z = (1 / 4 : ℝ) • grad3 (psi0 ρ) (z 1) := rfl

/-- The spectator components of the gradient of `ℓ`. -/
theorem gl_succ (a : Fin n) (z : Pos (n + 2)) :
    gl ρ a.succ z = (1 / 2 : ℝ) • -grad3 (chi ρ) (spec z a) := by
  simp [gl]

/-- `ℓ` written with `psi0` and `chi`. -/
theorem ell_eq (z : Pos (n + 2)) : ell ρ z = psi0 ρ (z 1) - ∑ a : Fin n, chi ρ (z a.succ.succ) :=
  rfl

/-- Partial derivatives of `ℓ`. -/
theorem pd_ell (j : Fin (n + 1)) (a : Fin 3) (z : Pos (n + 2)) :
    wt j.succ * pd (ell ρ) j.succ a z = gl ρ j z a := by
  have hd : HasFDerivAt (ell ρ : Pos (n + 2) → ℝ)
      ((fderiv ℝ (psi0 ρ) (z 1)).comp (ContinuousLinearMap.proj (R := ℝ) 1)
        - ∑ b : Fin n, (fderiv ℝ (chi ρ) (z b.succ.succ)).comp
            (ContinuousLinearMap.proj (R := ℝ) b.succ.succ)) z := by
    have h1 : HasFDerivAt (fun z : Pos (n + 2) => psi0 ρ (z 1))
        ((fderiv ℝ (psi0 ρ) (z 1)).comp (ContinuousLinearMap.proj (R := ℝ) 1)) z :=
      by
        have a := (((psi0_contDiff ρ).differentiable (by simp)) (z 1)).hasFDerivAt
        have b : HasFDerivAt (fun z : Pos (n + 2) => z 1)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 1) z :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) 1).hasFDerivAt
        exact a.comp z b
    have h2 : ∀ b : Fin n, HasFDerivAt (fun z : Pos (n + 2) => chi ρ (z b.succ.succ))
        ((fderiv ℝ (chi ρ) (z b.succ.succ)).comp
          (ContinuousLinearMap.proj (R := ℝ) b.succ.succ)) z := fun b =>
      by
        have a := (((chi_contDiff ρ).differentiable (by simp)) (z b.succ.succ)).hasFDerivAt
        have c : HasFDerivAt (fun z : Pos (n + 2) => z b.succ.succ)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3) b.succ.succ) z :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => E3)
            b.succ.succ).hasFDerivAt
        exact a.comp z c
    exact h1.sub (HasFDerivAt.fun_sum fun b _ => h2 b)
  unfold pd
  rw [hd.fderiv]
  simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  refine Fin.cases ?_ (fun b => ?_) j
  · have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
    have h2 : ∀ b : Fin n, b.succ.succ ≠ (0 : Fin (n + 1)).succ := fun b h =>
      Fin.succ_ne_zero b (Fin.succ_injective _ h)
    have hw : wt (0 : Fin (n + 1)).succ = 1 / 4 := rfl
    rw [hw, gl_zero, Finset.sum_eq_zero fun b _ => by
      rw [Pi.single_eq_of_ne (h2 b), map_zero], sub_zero]
    rw [← h1, Pi.single_eq_same]
    simp [grad3]
  · have h1 : (1 : Fin (n + 2)) ≠ b.succ.succ := fun h =>
      Fin.succ_ne_zero b (Fin.succ_injective _ (h.symm.trans rfl))
    have hw : wt b.succ.succ = 1 / 2 := by simp [wt]
    rw [hw, gl_succ, Pi.single_eq_of_ne h1, map_zero, zero_sub,
      Finset.sum_eq_single b (fun c _ hc => by
        rw [Pi.single_eq_of_ne (fun h => hc (Fin.succ_injective _ (Fin.succ_injective _ h))),
          map_zero]) (by simp), Pi.single_eq_same]
    simp [grad3, spec]

/-- `|∇ℓ|²` with the weights ¼, ½. -/
def lsq (ρ : ℝ) (z : Pos (n + 2)) : ℝ :=
  ∑ j : Fin (n + 1), (wt j.succ)⁻¹ * ∑ a, gl ρ j z a ^ 2

/-- The weights are positive. -/
theorem wt_pos (j : Fin (n + 2)) : 0 < wt j := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) j <;>
    simp only [wt, Fin.cases_zero, Fin.cases_succ] <;> norm_num

/-- `lsq` written with the gradient of `ℓ`. -/
theorem lsq_eq (z : Pos (n + 2)) :
    lsq ρ z = ∑ j : Fin (n + 1), wt j.succ * ∑ a, pd (ell ρ) j.succ a z ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← pd_ell, mul_pow]
  rw [← Finset.mul_sum, ← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ (wt_pos _).ne',
    one_mul]

/-! ### Smoothness -/

/-- The gradient of `ℓ` is smooth and bounded. -/
theorem sb_gl (hρ : 0 < ρ) (j : Fin (n + 1)) : SmoothBdd (gl ρ j : Pos (n + 2) → E3) := by
  refine Fin.cases ?_ (fun a => ?_) j
  · have h : SmoothBdd fun z : Pos (n + 2) => grad3 (psi0 ρ) (z 1) :=
      sb_clm (grad3_contDiff (psi0_contDiff ρ)) (grad3_compact (psi0_compact hρ))
        (ContinuousLinearMap.proj (R := ℝ) 1)
    exact sb_smul (sb_const (1 / 4 : ℝ)) h
  · have e : (gl ρ a.succ : Pos (n + 2) → E3)
        = fun z => (1 / 2 : ℝ) • -grad3 (chi ρ) (z a.succ.succ) := by
      funext z; rw [gl_succ]; rfl
    rw [e]
    have h : SmoothBdd fun z : Pos (n + 2) => grad3 (chi ρ) (z a.succ.succ) :=
      sb_clm (grad3_contDiff (chi_contDiff ρ)) (grad3_compact (chi_compact hρ))
        (ContinuousLinearMap.proj (R := ℝ) a.succ.succ)
    exact sb_smul (sb_const (1 / 2 : ℝ)) (sb_comp contDiff_neg h)

/-- `lsq` is smooth and bounded. -/
theorem sb_lsq (hρ : 0 < ρ) : SmoothBdd (lsq ρ : Pos (n + 2) → ℝ) := by
  refine sb_sum (E := ℝ) Finset.univ fun j _ => sb_mul (sb_const _) ?_
  have e : (fun z : Pos (n + 2) => ∑ a, gl ρ j z a ^ 2)
      = fun z => (fun y : E3 => ‖y‖ ^ 2) (gl ρ j z) := by
    funext z
    exact (EuclideanSpace.real_norm_sq_eq _).symm
  rw [e]
  exact sb_comp (contDiff_norm_sq ℝ) (sb_gl hρ j)

/-- `ℓ` is smooth and bounded. -/
theorem sb_ell (hρ : 0 < ρ) : SmoothBdd (ell ρ : Pos (n + 2) → ℝ) := by
  have h1 : SmoothBdd fun z : Pos (n + 2) => psi0 ρ (z 1) :=
    sb_clm (psi0_contDiff ρ) (psi0_compact hρ) (ContinuousLinearMap.proj (R := ℝ) 1)
  have h2 : ∀ a : Fin n, SmoothBdd fun z : Pos (n + 2) => chi ρ (z a.succ.succ) := fun a =>
    sb_clm (chi_contDiff ρ) (chi_compact hρ) (ContinuousLinearMap.proj (R := ℝ) a.succ.succ)
  have h3 := sb_comp (g := fun p : ℝ × ℝ => p.1 - p.2) (contDiff_fst.sub contDiff_snd)
    (sb_pair h1 (sb_sum (E := ℝ) Finset.univ fun a _ => h2 a))
  exact h3

/-! ### The cut-off in `x` -/

/-- A bump equal to 1 on the unit ball. -/
def bump : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `x` times the bump. -/
def sx (x : E3) : E3 := bump x • x

/-- The bounded cut of `x` is `x` in the unit ball. -/
theorem sx_eq {x : E3} (h : ‖x‖ ≤ 1) : sx x = x := by
  rw [sx, bump.one_of_mem_closedBall (by simpa [bump] using h), one_smul]

/-- The bounded cut of `|x|²` is `|x|²` in the unit ball. -/
theorem kx_eq {x : E3} (h : ‖x‖ ≤ 1) : bump x = 1 :=
  bump.one_of_mem_closedBall (by simpa [bump] using h)

/-- The cut of `|x|²` is smooth and bounded. -/
theorem sb_kx : SmoothBdd fun z : Pos (n + 2) => (bump : E3 → ℝ) (z 0) :=
  sb_clm bump.contDiff bump.hasCompactSupport (ContinuousLinearMap.proj (R := ℝ) 0)

/-- The cut of `x` is smooth and bounded. -/
theorem sb_sx : SmoothBdd fun z : Pos (n + 2) => sx (z 0) :=
  sb_clm (g := sx) (bump.contDiff.smul contDiff_id) (bump.hasCompactSupport.smul_right)
    (ContinuousLinearMap.proj (R := ℝ) 0)

/-- A smooth function of `(x, ℓ)`, cut off in `x`. -/
def cutF (ρ : ℝ) (f : E3 × ℝ → ℝ) (z : Pos (n + 2)) : ℝ := bump (z 0) * f (sx (z 0), ell ρ z)

/-- A cut-off function of `(x, ℓ)` is smooth and bounded. -/
theorem sb_cutF (hρ : 0 < ρ) {f : E3 × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    SmoothBdd (cutF ρ f : Pos (n + 2) → ℝ) :=
  sb_mul sb_kx (sb_comp hf (sb_pair sb_sx (sb_ell hρ)))

/-- The cut-off is the identity in the unit ball of `x`. -/
theorem cutF_eq {f : E3 × ℝ → ℝ} {z : Pos (n + 2)} (h : ‖z 0‖ ≤ 1) :
    cutF ρ f z = f (z 0, ell ρ z) := by
  rw [cutF, kx_eq h, one_mul, sx_eq h]

/-- A function of `(z 0, ℓ)` does not see the spectator permutations. -/
theorem blind_fun (hρ : 0 < ρ) {β : Type} (g : E3 → ℝ → β) :
    Blind ρ (fun z : Pos (n + 2) => g (z 0) (ell ρ z)) := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := ell_smooth hρ n
  refine ⟨fun π z => ?_, fun z z' h => ?_⟩
  · have h0 : (z ∘ liftP π) 0 = z 0 := rfl
    simp only [h0, h1 π z]
  · simp only [h.1, h2 z z' h]

/-- A cut-off function of `(x, ℓ)` does not see the spectator permutations. -/
theorem blind_cutF (hρ : 0 < ρ) (f : E3 × ℝ → ℝ) :
    Blind ρ (cutF ρ f : Pos (n + 2) → ℝ) :=
  blind_fun hρ fun x l => bump x * f (sx x, l)

end Results.Wall.Carl
