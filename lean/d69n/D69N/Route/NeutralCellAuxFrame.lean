/-
D69N formalization, the route to `WitnessHartree`: node M2a, first part: the cut-off reference
states.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Deviation

/-!
# M2a, first part: a frame multiplied by a symmetric function

Let `u` be an orthonormal frame with the scalar property and `F` a bounded symmetric function with
`⟨F²⟩_{u₀} = 1`.

* `M2a.frame_mulW`, `M2a.scalarOn_mulW`: `F u` is an orthonormal frame with the scalar property.
* `M2a.nSq_sub_mulW_le`: if `κ F² ≤ F`, then `‖u_i - F u_i‖² ≤ 2 (1 - κ)`.
* `M2a.defect_le_of_near`: two orthonormal frames of `m` elements at distance `ω` have almost the
  same defects:
  `‖f‖² - ∑ |⟨v_i, f⟩|² ≤ ‖f‖² - ∑ |⟨u_i, f⟩|² + 2 m ω ‖f‖²`.
* `M2a.mean_le_defect`: a function `D` with `0 ≤ D ≤ B` that vanishes where the `v_i` live has
  `⟨D⟩_f ≤ B (‖f‖² - ∑ |⟨v_i, f⟩|²)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N.M2a

open A9

variable {k r : ℕ}

/-! ## The frame `F u` -/

theorem mulW_mul (F H : Pos k → ℝ) (f : Wavefn k) :
    mulW F (mulW H f) = mulW (fun x => F x * H x) f := by
  funext s x
  simp only [mulW]
  push_cast
  ring

/-- `|F f|² = F² |f|²`. -/
theorem norm_mulW_sq (F : Pos k → ℝ) (f : Wavefn k) (s : Spin k) (x : Pos k) :
    ‖mulW F f s x‖ ^ 2 = F x ^ 2 * ‖f s x‖ ^ 2 := by
  rw [mulW, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `⟨H⟩_{F f} = ⟨H F²⟩_f`. -/
theorem mean_mulW (F H : Pos k → ℝ) (f : Wavefn k) :
    mean (mulW F f) H = mean f fun x => H x * F x ^ 2 := by
  simp only [mean, norm_mulW_sq, mul_assoc]

/-- `‖F f‖² = ⟨F²⟩_f`. -/
theorem nSq_mulW (F : Pos k → ℝ) (f : Wavefn k) : nSq (mulW F f) = mean f fun x => F x ^ 2 := by
  simp only [mean, nSq, norm_mulW_sq]

theorem integrable_sq {f : Wavefn k} (hf : L2 f) (s : Spin k) :
    Integrable fun x => ‖f s x‖ ^ 2 := ((memLp_two_iff _).1 (hf s)).2

variable {u : Fin (r + 1) → Wavefn k} {F : Pos k → ℝ}

theorem bdd_mul {F H : Pos k → ℝ} (hF : ∃ M, ∀ x, |F x| ≤ M) (hH : ∃ M, ∀ x, |H x| ≤ M) :
    ∃ M, ∀ x, |F x * H x| ≤ M := by
  obtain ⟨M, hM⟩ := hF
  obtain ⟨K, hK⟩ := hH
  refine ⟨M * K, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM x) (hK x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))

/-- If `⟨F²⟩ = 1` in the ground state, then `F u` is an orthonormal frame. -/
theorem frame_mulW (hu : Frame u) (hs : ScalarOn u) (hF : Measurable F) (hM : ∃ M, ∀ x, |F x| ≤ M)
    (hsym : ∀ (π : Equiv.Perm (Fin k)) x, F (x ∘ π) = F x)
    (h1 : (mean (u 0) fun x => F x ^ 2) = 1) : Frame fun i => mulW F (u i) := by
  refine ⟨fun i => l2_mulW hF hM (hu.1 i), fun i j => ?_⟩
  have hM2 : ∃ M, ∀ x, |F x ^ 2| ≤ M := by simpa only [sq] using bdd_mul hM hM
  rw [ovl_mulW_left, mulW_mulW, scalar_eq hs (hF.pow_const 2) hM2 (fun π x => by rw [hsym]), h1,
    Complex.ofReal_one]

/-- `F u` has the scalar property if `u` has it. -/
theorem scalarOn_mulW (hs : ScalarOn u) (hF : Measurable F) (hM : ∃ M, ∀ x, |F x| ≤ M)
    (hsym : ∀ (π : Equiv.Perm (Fin k)) x, F (x ∘ π) = F x) : ScalarOn fun i => mulW F (u i) := by
  intro H hH hHM hHs
  obtain ⟨a, ha⟩ := hs (fun x => F x * (H x * F x)) (hF.mul (hH.mul hF))
    (bdd_mul hM (bdd_mul hHM hM)) fun π x => by rw [hsym, hHs]
  refine ⟨a, fun i j => ?_⟩
  rw [← ha i j]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => ?_)
  simp only [mulW, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- The states `F v` and `v` are close: if `⟨F²⟩_v = 1` and `κ F² ≤ F` pointwise, then
`‖v - F v‖² ≤ 2 (1 - κ)`. -/
theorem nSq_sub_mulW_le {v : Wavefn k} (hv : L2 v) (hv1 : nSq v = 1) (hF : Measurable F)
    (hM : ∃ M, ∀ x, |F x| ≤ M) (h1 : (mean v fun x => F x ^ 2) = 1) {κ : ℝ}
    (hκ : ∀ x, κ * F x ^ 2 ≤ F x) :
    (nSq fun s x => v s x - mulW F v s x) ≤ 2 * (1 - κ) := by
  have hM2 : ∃ M, ∀ x, |F x ^ 2| ≤ M := by simpa only [sq] using bdd_mul hM hM
  have i1 := integrable_sq hv
  have i2 := fun s => integrable_mul_sq (hF.pow_const 2) hM2 hv s
  have e : ∀ s x, ‖v s x - mulW F v s x‖ ^ 2
      ≤ ‖v s x‖ ^ 2 + (1 - 2 * κ) * (F x ^ 2 * ‖v s x‖ ^ 2) := fun s x => by
    have h : v s x - mulW F v s x = ((1 - F x : ℝ) : ℂ) * v s x := by
      rw [mulW]; push_cast; ring
    rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.2 (hκ x)) (sq_nonneg ‖v s x‖)]
  calc (nSq fun s x => v s x - mulW F v s x)
      ≤ ∑ s, ∫ x, (‖v s x‖ ^ 2 + (1 - 2 * κ) * (F x ^ 2 * ‖v s x‖ ^ 2)) :=
        Finset.sum_le_sum fun s _ => integral_mono
          (((memLp_two_iff _).1 ((hv s).sub (l2_mulW hF hM hv s))).2)
          ((i1 s).add ((i2 s).const_mul _)) (e s)
    _ = nSq v + (1 - 2 * κ) * mean v fun x => F x ^ 2 := by
        rw [nSq, mean, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_add (i1 s) ((i2 s).const_mul _), integral_const_mul]
    _ = 2 * (1 - κ) := by rw [hv1, h1]; ring

/-! ## Defects with respect to two frames, debits -/

/-- `‖f - ∑ ⟨v_i, f⟩ v_i‖² = ‖f‖² - ∑ |⟨v_i, f⟩|²` for an orthonormal family. -/
theorem norm_sub_sum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    {v : Fin m → H} (hv : Orthonormal ℂ v) (f : H) :
    ‖f - ∑ i, (inner ℂ (v i) f : ℂ) • v i‖ ^ 2 = ‖f‖ ^ 2 - ∑ i, ‖(inner ℂ (v i) f : ℂ)‖ ^ 2 := by
  set p : H := ∑ i, (inner ℂ (v i) f : ℂ) • v i with hp
  set t : ℝ := ∑ i, ‖(inner ℂ (v i) f : ℂ)‖ ^ 2 with ht
  have hpf : inner ℂ p f = (t : ℂ) := by
    rw [hp, sum_inner, ht, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, Complex.ofReal_pow, ← Complex.conj_mul']
  have hpp : inner ℂ p p = (t : ℂ) := by
    rw [hp, hv.inner_sum, ht, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_pow, ← Complex.conj_mul']
  have hpp' : ‖p‖ ^ 2 = t := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p
    rw [hpp] at h
    exact (Complex.ofReal_injective (by rw [h]; push_cast; rfl)).symm
  rw [@norm_sub_sq ℂ, ← inner_conj_symm, hpf, hpp', Complex.conj_ofReal]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

theorem orthonormal_cls {m : ℕ} {v : Fin m → Wavefn k} (hv : Frame v) :
    Orthonormal ℂ fun i => cls (v i) (hv.1 i) :=
  orthonormal_iff_ite.2 fun i j => by rw [inner_cls, hv.2]

/-- `|⟨g, f⟩| ≤ ‖g‖ ‖f‖`. -/
theorem norm_ovl_le {f g : Wavefn k} (hg : L2 g) (hf : L2 f) :
    ‖ovl g f‖ ≤ ‖cls g hg‖ * ‖cls f hf‖ := by
  rw [← inner_cls hg hf]
  exact norm_inner_le_norm _ _

/-- Two orthonormal frames with `‖u_i - v_i‖ ≤ ω` have almost the same defects:
`defect v f ≤ defect u f + 2 m ω ‖f‖²`. -/
theorem defect_le_of_near {m : ℕ} {u v : Fin m → Wavefn k} (hu : Frame u) (hv : Frame v) {ω : ℝ}
    (hω : 0 ≤ ω) (h : ∀ i, (nSq fun s x => u i s x - v i s x) ≤ ω ^ 2) {f : Wavefn k}
    (hf : L2 f) : defect v f ≤ defect u f + 2 * m * ω * nSq f := by
  have key : ∀ i, ‖ovl (u i) f‖ ^ 2 ≤ ‖ovl (v i) f‖ ^ 2 + 2 * ω * nSq f := fun i => by
    have hd : L2 fun s x => u i s x - v i s x := fun s => (hu.1 i s).sub (hv.1 i s)
    have e : cls (fun s x => u i s x - v i s x) hd = cls (u i) (hu.1 i) - cls (v i) (hv.1 i) :=
      rfl
    have h1 : ‖cls (fun s x => u i s x - v i s x) hd‖ ≤ ω :=
      abs_le_of_sq_le_sq' (by rw [norm_cls_sq]; exact h i) hω |>.2
    have hn : ∀ {w : Fin m → Wavefn k} (hw : Frame w), ‖cls (w i) (hw.1 i)‖ = 1 := fun hw =>
      (orthonormal_cls hw).1 i
    have h2 : ‖ovl (u i) f - ovl (v i) f‖ ≤ ω * ‖cls f hf‖ := by
      rw [← inner_cls (hu.1 i) hf, ← inner_cls (hv.1 i) hf, ← inner_sub_left, ← e]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have h3 := norm_ovl_le (hu.1 i) hf
    have h4 := norm_ovl_le (hv.1 i) hf
    rw [hn hu, one_mul] at h3
    rw [hn hv, one_mul] at h4
    have h5 := norm_sub_norm_le (ovl (u i) f) (ovl (v i) f)
    rw [← norm_cls_sq hf]
    have h6 := norm_nonneg (ovl (u i) f)
    have h7 := norm_nonneg (ovl (v i) f)
    have h8 := norm_nonneg (cls f hf)
    have h9 : 0 ≤ ω * ‖cls f hf‖ := mul_nonneg hω h8
    have h10 : (‖ovl (u i) f‖ - ‖ovl (v i) f‖) * (‖ovl (u i) f‖ + ‖ovl (v i) f‖)
        ≤ ω * ‖cls f hf‖ * (‖cls f hf‖ + ‖cls f hf‖) :=
      mul_le_mul (h5.trans h2) (add_le_add h3 h4) (add_nonneg h6 h7) h9
    nlinarith
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  rw [defect, defect]
  linarith

/-- **The debit acts on the excited part only.**  Let `0 ≤ D ≤ B`, and let `D = 0` wherever some
state of the orthonormal frame `v` does not vanish.  Then `⟨D⟩_f ≤ B (‖f‖² - ∑ |⟨v_i, f⟩|²)`. -/
theorem mean_le_defect {m : ℕ} {v : Fin m → Wavefn k} (hv : Frame v) {D : Pos k → ℝ} {B : ℝ}
    (hB : ∀ x, 0 ≤ D x ∧ D x ≤ B) (h0 : ∀ i s x, v i s x ≠ 0 → D x = 0)
    {f : Wavefn k} (hf : L2 f) : mean f D ≤ B * defect v f := by
  set q : Wavefn k := fun s x => f s x - ∑ i, ovl (v i) f * v i s x with hq
  have hqL : L2 q := fun s => (hf s).sub (memLp_finsetSum _ fun i _ => (hv.1 i s).const_mul _)
  have hcls : cls q hqL = cls f hf - ∑ i, (inner ℂ (cls (v i) (hv.1 i)) (cls f hf) : ℂ)
      • cls (v i) (hv.1 i) := by
    refine PiLp.ext fun s => ?_
    rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Lp.ext ((hqL s).coeFn_toLp.trans ?_)
    have h1 : ∀ i, (((inner ℂ (cls (v i) (hv.1 i)) (cls f hf) : ℂ) • (cls (v i) (hv.1 i)) s :
        Lp ℂ 2 (volume : Measure (Pos k))) : Pos k → ℂ) =ᵐ[volume]
          fun x => ovl (v i) f * v i s x := fun i => by
      rw [inner_cls]
      filter_upwards [Lp.coeFn_smul (ovl (v i) f) ((cls (v i) (hv.1 i)) s),
        (hv.1 i s).coeFn_toLp] with x h2 h3
      rw [h2, Pi.smul_apply, smul_eq_mul]
      exact congrArg _ h3
    filter_upwards [Lp.coeFn_sub ((cls f hf) s) (∑ i, (inner ℂ (cls (v i) (hv.1 i)) (cls f hf) : ℂ)
      • (cls (v i) (hv.1 i)) s), (hf s).coeFn_toLp, ae_all_iff.2 h1,
      Lp.coeFn_finsetSum Finset.univ fun i => (inner ℂ (cls (v i) (hv.1 i)) (cls f hf) : ℂ)
        • (cls (v i) (hv.1 i)) s] with x h2 h3 h4 h5
    refine Eq.trans ?_ h2.symm
    rw [Pi.sub_apply, h5, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h4 i]
    exact congrArg (· - _) h3.symm
  have hqn : nSq q = defect v f := by
    rw [← norm_cls_sq hqL, hcls, norm_sub_sum_sq (orthonormal_cls hv)]
    simp only [inner_cls, norm_cls_sq, defect]
  have e : ∀ s x, D x * ‖f s x‖ ^ 2 = D x * ‖q s x‖ ^ 2 := fun s x => by
    by_cases hx : D x = 0
    · simp [hx]
    · have hz : ∀ i, v i s x = 0 := fun i => by
        by_contra hi
        exact hx (h0 i s x hi)
      simp [hq, hz]
  have e' : mean f D = mean q D := by simp only [mean, e]
  rw [e', ← hqn]
  exact (le_abs_self _).trans (abs_mean_le hqL fun x => by
    rw [abs_of_nonneg (hB x).1]; exact (hB x).2)

end D69N.M2a
