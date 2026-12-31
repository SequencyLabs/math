/-
D69N formalization, the route to `WitnessHartree`: node M0, monotonicity of cells and good units.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import D69N.Spectrum.EnergyForm

/-!
# M0, monotonicity

`M0_Monotone_holds` proves `M0_Monotone` (`D69N/Route/Statements.lean`): a cell stays a cell when
`Z₀` and `η` grow and `g`, `c`, `τ` and the window shrink; a good unit stays good on a smaller
window.  The only fact needed besides monotonicity is Bessel's inequality, `0 ≤ defect u f` for an
orthonormal family `u` and `f ∈ L²` (`M0.defect_nonneg`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {n k r : ℕ}

namespace M0

/-- `0 ≤ ‖f‖²`. -/
theorem nSq_nonneg (f : Wavefn n) : 0 ≤ nSq f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- A state in `C_c^∞` is square integrable. -/
theorem l2_of_smooth {f : Wavefn n} (hf : Smooth f) : L2 f := fun s => (hf s).memLp_two

/-- The class of a square integrable wave function in the Hilbert space `⊕_s L²(ℝ^{3n})`. -/
noncomputable def cls (f : Wavefn n) (hf : L2 f) :
    PiLp 2 (fun _ : Spin n => Lp ℂ 2 (volume : Measure (Pos n))) :=
  WithLp.toLp 2 fun s => (hf s).toLp (f s)

/-- The scalar product of the classes is the overlap. -/
theorem inner_cls {f g : Wavefn n} (hf : L2 f) (hg : L2 g) :
    inner ℂ (cls f hf) (cls g hg) = ovl f g := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun s _ => inner_toLp (hf s) (hg s)

/-- The squared norm of the class is `nSq`. -/
theorem norm_cls_sq {f : Wavefn n} (hf : L2 f) : ‖cls f hf‖ ^ 2 = nSq f := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => norm_toLp_sq (hf s)

/-- Bessel's inequality: `∑_i |⟨u_i, f⟩|² ≤ ‖f‖²` for an orthonormal family `u`. -/
theorem defect_nonneg {u : Fin r → Wavefn k} (hu : Frame u) {f : Wavefn k} (hf : L2 f) :
    0 ≤ defect u f := by
  have ho : Orthonormal ℂ fun i => cls (u i) (hu.1 i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_cls, hu.2]
  have h := ho.sum_inner_products_le (cls f hf) (s := Finset.univ)
  simp only [inner_cls, norm_cls_sq] at h
  exact sub_nonneg.2 h

end M0

open M0 in
/-- **M0, monotonicity.**  A cell with constants `(Z₀, g, c, τ, lo, hi)` and error `η` is a cell
with constants `(Z₀', g', c', τ', lo', hi')` and error `η'` if `Z₀ ≤ Z₀'`, `η ≤ η'`, `g' ≤ g`,
`c' ≤ c`, `τ' ≤ τ` and `[lo', hi'] ⊆ [lo, hi]`; a good unit stays good on a smaller window. -/
theorem M0_Monotone_holds : M0_Monotone := by
  refine ⟨?_, ?_⟩
  · intro q q' b η η' e y Y Z r u h hb hη hZ hg hc hτ _ hA hlo hhi
    refine ⟨h.card_eq, h.pos, h.card_le.trans hZ, h.near, h.frame, h.scalar, h.supp, ?_, ?_, ?_⟩
    · intro D hD hD1 hD2 f hf ha hs
      rw [hA] at hD1
      have h1 := h.neutral D hD hD1 hD2 f hf ha hs
      have h2 := mul_le_mul_of_nonneg_right hg (defect_nonneg h.frame (l2_of_smooth hf))
      have h3 := mul_le_mul_of_nonneg_right hη (nSq_nonneg f)
      linarith
    · intro k hk t ht f hf ha hs
      have h1 := h.charged k hk t ⟨hlo.trans ht.1, ht.2.trans hhi⟩ f hf ha hs
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (nSq_nonneg f)) h1
      have h2 : (0 : ℝ) ≤ (1 + k) ^ 2 / b + (1 + k) := by positivity
      have h3 := mul_le_mul_of_nonneg_right hτ h2
      have h4 := mul_le_mul_of_nonneg_right hc (abs_nonneg ((k : ℝ) - Z))
      linarith
    · intro ε hε
      obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := h.upper ε hε
      exact ⟨f, h1, h2, h3, h4, by linarith, h6⟩
  · intro Y Z r u g c lo hi lo' hi' h hlo hhi
    exact ⟨h.card_eq, h.pos, h.gap_pos, h.margin_pos, h.frame, h.ground, h.gap, h.scalar,
      fun k t ht => h.margin k t ⟨hlo.trans ht.1, ht.2.trans hhi⟩⟩

end D69N
