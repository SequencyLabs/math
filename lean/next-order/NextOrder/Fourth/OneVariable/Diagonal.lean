module

public import NextOrder.Assembly.Calculus

/-!
# The resolvent in a Hilbert space, and its diagonal

* `resA S W = S(1 - SWS)⁻¹S`: the resolvent `(S⁻² - W)⁻¹`, its equations, bounds and quadratic form.
* `form_ge_fcal`: the quadratic form of `S⁻² - W` is at least the one of a function of `resA S W`.
* `Slice.diagonal`: the diagonal of the resolvent kernel in terms of an approximate Green
  function.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology NextOrder.Asm
open scoped InnerProductSpace ComplexConjugate

namespace NextOrder.Fourth.OV

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `(H + c)⁻¹` for `H + c = S⁻² - W`. -/
def resA (S W : E →L[ℂ] E) : E →L[ℂ] E := S * Ring.inverse (1 - S * W * S) * S

variable {S W : E →L[ℂ] E}

theorem isUnit_res (hK : ‖S * W * S‖ ≤ 1/2) : IsUnit (1 - S * W * S) :=
  isUnit_one_sub_of_norm_lt_one (hK.trans_lt (by norm_num))

/-- The resolvent equation. -/
theorem resA_eq (hK : ‖S * W * S‖ ≤ 1/2) : resA S W = S * S + S * S * W * resA S W := by
  have h1 := Ring.mul_inverse_cancel _ (isUnit_res hK)
  have h2 : Ring.inverse (1 - S*W*S) = 1 + S * W * S * Ring.inverse (1 - S*W*S) := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h1; exact h1
  calc resA S W = S * (1 + S * W * S * Ring.inverse (1 - S*W*S)) * S := by rw [← h2]; rfl
    _ = _ := by rw [resA]; noncomm_ring

theorem resA_eq' (hK : ‖S * W * S‖ ≤ 1/2) : resA S W = S * S + resA S W * W * (S * S) := by
  have h1 := Ring.inverse_mul_cancel _ (isUnit_res hK)
  have h2 : Ring.inverse (1 - S*W*S) = 1 + Ring.inverse (1 - S*W*S) * (S * W * S) := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at h1; exact h1
  calc resA S W = S * (1 + Ring.inverse (1 - S*W*S) * (S * W * S)) * S := by rw [← h2]; rfl
    _ = _ := by rw [resA]; noncomm_ring

theorem isSelfAdjoint_K (hS : IsSelfAdjoint S) (hW : IsSelfAdjoint W) :
    IsSelfAdjoint (1 - S * W * S) := by
  refine (IsSelfAdjoint.one _).sub ?_
  have := hW.conjugate_self hS
  exact this

theorem isSelfAdjoint_inv {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (Ring.inverse T) := by
  rw [IsSelfAdjoint, ← Ring.inverse_star, hT.star_eq]

theorem isSelfAdjoint_resA (hS : IsSelfAdjoint S) (hW : IsSelfAdjoint W) :
    IsSelfAdjoint (resA S W) :=
  (isSelfAdjoint_inv (isSelfAdjoint_K hS hW)).conjugate_self hS

omit [CompleteSpace E] in
theorem form_one_sub_K (hK : ‖S * W * S‖ ≤ 1/2) (y : E) :
    0 ≤ (⟪y, (1 - S * W * S) y⟫_ℂ).re := by
  have h1 : (⟪y, (S * W * S) y⟫_ℂ).re ≤ 1/2 * ‖y‖^2 := by
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := ContinuousLinearMap.le_of_opNorm_le _ hK y
    nlinarith [norm_nonneg y]
  have h2 : (⟪y, (1 - S * W * S) y⟫_ℂ).re = ‖y‖^2 - (⟪y, (S * W * S) y⟫_ℂ).re := by
    change (⟪y, y - (S * W * S) y⟫_ℂ).re = _
    rw [inner_sub_right, sub_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2]; nlinarith [sq_nonneg ‖y‖]

/-- Completing the square. -/
theorem form_ge_linear (hS : IsSelfAdjoint S) (hW : IsSelfAdjoint W) (hK : ‖S * W * S‖ ≤ 1/2)
    (y w : E) : 2 * (⟪S y, w⟫_ℂ).re - (⟪w, resA S W w⟫_ℂ).re ≤
      (⟪y, (1 - S * W * S) y⟫_ℂ).re := by
  set T := 1 - S * W * S with hT
  have hTs : IsSelfAdjoint T := isSelfAdjoint_K hS hW
  set x := Ring.inverse T (S w) with hx
  have h1 : T x = S w := by
    have := Ring.mul_inverse_cancel _ (isUnit_res hK)
    exact congrArg (fun L : E →L[ℂ] E => L (S w)) this
  have hs (a b : E) : ⟪S a, b⟫_ℂ = ⟪a, S b⟫_ℂ := by
    conv_lhs => rw [← hS.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
  have ht (a b : E) : ⟪T a, b⟫_ℂ = ⟪a, T b⟫_ℂ := by
    conv_lhs => rw [← hTs.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
  have h2 := form_one_sub_K hK (y - x)
  have h3 : ⟪w, resA S W w⟫_ℂ = ⟪x, S w⟫_ℂ := by
    change ⟪w, S (Ring.inverse T (S w))⟫_ℂ = _
    rw [← hs]
    have := isSelfAdjoint_inv hTs
    conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_left, this.adjoint_eq]
  rw [h3, hs]
  rw [← hT, map_sub, h1, inner_sub_left, inner_sub_right, inner_sub_right] at h2
  have h4 : (⟪x, T y⟫_ℂ).re = (⟪y, S w⟫_ℂ).re := by
    rw [← ht, h1, ← inner_conj_symm, conj_re]
  simp only [sub_re] at h2
  linarith

/-- The energy of `Aw`: if `y = (1-K)⁻¹Sw`, then `Sy = Aw` and the form is `⟨w, Aw⟩`. -/
theorem form_eq_energy (hS : IsSelfAdjoint S) (hK : ‖S * W * S‖ ≤ 1/2) (w : E) :
    S (Ring.inverse (1 - S * W * S) (S w)) = resA S W w ∧
    ⟪Ring.inverse (1 - S * W * S) (S w), (1 - S * W * S) (Ring.inverse (1 - S * W * S) (S w))⟫_ℂ =
      ⟪resA S W w, w⟫_ℂ := by
  refine ⟨rfl, ?_⟩
  have h1 : (1 - S * W * S) (Ring.inverse (1 - S * W * S) (S w)) = S w := by
    have := Ring.mul_inverse_cancel _ (isUnit_res hK)
    exact congrArg (fun L : E →L[ℂ] E => L (S w)) this
  rw [h1]
  have hs (a b : E) : ⟪a, S b⟫_ℂ = ⟪S a, b⟫_ℂ := by
    conv_rhs => rw [← hS.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
  exact hs _ _

/-- **The lower bound for the form** by a function of the resolvent. -/
theorem form_ge_fcal (hS : IsSelfAdjoint S) (hW : IsSelfAdjoint W) (hK : ‖S * W * S‖ ≤ 1/2)
    {δ : ℝ} (hδ : 0 < δ) (y : E) :
    (⟪S y, fcal (fun a => (max a δ)⁻¹) (resA S W) (S y)⟫_ℂ).re ≤
      (⟪y, (1 - S * W * S) y⟫_ℂ).re := by
  set A := resA S W with hA
  have hAs : IsSelfAdjoint A := isSelfAdjoint_resA hS hW
  set k : ℝ → ℝ := fun a => (max a δ)⁻¹ with hk
  have hpos (a : ℝ) : 0 < max a δ := hδ.trans_le (le_max_right _ _)
  have ck : Continuous k := (continuous_id.max continuous_const).inv₀ fun a => (hpos a).ne'
  have ci : Continuous fun a : ℝ => a := continuous_id
  have cik : Continuous fun a : ℝ => a * k a := ci.mul ck
  have ckk : Continuous fun a : ℝ => k a * (a * k a) := ck.mul cik
  refine le_trans ?_ (form_ge_linear hS hW hK y (fcal k A (S y)))
  set g := S y with hg
  have e1 : (⟪fcal k A g, A (fcal k A g)⟫_ℂ).re =
      (⟪g, fcal (fun a => k a * (a * k a)) A g⟫_ℂ).re := by
    rw [fcal_mul_apply ck cik, fcal_mul_apply ci ck,
      ← ContinuousLinearMap.adjoint_inner_left (fcal k A), adjoint_fcal, fcal_id hAs]
  have e2 : fcal (fun a => k a * (a * k a)) A ≤ fcal k A := by
    refine fcal_mono_on ckk ck fun a _ => ?_
    have h1 := hpos a
    have h2 : a * k a ≤ 1 := by
      rw [hk]; change a * (max a δ)⁻¹ ≤ 1
      rw [← div_eq_mul_inv, div_le_one h1]; exact le_max_left _ _
    have h3 : 0 ≤ k a := (inv_pos.2 h1).le
    nlinarith
  have e3 := Kinetic.form_nonneg (sub_nonneg.2 e2) g
  have e4 : (⟪g, (fcal k A - fcal (fun a => k a * (a * k a)) A) g⟫_ℂ).re =
      (⟪g, fcal k A g⟫_ℂ).re - (⟪g, fcal (fun a => k a * (a * k a)) A g⟫_ℂ).re := by
    change (⟪g, fcal k A g - fcal (fun a => k a * (a * k a)) A g⟫_ℂ).re = _
    rw [inner_sub_right, sub_re]
  rw [e4] at e3
  rw [e1]; linarith

/-- `(H + c)⁻¹ ≥ 0`, and its norm is at most `(c - v)⁻¹` if `W ≤ v`. -/
theorem resA_bounds (hS : IsSelfAdjoint S) (hK : ‖S * W * S‖ ≤ 1/2) {c v : ℝ}
    (hv : v < c) (hSc : ∀ y, c * ‖S y‖^2 ≤ ‖y‖^2)
    (hWv : ∀ y, (⟪y, W y⟫_ℂ).re ≤ v * ‖y‖^2) :
    (∀ w, 0 ≤ (⟪w, resA S W w⟫_ℂ).re) ∧ ‖resA S W‖ ≤ (c - v)⁻¹ := by
  have key (w : E) : (c - v) * ‖resA S W w‖^2 ≤ (⟪w, resA S W w⟫_ℂ).re := by
    obtain ⟨h1, h2⟩ := form_eq_energy hS hK w
    set x := Ring.inverse (1 - S * W * S) (S w) with hx
    have hs (a b : E) : ⟪a, S b⟫_ℂ = ⟪S a, b⟫_ℂ := by
      conv_rhs => rw [← hS.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
    have h3 : (⟪x, (1 - S * W * S) x⟫_ℂ).re = ‖x‖^2 - (⟪S x, W (S x)⟫_ℂ).re := by
      change (⟪x, x - S (W (S x))⟫_ℂ).re = _
      rw [inner_sub_right, sub_re, inner_self_eq_norm_sq_to_K, hs]
      norm_cast
    have h4 : (⟪w, resA S W w⟫_ℂ).re = (⟪resA S W w, w⟫_ℂ).re := by
      rw [← inner_conj_symm, conj_re]
    rw [h4, ← h2, h3, ← h1]
    have := hSc x
    have := hWv (S x)
    linarith
  have h0 : 0 < c - v := by linarith
  refine ⟨fun w => le_trans (by positivity) (key w), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := (key w).trans ((re_le_norm _).trans (norm_inner_le_norm _ _))
  rcases (norm_nonneg (resA S W w)).eq_or_lt with h2 | h2
  · rw [← h2]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ h0]
    nlinarith

/-- Moving `1 + qB` to the other side. -/
theorem inner_one_add_mul (B q : E →L[ℂ] E) (u v : E) :
    ⟪u, (1 + q * B) v⟫_ℂ = ⟪(1 + star B * star q) u, v⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (1 + q * B) = 1 + star B * star q := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; simp
  rw [← h, ContinuousLinearMap.adjoint_inner_left]

theorem inner_one_add_smul (B : E →L[ℂ] E) (ζ : ℂ) (u v : E) :
    ⟪u, (1 + ζ • B) v⟫_ℂ = ⟪(1 + star ζ • star B) u, v⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (1 + ζ • B) = 1 + star ζ • star B := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul, star_one]
  rw [← h, ContinuousLinearMap.adjoint_inner_left]

end Hilbert

/-! ## The diagonal of the resolvent kernel -/

/-- `L²(ℝ)`. -/
abbrev LR := Lp ℂ 2 (volume : Measure ℝ)

section Diagonal

/-- Everything that is known for one `z`: `B = (H-z)⁻¹`, `ζ = z + c`, `q = Q_N - Q`,
`g x = G(x,·)`, `g' y = conj G(y,·)`. -/
structure Slice (A : LR →L[ℂ] LR) (e : ℝ → LR) (ζ : ℂ) (B q : LR →L[ℂ] LR) (G : ℝ → ℝ → ℂ)
    (g g' : ℝ → LR) : Prop where
  res : B = A * (1 + ζ • B)
  eq : ∀ x, (1 + B * q) (g x) = (1 + ζ • B) (e x)
  eq' : ∀ y, (1 + star B * star q) (g' y) = (1 + star ζ • star B) (e y)
  coe : ∀ x, g x =ᵐ[volume] G x
  cont : ∀ x, Continuous (G x)
  cont' : Continuous g'

variable {A : LR →L[ℂ] LR} {e : ℝ → LR} {ζ ζ' : ℂ} {B B' q q' : LR →L[ℂ] LR} {G G' : ℝ → ℝ → ℂ}
  {g g' g₁ g₁' : ℝ → LR}

/-- The kernel of the resolvent minus the kernel of `ζ A (1+ζB)`, off the diagonal. -/
theorem Slice.kernel_ae (hA : ∀ u, A u =ᵐ[volume] fun y => ⟪e y, u⟫_ℂ)
    (h : Slice A e ζ B q G g g') (x : ℝ) :
    ∀ᵐ y, G x y + ⟪g' y, q ((1 + ζ • B) (e x))⟫_ℂ - ζ * ⟪e y, (1 + ζ • B) (e x)⟫_ℂ = e x y := by
  set ε := (1 + ζ • B) (e x) with hε
  have h1 (y : ℝ) : ⟪g' y, q ε⟫_ℂ = ⟪e y, (1 + ζ • B) (q (g x))⟫_ℂ := by
    have a1 : q ε = (1 + q * B) (q (g x)) := by
      rw [hε, ← h.eq x]
      change q (g x + B (q (g x))) = q (g x) + q (B (q (g x)))
      rw [map_add]
    rw [a1, inner_one_add_mul, inner_one_add_smul, h.eq' y]
  have h2 : A ((1 + ζ • B) (q (g x))) = B (q (g x)) := by
    conv_rhs => rw [h.res]
    rfl
  have h3 : ζ • A ε = ε - e x := by
    have : A ε = B (e x) := by conv_rhs => rw [h.res]
                               rfl
    rw [this, hε]
    change _ = e x + ζ • B (e x) - e x
    abel
  have h4 : B (q (g x)) = ε - g x := by
    rw [hε, ← h.eq x]; change _ = g x + B (q (g x)) - g x; abel
  have k1 := hA ((1 + ζ • B) (q (g x)))
  rw [h2, h4] at k1
  have k2 := hA ε
  have k3 := Lp.coeFn_smul ζ (A ε)
  rw [h3] at k3
  filter_upwards [k1, k2, k3, h.coe x, Lp.coeFn_sub ε (g x), Lp.coeFn_sub ε (e x)]
    with y y1 y2 y3 y4 y5 y6
  rw [h1, ← y1, ← y2, y5]
  rw [y6] at y3
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at y3 ⊢
  rw [← y3, y4]; ring

/-- **The diagonal**: `G_N(x,x) + ⟨g'_x, q ε_x⟩ - ζ⟨e_x, (1+ζB)e_x⟩` does not depend on `z`. -/
theorem Slice.diagonal (hA : ∀ u, A u =ᵐ[volume] fun y => ⟪e y, u⟫_ℂ) (he : Continuous e)
    (h : Slice A e ζ B q G g g') (h' : Slice A e ζ' B' q' G' g₁ g₁') (x : ℝ) :
    G x x + ⟪g' x, q ((1 + ζ • B) (e x))⟫_ℂ - ζ * ⟪e x, (1 + ζ • B) (e x)⟫_ℂ =
      G' x x + ⟪g₁' x, q' ((1 + ζ' • B') (e x))⟫_ℂ - ζ' * ⟪e x, (1 + ζ' • B') (e x)⟫_ℂ := by
  have h1 := (h.kernel_ae hA x).and (h'.kernel_ae hA x)
  have h2 : (fun y => G x y + ⟪g' y, q ((1 + ζ • B) (e x))⟫_ℂ - ζ * ⟪e y, (1 + ζ • B) (e x)⟫_ℂ)
      =ᵐ[volume] fun y => G' x y + ⟪g₁' y, q' ((1 + ζ' • B') (e x))⟫_ℂ -
        ζ' * ⟪e y, (1 + ζ' • B') (e x)⟫_ℂ := by
    filter_upwards [h1] with y hy; rw [hy.1, hy.2]
  refine congrFun (Continuous.ae_eq_iff_eq volume ?_ ?_ |>.1 h2) x
  · exact ((h.cont x).add (h.cont'.inner continuous_const)).sub
      (continuous_const.mul (he.inner continuous_const))
  · exact ((h'.cont x).add (h'.cont'.inner continuous_const)).sub
      (continuous_const.mul (he.inner continuous_const))

end Diagonal

end NextOrder.Fourth.OV
