module

public import NextOrder.Assembly.UpperFixed
public import NextOrder.Fourth.OneVariable.LowerBound

/-!
# The trial family for densities of one variable

`A = (-h²∂_i² - V(x_i) + c)⁻¹`, `Π_j` the projection onto the momentum shell
`τj ≤ |2πhζ'|² < τ(j+1)`.  The trial functions are

`g_{j,m} = A Π_j upF_{τj}(A) 1_Q b_m`,  `j < J`,

with an orthonormal basis `(b_m)` of `L²(ℝ^{n+1})` and the cell `Q`.  They belong to the operator
`∑_j Π_j θ(H + τj)`, where `θ` is a continuous version of the indicator function of `(-∞,0)`.

`exists_trial_family`: Bessel's inequality, the density, and the kinetic energy.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology NextOrder.Asm
open Kinetic (Pos fourierMul mulFn IsBessel dirichlet)
open scoped InnerProductSpace ComplexConjugate Real ENNReal

namespace NextOrder.Fourth.OV

variable {n : ℕ} {h c v1 Λ : ℝ} {V : ℝ → ℝ}

/-! ## The sums over the shells -/

/-- The sum over the shells of `|S_j| θ(E+τj)(E+c)²`. -/
def upS (n : ℕ) (h τ c η : ℝ) (J : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * (upF c η (τ*j) a * upF c η (τ*j) a)

/-- The sum over the shells of `-|S_j| (E+τj)θ(E+τj)(E+c)²`. -/
def enS (n : ℕ) (h τ c η : ℝ) (J : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, volume.real (shell n h τ j) * (enF c η (τ*j) a * enF c η (τ*j) a)

theorem continuous_upS (hc : 0 < c) (n : ℕ) (h τ η : ℝ) (J : ℕ) :
    Continuous (upS n h τ c η J) :=
  continuous_finsetSum _ fun j _ => cont_cmul _
    (cont_mul (continuous_upF hc η (τ*j)) (continuous_upF hc η (τ*j)))

theorem continuous_enS (hc : 0 < c) (n : ℕ) (h τ η : ℝ) (J : ℕ) :
    Continuous (enS n h τ c η J) :=
  continuous_finsetSum _ fun j _ => cont_cmul _
    (cont_mul (continuous_enF hc η (τ*j)) (continuous_enF hc η (τ*j)))

/-- `quad` of a sum of squares over the shells. -/
theorem quad_shells {f : ℕ → ℝ → ℝ} (hf : ∀ j, Continuous (f j)) (w : ℕ → ℝ) (J : ℕ) (t : ℝ) :
    quad h c V (fun a => ∑ j ∈ Finset.range J, w j * (f j a * f j a)) t =
      ∑ j ∈ Finset.range J, w j * ‖fcal (f j) (AR h c V) (eR h c V t)‖^2 := by
  have cl := fun j : ℕ => cont_mul (hf j) (hf j)
  have h1 := quad_sum (h := h) (c := c) (V := V) (Finset.range J)
    (k := fun j a => w j * (f j a * f j a)) (fun j => cont_cmul _ (cl j)) t
  exact h1.trans (Finset.sum_congr rfl fun j _ => by rw [quad_const_mul (cl j), quad_sq (hf j)])

/-- `quad k` is periodic. -/
theorem quad_periodic (P : PotR V v1 c) (h : ℝ) {a : ℝ} (ha : ∀ t, V (t + a) = V t) {k : ℝ → ℝ}
    (hk : Continuous k) (t : ℝ) : quad h c V k (t + a) = quad h c V k t := by
  have hA := isSelfAdjoint_AR h c V
  have h1 := fcal_intertwine hA hA
    (T := ((Kinetic.shift a : LR ≃ₗᵢ[ℂ] LR).toContinuousLinearEquiv : LR →L[ℂ] LR))
    (fun u => AR_shift P h ha u) hk (eR h c V t)
  rw [quad, eR_shift P h ha]
  have h2 : fcal k (AR h c V) (Kinetic.shift a (eR h c V t)) =
      Kinetic.shift a (fcal k (AR h c V) (eR h c V t)) := h1
  rw [h2, LinearIsometryEquiv.inner_map_map]; rfl

/-! ## Families with two indices -/

theorem tsum_swap {A ι κ : Type} [Fintype ι] (F : A → ι → κ → ℝ≥0∞) :
    ∑' p : A × (ι × κ), F p.1 p.2.1 p.2.2 = ∑ j, ∑' q : A × κ, F q.1 j q.2 := by
  rw [tsum_prod' (f := fun p : A × (ι × κ) => F p.1 p.2.1 p.2.2)]
  have h1 (a : A) : ∑' q : ι × κ, F a q.1 q.2 = ∑' j, ∑' m, F a j m :=
    tsum_prod' (f := fun q : ι × κ => F a q.1 q.2)
  simp only [h1]
  rw [tsum_comm, tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (tsum_prod' (f := fun q : A × κ => F q.1 j q.2)).symm

theorem tsum_pair {ι κ : Type} [Fintype ι] (F : ι → κ → ℝ≥0∞) :
    ∑' p : ι × κ, F p.1 p.2 = ∑ j, ∑' m, F j m := by
  rw [tsum_prod' (f := fun q : ι × κ => F q.1 q.2), tsum_fintype]

/-- The sum of `|⟨g_p, f⟩|²` over the translates of the trial functions `BG1_Qb_m`. -/
theorem tsum_inner_trial {A : Type} [AddCommGroup A] {d : ℕ} {v : A →+ Pos d} {Q : Set (Pos d)}
    (hQ : IsTiling v Q) {κ : Type} (b : HilbertBasis κ ℂ (L2 d)) {B G : L2 d →L[ℂ] L2 d}
    (hB : LatComm v B) (hG : LatComm v G) (f : L2 d) :
    ∑' p, ‖⟪orbit v (fun m => B (G (cut Q (b m)))) p, f⟫_ℂ‖ₑ ^ 2 =
      ‖ContinuousLinearMap.adjoint G (ContinuousLinearMap.adjoint B f)‖ₑ ^ 2 := by
  simp_rw [orbit_trial b hB hG, ← ContinuousLinearMap.adjoint_inner_right B,
    ← ContinuousLinearMap.adjoint_inner_right G]
  rw [tsum_prod', tsum_inner_frame hQ b]

/-- The projections onto the shells: `∑_{j<J} ‖Π_jf‖² ≤ ‖f‖²`. -/
theorem sum_norm_PiP_le {τ : ℝ} (hτ : 0 < τ) (h : ℝ) (J : ℕ) (i : Fin (n+1)) (f : L2 (n+1)) :
    ∑ j ∈ Finset.range J, ‖PiP i (shell n h τ j) f‖^2 ≤ ‖f‖^2 := by
  have mS := measurableSet_shell n h τ
  have mO := fun t => measurableSet_outer n h t
  have e (u : L2 (n+1)) : (⟪u, (1 : L2 (n+1) →L[ℂ] L2 (n+1)) u⟫_ℂ).re = ‖u‖^2 := by
    change (⟪u, u⟫_ℂ).re = _
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h0 : PiP i (outer n h (τ * (0:ℕ))) f = f := by
    have : PiP (n := n) i (outer n h (τ * (0:ℕ))) = 1 := by
      rw [PiP]
      simp only [ind_outer_zero, ofReal_one]
      exact Kinetic.fourierMul_one
    rw [this]; rfl
  have h1 := sum_of_split (fun j : ℕ => ‖PiP i (outer n h (τ * j)) f‖^2)
    (fun j : ℕ => ‖PiP i (shell n h τ j) f‖^2) (fun j => by
      beta_reduce
      rw [← e, ← e, ← e, ← add_re, form_split (mS j) (mO _) (ind_outer_succ hτ h j) i
        (Commute.one_left _) (Commute.one_left _)]) J
  beta_reduce at h1
  rw [h0] at h1
  rw [h1]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ## The family -/

/-- **The trial family** for shells of the thickness `τ`: Bessel's inequality, the density
`quad (upS)`, and the kinetic energy. -/
theorem exists_trial_family (P : PotR V v1 c) (hv : v1 < c) (hper : ∀ t, V (t + Λ) = V t)
    (hΛ : 0 < Λ) (hh : 0 < h) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (J : ℕ) (i : Fin (n+1)) :
    ∃ g : ℕ → L2 (n+1), IsBessel (orbit (latt Λ) g) ∧
      (∀ᵐ x, ∑' p, ‖orbit (latt Λ) g p x‖ₑ ^ 2 =
        ENNReal.ofReal (quad h c V (upS n h τ c η J) (x i))) ∧
      ∑' m, dirichlet (g m : Pos (n+1) → ℂ) ≠ ⊤ ∧
      h^2 * (∑' m, dirichlet (g m : Pos (n+1) → ℂ)).toReal ≤
        (∫ x in Geom.cell (n+1) (.periodic Λ), V (x i) * quad h c V (upS n h τ c η J) (x i)) +
        τ * (∫ x in Geom.cell (n+1) (.periodic Λ), quad h c V (upS n h τ c η J) (x i)) -
          ∫ x in Geom.cell (n+1) (.periodic Λ), quad h c V (enS n h τ c η J) (x i) := by
  have hc := P.c_pos
  obtain ⟨s, β, -⟩ := exists_hilbertBasis ℂ (L2 (n+1))
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (L2 (n+1)) := Lp.SecondCountableTopology
  have : Countable s := Kinetic.countable_basis β
  have hQ := isTiling_cell (d := n+1) hΛ
  set Q := Geom.cell (n+1) (.periodic Λ) with hQdef
  set A := AP i h c V with hA
  have hAs : IsSelfAdjoint A := isSelfAdjoint_AP i h c V
  have hAc : LatComm (latt Λ) A := latComm_AP P hper i h
  have hsp := spectrum_AP P i h hv
  -- the operators of one shell
  set S : ℕ → Set (Pos n) := shell n h τ with hS
  have mS := measurableSet_shell n h τ
  have vS := volume_shell_ne_top hh n τ
  have hPc (j : ℕ) : LatComm (latt Λ) (A * PiP i (S j)) :=
    hAc.mul fun _ _ => (Kinetic.shift_fourierMul _ _ _).symm
  have hPa (j : ℕ) := adjoint_AP_mul_PiP P i h (mS j)
  have hPr (j : ℕ) := represents_eP P hh hper i (mS j) (vS j)
  have cu := fun j : ℕ => continuous_upF hc η (τ*j)
  have ce := fun j : ℕ => continuous_enF hc η (τ*j)
  let gj : ℕ → s → L2 (n+1) := fun j m =>
    (A * PiP i (S j)) (fcal (upF c η (τ*j)) A (cut Q (β m)))
  let G : Fin J × s → L2 (n+1) := fun p => gj p.1 p.2
  have hGo (p : (Fin (n+1) → ℤ) × (Fin J × s)) :
      orbit (latt Λ) G p = orbit (latt Λ) (gj p.2.1) (p.1, p.2.2) := rfl
  -- Bessel's inequality
  have hbe : IsBessel (orbit (latt Λ) G) := fun f => by
    simp_rw [hGo]
    rw [tsum_swap fun a (j : Fin J) m => ‖⟪orbit (latt Λ) (gj j) (a, m), f⟫_ℂ‖ₑ ^ 2]
    have h1 (j : ℕ) : ∑' q, ‖⟪orbit (latt Λ) (gj j) q, f⟫_ℂ‖ₑ ^ 2 ≤
        ENNReal.ofReal (‖PiP i (S j) f‖^2) := by
      rw [tsum_inner_trial hQ β (hPc j) (hAc.fcal (upF c η (τ*j))) f, hPa j, adjoint_fcal,
        ← Kinetic.ofReal_norm_sq]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      change ‖fcal (upF c η (τ*j)) A (A (PiP i (S j) f))‖ ≤ _
      have h2 : fcal (upF c η (τ*j)) A (A (PiP i (S j) f)) =
          fcal (fun a => upF c η (τ*j) a * a) A (PiP i (S j) f) := by
        rw [fcal_mul_apply (cu j) (g := fun a => a) continuous_id, fcal_id hAs]
      rw [h2]
      refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_fcal_le_on zero_le_one
        fun a ha => ?_) _).trans (one_mul _).le
      rw [mul_comm]; exact mul_upF_mem hc (hsp a ha).1
    calc ∑ j : Fin J, ∑' q : (Fin (n+1) → ℤ) × s, ‖⟪orbit (latt Λ) (gj j) (q.1, q.2), f⟫_ℂ‖ₑ ^ 2
        ≤ ∑ j : Fin J, ENNReal.ofReal (‖PiP i (S j) f‖^2) := Finset.sum_le_sum fun j _ => h1 j
      _ = ENNReal.ofReal (∑ j ∈ Finset.range J, ‖PiP i (S j) f‖^2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _, Finset.sum_range]
      _ ≤ ‖f‖ₑ ^ 2 := by
          rw [← Kinetic.ofReal_norm_sq]
          exact ENNReal.ofReal_le_ofReal (sum_norm_PiP_le hτ h J i f)
  -- the density
  have hq (t : ℝ) : quad h c V (upS n h τ c η J) t = ∑ j ∈ Finset.range J, volume.real (S j) *
      ‖fcal (upF c η (τ*j)) (AR h c V) (eR h c V t)‖^2 :=
    quad_shells cu (fun j => volume.real (S j)) J t
  have he (t : ℝ) : quad h c V (enS n h τ c η J) t = ∑ j ∈ Finset.range J, volume.real (S j) *
      ‖fcal (enF c η (τ*j)) (AR h c V) (eR h c V t)‖^2 :=
    quad_shells ce (fun j => volume.real (S j)) J t
  have hq0 (t : ℝ) : 0 ≤ quad h c V (upS n h τ c η J) t := by
    rw [hq]; exact Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have he0 (t : ℝ) : 0 ≤ quad h c V (enS n h τ c η J) t := by
    rw [he]; exact Finset.sum_nonneg fun j _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hde : ∀ᵐ x, ∑' p, ‖orbit (latt Λ) G p x‖ₑ ^ 2 =
      ENNReal.ofReal (quad h c V (upS n h τ c η J) (x i)) := by
    have h1 : ∀ᵐ x, ∀ j : Fin J, ∑' q, ‖orbit (latt Λ) (gj j) q x‖ₑ ^ 2 =
        ‖fcal (upF c η (τ*(j:ℕ))) A (eP i h c V (S j) x)‖ₑ ^ 2 :=
      ae_all_iff.2 fun j => density_trial hQ β (hPr j) (hPc j) (hAc.fcal _) (adjoint_fcal _ _)
    filter_upwards [h1] with x hx
    simp_rw [hGo]
    rw [tsum_swap fun a (j : Fin J) m => ‖orbit (latt Λ) (gj j) (a, m) x‖ₑ ^ 2]
    refine (Finset.sum_congr rfl fun j _ => hx j).trans ?_
    rw [hq, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg measureReal_nonneg (sq_nonneg _),
      Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Kinetic.ofReal_norm_sq, norm_fcal_eP P i h (mS j) (vS j) (cu j)]
  obtain ⟨g, hg1, hg2, hg3⟩ := Trial.exists_nat_family hbe
  have hgd : ∀ᵐ x, ∑' p, ‖orbit (latt Λ) g p x‖ₑ ^ 2 =
      ENNReal.ofReal (quad h c V (upS n h τ c η J) (x i)) := by
    filter_upwards [hde] with x hx; rw [hg2, hx]
  refine ⟨g, hg1, hgd, ?_⟩
  -- the sum of the energies, in `[0,∞]`
  have cVi : Continuous fun x : Pos (n+1) => V (x i) := P.cont.comp (continuous_coord i)
  have hone (p : Fin J × s) : ENNReal.ofReal (h^2) * dirichlet (G p : Pos (n+1) → ℂ) +
      ‖(A * PiP i (S p.1)) (fcal (enF c η (τ*(p.1:ℕ))) A (cut Q (β p.2)))‖ₑ^2 ≤
      (∫⁻ x, ENNReal.ofReal (V (x i)) * ‖G p x‖ₑ^2) + ENNReal.ofReal τ * ‖G p‖ₑ^2 :=
    upper_shell P hh i (t := τ * (p.1:ℕ)) (by positivity) hτ.le hη
      (fun ζ hζ => by have := (mem_shell.1 hζ).2; rw [kin] at this; linarith) (mS p.1) rfl
  have hsum := tsum_le_tsum hone
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at hsum
  have s1 : ∑' p, dirichlet (G p : Pos (n+1) → ℂ) = ∑' m, dirichlet (g m : Pos (n+1) → ℂ) :=
    (hg3 (fun f => dirichlet (f : Pos (n+1) → ℂ)) Loc.dirichlet_coe_zero).symm
  have s2 : ∑' p, ∫⁻ x, ENNReal.ofReal (V (x i)) * ‖G p x‖ₑ^2 =
      ∫⁻ x in Q, ENNReal.ofReal (V (x i) * quad h c V (upS n h τ c η J) (x i)) := by
    have h0 : (∫⁻ x, ENNReal.ofReal (V (x i)) * ‖(0 : L2 (n+1)) x‖ₑ^2) = 0 := by
      rw [← ofReal_form_WP P i 0]; simp
    rw [← hg3 (fun f => ∫⁻ x, ENNReal.ofReal (V (x i)) * ‖f x‖ₑ^2) h0,
      tsum_potential (U := fun x : Pos (n+1) => ENNReal.ofReal (V (x i))) hQ hgd
      (ENNReal.measurable_ofReal.comp cVi.measurable) fun a x => by rw [coord_periodic hper]]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (P.nonneg _)).symm
  have s3 : ∑' p, ‖G p‖ₑ^2 = ∫⁻ x in Q, ENNReal.ofReal (quad h c V (upS n h τ c η J) (x i)) := by
    have h1 := tsum_potential (U := fun _ : Pos (n+1) => 1) hQ hgd measurable_const fun _ _ => rfl
    simp only [one_mul] at h1
    rw [← h1, ← hg3 (fun f => ‖f‖ₑ^2) (by simp)]
    exact tsum_congr fun m => Kinetic.lp_enorm_sq _
  have s4 : ∑' p : Fin J × s,
      ‖(A * PiP i (S p.1)) (fcal (enF c η (τ*(p.1:ℕ))) A (cut Q (β p.2)))‖ₑ^2 =
      ∫⁻ x in Q, ENNReal.ofReal (quad h c V (enS n h τ c η J) (x i)) := by
    rw [tsum_pair fun (j : Fin J) m =>
      ‖(A * PiP i (S j)) (fcal (enF c η (τ*(j:ℕ))) A (cut Q (β m)))‖ₑ^2]
    have h1 (j : ℕ) : ∑' m, ‖(A * PiP i (S j)) (fcal (enF c η (τ*j)) A (cut Q (β m)))‖ₑ^2 =
        ∫⁻ x in Q, ENNReal.ofReal (volume.real (S j) *
          ‖fcal (enF c η (τ*j)) (AR h c V) (eR h c V (x i))‖^2) := by
      have h2 := tsum_frame_eq hQ β (hPr j) (hAc.fcal (enF c η (τ*j)))
      rw [adjoint_fcal] at h2
      refine h2.trans (lintegral_congr fun x => ?_)
      rw [← Kinetic.ofReal_norm_sq, norm_fcal_eP P i h (mS j) (vS j) (ce j)]
    refine (Finset.sum_congr rfl fun (j : Fin J) _ => h1 j).trans ?_
    simp only [he]
    rw [← Finset.sum_range fun j => ∫⁻ x in Q, ENNReal.ofReal (volume.real (S j) *
      ‖fcal (enF c η (τ*j)) (AR h c V) (eR h c V (x i))‖^2), ← lintegral_finsetSum]
    · exact lintegral_congr fun x => (ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg measureReal_nonneg (sq_nonneg _)).symm
    · intro j _
      exact ENNReal.measurable_ofReal.comp (continuous_const.mul ((((fcal (enF c η (τ*j))
        (AR h c V)).continuous.comp (continuous_eR h c V)).comp
          (continuous_coord i)).norm.pow 2)).measurable
  rw [s1, s2, s3, s4] at hsum
  -- real numbers
  have cq : Continuous fun x : Pos (n+1) => quad h c V (upS n h τ c η J) (x i) :=
    (continuous_quad h c V _).comp (continuous_coord i)
  have ce' : Continuous fun x : Pos (n+1) => quad h c V (enS n h τ c η J) (x i) :=
    (continuous_quad h c V _).comp (continuous_coord i)
  rw [lintegral_cell_ofReal ce' (fun x => he0 _) Λ, lintegral_cell_ofReal cq (fun x => hq0 _) Λ,
    lintegral_cell_ofReal (f := fun x => V (x i) * quad h c V (upS n h τ c η J) (x i))
      (cVi.mul cq) (fun x => mul_nonneg (P.nonneg _) (hq0 _)) Λ] at hsum
  have n1 : 0 ≤ ∫ x in Q, V (x i) * quad h c V (upS n h τ c η J) (x i) :=
    integral_nonneg fun x => mul_nonneg (P.nonneg _) (hq0 _)
  have n2 : 0 ≤ ∫ x in Q, quad h c V (upS n h τ c η J) (x i) := integral_nonneg fun x => hq0 _
  have n3 : 0 ≤ ∫ x in Q, quad h c V (enS n h τ c η J) (x i) := integral_nonneg fun x => he0 _
  rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_add n1 (by positivity)] at hsum
  have hD : ∑' m, dirichlet (g m : Pos (n+1) → ℂ) ≠ ⊤ := fun hD => by
    rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add] at hsum
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hsum)
  refine ⟨hD, ?_⟩
  rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (sq_nonneg h),
    ← ENNReal.ofReal_add (by positivity) n3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  linarith

end NextOrder.Fourth.OV
