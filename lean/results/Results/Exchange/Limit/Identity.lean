import Results.Exchange.Limit.Cut
import Results.Exchange.Limit.Bounds
import Results.Exchange.RealSobolev.Lip

/-! Package B23: the flux identity with the symmetric step, and the integration by parts in `D`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff

namespace Results.Exchange.Limit

variable {n : ℕ} {C : Fin n → E3} {a d : ℝ} {p q : Fin n}

/-- `F = Θ ζ'(s)`. -/
def Fz (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) (x : Pos n) : ℝ :=
  cut C a p q d x * deriv zet (slab C a p q x)

/-- The slab coordinate is smooth. -/
theorem contDiff_slab (C : Fin n → E3) (a : ℝ) (p q : Fin n) :
    ContDiff ℝ ∞ fun x : Pos n => slab C a p q x := by
  simp only [← Flux.slabL_apply]
  exact (Flux.slabL C a p q).contDiff

/-- A directional derivative as a sum over the coordinates of the slab. -/
theorem sum_sd_fderiv (L : Pos n →L[ℝ] ℝ) :
    ∑ j, ∑ b, Flux.sd C a p q j b * L (Pi.single j (EuclideanSpace.single b 1))
      = L (vdir C a p q) := by
  rw [Flux.sum_sd C a p q fun j b => L (Pi.single j (EuclideanSpace.single b 1))]
  have he : ax C a p q = ∑ b, ax C a p q b • EuclideanSpace.single b (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (ax C a p q)
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    exact h.symm
  have h1 : ∀ i : Fin n, L (Pi.single i (ax C a p q))
      = ∑ b, ax C a p q b * L (Pi.single i (EuclideanSpace.single b 1)) := by
    intro i
    have e : (Pi.single i (ax C a p q) : Pos n)
        = ∑ b, ax C a p q b • Pi.single i (EuclideanSpace.single b (1 : ℝ)) := by
      conv_lhs => rw [he]
      have h := map_sum (AddMonoidHom.single (fun _ : Fin n => E3) i)
        (fun b => ax C a p q b • EuclideanSpace.single b (1 : ℝ)) Finset.univ
      simp only [AddMonoidHom.single_apply] at h
      rw [h]
      exact Finset.sum_congr rfl fun b _ => by rw [Pi.single_smul']
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
  rw [vdir, map_sub, h1, h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The derivative of `Θ g(s)` along a direction in which `Θ` is constant and `s` has speed `2`. -/
theorem fderiv_along {Θ s : Pos n → ℝ} {g : ℝ → ℝ} {x v : Pos n}
    (hF : DifferentiableAt ℝ (fun y => Θ y * g (s y)) x) (hg : DifferentiableAt ℝ g (s x))
    (hΘ : ∀ t : ℝ, Θ (x + t • v) = Θ x) (hs : ∀ t : ℝ, s (x + t • v) = s x + 2 * t) :
    fderiv ℝ (fun y => Θ y * g (s y)) x v = 2 * (Θ x * deriv g (s x)) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa using h
  have h0 : HasFDerivAt (fun y => Θ y * g (s y)) (fderiv ℝ (fun y => Θ y * g (s y)) x)
      (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hF.hasFDerivAt
  have h1 := h0.comp_hasDerivAt (0 : ℝ) hl
  have e : (fun y => Θ y * g (s y)) ∘ (fun t : ℝ => x + t • v)
      = fun t => Θ x * g (s x + 2 * t) := by
    funext t
    simp only [Function.comp_apply, hΘ, hs]
  rw [e] at h1
  have h4 : HasDerivAt (fun t : ℝ => Θ x * g (s x + 2 * t)) (Θ x * (deriv g (s x) * 2)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => s x + 2 * t) 2 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add _).congr_deriv (mul_one _)
    have h3 : HasFDerivAt g (fderiv ℝ g (s x)) (s x + 2 * (0 : ℝ)) := by
      rw [mul_zero, add_zero]
      exact hg.hasFDerivAt
    have h5 := h3.comp_hasDerivAt (0 : ℝ) h2
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm] at h5
    exact h5.const_mul (Θ x)
  rw [h1.unique h4]
  ring

/-! ### The multiplier `F` -/

section

variable (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q) (hΘ : ContDiff ℝ ∞ (cut C a p q d))

include hΘ in
/-- `F` is smooth. -/
theorem contDiff_Fz : ContDiff ℝ ∞ (Fz C a p q d) :=
  hΘ.mul (contDiff_deriv_zet.comp (contDiff_slab C a p q))

include ha hC hpq hΘ in
/-- `D F = 2 Θ ζ''`. -/
theorem fderiv_Fz (x : Pos n) :
    fderiv ℝ (Fz C a p q d) x (vdir C a p q)
      = 2 * (cut C a p q d x * deriv (deriv zet) (slab C a p q x)) :=
  fderiv_along (contDiff_Fz hΘ |>.differentiable (by simp) x)
    (contDiff_deriv_zet.differentiable (by simp) _) (cut_add ha hC hpq d x)
    (slab_add ha hC hpq x)

include ha hC hpq in
/-- `F` has compact support, if `Θ` is the cut-off. -/
theorem hasCompactSupport_Fz (hd : 0 < d) (hd4 : d < 1 / 4) :
    HasCompactSupport (Fz C a p q d) := by
  obtain ⟨M, hM⟩ := bounded_core (d := d) ha hC hpq
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pos n) M)
    fun x hx => ?_
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hx
  rw [mem_closedBall_zero_iff]
  refine hM x ?_ (core_of_cut ha hd hd4 h1)
  exact (abs_le_of_deriv_zet h2).trans one_le_two

include ha hC hpq hΘ in
/-- `F` is a `C^1` multiplier. -/
theorem isC1Mult_Fz (hd : 0 < d) (hd4 : d < 1 / 4) : Flux.IsC1Mult (Fz C a p q d) := by
  have h1 : ContDiff ℝ 1 (Fz C a p q d) := (contDiff_Fz hΘ).of_le (by norm_cast)
  have hc := hasCompactSupport_Fz ha hC hpq hd hd4
  refine ⟨h1, hc.exists_bound_of_continuous h1.continuous, ?_⟩
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (h1.continuous_fderiv one_ne_zero)
  refine ⟨M, fun j b x => ?_⟩
  have h := (fderiv ℝ (Fz C a p q d) x).le_opNorm (Pi.single j (EuclideanSpace.single b 1))
  have h1 : ‖(Pi.single j (EuclideanSpace.single b 1) : Pos n)‖ = 1 := by
    rw [Pi.norm_single, PiLp.norm_single, norm_one]
  rw [h1, mul_one] at h
  exact h.trans (hM x)

end

/-- `F` is symmetric under the exchange. -/
theorem Fz_swap (x : Pos n) : Fz C a p q d (x ∘ Equiv.swap p q) = Fz C a p q d x := by
  unfold Fz
  rw [cut_swap, slab_swap, deriv_zet_neg]

/-! ### The flux identity with the symmetric step -/

/-- The term with `ζ''` cancels by symmetry. -/
theorem integral_deriv2_zero (C : Fin n → E3) (a : ℝ) (p q : Fin n) (w φ : Pos n → ℝ)
    (hw : ∀ x, w (x ∘ Equiv.swap p q) = w x) :
    ∫ x, w x * deriv (deriv zet) (slab C a p q x) * φ x * φ (x ∘ Equiv.swap p q) = 0 := by
  set σ := Equiv.swap p q with hσ
  have hxx : ∀ x : Pos n, (x ∘ σ) ∘ σ = x := fun x => funext fun i => by
    simp [hσ, Equiv.swap_apply_self]
  have h := Flux.integral_perm σ
    fun x => w x * deriv (deriv zet) (slab C a p q x) * φ x * φ (x ∘ σ)
  have e : ∀ x, w (x ∘ σ) * deriv (deriv zet) (slab C a p q (x ∘ σ)) * φ (x ∘ σ)
        * φ ((x ∘ σ) ∘ σ)
      = -(w x * deriv (deriv zet) (slab C a p q x) * φ x * φ (x ∘ σ)) := fun x => by
    rw [hxx, hw, hσ, slab_swap, deriv2_zet_neg]
    ring
  simp only [e, integral_neg] at h
  linarith

/-- Lemma 7 with the symmetric step. -/
theorem tex_eq (ha : 8 < a) (hC : Equi a C) (G : Ground C a) (hpq : p ≠ q) :
    tex C a G.φ p q = ∫ x, deriv zet (slab C a p q x) * Dgr G p q x
      * G.φ (x ∘ Equiv.swap p q) := by
  rw [flux ha hC G hpq isStep_zet]
  have hφ := Flux.memLp_phi G
  have hφσ : MemLp (fun x => G.φ (x ∘ Equiv.swap p q)) 2 volume :=
    hφ.comp_measurePreserving (measurePreserving_comp_perm _)
  obtain ⟨-, ⟨M1, h1⟩, ⟨M2, h2⟩⟩ := Flux.step_bounds isStep_zet
  have i1 : Integrable fun x => deriv (deriv zet) (slab C a p q x)
      * (G.φ x * G.φ (x ∘ Equiv.swap p q)) :=
    Flux.integrable_bdd3 (contDiff_deriv2_zet.continuous.comp (continuous_slab C a p q))
      ⟨M2, fun x => h2 _⟩ hφ hφσ
  have i2 : Integrable fun x => deriv zet (slab C a p q x)
      * (Dgr G p q x * G.φ (x ∘ Equiv.swap p q)) :=
    Flux.integrable_bdd3 (contDiff_deriv_zet.continuous.comp (continuous_slab C a p q))
      ⟨M1, fun x => h1 _⟩ (memLp_Dgr G p q) hφσ
  have z := integral_deriv2_zero C a p q (fun _ => 1) G.φ fun _ => rfl
  simp only [one_mul] at z
  have e : ∀ x, (deriv (deriv zet) (slab C a p q x) * G.φ x
        + deriv zet (slab C a p q x) * Dgr G p q x) * G.φ (x ∘ Equiv.swap p q)
      = deriv (deriv zet) (slab C a p q x) * G.φ x * G.φ (x ∘ Equiv.swap p q)
        + deriv zet (slab C a p q x) * Dgr G p q x * G.φ (x ∘ Equiv.swap p q) := fun x => by
    ring
  simp only [e]
  rw [integral_add (i1.congr (Eventually.of_forall fun x => by ring))
    (i2.congr (Eventually.of_forall fun x => by ring)), z, zero_add]

/-! ### Integration by parts -/

/-- A compactly supported locally Lipschitz function as an element of `H¹`. -/
theorem exists_H1 {S : Pos n → ℝ} (hL : LocallyLipschitz S) (hc : HasCompactSupport S) :
    ∃ w : H1Fun n, (∀ x, w.ψ x = (S x : ℂ)) ∧
      (∀ j b x, w.grad j b x = (rd S j b x : ℂ)) ∧ ∀ j b, MemLp (rd S j b) 2 volume := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Pos n)
  obtain ⟨K, hK⟩ := (hL.locallyLipschitzOn (s := Metric.closedBall (0 : Pos n)
    (R + 1))).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have hb : ∀ x, ‖fderiv ℝ S x‖ ≤ K := by
    intro x
    by_cases h : fderiv ℝ S x = 0
    · rw [h, norm_zero]; exact K.2
    have hx : x ∈ Metric.ball (0 : Pos n) (R + 1) :=
      Metric.closedBall_subset_ball (lt_add_one R) (hR (support_fderiv_subset ℝ h))
    exact norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall) hK
  have hg : ∀ j b, MemLp (rd S j b) 2 volume := by
    intro j b
    refine HasCompactSupport.memLp_of_bound (hc.fderiv_apply ℝ _)
      (measurable_fderiv_apply_const ℝ S _).aestronglyMeasurable
      K (Eventually.of_forall fun x => ?_)
    have h := (fderiv ℝ S x).le_opNorm (Pi.single j (EuclideanSpace.single b 1))
    have h1 : ‖(Pi.single j (EuclideanSpace.single b 1) : Pos n)‖ = 1 := by
      rw [Pi.norm_single, PiLp.norm_single, norm_one]
    rw [h1, mul_one] at h
    exact h.trans (hb x)
  refine ⟨{ ψ := fun x => (S x : ℂ)
            grad := fun j b x => (rd S j b x : ℂ)
            ψ_memLp := (hL.continuous.memLp_of_hasCompactSupport hc).ofReal
            grad_memLp := fun j b => (hg j b).ofReal
            weak := fun j b => RealSob.hasWeakPartial_of_locallyLipschitz hL
              ((hg j b).ofReal.locallyIntegrable one_le_two) },
    fun _ => rfl, fun _ _ _ => rfl, hg⟩

/-- Integration by parts in the direction `D` for `φ - Ψ` against `F φ_q`. -/
theorem parts (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q) (G : Ground C a) (hd : 0 < d)
    (hd4 : d < 1 / 4) (hΘ : ContDiff ℝ ∞ (cut C a p q d)) {S : Pos n → ℝ}
    (hL : LocallyLipschitz S) (hc : HasCompactSupport S) :
    Integrable (fun x => Fz C a p q d x * Dgr G p q x * G.φ (x ∘ Equiv.swap p q)) ∧
    Integrable (fun x => Fz C a p q d x * fderiv ℝ S x (vdir C a p q)
      * G.φ (x ∘ Equiv.swap p q)) ∧
    Integrable (fun x => Fz C a p q d x * (G.φ x - S x) * Dgr G p q (x ∘ Equiv.swap p q)) ∧
    Integrable (fun x => cut C a p q d x * deriv (deriv zet) (slab C a p q x) * (G.φ x - S x)
      * G.φ (x ∘ Equiv.swap p q)) ∧
    ∫ x, Fz C a p q d x * Dgr G p q x * G.φ (x ∘ Equiv.swap p q)
      = (∫ x, Fz C a p q d x * fderiv ℝ S x (vdir C a p q) * G.φ (x ∘ Equiv.swap p q))
        + (∫ x, Fz C a p q d x * (G.φ x - S x) * Dgr G p q (x ∘ Equiv.swap p q))
        - 2 * ∫ x, cut C a p q d x * deriv (deriv zet) (slab C a p q x) * (G.φ x - S x)
          * G.φ (x ∘ Equiv.swap p q) := by
  set σ := Equiv.swap p q with hσdef
  have hsymm : σ.symm = σ := Equiv.symm_swap p q
  have mp := measurePreserving_comp_perm (N := n) σ
  have hF := isC1Mult_Fz ha hC hpq hΘ hd hd4
  obtain ⟨w, wψ, wg, wm⟩ := exists_H1 hL hc
  have hφ := Flux.memLp_phi G
  have hφσ : MemLp (fun x => G.φ (x ∘ σ)) 2 volume := hφ.comp_measurePreserving mp
  have hS : MemLp S 2 volume := hL.continuous.memLp_of_hasCompactSupport hc
  have hw : MemLp (fun x => G.φ x - S x) 2 volume := hφ.sub hS
  have hdφ := Flux.memLp_dphi G
  have hdφσ : ∀ j b, MemLp (fun x => G.dφ (σ j) b (x ∘ σ)) 2 volume := fun j b =>
    (hdφ (σ j) b).comp_measurePreserving mp
  have hDσ : MemLp (fun x => Dgr G p q (x ∘ σ)) 2 volume :=
    (memLp_Dgr G p q).comp_measurePreserving mp
  have hDS : MemLp (fun x => fderiv ℝ S x (vdir C a p q)) 2 volume := by
    have e : (fun x => fderiv ℝ S x (vdir C a p q))
        = fun x => ∑ j, ∑ b, Flux.sd C a p q j b * rd S j b x := by
      funext x
      exact (sum_sd_fderiv (fderiv ℝ S x)).symm
    rw [e]
    exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun b _ => (wm j b).const_mul _
  have hFc := hF.smooth.continuous
  have hΘc : Continuous fun x => cut C a p q d x * deriv (deriv zet) (slab C a p q x) :=
    hΘ.continuous.mul (contDiff_deriv2_zet.continuous.comp (continuous_slab C a p q))
  have hΘb : ∃ M, ∀ x, |cut C a p q d x * deriv (deriv zet) (slab C a p q x)| ≤ M := by
    obtain ⟨-, -, ⟨M2, h2⟩⟩ := Flux.step_bounds isStep_zet
    have hcs : HasCompactSupport
        fun x => cut C a p q d x * deriv (deriv zet) (slab C a p q x) := by
      obtain ⟨M, hM⟩ := bounded_core (d := d) ha hC hpq
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pos n) M)
        fun x hx => ?_
      obtain ⟨h1, h3⟩ := mul_ne_zero_iff.1 hx
      rw [mem_closedBall_zero_iff]
      refine hM x ?_ (core_of_cut ha hd hd4 h1)
      by_contra hs
      rw [not_le] at hs
      refine h3 ?_
      have e : deriv zet =ᶠ[𝓝 (slab C a p q x)] fun _ => 0 := by
        have ho : IsOpen {s : ℝ | 2 < |s|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [ho.mem_nhds hs] with s hs'
        by_contra hne
        exact absurd (abs_le_of_deriv_zet hne) (not_le.2 (one_lt_two.trans hs'))
      rw [e.deriv_eq, deriv_const]
    exact hcs.exists_bound_of_continuous hΘc
  have I1 : Integrable fun x => Fz C a p q d x * (Dgr G p q x * G.φ (x ∘ σ)) :=
    Flux.integrable_bdd3 hFc hF.bdd (memLp_Dgr G p q) hφσ
  have I2 : Integrable fun x => Fz C a p q d x * (fderiv ℝ S x (vdir C a p q) * G.φ (x ∘ σ)) :=
    Flux.integrable_bdd3 hFc hF.bdd hDS hφσ
  have I3 : Integrable fun x => Fz C a p q d x * ((G.φ x - S x) * Dgr G p q (x ∘ σ)) :=
    Flux.integrable_bdd3 hFc hF.bdd hw hDσ
  have I4 : Integrable fun x => cut C a p q d x * deriv (deriv zet) (slab C a p q x)
      * ((G.φ x - S x) * G.φ (x ∘ σ)) := Flux.integrable_bdd3 hΘc hΘb hw hφσ
  have J1 := I1.congr (g := fun x => Fz C a p q d x * Dgr G p q x * G.φ (x ∘ σ))
    (Eventually.of_forall fun x => by ring)
  have J2 := I2.congr
    (g := fun x => Fz C a p q d x * fderiv ℝ S x (vdir C a p q) * G.φ (x ∘ σ))
    (Eventually.of_forall fun x => by ring)
  have J3 := I3.congr (g := fun x => Fz C a p q d x * (G.φ x - S x) * Dgr G p q (x ∘ σ))
    (Eventually.of_forall fun x => by ring)
  have J4 := I4.congr (g := fun x => cut C a p q d x * deriv (deriv zet) (slab C a p q x)
    * (G.φ x - S x) * G.φ (x ∘ σ)) (Eventually.of_forall fun x => by ring)
  refine ⟨J1, J2, J3, J4, ?_⟩
  -- the identity in each coordinate
  set v := Flux.mulC1 hF (Flux.permH σ G.u) with hv
  have vψ : ∀ x, v.ψ x = ((Fz C a p q d x * G.φ (x ∘ σ) : ℝ) : ℂ) := fun x => by
    simp [hv, Flux.mulC1, Flux.permH, G.u_eq]
  have vg : ∀ j b x, v.grad j b x = ((Fz C a p q d x * G.dφ (σ j) b (x ∘ σ)
      + rd (Fz C a p q d) j b x * G.φ (x ∘ σ) : ℝ) : ℂ) := fun j b x => by
    simp [hv, Flux.mulC1, Flux.permH, G.u_eq, G.grad_eq, hsymm]
  have hrdc : ∀ j b, Continuous (rd (Fz C a p q d) j b) := hF.continuous_rd
  have hrdb : ∀ j b, ∃ M, ∀ x, |rd (Fz C a p q d) j b x| ≤ M := fun j b =>
    hF.bdd'.imp fun _ h x => h j b x
  set g : Fin n → Fin 3 → Pos n → ℝ := fun j b x => Fz C a p q d x * G.φ (x ∘ σ)
    * (G.dφ j b x - rd S j b x) with hg
  set k : Fin n → Fin 3 → Pos n → ℝ := fun j b x => (G.φ x - S x)
    * (Fz C a p q d x * G.dφ (σ j) b (x ∘ σ) + rd (Fz C a p q d) j b x * G.φ (x ∘ σ)) with hk
  have ig : ∀ j b, Integrable (g j b) := fun j b =>
    (Flux.integrable_bdd3 hFc hF.bdd hφσ ((hdφ j b).sub (wm j b))).congr
      (Eventually.of_forall fun x => by simp only [hg, Pi.sub_apply]; ring)
  have ik : ∀ j b, Integrable (k j b) := fun j b =>
    ((Flux.integrable_bdd3 hFc hF.bdd hw (hdφσ j b)).add
      (Flux.integrable_bdd3 (hrdc j b) (hrdb j b) hw hφσ)).congr
      (Eventually.of_forall fun x => by simp only [hk, Pi.add_apply]; ring)
  have coord : ∀ j b, ∫ x, g j b x = -∫ x, k j b x := by
    intro j b
    have h1 := F5.integral_mul_grad v G.u j b
    have h2 := F5.integral_mul_grad v w j b
    simp only [vψ, vg, G.u_eq, G.grad_eq, ← Complex.ofReal_mul, integral_complex_ofReal] at h1
    simp only [vψ, vg, wψ, wg, ← Complex.ofReal_mul, integral_complex_ofReal] at h2
    have r1 : ∫ x, G.dφ j b x * (Fz C a p q d x * G.φ (x ∘ σ))
        = -∫ x, G.φ x * (Fz C a p q d x * G.dφ (σ j) b (x ∘ σ)
          + rd (Fz C a p q d) j b x * G.φ (x ∘ σ)) := by exact_mod_cast h1
    have r2 : ∫ x, rd S j b x * (Fz C a p q d x * G.φ (x ∘ σ))
        = -∫ x, S x * (Fz C a p q d x * G.dφ (σ j) b (x ∘ σ)
          + rd (Fz C a p q d) j b x * G.φ (x ∘ σ)) := by exact_mod_cast h2
    have a1 : Integrable fun x => G.dφ j b x * (Fz C a p q d x * G.φ (x ∘ σ)) :=
      (Flux.integrable_bdd3 hFc hF.bdd (hdφ j b) hφσ).congr
        (Eventually.of_forall fun x => by ring)
    have a2 : Integrable fun x => rd S j b x * (Fz C a p q d x * G.φ (x ∘ σ)) :=
      (Flux.integrable_bdd3 hFc hF.bdd (wm j b) hφσ).congr
        (Eventually.of_forall fun x => by ring)
    have b1 : ∀ {u : Pos n → ℝ}, MemLp u 2 volume → Integrable fun x => u x
        * (Fz C a p q d x * G.dφ (σ j) b (x ∘ σ) + rd (Fz C a p q d) j b x * G.φ (x ∘ σ)) :=
      fun hu => ((Flux.integrable_bdd3 hFc hF.bdd hu (hdφσ j b)).add
        (Flux.integrable_bdd3 (hrdc j b) (hrdb j b) hu hφσ)).congr
        (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
    have s1 : ∫ x, g j b x = (∫ x, G.dφ j b x * (Fz C a p q d x * G.φ (x ∘ σ)))
        - ∫ x, rd S j b x * (Fz C a p q d x * G.φ (x ∘ σ)) := by
      rw [← integral_sub a1 a2]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hg]; ring)
    have s2 : ∫ x, k j b x = (∫ x, G.φ x * (Fz C a p q d x * G.dφ (σ j) b (x ∘ σ)
          + rd (Fz C a p q d) j b x * G.φ (x ∘ σ)))
        - ∫ x, S x * (Fz C a p q d x * G.dφ (σ j) b (x ∘ σ)
          + rd (Fz C a p q d) j b x * G.φ (x ∘ σ)) := by
      rw [← integral_sub (b1 hφ) (b1 hS)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hk]; ring)
    rw [s1, s2, r1, r2]
    ring
  -- the sum over the coordinates
  have sg : ∀ x, ∑ j, ∑ b, Flux.sd C a p q j b * g j b x
      = Fz C a p q d x * Dgr G p q x * G.φ (x ∘ σ)
        - Fz C a p q d x * fderiv ℝ S x (vdir C a p q) * G.φ (x ∘ σ) := by
    intro x
    have h1 : ∑ j, ∑ b, Flux.sd C a p q j b * G.dφ j b x = Dgr G p q x :=
      Flux.sum_sd C a p q fun j b => G.dφ j b x
    have h2 : ∑ j, ∑ b, Flux.sd C a p q j b * rd S j b x = fderiv ℝ S x (vdir C a p q) :=
      sum_sd_fderiv (fderiv ℝ S x)
    rw [← h1, ← h2]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by
      simp only [hg]; ring
  have sk : ∀ x, ∑ j, ∑ b, Flux.sd C a p q j b * k j b x
      = -(Fz C a p q d x * (G.φ x - S x) * Dgr G p q (x ∘ σ))
        + 2 * (cut C a p q d x * deriv (deriv zet) (slab C a p q x) * (G.φ x - S x)
          * G.φ (x ∘ σ)) := by
    intro x
    have h1 : ∑ j, ∑ b, Flux.sd C a p q j b * G.dφ (σ j) b (x ∘ σ)
        = -Dgr G p q (x ∘ σ) := by
      rw [Flux.sum_sd C a p q fun j b => G.dφ (σ j) b (x ∘ σ), Dgr, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hσdef, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    have h2 : ∑ j, ∑ b, Flux.sd C a p q j b * rd (Fz C a p q d) j b x
        = 2 * (cut C a p q d x * deriv (deriv zet) (slab C a p q x)) :=
      (sum_sd_fderiv (fderiv ℝ (Fz C a p q d) x)).trans
        (fderiv_Fz ha hC hpq hΘ x)
    have e : ∑ j, ∑ b, Flux.sd C a p q j b * k j b x
        = (G.φ x - S x) * (Fz C a p q d x
            * (∑ j, ∑ b, Flux.sd C a p q j b * G.dφ (σ j) b (x ∘ σ))
          + (∑ j, ∑ b, Flux.sd C a p q j b * rd (Fz C a p q d) j b x) * G.φ (x ∘ σ)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by
        simp only [hk]; ring
    rw [e, h1, h2]
    ring
  have total : ∫ x, ∑ j, ∑ b, Flux.sd C a p q j b * g j b x
      = -∫ x, ∑ j, ∑ b, Flux.sd C a p q j b * k j b x := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => (ig j b).const_mul _,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => (ik j b).const_mul _,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun b _ => (ig j b).const_mul _,
      integral_finsetSum _ fun b _ => (ik j b).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_const_mul, coord, mul_neg]
  simp only [sg, sk] at total
  rw [integral_sub J1 J2] at total
  have i5 : Integrable fun x => -(Fz C a p q d x * (G.φ x - S x) * Dgr G p q (x ∘ σ)) := J3.neg
  rw [integral_add i5 (J4.const_mul 2), integral_neg, integral_const_mul] at total
  linarith

end Results.Exchange.Limit
