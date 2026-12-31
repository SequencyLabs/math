import Results.Wall.Carleman.Identity

/-! The integrated identity: the left side of the Carleman inequality is at least `τ` times the
integrals of the virial theorem (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ}

/-! ### Tools -/

/-- `Re (f ḡ)`. -/
def pr {m : ℕ} (f g : Pos m → ℂ) (z : Pos m) : ℝ := (f z * conj (g z)).re

/-- The real part of a product of two `L²` functions is integrable. -/
theorem pr_int {m : ℕ} {f g : Pos m → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (pr f g) := (hf.integrable_mul hg.star).re

/-- The derivative applied to a measurable field is measurable. -/
theorem meas_fderiv_apply {m : ℕ} (f : Pos m → ℝ) {X : Pos m → Pos m} (hX : Measurable X) :
    Measurable fun z => fderiv ℝ f z (X z) := by
  have h1 : StronglyMeasurable (fderiv ℝ f) := (measurable_fderiv ℝ _).stronglyMeasurable
  exact (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (h1.prodMk hX.stronglyMeasurable)).measurable

/-- A partial derivative is measurable. -/
theorem meas_pd {m : ℕ} (f : Pos m → ℝ) (j : Fin m) (a : Fin 3) : Measurable (pd f j a) :=
  measurable_fderiv_apply_const ℝ f _

/-- Norm of a single-coordinate direction. -/
theorem norm_single_le {m : ℕ} (j : Fin m) (a : Fin 3) :
    ‖(Pi.single j (EuclideanSpace.single a (1 : ℝ)) : Pos m)‖ ≤ 1 := by
  rw [Pi.norm_single]
  simp

/-- Partial derivatives of a smooth bounded function are bounded. -/
theorem pd_bdd {m : ℕ} {f : Pos m → ℝ} (hf : SmoothBdd f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j a z, ‖pd f j a z‖ ≤ C := by
  obtain ⟨C, hC⟩ := sb_fderiv hf
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun j a z => ?_⟩
  refine ((fderiv ℝ f z).le_opNorm _).trans ?_
  have := mul_le_mul (hC z) (norm_single_le j a) (norm_nonneg _) ((norm_nonneg _).trans (hC z))
  simpa using this

/-- A coordinate of a vector is bounded by its norm. -/
theorem comp_le {m : ℕ} (x : Pos m) (j : Fin m) (a : Fin 3) : ‖x j a‖ ≤ ‖x‖ :=
  (PiLp.norm_apply_le (x j) a).trans (norm_le_pi_norm x j)

/-! ### Square integrability -/

variable (G : Good ρ r₀ δ) (τ : ℝ) (W : Lab r n → H2Fun (n + 2))

include G

/-- The kinetic part is square integrable. -/
theorem Kf_memLp (l : Lab r n) : MemLp (Kf G τ W l) 2 volume := by
  unfold Kf
  refine (memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun a _ => MemLp.add ?_ ?_).neg
  · obtain ⟨C, -, hC⟩ := pd_bdd (Gg_sb (n := n) j)
    exact memLp_bdd ((wE G τ W l).d_memLp j a) (meas_pd _ j a).aestronglyMeasurable (hC j a)
  · obtain ⟨C, hC⟩ := sb_bound (Gg_sb (n := n) j)
    exact memLp_bdd ((wE G τ W l).dd_memLp j a j a)
      (Gg_sb j).1.continuous.aestronglyMeasurable hC

/-- The divergence of the field is bounded. -/
theorem dvg_bdd : ∃ C : ℝ, ∀ z, ‖dvg (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2)) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := sb_fderiv (Xg_sb (n := n) G)
  refine ⟨∑ _j : Fin (n + 2), ∑ _a : Fin 3, C, fun z => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun a _ => (comp_le _ j a).trans ?_))
  refine ((fderiv ℝ (Xg ρ r₀ δ) z).le_opNorm _).trans ?_
  have := mul_le_mul (hC z) (norm_single_le j a) (norm_nonneg _) ((norm_nonneg _).trans (hC z))
  simpa using this

omit G in
/-- The divergence of the field is measurable. -/
theorem dvg_meas : Measurable (dvg (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2))) := by
  unfold dvg
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun a _ => ?_
  have h := measurable_fderiv_apply_const ℝ (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2))
    (Pi.single j (EuclideanSpace.single a 1))
  exact ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable).comp
    ((measurable_pi_apply j).comp h)

/-- The drift term is square integrable. -/
theorem drift_memLp (h : H1Fun (n + 2)) :
    MemLp (drift (Xg ρ r₀ δ) h) 2 volume := by
  obtain ⟨C, hC⟩ := sb_bound (Xg_sb (n := n) G)
  have e : drift (Xg ρ r₀ δ) h
      = fun z => ∑ j, ∑ a, ((Xg ρ r₀ δ z j a : ℝ) : ℂ) * h.d j a z := rfl
  rw [e]
  refine memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun a _ =>
    memLp_bdd (h.d_memLp j a) ?_ (fun z => (comp_le _ j a).trans (hC z))
  exact ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
    ((continuous_apply j).comp (Xg_sb G).1.continuous)).aestronglyMeasurable

/-- The divergence term is square integrable. -/
theorem dvgu_memLp (h : H1Fun (n + 2)) :
    MemLp (fun z => (dvg (Xg ρ r₀ δ) z : ℂ) * h.u z) 2 volume := by
  obtain ⟨C, hC⟩ := dvg_bdd (n := n) G
  exact memLp_bdd h.u_memLp dvg_meas.aestronglyMeasurable hC

/-- The antisymmetric part applied to an `H¹` function is square integrable. -/
theorem A_memLp (h : H1Fun (n + 2)) : MemLp
    (fun z => 2 * drift (Xg ρ r₀ δ) h z + (dvg (Xg ρ r₀ δ) z : ℂ) * h.u z) 2 volume :=
  ((drift_memLp G h).const_mul 2).add (dvgu_memLp G h)

/-- The antisymmetric part applied to `w` is square integrable. -/
theorem Af_memLp (l : Lab r n) : MemLp (Af G τ W l) 2 volume := A_memLp G (wE G τ W l).toH1Fun

/-- The scalar part is square integrable. -/
theorem Sf_memLp (κ0 : ℝ) (l : Lab r n) : MemLp (Sf G τ κ0 W l) 2 volume := by
  obtain ⟨C, hC⟩ := sb_bound (Bs_sb (n := n) G τ κ0)
  exact memLp_bdd (wE G τ W l).u_memLp (Bs_sb G τ κ0).1.continuous.aestronglyMeasurable hC

/-- The scalar potential is smooth and bounded. -/
theorem B_sb (mol : Molecule) (i : Idx n mol.M) :
    SmoothBdd fun z : Pos (n + 2) => kap mol i * B2 ρ r₀ z :=
  sb_mul (sb_const _) (B2_sb G)

/-- The pole parts are square integrable. -/
theorem Pf_memLp (mol : Molecule) (i : Idx n mol.M) (l : Lab r n) :
    MemLp (Pf G τ mol i W l) 2 volume := by
  obtain ⟨C, hC⟩ := sb_bound (B_sb G mol i)
  have h := memLp_bdd (((pole mol i).memLp (wE G τ W l).toH1Fun))
    (B_sb G mol i).1.continuous.aestronglyMeasurable hC
  have e : Pf G τ mol i W l = fun z => ((kap mol i * B2 ρ r₀ z : ℝ) : ℂ)
      * (((pole mol i).v z : ℂ) * (wE G τ W l).u z) := by
    funext z
    unfold Pf Pole.v Pole.y
    push_cast
    ring
  rw [e]
  exact h

/-! ### The virial theorem -/

/-- The integrand of the virial theorem for `-div(G∇)`. -/
def kinI (l : Lab r n) (z : Pos (n + 2)) : ℝ :=
  4 * (∑ j, ∑ a, ∑ k, ∑ b, Gg j z * pd (fun y => Xg ρ r₀ δ y k b) j a z
      * (starRingEnd ℂ ((wE G τ W l).d j a z) * (wE G τ W l).d k b z).re)
    - 2 * (∑ j, ∑ a, fderiv ℝ (Gg j) z (Xg ρ r₀ δ z) * ‖(wE G τ W l).d j a z‖ ^ 2)
    - (∑ j, ∑ a, pd (fun y => Gg j y * pd (dvg (Xg ρ r₀ δ)) j a y) j a z)
      * ‖(wE G τ W l).u z‖ ^ 2

/-- Virial identity for the kinetic part. -/
theorem vir_K (l : Lab r n) :
    2 * ∫ z, pr (Kf G τ W l) (Af G τ W l) z = ∫ z, kinI G τ W l z :=
  virial_kin (wE G τ W l) (fun j => Gg_sb j) (Xg_sb G)

/-- The integrand of the virial theorem for the smooth potential. -/
def sI (κ0 : ℝ) (l : Lab r n) (z : Pos (n + 2)) : ℝ :=
  -(2 * (fderiv ℝ (Bs ρ r₀ δ τ κ0) z (Xg ρ r₀ δ z) * ‖(wE G τ W l).u z‖ ^ 2))

/-- The smooth potential integrand is integrable. -/
theorem sI_int (κ0 : ℝ) (l : Lab r n) : Integrable (sI G τ W κ0 l) := by
  obtain ⟨C, hC⟩ := sb_fderiv (Bs_sb (n := n) G τ κ0)
  obtain ⟨D, hD⟩ := sb_bound (Xg_sb (n := n) G)
  refine ((int_of_le (u := (wE G τ W l).u) (wE G τ W l).u_memLp ?_ (C * D)
    (Eventually.of_forall fun z => ?_) :
    Integrable fun z => fderiv ℝ (Bs ρ r₀ δ τ κ0) z (Xg ρ r₀ δ z)
      * ‖(wE G τ W l).u z‖ ^ 2).const_mul 2).neg
  · exact (meas_fderiv_apply _ (Xg_sb G).1.continuous.measurable).aestronglyMeasurable.mul
      ((wE G τ W l).u_memLp.aestronglyMeasurable.norm.pow 2)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(wE G τ W l).u z‖)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ _ z).le_opNorm _).trans
      (mul_le_mul (hC z) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hC z)))

/-- Virial identity for the smooth potential. -/
theorem vir_S (κ0 : ℝ) (l : Lab r n) :
    2 * ∫ z, pr (Sf G τ κ0 W l) (Af G τ W l) z = ∫ z, sI G τ W κ0 l z := by
  have h := virial_smooth (wE G τ W l) (Bs_sb (n := n) G τ κ0) (Xg_sb G)
  unfold sI
  rw [integral_neg, integral_const_mul]
  exact h

/-- The integrand of the virial theorem for a Coulomb term. -/
def pI (mol : Molecule) (i : Idx n mol.M) (l : Lab r n) (z : Pos (n + 2)) : ℝ :=
  -(2 * (fderiv ℝ (fun y => kap mol i * B2 ρ r₀ y * cou ((pole mol i).L y + (pole mol i).b)) z
      (Xg ρ r₀ δ z) * ‖(wE G τ W l).u z‖ ^ 2))

/-- Virial identity for a pole. -/
theorem vir_P (mol : Molecule) (i : Idx n mol.M) (l : Lab r n) :
    2 * ∫ z, pr (Pf G τ mol i W l) (Af G τ W l) z = ∫ z, pI G τ W mol i l z := by
  have h := virial_pot (wE G τ W l) (B_sb (n := n) G mol i) (Xg_sb G) (pole mol i).L
    (pole mol i).surj (pole mol i).b
  unfold pI
  rw [integral_neg, integral_const_mul]
  exact h

/-- The pole integrand is integrable. -/
theorem pI_int (mol : Molecule) (i : Idx n mol.M) (l : Lab r n) :
    Integrable (pI G τ W mol i l) := by
  obtain ⟨C, hC⟩ := sb_fderiv (B_sb (n := n) G mol i)
  obtain ⟨B, hB⟩ := sb_bound (B_sb (n := n) G mol i)
  obtain ⟨D, hD⟩ := sb_bound (Xg_sb (n := n) G)
  set p := pole mol i with hp
  set w := (wE G τ W l).toH1Fun with hw
  have h1 : Integrable fun z => ‖(p.v z : ℂ) * w.u z‖ ^ 2 := int_sq (p.memLp w)
  have h2 : Integrable fun z => ‖(p.v z : ℂ) * w.u z‖ * ‖w.u z‖ :=
    (p.memLp w).norm.integrable_mul w.u_memLp.norm
  have hm : AEStronglyMeasurable (fun z => fderiv ℝ
      (fun y => kap mol i * B2 ρ r₀ y * cou (p.L y + p.b)) z (Xg ρ r₀ δ z)
        * ‖w.u z‖ ^ 2) volume :=
    (meas_fderiv_apply _ (Xg_sb G).1.continuous.measurable).aestronglyMeasurable.mul
      (w.u_memLp.aestronglyMeasurable.norm.pow 2)
  refine (((?_ : Integrable fun z => fderiv ℝ
      (fun y => kap mol i * B2 ρ r₀ y * cou (p.L y + p.b)) z (Xg ρ r₀ δ z)
        * ‖w.u z‖ ^ 2).const_mul 2).neg)
  refine Integrable.mono' ((h2.const_mul (C * D)).add (h1.const_mul (B * (‖p.L‖ * D)))) hm ?_
  filter_upwards [p.ae_ne] with z hz
  have hf : DifferentiableAt ℝ (fun y : Pos (n + 2) => kap mol i * B2 ρ r₀ y) z :=
    ((B_sb G mol i).1.differentiable (by simp)) z
  have hv := p.diff hz
  have e : (fun y => kap mol i * B2 ρ r₀ y * cou (p.L y + p.b))
      = fun y => kap mol i * B2 ρ r₀ y * p.v y := rfl
  have hv0 : 0 ≤ p.v z := by unfold Pole.v cou; positivity
  have hd : |fderiv ℝ (fun y => kap mol i * B2 ρ r₀ y * p.v y) z (Xg ρ r₀ δ z)|
      ≤ C * D * p.v z + B * (‖p.L‖ * D) * p.v z ^ 2 := by
    rw [(hf.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · rw [abs_mul, abs_of_nonneg hv0, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hv0
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ _ z).le_opNorm _).trans
        (mul_le_mul (hC z) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hC z)))
    · rw [abs_mul, ← Real.norm_eq_abs (kap mol i * B2 ρ r₀ z), mul_assoc]
      refine mul_le_mul (hB z) ?_ (abs_nonneg _) ((norm_nonneg _).trans (hB z))
      refine (p.fderiv_le hz _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact (p.L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD z) (norm_nonneg _))
  rw [e, norm_mul, Real.norm_eq_abs, norm_pow, norm_norm]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (le_of_eq ?_)
  rw [Pi.add_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv0]
  ring

end Results.Wall.Carl
