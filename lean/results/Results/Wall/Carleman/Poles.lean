import Results.Wall.Defs
import D69N.Route.OperatorCoreAuxHardy

/-! The potential as a sum of Coulomb poles, Hardy's inequality for them, and supports of weak
derivatives (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos Molecule HasWeakPartial IsTestFunction partialDeriv coulomb nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {m n : ℕ}

/-! ### Weak derivatives vanish where the function does -/

/-- A function supported in a closed set has weak derivatives vanishing outside it. -/
theorem weak_zero {U : Set (Pos m)} (hU : IsOpen U) {f g : Pos m → ℂ} {j : Fin m} {a : Fin 3}
    (hf : ∀ᵐ x, x ∈ U → f x = 0) (hg : LocallyIntegrable g volume)
    (hw : HasWeakPartial f g j a) : ∀ᵐ x, x ∈ U → g x = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrableOn U)
    fun φ hφ hc hs => ?_
  have ht : IsTestFunction fun x => (φ x : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp hφ, hc.comp_left Complex.ofReal_zero⟩
  have h0 : ∫ x, f x * partialDeriv (fun x => (φ x : ℂ)) j a x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf] with x hx
    by_cases h : x ∈ U
    · simp [hx h]
    · have h2 : x ∉ tsupport fun x => (φ x : ℂ) := fun h' =>
        h (hs (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero φ h'))
      simp [partialDeriv, fderiv_of_notMem_tsupport ℝ h2]
  have h1 := hw _ ht
  rw [h0] at h1
  have h2 : ∫ x, g x * (φ x : ℂ) = 0 := neg_eq_zero.1 h1.symm
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

/-! ### Poles -/

/-- A Coulomb pole `1/|Lz+b|` for which Hardy's inequality can be used in the particle `j`. -/
structure Pole (m : ℕ) where
  j : Fin m
  L : Pos m →L[ℝ] E3
  b : E3
  hL : ∀ v : E3, L (Pi.single j v) = v

/-- The linear map of a pole is surjective. -/
theorem Pole.surj (p : Pole m) : Function.Surjective p.L := fun v => ⟨_, p.hL v⟩

/-- `Lz + b`. -/
def Pole.y (p : Pole m) (z : Pos m) : E3 := p.L z + p.b

/-- The Coulomb kernel of the pole. -/
def Pole.v (p : Pole m) (z : Pos m) : ℝ := cou (p.y z)

/-- The pole coordinate is continuous. -/
theorem Pole.y_cont (p : Pole m) : Continuous p.y := p.L.continuous.add continuous_const

/-- The pole potential is measurable. -/
theorem Pole.v_meas (p : Pole m) : Measurable p.v :=
  measurable_const.div p.y_cont.norm.measurable

/-- Hardy: `|Lz+b|⁻¹ w ∈ L²` for `w ∈ H¹`. -/
theorem Pole.memLp (p : Pole m) (w : H1Fun m) :
    MemLp (fun z => (p.v z : ℂ) * w.u z) 2 volume := by
  have hd : ∀ x, HasFDerivAt p.y p.L x := fun x => p.L.hasFDerivAt.add_const p.b
  have h := (D69N.integral_norm_sq_div_norm_sq_le_of_hasWeakPartial w.u (fun a => w.d p.j a) p.j
    w.u_memLp (fun a => w.d_memLp p.j a) (fun a => w.weak p.j a) (r := p.y)
    (fun x => (hd x).differentiableAt) (fun x a => by rw [(hd x).fderiv, p.hL])).1
  have hm : AEStronglyMeasurable (fun z => (p.v z : ℂ) * w.u z) volume :=
    (Complex.measurable_ofReal.comp p.v_meas).aestronglyMeasurable.mul
      w.u_memLp.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [norm_mul, Complex.norm_real, Pole.v, cou, one_div, norm_inv, norm_norm, mul_pow,
    inv_pow]
  rw [div_eq_inv_mul]

/-- The pole set is null. -/
theorem Pole.ae_ne (p : Pole m) : ∀ᵐ z : Pos m, p.y z ≠ 0 := by
  obtain ⟨z₀, h₀⟩ := p.surj (-p.b)
  have hk : (p.L.toLinearMap).ker ≠ ⊤ := fun h => by
    have h1 : Pi.single p.j (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        ∈ (p.L.toLinearMap).ker := h ▸ Submodule.mem_top
    have h2 := congrArg (fun v : E3 => v 0) ((p.hL _).symm.trans (LinearMap.mem_ker.1 h1))
    simp at h2
  have h0 := Measure.addHaar_submodule (volume : Measure (Pos m)) _ hk
  rw [ae_iff]
  have e : {z : Pos m | ¬p.y z ≠ 0}
      = (fun z => z + -z₀) ⁻¹' ((p.L.toLinearMap).ker : Set (Pos m)) := by
    ext z
    simp only [ne_eq, not_not, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_add, map_neg, h₀, neg_neg, Pole.y]
  rw [e, measure_preimage_add_right]
  exact h0

/-- The pole potential is differentiable away from the pole. -/
theorem Pole.diff (p : Pole m) {z : Pos m} (h : p.y z ≠ 0) : DifferentiableAt ℝ p.v z := by
  have h1 : DifferentiableAt ℝ (fun z => ‖p.y z‖) z :=
    DifferentiableAt.norm ℝ (p.L.hasFDerivAt.add_const p.b).differentiableAt h
  have e : p.v = fun z => ‖p.y z‖⁻¹ := by funext z; simp [Pole.v, cou]
  rw [e]
  exact h1.inv (norm_ne_zero_iff.2 h)

/-- Bound for the derivative of a pole potential. -/
theorem Pole.fderiv_le (p : Pole m) {z : Pos m} (h : p.y z ≠ 0) (V : Pos m) :
    |fderiv ℝ p.v z V| ≤ ‖p.L V‖ * p.v z ^ 2 := by
  have h1 : HasFDerivAt (fun z => ‖p.y z‖) ((fderiv ℝ (fun y : E3 => ‖y‖) (p.y z)).comp p.L) z :=
    (DifferentiableAt.norm ℝ differentiableAt_id h).hasFDerivAt.comp z
      (p.L.hasFDerivAt.add_const p.b)
  have h2 := (hasDerivAt_inv (norm_ne_zero_iff.2 h)).comp_hasFDerivAt z h1
  have e : p.v = Inv.inv ∘ fun z => ‖p.y z‖ := by funext z; simp [Pole.v, cou]
  have e2 : p.v z = ‖p.y z‖⁻¹ := by simp [Pole.v, cou]
  rw [e2, e, h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, abs_mul,
    abs_neg, abs_inv, abs_pow, abs_norm, inv_pow]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h3 := norm_fderiv_le_of_lipschitz ℝ (f := fun y : E3 => ‖y‖) (x₀ := p.y z)
    lipschitzWith_one_norm
  refine le_trans (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y : E3 => ‖y‖) (p.y z)) (p.L V)) ?_
  exact le_trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (by simp)

/-! ### The potential as a sum of poles -/

/-- The terms of `zpot`. -/
abbrev Idx (n M : ℕ) : Type :=
  (Fin n × Fin 2) ⊕ (Fin M × Fin 2) ⊕ (Fin n × Fin M) ⊕ {p : Fin n × Fin n // p.1 < p.2}

/-- `±1/2`. -/
def sg (s : Fin 2) : ℝ := if s = 0 then 1 / 2 else -(1 / 2)

/-- The projections on the particles. -/
def pj (k : Fin m) : Pos m →L[ℝ] E3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) k

/-- The single-particle projection on its own coordinate. -/
theorem pj_same (k : Fin m) (v : E3) : pj k (Pi.single k v) = v :=
  Pi.single_eq_same (M := fun _ : Fin m => E3) k v

/-- The single-particle projection on another coordinate. -/
theorem pj_ne {k l : Fin m} (h : k ≠ l) (v : E3) : pj k (Pi.single l v) = 0 :=
  Pi.single_eq_of_ne (M := fun _ : Fin m => E3) h v

/-- A spectator index differs from `0`. -/
theorem ss_ne0 (a : Fin n) : (a.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _

/-- A spectator index differs from `1`. -/
theorem ss_ne1 (a : Fin n) : (a.succ.succ : Fin (n + 2)) ≠ 1 := fun h =>
  Fin.succ_ne_zero a (Fin.succ_injective _ (h.trans rfl))

/-- The poles of `zpot`. -/
def pole (mol : Molecule) : Idx n mol.M → Pole (n + 2)
  | .inl (a, s) =>
    { j := a.succ.succ
      L := pj a.succ.succ - pj 1 - sg s • pj 0
      b := 0
      hL := fun v => by
        rw [sub_apply, sub_apply, smul_apply,
          pj_same, pj_ne (ss_ne1 a).symm, pj_ne (ss_ne0 a).symm]
        simp }
  | .inr (.inl (k, s)) =>
    { j := 1
      L := pj 1 + sg s • pj 0
      b := -mol.pos k
      hL := fun v => by
        rw [add_apply, smul_apply, pj_same,
          pj_ne (show (0 : Fin (n + 2)) ≠ 1 from Fin.zero_ne_one)]
        simp }
  | .inr (.inr (.inl (a, k))) =>
    { j := a.succ.succ
      L := pj a.succ.succ
      b := -mol.pos k
      hL := pj_same _ }
  | .inr (.inr (.inr ⟨(a, c), h⟩)) =>
    { j := a.succ.succ
      L := pj a.succ.succ - pj c.succ.succ
      b := 0
      hL := fun v => by
        rw [sub_apply, pj_same, pj_ne fun e => (ne_of_lt h)
          (Fin.succ_injective _ (Fin.succ_injective _ e)).symm, sub_zero] }

/-- The charges of the poles. -/
def kap (mol : Molecule) : Idx n mol.M → ℝ
  | .inl _ => 1
  | .inr (.inl (k, _)) => -(mol.charge k : ℝ)
  | .inr (.inr (.inl (_, k))) => -(mol.charge k : ℝ)
  | .inr (.inr (.inr _)) => 1

/-- The potential as a function of `z`. -/
def Zf (mol : Molecule) (E : ℝ) (z : Pos (n + 2)) : ℝ := zpot mol E (z 0) (z 1) (spec z)

/-- Splitting of a sum over ordered pairs. -/
theorem sum_lt (f : Fin n → Fin n → ℝ) :
    ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2
      = ∑ j, ∑ k with j < k, f j k := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
    (by simp) (fun p => f p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

/-- The potential `Zf` as a sum of poles plus a constant. -/
theorem Zf_eq (mol : Molecule) (E : ℝ) (z : Pos (n + 2)) :
    Zf mol E z = (∑ i : Idx n mol.M, kap mol i * (pole mol i).v z)
      + (nuclearRepulsion mol - E) := by
  have h1 : ∀ a : Fin n, ∑ s : Fin 2, (pole (n := n) mol (.inl (a, s))).v z
      = cou (z 1 + (1 / 2 : ℝ) • z 0 - spec z a) + cou (z 1 - (1 / 2 : ℝ) • z 0 - spec z a) := by
    intro a
    have e : ∀ s, (pole (n := n) mol (.inl (a, s))).v z
        = cou (z 1 + sg s • z 0 - spec z a) := by
      intro s
      have : (pole (n := n) mol (.inl (a, s))).y z = -(z 1 + sg s • z 0 - spec z a) := by
        change z a.succ.succ - z 1 - sg s • z 0 + 0 = _
        rw [add_zero, spec]; abel
      simp only [Pole.v, this, cou, norm_neg]
    rw [Fin.sum_univ_two, e, e]
    have e0 : sg 0 = 1 / 2 := rfl
    have e1 : sg 1 = -(1 / 2) := rfl
    rw [e0, e1, neg_smul, ← sub_eq_add_neg]
  have h2 : ∀ k : Fin mol.M, ∑ s : Fin 2, (pole (n := n) mol (.inr (.inl (k, s)))).v z
      = cou (z 1 + (1 / 2 : ℝ) • z 0 - mol.pos k) + cou (z 1 - (1 / 2 : ℝ) • z 0 - mol.pos k) := by
    intro k
    have e : ∀ s, (pole (n := n) mol (.inr (.inl (k, s)))).v z
        = cou (z 1 + sg s • z 0 - mol.pos k) := by
      intro s
      have : (pole (n := n) mol (.inr (.inl (k, s)))).y z = z 1 + sg s • z 0 - mol.pos k := by
        change z 1 + sg s • z 0 + -mol.pos k = _
        rw [← sub_eq_add_neg]
      simp only [Pole.v, this]
    rw [Fin.sum_univ_two, e, e]
    have e0 : sg 0 = 1 / 2 := rfl
    have e1 : sg 1 = -(1 / 2) := rfl
    rw [e0, e1, neg_smul, ← sub_eq_add_neg]
  have s1 : ∑ i : Fin n × Fin 2, kap mol (.inl i) * (pole (n := n) mol (.inl i)).v z
      = ∑ a, (cou (z 1 + (1 / 2 : ℝ) • z 0 - spec z a)
        + cou (z 1 - (1 / 2 : ℝ) • z 0 - spec z a)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h1 a]
    exact Finset.sum_congr rfl fun s _ => one_mul _
  have s2 : ∑ i : Fin mol.M × Fin 2,
        kap (n := n) mol (.inr (.inl i)) * (pole (n := n) mol (.inr (.inl i))).v z
      = -npot cou mol (z 1 + (1 / 2 : ℝ) • z 0) - npot cou mol (z 1 - (1 / 2 : ℝ) • z 0) := by
    rw [Fintype.sum_prod_type]
    have e : ∀ k, ∑ s : Fin 2, kap (n := n) mol (.inr (.inl (k, s)))
          * (pole (n := n) mol (.inr (.inl (k, s)))).v z
        = -(mol.charge k : ℝ) * (cou (z 1 + (1 / 2 : ℝ) • z 0 - mol.pos k)
          + cou (z 1 - (1 / 2 : ℝ) • z 0 - mol.pos k)) := by
      intro k
      rw [← h2 k, Finset.mul_sum]
      rfl
    simp only [e, npot, neg_mul, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    ring
  have s3 : ∑ i : Fin n × Fin mol.M,
        kap (n := n) mol (.inr (.inr (.inl i))) * (pole (n := n) mol (.inr (.inr (.inl i)))).v z
      = -∑ j : Fin n, ∑ k : Fin mol.M, (mol.charge k : ℝ) / ‖spec z j - mol.pos k‖ := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : (pole (n := n) mol (.inr (.inr (.inl (j, k))))).y z = spec z j - mol.pos k := by
      change z j.succ.succ + -mol.pos k = _
      rw [← sub_eq_add_neg, spec]
    simp only [kap, Pole.v, this, cou]
    ring
  have s4 : ∑ i : {p : Fin n × Fin n // p.1 < p.2},
        kap (n := n) mol (.inr (.inr (.inr i))) * (pole (n := n) mol (.inr (.inr (.inr i)))).v z
      = ∑ j : Fin n, ∑ k : Fin n with j < k, 1 / ‖spec z j - spec z k‖ := by
    rw [← sum_lt fun j k => 1 / ‖spec z j - spec z k‖]
    refine Finset.sum_congr rfl fun ⟨⟨j, k⟩, h⟩ _ => ?_
    have : (pole (n := n) mol (.inr (.inr (.inr ⟨(j, k), h⟩)))).y z = spec z j - spec z k := by
      change z j.succ.succ - z k.succ.succ + 0 = _
      rw [add_zero, spec, spec]
    simp only [kap, Pole.v, this, cou, one_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, s1, s2, s3, s4]
  unfold Zf zpot wpot coulomb
  ring

/-- `Zf` is measurable. -/
theorem Zf_meas (mol : Molecule) (E : ℝ) : Measurable (Zf mol E : Pos (n + 2) → ℝ) := by
  have e : (Zf mol E : Pos (n + 2) → ℝ) = fun z =>
      (∑ i : Idx n mol.M, kap mol i * (pole mol i).v z) + (nuclearRepulsion mol - E) :=
    funext (Zf_eq mol E)
  rw [e]
  exact (Finset.measurable_sum _ fun i _ => (pole mol i).v_meas.const_mul _).add_const _

/-- At almost every point no denominator vanishes. -/
theorem ae_poles (mol : Molecule) :
    ∀ᵐ z : Pos (n + 2), ∀ i : Idx n mol.M, (pole mol i).y z ≠ 0 :=
  ae_all_iff.2 fun i => (pole mol i).ae_ne

/-- `Zf` is differentiable away from the poles. -/
theorem Zf_hasFDerivAt (mol : Molecule) (E : ℝ) {z : Pos (n + 2)}
    (h : ∀ i : Idx n mol.M, (pole mol i).y z ≠ 0) :
    HasFDerivAt (Zf mol E)
      (∑ i : Idx n mol.M, kap mol i • fderiv ℝ (pole mol i).v z) z := by
  have e : (Zf mol E : Pos (n + 2) → ℝ) = fun z =>
      (∑ i : Idx n mol.M, kap mol i * (pole mol i).v z) + (nuclearRepulsion mol - E) :=
    funext (Zf_eq mol E)
  rw [e]
  refine HasFDerivAt.add_const _ (HasFDerivAt.fun_sum fun i _ => ?_)
  exact ((pole mol i).diff (h i)).hasFDerivAt.const_mul _

/-- `Z |w|²` is integrable. -/
theorem Zf_integrable (mol : Molecule) (E : ℝ) (w : H1Fun (n + 2)) :
    Integrable fun z => Zf mol E z * ‖w.u z‖ ^ 2 := by
  have hw := (memLp_two_iff_integrable_sq_norm w.u_memLp.aestronglyMeasurable).1 w.u_memLp
  have h : ∀ i : Idx n mol.M, Integrable fun z => (pole mol i).v z * ‖w.u z‖ ^ 2 := by
    intro i
    have h1 := (((pole mol i).memLp w).norm).integrable_mul w.u_memLp.norm
    refine h1.congr (Eventually.of_forall fun z => ?_)
    have : 0 ≤ (pole mol i).v z := by unfold Pole.v cou; positivity
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg this]
    ring
  have e : (fun z => Zf mol E z * ‖w.u z‖ ^ 2) = fun z =>
      (∑ i : Idx n mol.M, kap mol i * ((pole mol i).v z * ‖w.u z‖ ^ 2))
        + (nuclearRepulsion mol - E) * ‖w.u z‖ ^ 2 := by
    funext z
    rw [Zf_eq, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  rw [e]
  exact (integrable_finsetSum _ fun i _ => (h i).const_mul _).add (hw.const_mul _)

/-- The derivative of the potential along a bounded field, times `|w|²`, is integrable. -/
theorem dZf_integrable (mol : Molecule) (E : ℝ) (w : H1Fun (n + 2))
    {V : Pos (n + 2) → Pos (n + 2)} (hV : Measurable V) {C : ℝ} (hC : ∀ z, ‖V z‖ ≤ C) :
    Integrable fun z => fderiv ℝ (Zf mol E) z (V z) * ‖w.u z‖ ^ 2 := by
  have hbound : Integrable fun z => ∑ i : Idx n mol.M,
      |kap mol i| * ‖(pole mol i).L‖ * C * ‖((pole mol i).v z : ℂ) * w.u z‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => (((memLp_two_iff_integrable_sq_norm
      ((pole mol i).memLp w).aestronglyMeasurable).1 ((pole mol i).memLp w))).const_mul _
  have hm : Measurable fun z => fderiv ℝ (Zf mol E : Pos (n + 2) → ℝ) z (V z) := by
    have h1 : StronglyMeasurable (fderiv ℝ (Zf mol E : Pos (n + 2) → ℝ)) :=
      (measurable_fderiv ℝ _).stronglyMeasurable
    exact (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (h1.prodMk hV.stronglyMeasurable)).measurable
  refine hbound.mono' (hm.aestronglyMeasurable.mul
    (w.u_memLp.aestronglyMeasurable.norm.pow 2)) ?_
  filter_upwards [ae_poles (n := n) mol] with z hz
  rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, (Zf_hasFDerivAt mol E hz).fderiv,
    sum_apply]
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := (pole mol i).fderiv_le (hz i) (V z)
  have h2 : ‖(pole mol i).L (V z)‖ ≤ ‖(pole mol i).L‖ * C :=
    ((pole mol i).L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _))
  have h0 : 0 ≤ (pole mol i).v z := by unfold Pole.v cou; positivity
  rw [smul_apply, smul_eq_mul, abs_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0,
    mul_pow]
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  calc _ ≤ |kap mol i| * (‖(pole mol i).L‖ * C * (pole mol i).v z ^ 2) * ‖w.u z‖ ^ 2 := by
        gcongr
    _ = _ := by ring

end Results.Wall.Carl
