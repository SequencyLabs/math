import Results.Exchange.Cluster.Abstract
import Results.Exchange.Cluster.Bounds

/-! Package B18, the permuted copies of a ground state: their weak equations and the matrix of
`H - E` on their span. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter D69N
open scoped ComplexConjugate

namespace Results.Exchange.Cluster

variable {n : ℕ} {a : ℝ} {C : Fin n → E3}

/-- Relabelling the electrons does not change integrals. -/
theorem integral_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin n)) (F : Pos n → E) : ∫ x, F (x ∘ σ) = ∫ x, F x :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) σ).symm.integral_comp' F

/-- A function in `H¹` with the electrons relabelled. -/
def perm (f : H1Fun n) (σ : Equiv.Perm (Fin n)) : H1Fun n where
  ψ x := f.ψ (x ∘ σ)
  grad j b x := f.grad (σ.symm j) b (x ∘ σ)
  ψ_memLp := f.ψ_memLp.comp_measurePreserving (measurePreserving_comp_perm σ)
  grad_memLp j b :=
    (f.grad_memLp (σ.symm j) b).comp_measurePreserving (measurePreserving_comp_perm σ)
  weak j b := by
    have h := HasWeakPartial.comp_perm σ (f.weak (σ.symm j) b)
    rwa [Equiv.apply_symm_apply] at h

/-- The form of a symmetric potential does not change under relabelling. -/
theorem bform_perm {V : Pos n → ℝ} (σ : Equiv.Perm (Fin n)) (hV : ∀ x, V (x ∘ σ) = V x)
    (v u : H1Fun n) : bform V (perm v σ) (perm u σ) = bform V v u := by
  unfold bform
  congr 1
  · congr 1
    rw [← Equiv.sum_comp σ.symm fun j => ∑ b, ∫ x, conj (v.grad j b x) * u.grad j b x]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    exact integral_perm σ fun x => conj (v.grad (σ.symm j) b x) * u.grad (σ.symm j) b x
  · rw [← integral_perm σ fun x => (V x : ℂ) * (conj (v.ψ x) * u.ψ x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (V x : ℂ) * (conj (v.ψ (x ∘ σ)) * u.ψ (x ∘ σ))
      = (V (x ∘ σ) : ℂ) * (conj (v.ψ (x ∘ σ)) * u.ψ (x ∘ σ))
    rw [hV]

/-- Relabelling and back. -/
theorem perm_perm_inv (w : H1Fun n) (σ : Equiv.Perm (Fin n)) : perm (perm w σ) σ⁻¹ = w := by
  have h1 : (perm (perm w σ) σ⁻¹).ψ = w.ψ := by
    funext x
    change w.ψ ((x ∘ ⇑σ⁻¹) ∘ ⇑σ) = w.ψ x
    congr 1
    funext i
    simp
  have h2 : (perm (perm w σ) σ⁻¹).grad = w.grad := by
    funext j b x
    change w.grad (σ.symm (σ⁻¹.symm j)) b ((x ∘ ⇑σ⁻¹) ∘ ⇑σ) = w.grad j b x
    have e : (x ∘ ⇑σ⁻¹) ∘ ⇑σ = x := by
      funext i
      simp
    have e' : σ.symm (σ⁻¹.symm j) = j := σ.symm_apply_apply j
    rw [e, e']
  revert h1 h2
  generalize perm (perm w σ) σ⁻¹ = u
  intro h1 h2
  cases u
  cases w
  congr

/-- `x ∘ q⁻¹ ∈ N_p` means `x ∈ N_(pq)`. -/
theorem InN_perm (p q : Equiv.Perm (Fin n)) (x : Pos n) :
    InN C a p (x ∘ ⇑q⁻¹) ↔ InN C a (p * q) x := by
  constructor
  · intro h i
    have := h (q i)
    simpa using this
  · intro h i
    have := h (q⁻¹ i)
    simpa using this

/-- The sets `N_p` are disjoint. -/
theorem InN_unique (hC : Equi a C) {p q : Equiv.Perm (Fin n)} {x : Pos n} (hp : InN C a p x)
    (hq : InN C a q x) : p = q := by
  refine Equiv.ext fun i => by_contra fun h => ?_
  have h1 := hC _ _ h
  have h2 := hp i
  have h3 := hq i
  have t := norm_sub_le_norm_sub_add_norm_sub (C (p i)) (x i) (C (q i))
  rw [norm_sub_rev (C (p i)) (x i)] at t
  have := norm_nonneg (x i - C (p i))
  linarith

/-- The set `N_p` is measurable. -/
theorem measurableSet_InN (p : Equiv.Perm (Fin n)) : MeasurableSet {x : Pos n | InN C a p x} := by
  have e : {x : Pos n | InN C a p x} = ⋂ i, {x : Pos n | ‖x i - C (p i)‖ < a / 8} := by
    ext x
    simp [InN]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt ((measurable_pi_apply i).sub_const _).norm measurable_const

/-- The penalty at the relabelled point is a sum of indicators. -/
theorem pen_perm (hC : Equi a C) (q : Equiv.Perm (Fin n)) (x : Pos n) :
    pen C a (x ∘ ⇑q⁻¹)
      = ∑ p ∈ Finset.univ.erase q, {y : Pos n | InN C a p y}.indicator (fun _ => 1 / 4) x := by
  unfold pen
  split_ifs with h
  · obtain ⟨r, hr, hx⟩ := h
    rw [InN_perm] at hx
    have hne : r * q ≠ q := fun h => hr (mul_eq_right.1 h)
    rw [Finset.sum_eq_single (r * q)]
    · rw [Set.indicator_of_mem (by exact hx)]
    · exact fun p _ hp => Set.indicator_of_notMem (fun hp' => hp (InN_unique hC hp' hx)) _
    · exact fun h => absurd (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩) h
  · refine (Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (fun hx => h ?_) _).symm
    refine ⟨p * q⁻¹, fun h1 => (Finset.mem_erase.1 hp).1 (mul_inv_eq_one.1 h1), ?_⟩
    rw [InN_perm, inv_mul_cancel_right]
    exact hx

/-- The potential of `H` is symmetric. -/
theorem pot_perm (σ : Equiv.Perm (Fin n)) (x : Pos n) : pot C a (x ∘ σ) = pot C a x := by
  have hrep : ∀ y : Pos n, ∑ p ∈ allPairs n, 1 / ‖y p.1 - y p.2‖
      = (∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else 1 / ‖y p.1 - y p.2‖) / 2 := by
    intro y
    have h1 : ∀ p : Fin n × Fin n, (if p.1 = p.2 then 0 else 1 / ‖y p.1 - y p.2‖)
        = (if p.1 < p.2 then 1 / ‖y p.1 - y p.2‖ else 0)
          + if p.2 < p.1 then 1 / ‖y p.2 - y p.1‖ else 0 := by
      intro p
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt, norm_sub_rev]
    have h2 : ∑ p : Fin n × Fin n, (if p.2 < p.1 then 1 / ‖y p.2 - y p.1‖ else 0)
        = ∑ p : Fin n × Fin n, if p.1 < p.2 then 1 / ‖y p.1 - y p.2‖ else 0 :=
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => rfl
    simp only [h1, Finset.sum_add_distrib, h2, allPairs, Finset.sum_filter]
    ring
  unfold pot labPot
  rw [hrep, hrep]
  congr 2
  · congr 1
    exact Equiv.sum_comp σ fun j => ∑ c ∈ Finset.univ.image C, 1 / ‖x j - c‖
  · congr 1
    refine Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ fun p => ?_
    change (if p.1 = p.2 then (0 : ℝ) else 1 / ‖x (σ p.1) - x (σ p.2)‖)
      = if σ p.1 = σ p.2 then 0 else 1 / ‖x (σ p.1) - x (σ p.2)‖
    simp only [σ.injective.eq_iff]

/-- The potential of `H` is integrable against products of `H¹` functions. -/
theorem integrable_pot (f g : H1Fun n) :
    Integrable fun x => (pot C a x : ℂ) * (conj (f.ψ x) * g.ψ x) :=
  integrable_labPot_comp (fun _ => Finset.univ.image C) (allPairs n) _ id f g

/-- The form of `H₁` is the form of `H` plus the penalty. -/
theorem bform_pot1 (v u : H1Fun n) :
    bform (pot1 C a) v u
      = bform (pot C a) v u + ∫ x, (pen C a x : ℂ) * (conj (v.ψ x) * u.ψ x) := by
  have hm : Measurable (pen C a) := by
    unfold pen
    refine Measurable.ite ?_ measurable_const measurable_const
    have e : {x : Pos n | ∃ q : Equiv.Perm (Fin n), q ≠ 1 ∧ InN C a q x}
        = ⋃ q : Equiv.Perm (Fin n), ⋃ _ : q ≠ 1, {x | InN C a q x} := by
      ext x
      simp
    rw [e]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_InN q
  have hpen : Integrable fun x => (pen C a x : ℂ) * (conj (v.ψ x) * u.ψ x) := by
    refine (integrable_conj_mul v.ψ_memLp u.ψ_memLp).bdd_mul (c := 1)
      (Complex.measurable_ofReal.comp hm).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Complex.norm_real]
    unfold pen
    split_ifs <;> norm_num
  have h : ∫ x, (pot1 C a x : ℂ) * (conj (v.ψ x) * u.ψ x)
      = (∫ x, (pot C a x : ℂ) * (conj (v.ψ x) * u.ψ x))
        + ∫ x, (pen C a x : ℂ) * (conj (v.ψ x) * u.ψ x) := by
    rw [← integral_add (integrable_pot v u) hpen]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [pot1, Complex.ofReal_add, add_mul]
  unfold bform
  rw [h, add_assoc]

/-- The copy of the ground state that lives at `N_q`. -/
def gq (G : Ground C a) (q : Equiv.Perm (Fin n)) : H1Fun n := perm G.u q⁻¹

/-- The values of the copy. -/
theorem gq_psi (G : Ground C a) (q : Equiv.Perm (Fin n)) (x : Pos n) :
    (gq G q).ψ x = (G.φ (x ∘ ⇑q⁻¹) : ℂ) := G.u_eq _

/-- The weak equation of the copy. -/
theorem weak_gq (G : Ground C a) (q : Equiv.Perm (Fin n)) (w : H1Fun n) :
    bform (pot C a) w (gq G q) - (E1 C a : ℂ) * H1Fun.ovl w (gq G q)
      = -∫ x, (pen C a (x ∘ ⇑q⁻¹) : ℂ) * (conj (w.ψ x) * (gq G q).ψ x) := by
  have h := G.eq (perm w q)
  rw [bform_pot1] at h
  have h1 : bform (pot C a) (perm w q) G.u = bform (pot C a) w (gq G q) := by
    rw [← bform_perm q⁻¹ (pot_perm q⁻¹), perm_perm_inv]
    rfl
  have e : ∀ x : Pos n, (x ∘ ⇑q⁻¹) ∘ ⇑q = x := fun x => by
    funext i
    simp
  have h2 : H1Fun.ovl (perm w q) G.u = H1Fun.ovl w (gq G q) := by
    unfold H1Fun.ovl
    rw [← integral_perm q⁻¹ fun x => conj ((perm w q).ψ x) * G.u.ψ x]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change conj (w.ψ ((x ∘ ⇑q⁻¹) ∘ ⇑q)) * G.u.ψ (x ∘ ⇑q⁻¹) = _
    rw [e]
    rfl
  have h3 : ∫ x, (pen C a x : ℂ) * (conj ((perm w q).ψ x) * G.u.ψ x)
      = ∫ x, (pen C a (x ∘ ⇑q⁻¹) : ℂ) * (conj (w.ψ x) * (gq G q).ψ x) := by
    rw [← integral_perm q⁻¹ fun x => (pen C a x : ℂ) * (conj ((perm w q).ψ x) * G.u.ψ x)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change (pen C a (x ∘ ⇑q⁻¹) : ℂ) * (conj (w.ψ ((x ∘ ⇑q⁻¹) ∘ ⇑q)) * G.u.ψ (x ∘ ⇑q⁻¹)) = _
    rw [e]
    rfl
  rw [h1, h2, h3] at h
  rw [← h]
  ring

/-- The ground state is square integrable. -/
theorem memLp_phi (G : Ground C a) : MemLp G.φ 2 volume := by
  have h := G.u.ψ_memLp.re
  refine h.congr_norm ?_ (.of_forall fun x => by simp [G.u_eq])
  refine h.aestronglyMeasurable.congr (.of_forall fun x => ?_)
  simp [G.u_eq]

/-- A product of two relabelled copies of the ground state is integrable. -/
theorem integrable_phi_phi (G : Ground C a) (σ τ : Equiv.Perm (Fin n)) :
    Integrable fun x => G.φ (x ∘ σ) * G.φ (x ∘ τ) :=
  ((memLp_phi G).comp_measurePreserving (measurePreserving_comp_perm σ)).integrable_mul
    ((memLp_phi G).comp_measurePreserving (measurePreserving_comp_perm τ))

/-- `∫_{N_p} φ_q φ_s`. -/
def Jint (G : Ground C a) (p q s : Equiv.Perm (Fin n)) : ℝ :=
  ∫ x in {x | InN C a p x}, G.φ (x ∘ ⇑q⁻¹) * G.φ (x ∘ ⇑s⁻¹)

/-- `∫_{N_1} φ(x∘σ) φ(x∘τ)`. -/
def J1 (G : Ground C a) (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ∫ x in {x | InN C a 1 x}, G.φ (x ∘ σ) * G.φ (x ∘ τ)

/-- The exchange integral of a permutation. -/
def Tint (G : Ground C a) (σ : Equiv.Perm (Fin n)) : ℝ :=
  1 / 4 * ∫ x in {x | InN C a 1 x}, G.φ x * G.φ (x ∘ σ)

/-- The exchange integral of a transposition is `tex`. -/
theorem Tint_swap (G : Ground C a) (p q : Fin n) : Tint G (Equiv.swap p q) = tex C a G.φ p q := rfl

/-- `J1` is nonnegative. -/
theorem J1_nonneg (G : Ground C a) (σ τ : Equiv.Perm (Fin n)) : 0 ≤ J1 G σ τ :=
  integral_nonneg fun _ => mul_nonneg (G.nonneg _) (G.nonneg _)

/-- The exchange integrals are nonnegative. -/
theorem Tint_nonneg (G : Ground C a) (σ : Equiv.Perm (Fin n)) : 0 ≤ Tint G σ :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (G.nonneg _) (G.nonneg _))

/-- Change of variables from `N_p` to `N_1`. -/
theorem Jint_eq (G : Ground C a) (p q s : Equiv.Perm (Fin n)) :
    Jint G p q s = J1 G (p * q⁻¹) (p * s⁻¹) := by
  unfold Jint J1
  rw [← integral_indicator (measurableSet_InN p), ← integral_indicator (measurableSet_InN 1)]
  conv_rhs => rw [← integral_perm p⁻¹]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hm : (x ∘ ⇑p⁻¹ ∈ {x | InN C a 1 x}) ↔ x ∈ {x | InN C a p x} := by
    change InN C a 1 (x ∘ ⇑p⁻¹) ↔ InN C a p x
    rw [InN_perm, one_mul]
  have e : ∀ r : Equiv.Perm (Fin n), (x ∘ ⇑p⁻¹) ∘ ⇑(p * r⁻¹) = x ∘ ⇑r⁻¹ := fun r => by
    funext i
    simp
  by_cases h : x ∈ {x | InN C a p x}
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hm.2 h), e]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hm.1 h)]

/-- The penalty against two copies. -/
theorem integral_pen (hC : Equi a C) (G : Ground C a) (r s : Equiv.Perm (Fin n)) :
    ∫ x, pen C a (x ∘ ⇑s⁻¹) * (G.φ (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑s⁻¹))
      = 1 / 4 * ∑ p ∈ Finset.univ.erase s, Jint G p r s := by
  have e : ∀ x : Pos n, pen C a (x ∘ ⇑s⁻¹) * (G.φ (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑s⁻¹))
      = ∑ p ∈ Finset.univ.erase s, {y : Pos n | InN C a p y}.indicator
          (fun x => 1 / 4 * (G.φ (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑s⁻¹))) x := by
    intro x
    rw [pen_perm hC, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => (Set.indicator_mul_left {y : Pos n | InN C a p y}
      (fun _ => (1 / 4 : ℝ)) (fun x => G.φ (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑s⁻¹))).symm
  simp only [e]
  rw [integral_finsetSum _ fun p _ =>
    ((integrable_phi_phi G _ _).const_mul _).indicator (measurableSet_InN p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_indicator (measurableSet_InN p), integral_const_mul]
  rfl

/-- The matrix of `H - E` on the copies. -/
theorem matrix_entry (hC : Equi a C) (G : Ground C a) (r s : Equiv.Perm (Fin n)) :
    bform (pot C a) (gq G r) (gq G s) - (E1 C a : ℂ) * H1Fun.ovl (gq G r) (gq G s)
      = ((-(1 / 4 * ∑ p ∈ Finset.univ.erase s, Jint G p r s) : ℝ) : ℂ) := by
  rw [weak_gq, Complex.ofReal_neg, ← integral_pen hC, ← integral_complex_ofReal]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
  simp only [gq_psi, Complex.conj_ofReal]
  push_cast
  ring

/-- The main part of the matrix is minus the exchange integral; the rest is small. -/
theorem matrix_error (G : Ground C a) {M : ℝ}
    (hJ : ∀ σ τ : Equiv.Perm (Fin n), σ ≠ 1 → τ ≠ 1 → J1 G σ τ ≤ M) (hM : 0 ≤ M)
    (r s : Equiv.Perm (Fin n)) :
    |-(1 / 4 * ∑ p ∈ Finset.univ.erase s, Jint G p r s)
        + (if r = s then 0 else Tint G (r * s⁻¹))|
      ≤ Fintype.card (Equiv.Perm (Fin n)) / 4 * M := by
  have hbound : ∀ S : Finset (Equiv.Perm (Fin n)), (∀ p ∈ S, p ≠ r ∧ p ≠ s) →
      |∑ p ∈ S, Jint G p r s| ≤ Fintype.card (Equiv.Perm (Fin n)) * M := by
    intro S hS
    have h1 : ∀ p ∈ S, Jint G p r s ≤ M := fun p hp => by
      rw [Jint_eq]
      exact hJ _ _ (fun h => (hS p hp).1 (mul_inv_eq_one.1 h))
        (fun h => (hS p hp).2 (mul_inv_eq_one.1 h))
    rw [abs_of_nonneg (Finset.sum_nonneg fun p _ => by rw [Jint_eq]; exact J1_nonneg _ _ _)]
    refine (Finset.sum_le_card_nsmul S _ M h1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_le_univ) hM
  have key : ∀ S : Finset (Equiv.Perm (Fin n)), (∀ p ∈ S, p ≠ r ∧ p ≠ s) →
      |-(1 / 4 * ∑ p ∈ S, Jint G p r s)| ≤ Fintype.card (Equiv.Perm (Fin n)) / 4 * M := by
    intro S hS
    have := hbound S hS
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith
  split_ifs with h
  · subst h
    rw [add_zero]
    exact key _ fun p hp => ⟨(Finset.mem_erase.1 hp).1, (Finset.mem_erase.1 hp).1⟩
  · have hr : r ∈ Finset.univ.erase s := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
    have e : Jint G r r s = 4 * Tint G (r * s⁻¹) := by
      rw [Jint_eq, mul_inv_cancel]
      unfold J1 Tint
      simp only [Equiv.Perm.coe_one, Function.comp_id]
      ring
    have e2 : -(1 / 4 * ∑ p ∈ Finset.univ.erase s, Jint G p r s) + Tint G (r * s⁻¹)
        = -(1 / 4 * ∑ p ∈ (Finset.univ.erase s).erase r, Jint G p r s) := by
      rw [← Finset.add_sum_erase _ _ hr, e]
      ring
    rw [e2]
    exact key _ fun p hp =>
      ⟨(Finset.mem_erase.1 hp).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1⟩

/-- Cauchy-Schwarz for `L²` functions. -/
theorem norm_integral_conj_mul_le {f g : Pos n → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ‖∫ x, conj (f x) * g x‖ ≤ √(∫ x, ‖f x‖ ^ 2) * √(∫ x, ‖g x‖ ^ 2) := by
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have e : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := f) (g := g) h2
    (by rwa [e]) (by rwa [e])
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  refine h.trans (le_of_eq ?_)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]

/-- The size of `(H - E) φ_r`. -/
theorem eta_bound (hC : Equi a C) (G : Ground C a) {M : ℝ}
    (hJ : ∀ σ τ : Equiv.Perm (Fin n), σ ≠ 1 → τ ≠ 1 → J1 G σ τ ≤ M) (hM : 0 ≤ M)
    (r : Equiv.Perm (Fin n)) (w : H1Fun n) :
    ‖bform (pot C a) w (gq G r) - (E1 C a : ℂ) * H1Fun.ovl w (gq G r)‖
      ≤ √(Fintype.card (Equiv.Perm (Fin n)) * M) * √w.nSq := by
  rw [weak_gq, norm_neg]
  have hpen0 : ∀ x, 0 ≤ pen C a x ∧ pen C a x ≤ 1 / 4 := fun x => by
    unfold pen
    split_ifs <;> norm_num
  set h : Pos n → ℂ := fun x => ((pen C a (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑r⁻¹) : ℝ) : ℂ) with hh
  have hm : Measurable fun x : Pos n => pen C a (x ∘ ⇑r⁻¹) := by
    simp only [pen_perm hC]
    exact Finset.measurable_sum _ fun p _ => measurable_const.indicator (measurableSet_InN p)
  have hφ := (memLp_phi G).comp_measurePreserving (measurePreserving_comp_perm r⁻¹)
  have hmem : MemLp h 2 volume := by
    refine hφ.of_le (Complex.measurable_ofReal.comp_aemeasurable
      (hm.aemeasurable.mul hφ.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [hh]
    simp only [Complex.norm_real, norm_mul, Function.comp_apply]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (hpen0 _).1]
    linarith [(hpen0 (x ∘ ⇑r⁻¹)).2]
  have e : ∫ x, (pen C a (x ∘ ⇑r⁻¹) : ℂ) * (conj (w.ψ x) * (gq G r).ψ x)
      = ∫ x, conj (w.ψ x) * h x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [gq_psi, hh]
    push_cast
    ring
  rw [e]
  refine (norm_integral_conj_mul_le w.ψ_memLp hmem).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have hle : ∫ x, ‖h x‖ ^ 2 ≤ ∑ p ∈ Finset.univ.erase r, Jint G p r r := by
    have hi : ∀ p : Equiv.Perm (Fin n), Integrable ({y : Pos n | InN C a p y}.indicator
        fun x => G.φ (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑r⁻¹)) := fun p =>
      (integrable_phi_phi G _ _).indicator (measurableSet_InN p)
    have e2 : ∑ p ∈ Finset.univ.erase r, Jint G p r r
        = ∫ x, ∑ p ∈ Finset.univ.erase r, {y : Pos n | InN C a p y}.indicator
            (fun x => G.φ (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑r⁻¹)) x := by
      rw [integral_finsetSum _ fun p _ => hi p]
      exact Finset.sum_congr rfl fun p _ => (integral_indicator (measurableSet_InN p)).symm
    rw [e2]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_finsetSum _ fun p _ => hi p) (.of_forall fun x => ?_)
    have h1 : ‖h x‖ ^ 2 = pen C a (x ∘ ⇑r⁻¹) ^ 2 * (G.φ (x ∘ ⇑r⁻¹) * G.φ (x ∘ ⇑r⁻¹)) := by
      rw [hh]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have h2 : pen C a (x ∘ ⇑r⁻¹) ^ 2 ≤ pen C a (x ∘ ⇑r⁻¹) := by
      rw [sq]
      exact mul_le_of_le_one_left (hpen0 _).1 (by linarith [(hpen0 (x ∘ ⇑r⁻¹)).2])
    change ‖h x‖ ^ 2 ≤ _
    rw [h1]
    refine (mul_le_mul_of_nonneg_right h2
      (mul_nonneg (G.nonneg _) (G.nonneg _))).trans ?_
    rw [pen_perm hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hx : x ∈ {y : Pos n | InN C a p y}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact mul_le_of_le_one_left (mul_nonneg (G.nonneg _) (G.nonneg _)) (by norm_num)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  refine hle.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ M fun p hp => ?_).trans ?_
  · have h1 : p * r⁻¹ ≠ 1 := fun h => (Finset.mem_erase.1 hp).1 (mul_inv_eq_one.1 h)
    rw [Jint_eq]
    exact hJ _ _ h1 h1
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hM

end Results.Exchange.Cluster
