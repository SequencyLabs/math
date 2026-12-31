import Results.Exchange.Localise.Trial

/-! Package B4 of `notes/B/PLAN.md`: localisation and the gap (Lemma 1). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange

open Loc

variable {n : ℕ}

/-- `k ≥ 2` electrons at one nucleus have energy at least `-k/3`; no symmetry is assumed. -/
theorem cluster_energy {k : ℕ} (hk : 2 ≤ k) (c : E3) (f : H1Fun k) :
    -(k / 3) * f.nSq ≤ sform (labPot (fun _ => {c}) (allPairs k) 0) f := by
  have h := cluster_ge f c Finset.univ (by simpa using hk)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans_eq ?_
  have hA : ∀ j : Fin k, Integrable fun x : Pos k => 1 / ‖x j - c‖ * ‖f.ψ x‖ ^ 2 := fun j =>
    (ScalarSpace.isWeight_attraction j c).integrable f
  have hR : ∀ p : Fin k × Fin k,
      Integrable fun x : Pos k => 1 / ‖x p.1 - x p.2‖ * ‖f.ψ x‖ ^ 2 := fun p =>
    (ScalarSpace.isWeight_repulsion p.1 p.2).integrable f
  have i1 : Integrable fun x : Pos k => ∑ j, 1 / ‖x j - c‖ * ‖f.ψ x‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => hA j
  have i2 : Integrable fun x : Pos k => ∑ p ∈ allPairs k, 1 / ‖x p.1 - x p.2‖ * ‖f.ψ x‖ ^ 2 :=
    integrable_finsetSum _ fun p _ => hR p
  have i3 : Integrable fun x : Pos k => -(∑ j, 1 / ‖x j - c‖ * ‖f.ψ x‖ ^ 2) := i1.neg
  have e : (fun x => labPot (fun _ => {c}) (allPairs k) 0 x * ‖f.ψ x‖ ^ 2) = fun x =>
      -(∑ j, 1 / ‖x j - c‖ * ‖f.ψ x‖ ^ 2)
        + ∑ p ∈ allPairs k, 1 / ‖x p.1 - x p.2‖ * ‖f.ψ x‖ ^ 2 := by
    funext x
    simp only [labPot, Finset.sum_singleton, add_zero, add_mul, neg_mul, Finset.sum_mul]
  have hp : ∑ p ∈ allPairs k, rep f p.1 p.2
      = ∑ j, ∑ l with j < l, rep f j l := by
    simp only [allPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have hk' : ∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2 = ∑ j, ScalarSpace.kinOf f j := rfl
  have hp' : ∑ p ∈ allPairs k, ∫ x : Pos k, 1 / ‖x p.1 - x p.2‖ * ‖f.ψ x‖ ^ 2
      = ∑ p ∈ allPairs k, rep f p.1 p.2 := rfl
  rw [sform, e, integral_add i3 i2, integral_neg, integral_finsetSum _ fun j _ => hA j,
    integral_finsetSum _ fun p _ => hR p, hp', hp, hk']
  simp only [one, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- A pair of electrons at one nucleus has energy at least `-2/3`. -/
theorem pair_energy (c : E3) (f : H1Fun 2) :
    -(2 / 3) * f.nSq ≤ sform (labPot (fun _ => {c}) (allPairs 2) 0) f :=
  pair_at c f

/-- Lemma 1. -/
theorem form_gap (hn : n = 2 ∨ n = 3) : ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    |E1 C a + n / 2| ≤ A * a ^ (-(4 / 3) : ℝ) ∧
    (∀ f : H1Fun n, (E1 C a + 1 / 5) * f.nSq
      ≤ sform (pot1 C a) f + A * ‖∫ x, (Uprod C x : ℂ) * f.ψ x‖ ^ 2) ∧
    ∀ f : H1Fun n, (E1 C a + 1 / 5) * f.nSq ≤ sform (pot C a) f
      + A * ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod C (x ∘ q) : ℂ) * f.ψ x‖ ^ 2 := by
  obtain ⟨A₀, hA, hpart⟩ := exists_part
  refine ⟨45 + 3 * A₀, ?_⟩
  filter_upwards [eventually_big (20 * (45 + 3 * A₀ + 207 + 2 * A₀))] with a ha C hC
  obtain ⟨b, hB, hbB, hpow⟩ := ha
  have hb : 0 < b := by linarith [hB.b_ge]
  have hb1 : 1 ≤ b := by linarith [hB.b_ge]
  have hbb : b ≤ b ^ 2 := le_self_pow₀ hb1 two_ne_zero
  obtain ⟨χ, h⟩ := hpart n C b hb fun i l hil => by
    rw [hC i l hil]
    linarith [hB.ab]
  have hlow : ∀ f : H1Fun n, (-(n / 2) - (45 + 2 * A₀) / b ^ 2) * f.nSq ≤ sform (pot1 C a) f :=
    fun f => form_low hn h hA.le hC hB f
  obtain ⟨v, hv1, hv2⟩ := trial hn h hA.le hC hB
  set S : Set ℝ := {e | ∃ f : H1Fun n, True ∧ f.nSq = 1 ∧ sform (pot1 C a) f = e} with hS
  have hE : E1 C a = sInf S := rfl
  have hmem : sform (pot1 C a) v ∈ S := ⟨v, trivial, hv1, rfl⟩
  have hSlow : ∀ e ∈ S, -(n / 2) - (45 + 2 * A₀) / b ^ 2 ≤ e := by
    rintro e ⟨f, -, h1, rfl⟩
    have h2 := hlow f
    rwa [h1, mul_one] at h2
  have hup : E1 C a ≤ -(n / 2) + (45 + 3 * A₀) / b ^ 2 := by
    rw [hE]
    exact (csInf_le ⟨_, hSlow⟩ hmem).trans hv2
  have hdown : -(n / 2) - (45 + 2 * A₀) / b ^ 2 ≤ E1 C a := by
    rw [hE]
    exact le_csInf ⟨_, hmem⟩ hSlow
  have hmono : (45 + 2 * A₀) / b ^ 2 ≤ (45 + 3 * A₀) / b ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)
  have hgap : ∀ K : ℝ, 0 ≤ K → K ≤ 207 + 2 * A₀ →
      E1 C a + 1 / 5 ≤ -(n / 2) + 1 / 4 - K / b := by
    intro K _ hK
    have h1 : (45 + 3 * A₀) / b ^ 2 ≤ (45 + 3 * A₀) / b :=
      div_le_div_of_nonneg_left (by positivity) hb hbb
    have h2 : (45 + 3 * A₀) / b + K / b ≤ 1 / 20 := by
      rw [← add_div, div_le_iff₀ hb]
      linarith
    linarith
  refine ⟨?_, fun f => ?_, fun f => ?_⟩
  · rw [hpow, mul_one_div, abs_le]
    constructor <;> linarith
  · have h1 := form_gap1 hn h hA.le hC hB f
    have h2 := mul_le_mul_of_nonneg_right (hgap (72 + 2 * A₀) (by linarith) (by linarith))
      (ScalarSpace.nSq_nonneg f)
    have h3 : 3 / 4 * ‖∫ x, (Uprod C x : ℂ) * f.ψ x‖ ^ 2
        ≤ (45 + 3 * A₀) * ‖∫ x, (Uprod C x : ℂ) * f.ψ x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · have h1 := form_gap0 hn h hA.le hC hB f
    have h2 := mul_le_mul_of_nonneg_right (hgap (207 + 2 * A₀) (by linarith) le_rfl)
      (ScalarSpace.nSq_nonneg f)
    have hsum : ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod C (x ∘ q) : ℂ) * f.ψ x‖ ^ 2
        = ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2 := by
      have e : ∀ (q : Equiv.Perm (Fin n)) (x : Pos n),
          Uprod C (x ∘ q) = Uprod (C ∘ q.symm) x := fun q x => by
        unfold Uprod
        rw [← Equiv.prod_comp q.symm fun i => hyd ((x ∘ q) i - C i)]
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
      simp only [e]
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
        fun q : Equiv.Perm (Fin n) => ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2
    have h3 : 3 / 4 * ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2
        ≤ (45 + 3 * A₀) * ∑ q : Equiv.Perm (Fin n), ‖∫ x, (Uprod (C ∘ q) x : ℂ) * f.ψ x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsum]
    linarith

/-- The trial energy of `U`, a by-product of the proof of `form_gap`. -/
theorem trial_energy {n : ℕ} (hn : n = 2 ∨ n = 3) : ∃ A : ℝ, ∀ᶠ a in atTop,
    ∀ C : Fin n → E3, Equi a C → ∃ f : H1Fun n, (∀ x, f.ψ x = Uprod C x) ∧ f.nSq = 1 ∧
      sform (pot1 C a) f ≤ -(n / 2) + A * a ^ (-(4 / 3) : ℝ) := by
  obtain ⟨A₀, hA, hpart⟩ := exists_part
  obtain ⟨K₀, hK₀⟩ := (ScalarSpace.isWeight_repul (allPairs n)).bound
  set K := max K₀ 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hrep : ∀ g : H1Fun n, ∫ x, ScalarSpace.repul (allPairs n) x * ‖g.ψ x‖ ^ 2
      ≤ K * (g.nSq + ScalarSpace.kin g) := fun g =>
    (hK₀ g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (ScalarSpace.nSq_nonneg g) (ScalarSpace.kin_nonneg g)))
  refine ⟨81 + K * (252 + 6 * A₀), ?_⟩
  filter_upwards [eventually_big 0] with a ha C hC
  obtain ⟨b, hB, -, hpow⟩ := ha
  have hb : 0 < b := by linarith [hB.b_ge]
  obtain ⟨χ, h⟩ := hpart n C b hb fun i l hil => by
    rw [hC i l hil]
    linarith [hB.ab]
  obtain ⟨u, huψ, hun, huw, -⟩ := atoms hn C
  refine ⟨u, huψ, hun, ?_⟩
  rw [hpow, mul_one_div]
  exact U_energy hn h hA.le hC hB hK hrep u huψ hun huw

end Results.Exchange
