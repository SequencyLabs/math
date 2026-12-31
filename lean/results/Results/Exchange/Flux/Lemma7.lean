import Results.Exchange.Flux.Identity

/-! Package B19: proof of Lemma 7. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ResponseProps
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Flux

variable {n : ℕ}

/-- A bounded continuous function times a product of two `L²` functions is integrable. -/
theorem integrable_bdd3 {m f g : Pos n → ℝ} (hm : Continuous m) (hb : ∃ M, ∀ x, |m x| ≤ M)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable fun x => m x * (f x * g x) := by
  obtain ⟨M, hM⟩ := hb
  exact (hf.integrable_mul hg).bdd_mul (c := M) hm.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

variable {C : Fin n → E3} {a : ℝ}

/-- Lemma 7, an exact identity. -/
theorem flux_identity (ha : 8 < a) (hC : Equi a C) (G : Ground C a)
    {p q : Fin n} (hpq : p ≠ q) {ζ : ℝ → ℝ} (hζ : IsStep ζ) :
    tex C a G.φ p q = ∫ x, (deriv (deriv ζ) (slab C a p q x) * G.φ x
      + deriv ζ (slab C a p q x) * Dgr G p q x) * G.φ (x ∘ Equiv.swap p q) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨b0, b1, b2⟩ := step_bounds hζ
  have hζ1 : ContDiff ℝ 1 ζ := hζ.1.of_le (by norm_cast)
  have hd : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 hζ.1).2
  have hd1 : ContDiff ℝ 1 (deriv ζ) := hd.of_le (by norm_cast)
  have hZ : IsC1Mult fun x : Pos n => ζ (slab C a p q x) := isC1Mult_slab C a p q hζ1 b0 b1
  have hZ1 : IsC1Mult fun x : Pos n => deriv ζ (slab C a p q x) := isC1Mult_slab C a p q hd1 b1 b2
  have hZ2c : Continuous fun x : Pos n => deriv (deriv ζ) (slab C a p q x) := by
    have h : Continuous fun x : Pos n => slab C a p q x := by
      simp only [← slabL_apply]
      exact (slabL C a p q).continuous
    exact (contDiff_infty_iff_deriv.1 hd).2.continuous.comp h
  have hZ2b : ∃ M, ∀ x : Pos n, |deriv (deriv ζ) (slab C a p q x)| ≤ M :=
    b2.imp fun _ h x => h _
  set σ := Equiv.swap p q with hσdef
  have hσ : ∀ i, σ (σ i) = i := fun i => Equiv.swap_apply_self p q i
  have hsymm : σ.symm = σ := Equiv.symm_swap p q
  have hxx : ∀ x : Pos n, (x ∘ σ) ∘ σ = x := fun x => funext fun i => by simp [hσ]
  have mp := measurePreserving_comp_perm (N := n) σ
  -- the functions
  have hφ := memLp_phi G
  have hφσ : MemLp (fun x => G.φ (x ∘ σ)) 2 volume := hφ.comp_measurePreserving mp
  have hdφ := memLp_dphi G
  have hdφσ : ∀ j b, MemLp (fun x => G.dφ (σ j) b (x ∘ σ)) 2 volume := fun j b =>
    (hdφ (σ j) b).comp_measurePreserving mp
  -- the two test functions
  have vAψ : ∀ x, (mulC1 hZ (permH σ G.u)).ψ x
      = ((ζ (slab C a p q x) * G.φ (x ∘ σ) : ℝ) : ℂ) := fun x => by
    simp [mulC1, permH, G.u_eq]
  have vAg : ∀ j b x, (mulC1 hZ (permH σ G.u)).grad j b x
      = ((ζ (slab C a p q x) * G.dφ (σ j) b (x ∘ σ)
        + deriv ζ (slab C a p q x) * sd C a p q j b * G.φ (x ∘ σ) : ℝ) : ℂ) := fun j b x => by
    simp [mulC1, permH, G.u_eq, G.grad_eq, hsymm, rd_slab C a p q hζ1]
  have vBψ : ∀ x, (permH σ (mulC1 hZ G.u)).ψ x
      = ((ζ (slab C a p q (x ∘ σ)) * G.φ (x ∘ σ) : ℝ) : ℂ) := fun x => by
    simp [mulC1, permH, G.u_eq]
  have vBg : ∀ j b x, (permH σ (mulC1 hZ G.u)).grad j b x
      = ((ζ (slab C a p q (x ∘ σ)) * G.dφ (σ j) b (x ∘ σ)
        + deriv ζ (slab C a p q (x ∘ σ)) * sd C a p q (σ j) b * G.φ (x ∘ σ) : ℝ) : ℂ) :=
      fun j b x => by
    simp [mulC1, permH, G.u_eq, G.grad_eq, hsymm, rd_slab C a p q hζ1]
  have eA := real_eq G _ vAψ vAg
  have eB := real_eq G _ vBψ vBg
  -- the integrals
  set I1 : Fin n → Fin 3 → ℝ := fun j b =>
    ∫ x, ζ (slab C a p q x) * (G.dφ (σ j) b (x ∘ σ) * G.dφ j b x) with hI1
  set J : Fin n → Fin 3 → ℝ := fun j b =>
    ∫ x, deriv ζ (slab C a p q x) * (G.φ (x ∘ σ) * G.dφ j b x) with hJ
  set K : Fin n → Fin 3 → ℝ := fun j b =>
    ∫ x, deriv ζ (slab C a p q x) * (G.φ x * G.dφ (σ j) b (x ∘ σ)) with hK
  set M : ℝ := ∫ x, deriv (deriv ζ) (slab C a p q x) * (G.φ x * G.φ (x ∘ σ)) with hM
  have i1 : ∀ j b, Integrable fun x =>
      ζ (slab C a p q x) * (G.dφ (σ j) b (x ∘ σ) * G.dφ j b x) := fun j b =>
    integrable_bdd3 hZ.smooth.continuous hZ.bdd (hdφσ j b) (hdφ j b)
  have iJ : ∀ j b, Integrable fun x =>
      deriv ζ (slab C a p q x) * (G.φ (x ∘ σ) * G.dφ j b x) := fun j b =>
    integrable_bdd3 hZ1.smooth.continuous hZ1.bdd hφσ (hdφ j b)
  have iK : ∀ j b, Integrable fun x =>
      deriv ζ (slab C a p q x) * (G.φ x * G.dφ (σ j) b (x ∘ σ)) := fun j b =>
    integrable_bdd3 hZ1.smooth.continuous hZ1.bdd hφ (hdφσ j b)
  have iM : Integrable fun x => deriv (deriv ζ) (slab C a p q x) * (G.φ x * G.φ (x ∘ σ)) :=
    integrable_bdd3 hZ2c hZ2b hφ hφσ
  have gA : ∀ j b, ∫ x, (ζ (slab C a p q x) * G.dφ (σ j) b (x ∘ σ)
        + deriv ζ (slab C a p q x) * sd C a p q j b * G.φ (x ∘ σ)) * G.dφ j b x
      = I1 j b + sd C a p q j b * J j b := fun j b => by
    simp only [hI1, hJ]
    rw [← integral_const_mul, ← integral_add (i1 j b) ((iJ j b).const_mul _)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have gB : ∀ b, ∑ j, ∫ x, (ζ (slab C a p q (x ∘ σ)) * G.dφ (σ j) b (x ∘ σ)
        + deriv ζ (slab C a p q (x ∘ σ)) * sd C a p q (σ j) b * G.φ (x ∘ σ)) * G.dφ j b x
      = ∑ j, (I1 j b + sd C a p q j b * K j b) := fun b => by
    rw [← Equiv.sum_comp σ fun j => I1 j b + sd C a p q j b * K j b]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_perm σ]
    simp only [hxx, hI1, hK, hσ]
    have h1 : Integrable fun x => ζ (slab C a p q x) * (G.dφ (σ j) b x * G.dφ j b (x ∘ σ)) := by
      have h := hdφσ (σ j) b
      simp only [hσ] at h
      exact integrable_bdd3 hZ.smooth.continuous hZ.bdd (hdφ (σ j) b) h
    have h2 := iK (σ j) b
    simp only [hσ] at h2
    rw [← integral_const_mul, ← integral_add _ (h2.const_mul _)]
    · exact integral_congr_ae (.of_forall fun x => by ring)
    · refine h1.congr (.of_forall fun x => ?_)
      ring
  -- integration by parts
  have parts : ∀ j b, K j b = -(J j b + sd C a p q j b * M) := fun j b => by
    have h := F5.integral_mul_grad (mulC1 hZ1 G.u) (permH σ G.u) j b
    have e1 : ∀ x, (permH σ G.u).grad j b x * (mulC1 hZ1 G.u).ψ x
        = ((deriv ζ (slab C a p q x) * (G.φ x * G.dφ (σ j) b (x ∘ σ)) : ℝ) : ℂ) := fun x => by
      simp [mulC1, permH, G.u_eq, G.grad_eq, hsymm]
      ring
    have e2 : ∀ x, (permH σ G.u).ψ x * (mulC1 hZ1 G.u).grad j b x
        = ((deriv ζ (slab C a p q x) * (G.φ (x ∘ σ) * G.dφ j b x)
          + sd C a p q j b * (deriv (deriv ζ) (slab C a p q x) * (G.φ x * G.φ (x ∘ σ))) : ℝ) : ℂ) :=
        fun x => by
      simp [mulC1, permH, G.u_eq, G.grad_eq, rd_slab C a p q hd1]
      ring
    simp only [e1, e2, integral_complex_ofReal] at h
    rw [integral_add (iJ j b) (iM.const_mul _), integral_const_mul] at h
    exact_mod_cast h
  -- the difference of the two potentials
  have iA := integrable_pot1_mul G _ vAψ
  have iB : Integrable fun x => pot1 C a (x ∘ σ)
      * (ζ (slab C a p q x) * G.φ x * G.φ (x ∘ σ)) := by
    have h := mp.integrable_comp_of_integrable (integrable_pot1_mul G _ vBψ)
    refine h.congr (.of_forall fun x => ?_)
    simp only [Function.comp_apply, hxx]
  have cB : ∫ x, pot1 C a x * (ζ (slab C a p q (x ∘ σ)) * G.φ (x ∘ σ) * G.φ x)
      = ∫ x, pot1 C a (x ∘ σ) * (ζ (slab C a p q x) * G.φ x * G.φ (x ∘ σ)) := by
    rw [← integral_perm σ]
    simp only [hxx]
  have cE : ∫ x, ζ (slab C a p q (x ∘ σ)) * G.φ (x ∘ σ) * G.φ x
      = ∫ x, ζ (slab C a p q x) * G.φ (x ∘ σ) * G.φ x := by
    rw [← integral_perm σ]
    simp only [hxx]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have dV : (∫ x, pot1 C a x * (ζ (slab C a p q x) * G.φ (x ∘ σ) * G.φ x))
      - ∫ x, pot1 C a (x ∘ σ) * (ζ (slab C a p q x) * G.φ x * G.φ (x ∘ σ))
      = -tex C a G.φ p q := by
    have hN : MeasurableSet {x : Pos n | InN C a 1 x} := by
      have e : {x : Pos n | InN C a 1 x} = ⋂ i, {x : Pos n | ‖x i - C i‖ < a / 8} := by
        ext x
        simp [InN]
      rw [e]
      exact .iInter fun i => measurableSet_lt
        ((measurable_pi_apply i).sub measurable_const).norm measurable_const
    rw [← integral_sub iA iB, tex, ← integral_const_mul, ← integral_indicator hN, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hp := pen_diff (C := C) ha0 hC hpq x
    have hs := slab_InN ha hC hpq x
    rw [← hσdef] at hp hs
    have hpot : pot1 C a x - pot1 C a (x ∘ σ) = pen C a x - pen C a (x ∘ σ) := by
      simp only [pot1, pot_perm C a σ hσ]
      ring
    have key : (pot1 C a x - pot1 C a (x ∘ σ)) * ζ (slab C a p q x)
        = -({x : Pos n | InN C a 1 x}.indicator (fun _ => (1 / 4 : ℝ)) x) := by
      classical
      rw [hpot, hp, Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      by_cases h1 : InN C a 1 x
      · have h2 : ¬InN C a σ x := fun h2 => by
          have := (hs.1 h1).trans (hs.2 h2)
          norm_num at this
        rw [ite_eq_right h2, ite_eq_left h1, hζ.2.2 _ (hs.1 h1)]
        ring
      · by_cases h2 : InN C a σ x
        · rw [hζ.2.1 _ (hs.2 h2), ite_eq_right h1]
          ring
        · rw [ite_eq_right h2, ite_eq_right h1]
          ring
    beta_reduce
    by_cases h : x ∈ {x : Pos n | InN C a 1 x}
    · rw [Set.indicator_of_mem h] at key ⊢
      linear_combination (G.φ x * G.φ (x ∘ σ)) * key
    · rw [Set.indicator_of_notMem h] at key ⊢
      linear_combination (G.φ x * G.φ (x ∘ σ)) * key
  -- assembly
  simp only [gA] at eA
  have sB : ∑ j, ∑ b, ∫ x, (ζ (slab C a p q (x ∘ σ)) * G.dφ (σ j) b (x ∘ σ)
        + deriv ζ (slab C a p q (x ∘ σ)) * sd C a p q (σ j) b * G.φ (x ∘ σ)) * G.dφ j b x
      = ∑ j, ∑ b, (I1 j b + sd C a p q j b * K j b) := by
    rw [Finset.sum_comm]
    simp only [gB]
    rw [Finset.sum_comm]
  rw [sB, cB, cE] at eB
  have sK : ∑ j, ∑ b, (I1 j b + sd C a p q j b * K j b)
      = (∑ j, ∑ b, (I1 j b + sd C a p q j b * J j b)) - 2 * (∑ j, ∑ b, sd C a p q j b * J j b)
        - (∑ j, ∑ b, sd C a p q j b * sd C a p q j b) * M := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by rw [parts]; ring
  rw [sK, sum_sd_sq ha0 hC hpq] at eB
  have htex : tex C a G.φ p q = (∑ j, ∑ b, sd C a p q j b * J j b) + M := by
    linear_combination dV - eA + eB
  have sJ : ∑ j, ∑ b, sd C a p q j b * J j b
      = ∫ x, deriv ζ (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ) := by
    have h : ∀ x, deriv ζ (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ)
        = ∑ j, ∑ b, sd C a p q j b
          * (deriv ζ (slab C a p q x) * (G.φ (x ∘ σ) * G.dφ j b x)) := fun x => by
      rw [Dgr, ← sum_sd C a p q fun j b => G.dφ j b x]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [h]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => (iJ j b).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun b _ => (iJ j b).const_mul _]
    exact Finset.sum_congr rfl fun b _ => (integral_const_mul _ _).symm
  have iD : Integrable fun x => deriv ζ (slab C a p q x) * Dgr G p q x * G.φ (x ∘ σ) := by
    have h : MemLp (fun x => Dgr G p q x) 2 volume := by
      unfold Dgr
      exact memLp_finsetSum _ fun b _ => ((hdφ q b).sub (hdφ p b)).const_mul _
    refine (integrable_bdd3 hZ1.smooth.continuous hZ1.bdd h hφσ).congr (.of_forall fun x => ?_)
    ring
  have iM' : Integrable fun x => deriv (deriv ζ) (slab C a p q x) * G.φ x * G.φ (x ∘ σ) :=
    iM.congr (.of_forall fun x => by ring)
  have hMM : M = ∫ x, deriv (deriv ζ) (slab C a p q x) * G.φ x * G.φ (x ∘ σ) :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [htex, sJ, hMM, add_comm, ← integral_add iM' iD]
  exact integral_congr_ae (.of_forall fun x => by ring)

end Results.Exchange.Flux
