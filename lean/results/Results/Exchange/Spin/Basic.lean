import Results.Exchange.Defs

/-! Package B1: operations on scalar `H¹` functions and on states, and the two inequalities that
turn a statement about `spinEnergy` into one about `level`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.SpinSpace

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Linear combinations and relabelling in `H¹` -/

/-- A finite linear combination in `H¹`. -/
def lin (c : ι → ℂ) (g : ι → H1Fun N) : H1Fun N where
  ψ := fun x => ∑ i, c i * (g i).ψ x
  grad := fun j a x => ∑ i, c i * (g i).grad j a x
  ψ_memLp := memLp_finsetSum _ fun i _ => (g i).ψ_memLp.const_mul (c i)
  grad_memLp := fun j a => memLp_finsetSum _ fun i _ => ((g i).grad_memLp j a).const_mul (c i)
  weak := fun j a φ hφ => by
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ =>
        (StateOps.integrable_mul_of_memLp_two (g i).ψ_memLp (hφ.partialDeriv j a).1.continuous
          (hφ.partialDeriv j a).2).const_mul (c i),
      integral_finsetSum _ fun i _ =>
        (StateOps.integrable_mul_of_memLp_two ((g i).grad_memLp j a) hφ.1.continuous
          hφ.2).const_mul (c i),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, (g i).weak j a φ hφ, mul_neg]

/-- A linear relation between functions holds almost everywhere between their gradients. -/
theorem grad_rel (c : ι → ℂ) (g : ι → H1Fun N) (h : ∀ x, ∑ i, c i * (g i).ψ x = 0)
    (j : Fin N) (a : Fin 3) : ∀ᵐ x, ∑ i, c i * (g i).grad j a x = 0 := by
  have h1 : HasWeakPartial (fun _ : Pos N => (0 : ℂ)) ((lin c g).grad j a) j a := by
    have e : (lin c g).ψ = fun _ => 0 := funext h
    exact e ▸ (lin c g).weak j a
  have h2 : HasWeakPartial (fun _ : Pos N => (0 : ℂ)) (fun _ => 0) j a := fun φ _ => by simp
  exact HasWeakPartial.ae_eq h1 h2 (((lin c g).grad_memLp j a).locallyIntegrable one_le_two)
    (locallyIntegrable_const 0)

/-- `c f` in `H¹`. -/
def scale (c : ℂ) (f : H1Fun N) : H1Fun N := lin (fun _ : Unit => c) fun _ => f

/-- The values of `c f`. -/
theorem scale_ψ (c : ℂ) (f : H1Fun N) (x : Pos N) : (scale c f).ψ x = c * f.ψ x := by
  simp [scale, lin]

/-- The gradient of `c f`. -/
theorem scale_grad (c : ℂ) (f : H1Fun N) (j : Fin N) (a : Fin 3) (x : Pos N) :
    (scale c f).grad j a x = c * f.grad j a x := by
  simp [scale, lin]

/-- `‖c f‖² = |c|² ‖f‖²`. -/
theorem nSq_scale (c : ℂ) (f : H1Fun N) : (scale c f).nSq = ‖c‖ ^ 2 * f.nSq := by
  simp only [H1Fun.nSq, scale_ψ, norm_mul, mul_pow, integral_const_mul]

/-- The form of `c f`. -/
theorem sform_scale (V : Pos N → ℝ) (c : ℂ) (f : H1Fun N) :
    sform V (scale c f) = ‖c‖ ^ 2 * sform V f := by
  have h : ∀ x, V x * (‖c‖ ^ 2 * ‖f.ψ x‖ ^ 2) = ‖c‖ ^ 2 * (V x * ‖f.ψ x‖ ^ 2) := fun x => by ring
  simp only [sform, scale_ψ, scale_grad, norm_mul, mul_pow, h, integral_const_mul,
    ← Finset.mul_sum]
  ring

/-- `x ↦ f (x ∘ π)` in `H¹`. -/
def perm (f : H1Fun N) (π : Equiv.Perm (Fin N)) : H1Fun N where
  ψ := fun x => f.ψ (x ∘ π)
  grad := fun j a x => f.grad (π.symm j) a (x ∘ π)
  ψ_memLp := f.ψ_memLp.comp_measurePreserving (measurePreserving_comp_perm π)
  grad_memLp := fun _ a => (f.grad_memLp _ a).comp_measurePreserving (measurePreserving_comp_perm π)
  weak := fun _ a => HasWeakPartial.comp_perm_symm π (f.weak _ a)

/-- Relabelling does not change real integrals. -/
theorem integral_relabel (π : Equiv.Perm (Fin N)) (F : Pos N → ℝ) :
    ∫ x : Pos N, F (x ∘ π) = ∫ x, F x :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) π).symm.integral_comp' F

/-- Relabelling keeps the norm. -/
theorem nSq_perm (f : H1Fun N) (π : Equiv.Perm (Fin N)) : (perm f π).nSq = f.nSq :=
  integral_relabel π fun x => ‖f.ψ x‖ ^ 2

/-- Relabelling keeps the form, for a symmetric potential. -/
theorem sform_perm (V : Pos N → ℝ) (hV : ∀ (π : Equiv.Perm (Fin N)) x, V (x ∘ π) = V x)
    (f : H1Fun N) (π : Equiv.Perm (Fin N)) : sform V (perm f π) = sform V f := by
  have h1 : ∫ x, V x * ‖(perm f π).ψ x‖ ^ 2 = ∫ x, V x * ‖f.ψ x‖ ^ 2 := by
    rw [← integral_relabel π fun x => V x * ‖f.ψ x‖ ^ 2]
    simp only [perm, hV]
  have h2 : ∀ j a, ∫ x, ‖(perm f π).grad j a x‖ ^ 2 = ∫ x, ‖f.grad (π.symm j) a x‖ ^ 2 :=
    fun j a => integral_relabel π fun x => ‖f.grad (π.symm j) a x‖ ^ 2
  simp only [sform, h1, h2]
  rw [Equiv.sum_comp π.symm fun j => ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2]

/-! ### Sums of forms from pointwise identities -/

/-- `|u|²` is integrable for `u ∈ L²`. -/
theorem integrable_sq {u : Pos N → ℂ} (hu : MemLp u 2 volume) :
    Integrable fun x => ‖u x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu

/-- A pointwise identity between sums of squares passes to the integrals. -/
theorem sum_integral (w : Pos N → ℝ) (u : ι → Pos N → ℂ) (v : κ → Pos N → ℂ) (K : ℝ)
    (hu : ∀ i, Integrable fun x => w x * ‖u i x‖ ^ 2)
    (hv : ∀ k, Integrable fun x => w x * ‖v k x‖ ^ 2)
    (h : ∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = K * ∑ k, ‖v k x‖ ^ 2) :
    ∑ i, ∫ x, w x * ‖u i x‖ ^ 2 = K * ∑ k, ∫ x, w x * ‖v k x‖ ^ 2 := by
  rw [← integral_finsetSum _ fun i _ => hu i, ← integral_finsetSum _ fun k _ => hv k,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [← Finset.mul_sum, hx, ← Finset.mul_sum]
  ring

/-- Exchanging the order of the sums in the kinetic energy of a family. -/
theorem sum_grad_comm (Z : ι → H1Fun N) :
    ∑ i, ∑ j, ∑ a, ∫ x, ‖(Z i).grad j a x‖ ^ 2
      = ∑ j, ∑ a, ∑ i, ∫ x, ‖(Z i).grad j a x‖ ^ 2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- Norms and forms of two families with the same pointwise sums of squares. -/
theorem sum_form (V : Pos N → ℝ)
    (hint : ∀ g : H1Fun N, Integrable fun x => V x * ‖g.ψ x‖ ^ 2)
    (U : ι → H1Fun N) (W : κ → H1Fun N) (K : ℝ)
    (h0 : ∀ᵐ x, ∑ i, ‖(U i).ψ x‖ ^ 2 = K * ∑ k, ‖(W k).ψ x‖ ^ 2)
    (h1 : ∀ j a, ∀ᵐ x, ∑ i, ‖(U i).grad j a x‖ ^ 2 = K * ∑ k, ‖(W k).grad j a x‖ ^ 2) :
    ∑ i, (U i).nSq = K * ∑ k, (W k).nSq ∧ ∑ i, sform V (U i) = K * ∑ k, sform V (W k) := by
  refine ⟨?_, ?_⟩
  · have := sum_integral (fun _ => 1) (fun i => (U i).ψ) (fun k => (W k).ψ) K
      (fun i => by simpa only [one_mul] using integrable_sq (U i).ψ_memLp)
      (fun k => by simpa only [one_mul] using integrable_sq (W k).ψ_memLp) h0
    simpa only [one_mul, H1Fun.nSq] using this
  · have hp := sum_integral V (fun i => (U i).ψ) (fun k => (W k).ψ) K
      (fun i => hint _) (fun k => hint _) h0
    have hg : ∀ j a, ∑ i, ∫ x, ‖(U i).grad j a x‖ ^ 2
        = K * ∑ k, ∫ x, ‖(W k).grad j a x‖ ^ 2 := fun j a => by
      have := sum_integral (fun _ => 1) (fun i => (U i).grad j a) (fun k => (W k).grad j a) K
        (fun i => by simpa only [one_mul] using integrable_sq ((U i).grad_memLp j a))
        (fun k => by simpa only [one_mul] using integrable_sq ((W k).grad_memLp j a)) (h1 j a)
      simpa only [one_mul] using this
    have hk : ∑ i, ∑ j, ∑ a, ∫ x, ‖(U i).grad j a x‖ ^ 2
        = K * ∑ k, ∑ j, ∑ a, ∫ x, ‖(W k).grad j a x‖ ^ 2 := by
      rw [sum_grad_comm U, sum_grad_comm W]
      simp only [hg, ← Finset.mul_sum]
    simp only [sform, Finset.sum_add_distrib, ← Finset.mul_sum, hk, hp]
    ring

/-! ### States and their spin components -/

/-- A spin component of a state. -/
def comp (Φ : H1State N) (s : Spin N) : H1Fun N where
  ψ := Φ.ψ s
  grad := fun j a => Φ.grad j a s
  ψ_memLp := Φ.ψ_memLp s
  grad_memLp := fun j a => Φ.grad_memLp j a s
  weak := fun j a => Φ.weak j a s

/-- The state with the spin components `g s`. -/
def ofComp (g : Spin N → H1Fun N)
    (h : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      (g (s ∘ π)).ψ (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * (g s).ψ x) : H1State N :=
  H1State.mk' (fun s => (g s).ψ) (fun j a s => (g s).grad j a) (fun s => (g s).ψ_memLp)
    (fun j a s => (g s).grad_memLp j a) (fun j a s => (g s).weak j a) h

/-- The norm of a state is the sum of the norms of its components. -/
theorem normSq_eq (Φ : H1State N) : Φ.normSq = ∑ s, (comp Φ s).nSq := rfl

/-- The energy of a state is the sum of the forms of its components. -/
theorem energy_eq {mol : Molecule} {V : Pos N → ℝ} (hmol : ∀ x, coulomb mol N x = V x)
    (Φ : H1State N) : energy (1 / 2) 1 mol Φ = ∑ s, sform V (comp Φ s) := by
  simp only [energy, H1State.kinetic, H1State.potential, sform, comp, hmol, one_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A multiple of a state of spin `S` has spin `S`. -/
theorem hasSpin_smul {S : ℝ} {Φ : H1State N} (h : HasSpin S Φ) (c : ℂ) :
    HasSpin S (Φ.smul c) := by
  intro s x
  have h' := h s x
  simp only [spinSq, H1State.smul_ψ, ← Finset.mul_sum] at h' ⊢
  linear_combination c * h'

/-- `spinEnergy` bounds the energy of every state of spin `S`, normalised or not. -/
theorem lower {S : ℝ} {mol : Molecule} (Φ : H1State N) (h : HasSpin S Φ) :
    spinEnergy S N mol * Φ.normSq ≤ energy (1 / 2) 1 mol Φ := by
  rcases Φ.normSq_nonneg.lt_or_eq with hpos | h0
  · obtain ⟨c, hc, -⟩ := Φ.exists_smul_normSq_eq_one hpos
    have hle : spinEnergy S N mol ≤ energy (1 / 2) 1 mol (Φ.smul c) :=
      csInf_le (bddBelow_spinEnergySet S N mol) ⟨_, hasSpin_smul h c, hc, rfl⟩
    have he : energy (1 / 2) 1 mol (Φ.smul c) = ‖c‖ ^ 2 * energy (1 / 2) 1 mol Φ := by
      simp only [energy, H1State.kinetic_smul, H1State.potential_smul]
      ring
    rw [H1State.normSq_smul] at hc
    have := mul_le_mul_of_nonneg_right (hle.trans_eq he) Φ.normSq_nonneg
    calc spinEnergy S N mol * Φ.normSq
        ≤ ‖c‖ ^ 2 * energy (1 / 2) 1 mol Φ * Φ.normSq := this
      _ = (‖c‖ ^ 2 * Φ.normSq) * energy (1 / 2) 1 mol Φ := by ring
      _ = energy (1 / 2) 1 mol Φ := by rw [hc, one_mul]
  · have hz : ∀ s, ∫ x, ‖Φ.ψ s x‖ ^ 2 = 0 := fun s =>
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ => integral_nonneg fun x => sq_nonneg _).1
        h0.symm s (Finset.mem_univ s)
    have hp : Φ.potential mol = 0 := by
      refine Finset.sum_eq_zero fun s _ => integral_eq_zero_of_ae ?_
      have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
        (Φ.integrable_norm_sq s)).1 (hz s)
      filter_upwards [this] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, mul_zero]
    rw [← h0, mul_zero, energy, hp]
    have := Φ.kinetic_nonneg
    positivity

/-- The criterion for `spinEnergy = level`: the components of the states of spin `S` have the
property `P`, and every function with the property `P` has at least the energy `spinEnergy`. -/
theorem spinEnergy_eq_level {S : ℝ} {mol : Molecule} {V : Pos N → ℝ}
    (hmol : ∀ x, coulomb mol N x = V x) (P : (Pos N → ℂ) → Prop)
    (hP : ∀ (c : ℂ) (f : Pos N → ℂ), P f → P fun x => c * f x)
    (hne : (spinEnergySet S N mol).Nonempty)
    (hcomp : ∀ Φ : H1State N, HasSpin S Φ → ∀ s, P (Φ.ψ s))
    (hlow : ∀ f : H1Fun N, P f.ψ → f.nSq = 1 → spinEnergy S N mol ≤ sform V f) :
    spinEnergy S N mol = level P V := by
  have hbdd : BddBelow {e | ∃ f : H1Fun N, P f.ψ ∧ f.nSq = 1 ∧ sform V f = e} :=
    ⟨spinEnergy S N mol, by rintro _ ⟨f, h1, h2, rfl⟩; exact hlow f h1 h2⟩
  have hsc : ∀ g : H1Fun N, P g.ψ → 0 < g.nSq →
      ∃ c : ℂ, P (scale c g).ψ ∧ (scale c g).nSq = 1 ∧ ‖c‖ ^ 2 * g.nSq = 1 := by
    intro g hg hpos
    refine ⟨((√g.nSq)⁻¹ : ℝ), ?_⟩
    have hn : ‖(((√g.nSq)⁻¹ : ℝ) : ℂ)‖ ^ 2 * g.nSq = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le,
        inv_mul_cancel₀ hpos.ne']
    refine ⟨?_, by rw [nSq_scale, hn], hn⟩
    have e : (scale (((√g.nSq)⁻¹ : ℝ) : ℂ) g).ψ = fun x => (((√g.nSq)⁻¹ : ℝ) : ℂ) * g.ψ x :=
      funext (scale_ψ _ _)
    rw [e]
    exact hP _ _ hg
  have hlev : ∀ g : H1Fun N, P g.ψ → level P V * g.nSq ≤ sform V g := by
    intro g hg
    have h0 : 0 ≤ g.nSq := integral_nonneg fun x => sq_nonneg _
    rcases h0.lt_or_eq with hpos | h0
    · obtain ⟨c, h1, h2, h3⟩ := hsc g hg hpos
      have hle : level P V ≤ sform V (scale c g) := csInf_le hbdd ⟨_, h1, h2, rfl⟩
      rw [sform_scale] at hle
      calc level P V * g.nSq ≤ ‖c‖ ^ 2 * sform V g * g.nSq :=
            mul_le_mul_of_nonneg_right hle hpos.le
        _ = (‖c‖ ^ 2 * g.nSq) * sform V g := by ring
        _ = sform V g := by rw [h3, one_mul]
    · have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
        (integrable_sq g.ψ_memLp)).1 h0.symm
      have hp : ∫ x, V x * ‖g.ψ x‖ ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        rw [hx, mul_zero]
      rw [← h0, mul_zero, sform, hp, add_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  apply le_antisymm
  · obtain ⟨e, Φ, hS, h1, -⟩ := hne
    have hex : ∃ s, 0 < (comp Φ s).nSq := by
      by_contra h
      have : Φ.normSq ≤ 0 := by
        rw [normSq_eq]
        exact Finset.sum_nonpos fun s _ => not_lt.1 fun hs => h ⟨s, hs⟩
      linarith
    obtain ⟨s, hs⟩ := hex
    obtain ⟨c, h2, h3, -⟩ := hsc (comp Φ s) (hcomp Φ hS s) hs
    refine le_csInf (s := {e | ∃ f : H1Fun N, P f.ψ ∧ f.nSq = 1 ∧ sform V f = e})
      ⟨_, _, h2, h3, rfl⟩ ?_
    rintro _ ⟨f, h4, h5, rfl⟩
    exact hlow f h4 h5
  · refine le_csInf hne ?_
    rintro _ ⟨Φ, hS, h1, rfl⟩
    rw [energy_eq hmol]
    calc level P V = ∑ s, level P V * (comp Φ s).nSq := by
          rw [← Finset.mul_sum, ← normSq_eq, h1, mul_one]
      _ ≤ ∑ s, sform V (comp Φ s) :=
          Finset.sum_le_sum fun s _ => hlev _ (hcomp Φ hS s)

end Results.Exchange.SpinSpace
