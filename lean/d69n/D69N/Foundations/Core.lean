/-
D69N formalization, foundations: smooth compactly supported antisymmetric wavefunctions are dense
in the energy norm, and the ground state energy is the infimum over them (bridge `B1`).
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Foundations.BoundedBelow
public import D69N.Foundations.Cutoff
public import D69N.Foundations.Mollify
public import D69N.Foundations.Slater

/-!
# The energy is the infimum over smooth compactly supported wavefunctions

`groundEnergy κ g N mol` is the infimum of the energy over the normalized elements of the form
domain `H1State N`, which are described by weak derivatives.  This file proves that the infimum
does not change when only antisymmetric wavefunctions with `C_c^∞` components and their classical
derivatives are allowed (`groundEnergy_eq_sInf_core`, for `κ > 0` and `g ≥ 0`).

## Method

* **Continuity of the energy.**  If `Φ_n → Φ` and `∂_{j,a}Φ_n → ∂_{j,a}Φ` in `L²` for every spin
  configuration, then `⟨Φ_n, Φ_n⟩ → ⟨Φ, Φ⟩` (`Core.tendsto_normSq`) and all energies converge
  (`Core.tendsto_energy`).  For the attractions and repulsions this is Minkowski's inequality in
  the weighted `L²` spaces together with the Coulomb uncertainty inequality
  `⟨1/|x_j − y|⟩ ≤ ‖D‖ ‖∇_j D‖`, applied to the differences `D_n = Φ_n − Φ`.
* **Density.**  Given `Φ`, multiply by the cutoff `χ_n` (which is `1` where all `|x_j| ≤ n + 1`)
  and mollify: `ψ_n = ρ_{m(n)} ⋆ (χ_n Φ)`.  The classical gradient of `ψ_n` is
  `ρ_{m(n)} ⋆ (χ_n ∇Φ + (∇χ_n) Φ)`.  Both converge in `L²` when `m(n)` is chosen large enough
  (`exists_core_approx`).  Cutoff and mollification commute with permutations of the electrons, so
  `ψ_n` is antisymmetric.
* **The bridge.**  The Rayleigh quotients of the `ψ_n` are energies of normalized `C_c^∞` states
  (`energy_div_normSq_mem_coreEnergySet`) and converge to the energy of `Φ` if `⟨Φ, Φ⟩ = 1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

/-! ## The core energies -/

/-- Energies of normalised antisymmetric wavefunctions with `C_c^∞` components. -/
def coreEnergySet (κ g : ℝ) (N : ℕ) (mol : Molecule) : Set ℝ :=
  {e | ∃ (ψ : Wavefn N) (hψ : ∀ s, IsTestFunction (ψ s))
      (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x),
      (H1State.ofTestFunction ψ hψ hanti).normSq = 1 ∧
        energy κ g mol (H1State.ofTestFunction ψ hψ hanti) = e}

/-- For every electron number there is a normalised antisymmetric `C_c^∞` wavefunction (a Slater
determinant of bump functions), so `coreEnergySet` is not empty. -/
theorem coreEnergySet_nonempty (κ g : ℝ) (N : ℕ) (mol : Molecule) :
    (coreEnergySet κ g N mol).Nonempty := by
  obtain ⟨ψ, hψ, hanti, h⟩ := exists_testFunction_state N
  exact ⟨_, ψ, hψ, hanti, h, rfl⟩

/-- The `C_c^∞` wavefunctions are elements of the form domain. -/
theorem coreEnergySet_subset_energySet (κ g : ℝ) (N : ℕ) (mol : Molecule) :
    coreEnergySet κ g N mol ⊆ energySet κ g N mol := by
  rintro e ⟨ψ, hψ, hanti, h, he⟩
  exact ⟨_, h, he⟩

/-- Rayleigh quotient: an antisymmetric `C_c^∞` wavefunction `ψ` of positive norm gives the element
`⟨ψ, H ψ⟩ / ⟨ψ, ψ⟩` of the core energy set. -/
theorem energy_div_normSq_mem_coreEnergySet (κ g : ℝ) {N : ℕ} (mol : Molecule) (ψ : Wavefn N)
    (hψ : ∀ s, IsTestFunction (ψ s))
    (hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x)
    (h : 0 < (H1State.ofTestFunction ψ hψ hanti).normSq) :
    energy κ g mol (H1State.ofTestFunction ψ hψ hanti)
      / (H1State.ofTestFunction ψ hψ hanti).normSq ∈ coreEnergySet κ g N mol := by
  obtain ⟨c, h1, he⟩ := (H1State.ofTestFunction ψ hψ hanti).exists_smul_normSq_eq_one h
  have hψ' : ∀ s, IsTestFunction fun x => c * ψ s x := fun s =>
    ⟨contDiff_const.mul (hψ s).1, (hψ s).2.mul_left⟩
  have hanti' : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      c * ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * (c * ψ s x) := fun π s x => by
    rw [hanti π s x, mul_left_comm]
  have hcongr : ∀ s, (H1State.ofTestFunction (fun s x => c * ψ s x) hψ' hanti').ψ s
      =ᵐ[volume] ((H1State.ofTestFunction ψ hψ hanti).smul c).ψ s := fun s => ae_eq_refl _
  exact ⟨fun s x => c * ψ s x, hψ', hanti', (H1State.normSq_congr hcongr).trans h1,
    (energy_congr κ g mol hcongr).trans (he κ g mol)⟩

/-! ## Continuity of the energy in the energy norm -/

namespace Core

variable {N : ℕ}

/-- If `√a_n` and `√A` differ by at most `√d_n` and `d_n → 0`, then `a_n → A` (`a_n, A ≥ 0`). -/
theorem tendsto_of_sqrt_le {a d : ℕ → ℝ} {A : ℝ} (ha : ∀ n, 0 ≤ a n) (hA : 0 ≤ A)
    (h1 : ∀ n, Real.sqrt (a n) ≤ Real.sqrt A + Real.sqrt (d n))
    (h2 : ∀ n, Real.sqrt A ≤ Real.sqrt (a n) + Real.sqrt (d n))
    (hd : Filter.Tendsto d Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds A) := by
  have hd' : Filter.Tendsto (fun n => Real.sqrt (d n)) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hd.sqrt
  have hs : Filter.Tendsto (fun n => Real.sqrt (a n)) Filter.atTop (nhds (Real.sqrt A)) := by
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd')
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h1 n, h2 n]
  simpa only [Real.sq_sqrt (ha _), Real.sq_sqrt hA] using hs.pow 2

/-- `Φ − Ψ` as a state. -/
noncomputable def sub (Φ Ψ : H1State N) : H1State N := Φ.add (Ψ.smul (-1))

/-- The wavefunction of `Φ − Ψ`. -/
theorem sub_ψ (Φ Ψ : H1State N) (s : Spin N) (x : Pos N) :
    (sub Φ Ψ).ψ s x = Φ.ψ s x - Ψ.ψ s x := by
  rw [sub, H1State.add_ψ, H1State.smul_ψ, neg_one_mul, sub_eq_add_neg]

/-- The weak gradient of `Φ − Ψ`. -/
theorem sub_grad (Φ Ψ : H1State N) (j : Fin N) (a : Fin 3) (s : Spin N) (x : Pos N) :
    (sub Φ Ψ).grad j a s x = Φ.grad j a s x - Ψ.grad j a s x := by
  rw [sub, H1State.add_grad, H1State.smul_grad, neg_one_mul, sub_eq_add_neg]

/-- The attraction integrals do not see the order of a difference. -/
theorem attraction_sub_comm (Φ Ψ : H1State N) (j : Fin N) (y : E3) :
    (sub Φ Ψ).attraction j y = (sub Ψ Φ).attraction j y := by
  simp only [H1State.attraction, sub_ψ, norm_sub_rev]

/-- The repulsion integrals do not see the order of a difference. -/
theorem repulsion_sub_comm (Φ Ψ : H1State N) (j k : Fin N) :
    (sub Φ Ψ).repulsion j k = (sub Ψ Φ).repulsion j k := by
  simp only [H1State.repulsion, sub_ψ, norm_sub_rev]

/-- `⟨1/|x_j − y|⟩_Φ^{1/2} ≤ ⟨1/|x_j − y|⟩_Ψ^{1/2} + ⟨1/|x_j − y|⟩_{Φ−Ψ}^{1/2}`. -/
theorem sqrt_attraction_le (Φ Ψ : H1State N) (j : Fin N) (y : E3) :
    Real.sqrt (Φ.attraction j y)
      ≤ Real.sqrt (Ψ.attraction j y) + Real.sqrt ((sub Φ Ψ).attraction j y) := by
  have h : Φ.attraction j y = (Ψ.add (sub Φ Ψ)).attraction j y := by
    simp only [H1State.attraction, H1State.add_ψ, sub_ψ, add_sub_cancel]
  rw [h]
  exact H1State.sqrt_attraction_add_le _ _ j y

/-- `⟨1/|x_j − x_k|⟩_Φ^{1/2} ≤ ⟨1/|x_j − x_k|⟩_Ψ^{1/2} + ⟨1/|x_j − x_k|⟩_{Φ−Ψ}^{1/2}`. -/
theorem sqrt_repulsion_le (Φ Ψ : H1State N) (j k : Fin N) :
    Real.sqrt (Φ.repulsion j k)
      ≤ Real.sqrt (Ψ.repulsion j k) + Real.sqrt ((sub Φ Ψ).repulsion j k) := by
  have h : Φ.repulsion j k = (Ψ.add (sub Φ Ψ)).repulsion j k := by
    simp only [H1State.repulsion, H1State.add_ψ, sub_ψ, add_sub_cancel]
  rw [h]
  exact H1State.sqrt_repulsion_add_le _ _ j k

/-- If `‖u_n − v‖₂ → 0` then `∫ |u_n − v|² → 0`. -/
theorem tendsto_integral_norm_sub_sq {u : ℕ → Pos N → ℂ} {v : Pos N → ℂ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : MemLp v 2 volume)
    (h : Filter.Tendsto (fun n => eLpNorm (u n - v) 2 volume) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ x, ‖u n x - v x‖ ^ 2) Filter.atTop (nhds 0) := by
  have h' : Filter.Tendsto (fun n => (eLpNorm (u n - v) 2 volume).toReal ^ 2) Filter.atTop
      (nhds 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  refine h'.congr fun n => ?_
  simpa only [Pi.sub_apply] using toReal_eLpNorm_two_sq ((hu n).sub hv)

section Limits

variable {Ψ : ℕ → H1State N} {Φ : H1State N}

/-- If `Ψ_n → Φ` in `L²` for every spin configuration, then `⟨Ψ_n, Ψ_n⟩ → ⟨Φ, Φ⟩`. -/
theorem tendsto_normSq
    (h : ∀ s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).ψ s - Φ.ψ s) 2 volume) Filter.atTop
      (nhds 0)) :
    Filter.Tendsto (fun n => (Ψ n).normSq) Filter.atTop (nhds Φ.normSq) :=
  tendsto_finsetSum _ fun s _ =>
    tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (fun n => (Ψ n).ψ_memLp s) (Φ.ψ_memLp s) (h s)

/-- If `∂_{j,a}Ψ_n → ∂_{j,a}Φ` in `L²`, then the kinetic energies converge. -/
theorem tendsto_kinetic
    (hg : ∀ j a s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).grad j a s - Φ.grad j a s) 2 volume)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => (Ψ n).kinetic) Filter.atTop (nhds Φ.kinetic) :=
  tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ =>
    tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (fun n => (Ψ n).grad_memLp j a s)
      (Φ.grad_memLp j a s) (hg j a s)

/-- The bound of the Coulomb uncertainty inequality for the differences tends to `0`:
`‖Ψ_n − Φ‖ ‖∇_j(Ψ_n − Φ)‖ → 0`. -/
theorem tendsto_sqrt_mul_sqrt_sub
    (h : ∀ s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).ψ s - Φ.ψ s) 2 volume) Filter.atTop
      (nhds 0))
    (hg : ∀ j a s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).grad j a s - Φ.grad j a s) 2 volume)
      Filter.atTop (nhds 0)) (j : Fin N) :
    Filter.Tendsto (fun n => Real.sqrt (sub (Ψ n) Φ).normSq
      * Real.sqrt ((sub (Ψ n) Φ).kineticOf j)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n => (sub (Ψ n) Φ).normSq) Filter.atTop (nhds 0) := by
    simp only [H1State.normSq, sub_ψ]
    simpa using tendsto_finsetSum Finset.univ fun s _ =>
      tendsto_integral_norm_sub_sq (fun n => (Ψ n).ψ_memLp s) (Φ.ψ_memLp s) (h s)
  have h2 : Filter.Tendsto (fun n => (sub (Ψ n) Φ).kineticOf j) Filter.atTop (nhds 0) := by
    simp only [H1State.kineticOf, sub_grad]
    simpa using tendsto_finsetSum Finset.univ fun s _ => tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_integral_norm_sub_sq (fun n => (Ψ n).grad_memLp j a s) (Φ.grad_memLp j a s)
        (hg j a s)
  simpa using h1.sqrt.mul h2.sqrt

/-- The attraction integrals are continuous in the energy norm. -/
theorem tendsto_attraction
    (h : ∀ s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).ψ s - Φ.ψ s) 2 volume) Filter.atTop
      (nhds 0))
    (hg : ∀ j a s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).grad j a s - Φ.grad j a s) 2 volume)
      Filter.atTop (nhds 0)) (j : Fin N) (y : E3) :
    Filter.Tendsto (fun n => (Ψ n).attraction j y) Filter.atTop (nhds (Φ.attraction j y)) :=
  tendsto_of_sqrt_le (fun n => (Ψ n).attraction_nonneg j y) (Φ.attraction_nonneg j y)
    (fun n => sqrt_attraction_le (Ψ n) Φ j y)
    (fun n => attraction_sub_comm (Ψ n) Φ j y ▸ sqrt_attraction_le Φ (Ψ n) j y)
    (squeeze_zero (fun n => (sub (Ψ n) Φ).attraction_nonneg j y)
      (fun n => (sub (Ψ n) Φ).attraction_le j y) (tendsto_sqrt_mul_sqrt_sub h hg j))

/-- The repulsion integrals are continuous in the energy norm. -/
theorem tendsto_repulsion
    (h : ∀ s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).ψ s - Φ.ψ s) 2 volume) Filter.atTop
      (nhds 0))
    (hg : ∀ j a s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).grad j a s - Φ.grad j a s) 2 volume)
      Filter.atTop (nhds 0)) (j k : Fin N) (hjk : j ≠ k) :
    Filter.Tendsto (fun n => (Ψ n).repulsion j k) Filter.atTop (nhds (Φ.repulsion j k)) :=
  tendsto_of_sqrt_le (fun n => (Ψ n).repulsion_nonneg j k) (Φ.repulsion_nonneg j k)
    (fun n => sqrt_repulsion_le (Ψ n) Φ j k)
    (fun n => repulsion_sub_comm (Ψ n) Φ j k ▸ sqrt_repulsion_le Φ (Ψ n) j k)
    (squeeze_zero (fun n => (sub (Ψ n) Φ).repulsion_nonneg j k)
      (fun n => (sub (Ψ n) Φ).repulsion_le j k hjk) (tendsto_sqrt_mul_sqrt_sub h hg j))

/-- **Continuity of the energy.**  If `Ψ_n → Φ` and `∂_{j,a}Ψ_n → ∂_{j,a}Φ` in `L²((ℝ³)^N)` for
every spin configuration, every electron `j` and every coordinate `a`, then
`⟨Ψ_n, H Ψ_n⟩ → ⟨Φ, H Φ⟩` for `H = κ ∑_j (−Δ_j) + g I_N(Y,Z)`, for all real `κ`, `g` and all
systems of nuclei. -/
theorem tendsto_energy
    (h : ∀ s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).ψ s - Φ.ψ s) 2 volume) Filter.atTop
      (nhds 0))
    (hg : ∀ j a s, Filter.Tendsto (fun n => eLpNorm ((Ψ n).grad j a s - Φ.grad j a s) 2 volume)
      Filter.atTop (nhds 0)) (κ g : ℝ) (mol : Molecule) :
    Filter.Tendsto (fun n => energy κ g mol (Ψ n)) Filter.atTop (nhds (energy κ g mol Φ)) := by
  simp only [energy, H1State.potential_eq]
  refine ((tendsto_kinetic hg).const_mul κ).add (Filter.Tendsto.const_mul g ?_)
  refine (Filter.Tendsto.add (Filter.Tendsto.neg ?_) ?_).add ((tendsto_normSq h).const_mul _)
  · exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun m _ =>
      (tendsto_attraction h hg j _).const_mul _
  · exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k hk =>
      tendsto_repulsion h hg j k (Finset.mem_filter.1 hk).2.ne

end Limits

/-! ## Cutoff and mollification of a state -/

/-- The cutoff wavefunction `χ_n Φ(·,s)`, with `χ_n = cutoff N (n+1)`. -/
noncomputable def cutψ (Φ : H1State N) (n : ℕ) (s : Spin N) (x : Pos N) : ℂ :=
  (cutoff N ((n : ℝ) + 1) x : ℂ) * Φ.ψ s x

/-- The weak gradient `χ_n ∂_{j,a}Φ(·,s) + (∂_{j,a}χ_n) Φ(·,s)` of the cutoff wavefunction. -/
noncomputable def cutGrad (Φ : H1State N) (n : ℕ) (j : Fin N) (a : Fin 3) (s : Spin N)
    (x : Pos N) : ℂ :=
  (cutoff N ((n : ℝ) + 1) x : ℂ) * Φ.grad j a s x
    + partialDeriv (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ)) j a x * Φ.ψ s x

/-- A test function times an `L²` function is in `L²`. -/
theorem memLp_testFunction_mul {χ f : Pos N → ℂ} (hχ : IsTestFunction χ)
    (hf : MemLp f 2 volume) : MemLp (fun x => χ x * f x) 2 volume := by
  obtain ⟨C, hC⟩ := hχ.2.exists_bound_of_continuous hχ.1.continuous
  exact hf.of_le_mul (hχ.1.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- The cutoff at radius `n + 1` is a test function. -/
theorem isTestFunction_cutoff_succ (N n : ℕ) :
    IsTestFunction fun x : Pos N => (cutoff N ((n : ℝ) + 1) x : ℂ) :=
  isTestFunction_cutoff N n.cast_add_one_pos

/-- The cutoff wavefunction is in `L²`. -/
theorem cutψ_memLp (Φ : H1State N) (n : ℕ) (s : Spin N) : MemLp (cutψ Φ n s) 2 volume :=
  memLp_testFunction_mul (isTestFunction_cutoff_succ N n) (Φ.ψ_memLp s)

/-- The weak gradient of the cutoff wavefunction is in `L²`. -/
theorem cutGrad_memLp (Φ : H1State N) (n : ℕ) (j : Fin N) (a : Fin 3) (s : Spin N) :
    MemLp (cutGrad Φ n j a s) 2 volume :=
  (memLp_testFunction_mul (isTestFunction_cutoff_succ N n) (Φ.grad_memLp j a s)).add
    (memLp_testFunction_mul ((isTestFunction_cutoff_succ N n).partialDeriv j a) (Φ.ψ_memLp s))

/-- The cutoff wavefunction has compact support. -/
theorem cutψ_hasCompactSupport (Φ : H1State N) (n : ℕ) (s : Spin N) :
    HasCompactSupport (cutψ Φ n s) :=
  (isTestFunction_cutoff_succ N n).2.mul_right

/-- `cutGrad` is the weak gradient of the cutoff wavefunction. -/
theorem cutψ_hasWeakPartial (Φ : H1State N) (n : ℕ) (j : Fin N) (a : Fin 3) (s : Spin N) :
    HasWeakPartial (cutψ Φ n s) (cutGrad Φ n j a s) j a :=
  (Φ.weak j a s).smooth_mul _ (isTestFunction_cutoff_succ N n).1
    ((Φ.ψ_memLp s).locallyIntegrable one_le_two)
    ((Φ.grad_memLp j a s).locallyIntegrable one_le_two)

/-- `‖χ_n Φ(·,s) − Φ(·,s)‖₂ → 0`. -/
theorem tendsto_cutψ (Φ : H1State N) (s : Spin N) :
    Filter.Tendsto (fun n => eLpNorm (cutψ Φ n s - Φ.ψ s) 2 volume) Filter.atTop (nhds 0) :=
  tendsto_eLpNorm_cutoff_mul_sub (Φ.ψ_memLp s)

/-- The weak gradients of the cutoff wavefunctions converge in `L²` to the weak gradient of
`Φ`. -/
theorem tendsto_cutGrad (Φ : H1State N) (j : Fin N) (a : Fin 3) (s : Spin N) :
    Filter.Tendsto (fun n => eLpNorm (cutGrad Φ n j a s - Φ.grad j a s) 2 volume) Filter.atTop
      (nhds 0) := by
  have h := (tendsto_eLpNorm_cutoff_mul_sub (Φ.grad_memLp j a s)).add
    (tendsto_eLpNorm_cutoff_deriv_mul (Φ.ψ_memLp s) j a)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  have e : cutGrad Φ n j a s - Φ.grad j a s
      = (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ) * Φ.grad j a s x - Φ.grad j a s x)
        + fun x => partialDeriv (fun x => (cutoff N ((n : ℝ) + 1) x : ℂ)) j a x * Φ.ψ s x := by
    funext x
    simp only [cutGrad, Pi.sub_apply, Pi.add_apply]
    ring
  rw [e]
  exact eLpNorm_add_le one_le_two

/-- The mollified cutoff wavefunctions are antisymmetric. -/
theorem mollify_cutψ_antisymm (Φ : H1State N) (m n : ℕ) (π : Equiv.Perm (Fin N)) (s : Spin N)
    (x : Pos N) : mollify m (cutψ Φ n (s ∘ π)) (x ∘ π)
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * mollify m (cutψ Φ n s) x := by
  have h1 := congrFun (mollify_comp_perm m π (cutψ Φ n (s ∘ π))) x
  have h2 := congrFun (mollify_smul m ((Equiv.Perm.sign π : ℤ) : ℂ) (cutψ Φ n s)) x
  have e : (fun x : Pos N => cutψ Φ n (s ∘ π) (x ∘ π))
      = fun x => ((Equiv.Perm.sign π : ℤ) : ℂ) * cutψ Φ n s x := by
    funext x
    rw [cutψ, cutψ, cutoff_comp_perm, Φ.antisymm π s x, mul_left_comm]
  rw [← h1, e, h2]

/-- Diagonal choice: if `F_n → f` in `L²` and `‖ρ_{m(n)} ⋆ F_n − F_n‖₂ ≤ 1/(n+1)` for all `n`,
then `ρ_{m(n)} ⋆ F_n → f` in `L²`. -/
theorem tendsto_mollify_diag {F : ℕ → Pos N → ℂ} {f : Pos N → ℂ} {m : ℕ → ℕ}
    (hlim : Filter.Tendsto (fun n => eLpNorm (F n - f) 2 volume) Filter.atTop (nhds 0))
    (hm : ∀ n, eLpNorm (mollify (m n) (F n) - F n) 2 volume ≤ ((n : ENNReal) + 1)⁻¹) :
    Filter.Tendsto (fun n => eLpNorm (mollify (m n) (F n) - f) 2 volume) Filter.atTop
      (nhds 0) := by
  have h0 : Filter.Tendsto (fun n : ℕ => ((n : ENNReal) + 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have h := h0.add hlim
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  have e : mollify (m n) (F n) - f = (mollify (m n) (F n) - F n) + (F n - f) := by abel
  rw [e]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (hm n) le_rfl)

/-- For every `n` there is `m` such that mollification at scale `m` moves all the cutoff
wavefunctions `χ_n Φ(·,s)` and all their weak derivatives by at most `1/(n+1)` in `L²`. -/
theorem exists_mollify_close (Φ : H1State N) (n : ℕ) :
    ∃ m : ℕ, (∀ s, eLpNorm (mollify m (cutψ Φ n s) - cutψ Φ n s) 2 volume
        ≤ ((n : ENNReal) + 1)⁻¹) ∧
      ∀ j a s, eLpNorm (mollify m (cutGrad Φ n j a s) - cutGrad Φ n j a s) 2 volume
        ≤ ((n : ENNReal) + 1)⁻¹ := by
  have hpos : 0 < ((n : ENNReal) + 1)⁻¹ := by simp
  have h1 : ∀ᶠ m : ℕ in Filter.atTop, ∀ s,
      eLpNorm (mollify m (cutψ Φ n s) - cutψ Φ n s) 2 volume ≤ ((n : ENNReal) + 1)⁻¹ :=
    Filter.eventually_all.2 fun s =>
      (tendsto_eLpNorm_mollify_sub (cutψ_memLp Φ n s)).eventually_le_const hpos
  have h2 : ∀ᶠ m : ℕ in Filter.atTop, ∀ j a s,
      eLpNorm (mollify m (cutGrad Φ n j a s) - cutGrad Φ n j a s) 2 volume
        ≤ ((n : ENNReal) + 1)⁻¹ :=
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun a =>
      Filter.eventually_all.2 fun s =>
        (tendsto_eLpNorm_mollify_sub (cutGrad_memLp Φ n j a s)).eventually_le_const hpos
  exact (h1.and h2).exists

end Core

/-! ## Density of the core -/

/-- **Density of `C_c^∞` in the form domain, in `H¹`.**  Every state `Φ` is the limit of
antisymmetric wavefunctions `ψ_n` with `C_c^∞` components: `‖ψ_n(·,s) − Φ(·,s)‖₂ → 0` and
`‖∂_{j,a}ψ_n(·,s) − ∂_{j,a}Φ(·,s)‖₂ → 0` (classical derivative of `ψ_n`, weak derivative of `Φ`)
for all `s`, `j`, `a`. -/
theorem exists_core_approx_eLpNorm {N : ℕ} (Φ : H1State N) :
    ∃ (ψ : ℕ → Wavefn N) (_ : ∀ n s, IsTestFunction (ψ n s))
      (_ : ∀ n (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ n (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ n s x),
      (∀ s, Filter.Tendsto (fun n => eLpNorm (ψ n s - Φ.ψ s) 2 volume) Filter.atTop (nhds 0)) ∧
      ∀ j a s, Filter.Tendsto
        (fun n => eLpNorm (partialDeriv (ψ n s) j a - Φ.grad j a s) 2 volume)
        Filter.atTop (nhds 0) := by
  choose m hm1 hm2 using Core.exists_mollify_close Φ
  have hloc : ∀ n s, LocallyIntegrable (Core.cutψ Φ n s) volume := fun n s =>
    (Core.cutψ_memLp Φ n s).locallyIntegrable one_le_two
  refine ⟨fun n s => mollify (m n) (Core.cutψ Φ n s),
    fun n s => isTestFunction_mollify _ (hloc n s) (Core.cutψ_hasCompactSupport Φ n s),
    fun n π s x => Core.mollify_cutψ_antisymm Φ (m n) n π s x, fun s => ?_, fun j a s => ?_⟩
  · exact Core.tendsto_mollify_diag (Core.tendsto_cutψ Φ s) fun n => hm1 n s
  · simp only [partialDeriv_mollify_of_hasWeakPartial _ (hloc _ s)
      (Core.cutψ_hasWeakPartial Φ _ j a s)]
    exact Core.tendsto_mollify_diag (Core.tendsto_cutGrad Φ j a s) fun n => hm2 n j a s

/-- Energy-norm density: every state is approximated by `C_c^∞` states.  For every `Φ` in the form
domain there are antisymmetric wavefunctions `ψ_n` with `C_c^∞` components such that
`⟨ψ_n, ψ_n⟩ → ⟨Φ, Φ⟩` and `⟨ψ_n, H ψ_n⟩ → ⟨Φ, H Φ⟩` for `H = κ ∑_j (−Δ_j) + g I_N(Y,Z)`, with the
same sequence for all real `κ`, `g` and all systems of nuclei. -/
theorem exists_core_approx {N : ℕ} (Φ : H1State N) :
    ∃ (ψ : ℕ → Wavefn N) (hψ : ∀ n s, IsTestFunction (ψ n s))
      (hanti : ∀ n (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
        ψ n (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ n s x),
      Filter.Tendsto (fun n => (H1State.ofTestFunction (ψ n) (hψ n) (hanti n)).normSq)
        Filter.atTop (nhds Φ.normSq) ∧
      ∀ (κ g : ℝ) (mol : Molecule),
        Filter.Tendsto
          (fun n => energy κ g mol (H1State.ofTestFunction (ψ n) (hψ n) (hanti n)))
          Filter.atTop (nhds (energy κ g mol Φ)) := by
  obtain ⟨ψ, hψ, hanti, h, hg⟩ := exists_core_approx_eLpNorm Φ
  exact ⟨ψ, hψ, hanti, Core.tendsto_normSq h, Core.tendsto_energy h hg⟩

/-! ## The bridge -/

/-- For `κ > 0`, `g ≥ 0` the energies of the normalised `C_c^∞` states are bounded below. -/
theorem bddBelow_coreEnergySet {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (N : ℕ) (mol : Molecule) :
    BddBelow (coreEnergySet κ g N mol) :=
  (S2_holds κ g hκ hg N mol).mono (coreEnergySet_subset_energySet κ g N mol)

/-- Bridge B1.  For `κ > 0` and `g ≥ 0` the ground state energy, defined as the infimum of
`⟨Φ, H Φ⟩` over the normalised elements of the form domain (weak derivatives), is the infimum of
`⟨ψ, H ψ⟩` over the normalised antisymmetric wavefunctions `ψ` with `C_c^∞` components (classical
derivatives), for `H = κ ∑_j (−Δ_j) + g I_N(Y,Z)`.  Both sets of energies are nonempty and bounded
below, so both sides are genuine infima. -/
theorem groundEnergy_eq_sInf_core {κ g : ℝ} (hκ : 0 < κ) (hg : 0 ≤ g) (N : ℕ)
    (mol : Molecule) : groundEnergy κ g N mol = sInf (coreEnergySet κ g N mol) := by
  have hne := coreEnergySet_nonempty κ g N mol
  have hsub := coreEnergySet_subset_energySet κ g N mol
  refine le_antisymm (csInf_le_csInf (S2_holds κ g hκ hg N mol) hne hsub)
    (le_groundEnergy (hne.mono hsub) fun Φ hΦ => ?_)
  obtain ⟨ψ, hψ, hanti, hn, he⟩ := exists_core_approx Φ
  rw [hΦ] at hn
  have hq := (he κ g mol).div hn one_ne_zero
  rw [div_one] at hq
  refine ge_of_tendsto hq ?_
  filter_upwards [hn.eventually_const_lt one_pos] with n hpos
  exact csInf_le (bddBelow_coreEnergySet hκ hg N mol)
    (energy_div_normSq_mem_coreEnergySet κ g mol (ψ n) (hψ n) (hanti n) hpos)

end D69N
