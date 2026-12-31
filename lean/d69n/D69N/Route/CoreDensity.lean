/-
D69N formalization, the route to `WitnessHartree`: node A10 of `BLUEPRINT.md`, density of the core.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.Statements
public import D69N.Route.ScalarSpace

/-!
# Node A10: density of smooth compactly supported wavefunctions

`A10_CoreDensity_holds`: let `J_s ∈ H¹((ℝ³)^n)`, one function for every spin configuration `s`.
There are `J_m ∈ C_c^∞` with `J_m → J` and `∂J_m → ∂J` in `L²`, with every antisymmetry on a group
of electrons that `J` has, with supports in arbitrarily small neighbourhoods of the support of `J`,
and with `form_Y(S; J_m) → form_Y(S; J)` for all `Y` and `S`.  One sequence serves all `S`, `Y`.

## Proof

* `J_m(·,s) = ρ_{k(m)} ⋆ (χ_m J_s)` with the cutoff `χ_m` (equal to `1` where all `|x_j| ≤ m + 1`)
  and the permutation invariant mollifier `ρ_k`; `k(m) ≥ m` is so large that the mollification
  moves `χ_m J_s` and its weak gradient by at most `1/(m+1)` in `L²` (`A10.exists_scale`).
* Cutoff and mollifier are invariant under permutations: `A10.antisymmOn_approx`.
* `ρ_k` vanishes as soon as one `|x_j| > 1/(k+1)`, so `J_m(x,s) ≠ 0` gives a configuration `t` with
  `J_s(t) ≠ 0` and `|x_j - t_j| ≤ 1/(k(m)+1)` for all `j`: `A10.exists_of_mollify_ne_zero`.
* `coulOn Y S` is a labelled Coulomb potential (`A10.coulOn_eq_labPot`), and the form of a labelled
  Coulomb potential is a bounded form on the Hilbert space `H¹` (`ScalarSpace.labForm`, from the
  Coulomb uncertainty inequality).  So `∫ coulOn Y S |f|²` is continuous in the norm of `H¹`:
  `A10.tendsto_integral_coulOn`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

variable {n N : ℕ}

namespace A10

/-! ## The approximating wavefunctions -/

/-- For every `m` there is `k ≥ m` such that mollification at scale `k` moves all the cutoff
functions `χ_m J_s` and all their weak derivatives by at most `1/(m+1)` in `L²`. -/
theorem exists_scale (J : Spin n → H1Fun n) (m : ℕ) : ∃ k : ℕ, m ≤ k ∧ ∀ s,
    eLpNorm (mollify k (ScalarSpace.cut (J s) m).ψ - (ScalarSpace.cut (J s) m).ψ) 2 volume
      ≤ ((m : ENNReal) + 1)⁻¹ ∧
    ∀ j a, eLpNorm (mollify k ((ScalarSpace.cut (J s) m).grad j a)
      - (ScalarSpace.cut (J s) m).grad j a) 2 volume ≤ ((m : ENNReal) + 1)⁻¹ := by
  have hpos : 0 < ((m : ENNReal) + 1)⁻¹ := by simp
  exact ((Filter.eventually_ge_atTop m).and (Filter.eventually_all.2 fun s =>
    ((tendsto_eLpNorm_mollify_sub (ScalarSpace.cut (J s) m).ψ_memLp).eventually_le_const
      hpos).and (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun a =>
        (tendsto_eLpNorm_mollify_sub
          ((ScalarSpace.cut (J s) m).grad_memLp j a)).eventually_le_const hpos))).exists

/-- Cut off at radius `m + 1`, then mollified at scale `k`: `ρ_k ⋆ (χ_m J_s)`. -/
noncomputable def approx (J : Spin n → H1Fun n) (k m : ℕ) : Wavefn n :=
  fun s => mollify k (ScalarSpace.cut (J s) m).ψ

/-- `χ_m f` is locally integrable. -/
theorem locallyIntegrable_cut (f : H1Fun N) (m : ℕ) :
    LocallyIntegrable (ScalarSpace.cut f m).ψ volume :=
  (ScalarSpace.cut f m).ψ_memLp.locallyIntegrable one_le_two

/-- The approximating wavefunctions have components in `C_c^∞`. -/
theorem smooth_approx (J : Spin n → H1Fun n) (k m : ℕ) : Smooth (approx J k m) := fun s =>
  isTestFunction_mollify _ (locallyIntegrable_cut (J s) m)
    (ScalarSpace.cut_hasCompactSupport (J s) m)

/-- Cutoff and mollification keep the antisymmetry on every group of electrons. -/
theorem antisymmOn_approx {S : Finset (Fin n)} {J : Spin n → H1Fun n}
    (h : AntisymmOn S fun s => (J s).ψ) (k m : ℕ) : AntisymmOn S (approx J k m) := by
  intro π hπ s x
  have h1 := congrFun (mollify_comp_perm k π (ScalarSpace.cut (J (s ∘ π)) m).ψ) x
  have h2 := congrFun (mollify_smul k ((Equiv.Perm.sign π : ℤ) : ℂ)
    (ScalarSpace.cut (J s) m).ψ) x
  have e : (fun x : Pos n => (ScalarSpace.cut (J (s ∘ π)) m).ψ (x ∘ π))
      = fun x => ((Equiv.Perm.sign π : ℤ) : ℂ) * (ScalarSpace.cut (J s) m).ψ x := by
    funext x
    have h3 : (J (s ∘ π)).ψ (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * (J s).ψ x := h π hπ s x
    simp only [ScalarSpace.cut]
    rw [cutoff_comp_perm, h3, mul_left_comm]
  simp only [approx]
  rw [← h1, e, h2]

/-! ## Supports -/

/-- Mollification at scale `k` moves every electron by at most `1/(k+1)`: if `(ρ_k ⋆ g)(x) ≠ 0`,
there is a configuration `t` with `g(t) ≠ 0` and `|x_j - t_j| ≤ 1/(k+1)` for every `j`. -/
theorem exists_of_mollify_ne_zero {k : ℕ} {g : Pos N → ℂ} {x : Pos N} (h : mollify k g x ≠ 0) :
    ∃ t, g t ≠ 0 ∧ ∀ j, dist (x j) (t j) ≤ 1 / ((k : ℝ) + 1) := by
  by_contra hne
  push Not at hne
  refine h (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_))
  by_cases ht : g t = 0
  · simp [ht]
  · obtain ⟨j, hj⟩ := hne t ht
    rw [dist_eq_norm] at hj
    simp [mollifier_eq_zero_of_lt N k (x - t) j hj]

/-- If `J` lives on `U` in the electrons of `S`, then the approximations at scales `1/(k+1) ≤ δ`
live on the closed `δ`-neighbourhood of `U` in the electrons of `S`. -/
theorem suppIn_approx {S : Finset (Fin n)} {U : Set E3} {δ : ℝ} {J : Spin n → H1Fun n}
    (h : SuppIn U S fun s => (J s).ψ) {k : ℕ} (hk : 1 / ((k : ℝ) + 1) ≤ δ) (m : ℕ) :
    SuppIn (Metric.cthickening δ U) S (approx J k m) := by
  intro s x hx j hj
  obtain ⟨t, ht, hd⟩ := exists_of_mollify_ne_zero hx
  exact Metric.mem_cthickening_of_dist_le _ (t j) δ U
    (h s t (right_ne_zero_of_mul ht) j hj) ((hd j).trans hk)

/-! ## Convergence in `H¹` -/

section Limits

variable {J : Spin n → H1Fun n} {k : ℕ → ℕ}

/-- `ρ_{k(m)} ⋆ (χ_m J_s) → J_s` in `L²`. -/
theorem tendsto_approx {s : Spin n}
    (hk : ∀ m, eLpNorm (mollify (k m) (ScalarSpace.cut (J s) m).ψ
      - (ScalarSpace.cut (J s) m).ψ) 2 volume ≤ ((m : ENNReal) + 1)⁻¹) :
    Filter.Tendsto (fun m => eLpNorm (approx J (k m) m s - (J s).ψ) 2 volume) Filter.atTop
      (nhds 0) :=
  Core.tendsto_mollify_diag (tendsto_eLpNorm_cutoff_mul_sub (J s).ψ_memLp) hk

/-- `∂(ρ_{k(m)} ⋆ (χ_m J_s)) → ∂J_s` in `L²`. -/
theorem tendsto_partialDeriv_approx {s : Spin n} {j : Fin n} {a : Fin 3}
    (hk : ∀ m, eLpNorm (mollify (k m) ((ScalarSpace.cut (J s) m).grad j a)
      - (ScalarSpace.cut (J s) m).grad j a) 2 volume ≤ ((m : ENNReal) + 1)⁻¹) :
    Filter.Tendsto (fun m => eLpNorm (partialDeriv (approx J (k m) m s) j a - (J s).grad j a) 2
      volume) Filter.atTop (nhds 0) := by
  simp only [approx, partialDeriv_mollify_of_hasWeakPartial _ (locallyIntegrable_cut _ _)
    ((ScalarSpace.cut (J s) _).weak j a)]
  exact Core.tendsto_mollify_diag (ScalarSpace.tendsto_cut_grad (J s) j a) hk

end Limits

/-! ## Convergence of the Coulomb energies -/

/-- The energy of the electrons of `S` in the field of `Y` is a labelled Coulomb potential: the
electrons of `S` are attracted by `Y`, the other electrons by nothing, and the pairs in `S`
repel each other. -/
theorem coulOn_eq_labPot (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) :
    coulOn Y S x = labPot (fun j => if j ∈ S then Y else ∅)
      ((S ×ˢ S).filter fun p => p.1 < p.2) (nucRep Y) x := by
  have h1 : ∑ j, ∑ a ∈ (if j ∈ S then Y else ∅), 1 / ‖x j - a‖
      = ∑ j ∈ S, ∑ a ∈ Y, 1 / ‖x j - a‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_left hj], add_eq_left]
    exact Finset.sum_eq_zero fun j hj => by
      rw [ite_eq_right (Finset.mem_filter.1 hj).2, Finset.sum_empty]
  have h2 : ∑ p ∈ (S ×ˢ S).filter fun p => p.1 < p.2, 1 / ‖x p.1 - x p.2‖
      = ∑ j ∈ S, ∑ l ∈ S with j < l, 1 / ‖x j - x l‖ := by
    simp only [Finset.sum_filter]
    exact Finset.sum_product _ _ _
  rw [coulOn, labPot, h1, h2]

/-- The energy form of a labelled Coulomb potential is continuous in the norm of `H¹`. -/
theorem tendsto_sform {F : ℕ → H1Fun N} {f : H1Fun N}
    (h : Filter.Tendsto (fun m => (F m).toS) Filter.atTop (nhds f.toS))
    (C : Fin N → Finset E3) (R : Finset (Fin N × Fin N)) (c : ℝ) :
    Filter.Tendsto (fun m => sform (labPot C R c) (F m)) Filter.atTop
      (nhds (sform (labPot C R c) f)) := by
  have hc : Continuous fun u : ScalarSpace N => ScalarSpace.labForm C R c u u :=
    (ScalarSpace.labForm C R c).continuous.clm_apply continuous_id
  have h1 := (hc.tendsto f.toS).comp h
  simp only [Function.comp_def, ScalarSpace.labForm_self] at h1
  exact (Complex.continuous_re.tendsto _).comp h1

/-- If `f_m → f` and `∂f_m → ∂f` in `L²`, then `∫ V |f_m|² → ∫ V |f|²` for the energy
`V = coulOn Y S` of a group of electrons. -/
theorem tendsto_integral_coulOn {F : ℕ → H1Fun N} {f : H1Fun N}
    (h : Filter.Tendsto (fun m => eLpNorm ((F m).ψ - f.ψ) 2 volume) Filter.atTop (nhds 0))
    (hg : ∀ j a, Filter.Tendsto (fun m => eLpNorm ((F m).grad j a - f.grad j a) 2 volume)
      Filter.atTop (nhds 0)) (Y : Finset E3) (S : Finset (Fin N)) :
    Filter.Tendsto (fun m => ∫ x, coulOn Y S x * ‖(F m).ψ x‖ ^ 2) Filter.atTop
      (nhds (∫ x, coulOn Y S x * ‖f.ψ x‖ ^ 2)) := by
  have h1 := tendsto_sform (ScalarSpace.tendsto_toS h hg) (fun j => if j ∈ S then Y else ∅)
    ((S ×ˢ S).filter fun p => p.1 < p.2) (nucRep Y)
  have h2 : Filter.Tendsto (fun m => ∑ j, ∑ a, ∫ x, ‖(F m).grad j a x‖ ^ 2) Filter.atTop
      (nhds (∑ j, ∑ a, ∫ x, ‖f.grad j a x‖ ^ 2)) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ =>
      tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (fun m => (F m).grad_memLp j a)
        (f.grad_memLp j a) (hg j a)
  have h3 := h1.sub (h2.const_mul (1 / 2))
  simpa only [sform, add_sub_cancel_left, ← coulOn_eq_labPot] using h3

/-- **Continuity of `form_Y(S; ·)` in `H¹`.**  If `J_m ∈ C_c^∞`, `J_m → J` and `∂J_m → ∂J` in `L²`,
then `form_Y(S; J_m) → form_Y(S; J)`. -/
theorem tendsto_formOn {J : Spin n → H1Fun n} {Jm : ℕ → Wavefn n} (hs : ∀ m, Smooth (Jm m))
    (h : ∀ s, Filter.Tendsto (fun m => eLpNorm (Jm m s - (J s).ψ) 2 volume) Filter.atTop
      (nhds 0))
    (hg : ∀ s j a, Filter.Tendsto (fun m => eLpNorm (partialDeriv (Jm m s) j a - (J s).grad j a)
      2 volume) Filter.atTop (nhds 0)) (Y : Finset E3) (S : Finset (Fin n)) :
    Filter.Tendsto (fun m => formOn Y S (Jm m)) Filter.atTop
      (nhds (1 / 2 * (∑ s, ∑ j ∈ S, ∑ a, ∫ x, ‖(J s).grad j a x‖ ^ 2)
        + ∑ s, ∫ x, coulOn Y S x * ‖(J s).ψ x‖ ^ 2)) := by
  refine (Filter.Tendsto.const_mul _ ?_).add ?_
  · exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun a _ => tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
        (fun m => ((hs m s).partialDeriv j a).memLp_two) ((J s).grad_memLp j a) (hg s j a)
  · exact tendsto_finsetSum _ fun s _ =>
      tendsto_integral_coulOn (F := fun m => H1Fun.ofTest (Jm m s) (hs m s)) (h s) (hg s) Y S

end A10

/-- **Node A10, density of the core.**  For `J_s ∈ H¹((ℝ³)^n)`, one for every spin configuration,
there are `J_m ∈ C_c^∞` with `J_m → J` and `∂J_m → ∂J` in `L²`, with every antisymmetry on a group
of electrons that `J` has, with supports in arbitrarily small neighbourhoods of the support of `J`
(group by group), and with `form_Y(S; J_m) → form_Y(S; J)` for all `Y`, `S`. -/
theorem A10_CoreDensity_holds : A10_CoreDensity := by
  intro n J
  choose k hk h1 using A10.exists_scale J
  have hs : ∀ m, Smooth (A10.approx J (k m) m) := fun m => A10.smooth_approx J (k m) m
  have h2 := fun s => A10.tendsto_approx fun m => (h1 m s).1
  have h3 := fun s j a => A10.tendsto_partialDeriv_approx fun m => (h1 m s).2 j a
  refine ⟨fun m => A10.approx J (k m) m, hs, fun S h m => A10.antisymmOn_approx h (k m) m,
    fun S U δ hδ h => ?_, h2, h3, A10.tendsto_formOn hs h2 h3⟩
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 1 / ((m : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with m hm
  have hkm : (m : ℝ) ≤ k m := by exact_mod_cast hk m
  refine A10.suppIn_approx h ((one_div_le_one_div_of_le (by positivity) ?_).trans hm.le) m
  linarith

end D69N
