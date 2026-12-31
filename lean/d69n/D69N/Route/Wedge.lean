/-
D69N formalization, the route to `WitnessHartree`: node A5, wedge product.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.WedgeAuxAlt
public import D69N.Route.WedgeAuxProduct
public import D69N.Spectrum.HamiltonianAux
public import Mathlib.GroupTheory.Perm.Finite

/-!
# Node A5: the wedge product of two states with disjoint supports

`f₁`, `f₂` are normalised antisymmetric states in `C_c^∞` of `n₁` and `n₂` electrons, whose
electrons live in disjoint compact sets `K₁`, `K₂`.  With `Φ = f₁(x₁, …) f₂(x_{n₁+1}, …)`
(`prd f₁ f₂`) and `H` the set of the permutations that preserve the two blocks,
`Ψ = (|H| (n₁+n₂)!)^{-1/2} ∑_π sign(π) Φ ∘ π`.

The terms of the sum are equal up to the sign, or have disjoint supports (`coset_prd`).  So
quadratic expressions that are symmetric in the electrons have the same value in `Ψ` as in the
product `Φ` (`mean_wedge`, `kinOn_wedge`), where they are computed with Fubini's theorem
(`WedgeAuxProduct.lean`).  The sum over all permutations contains the term of each set
`S = {π 1, …, π n₁}` exactly `|H| = n₁! n₂!` times, so `Ψ` is the usual
`binom(n₁+n₂, n₁)^{-1/2} ∑_{|S| = n₁} ± f₁(x_S) f₂(x_{Sᶜ})`.  The number `|H|` is not needed.

Of the hypotheses on `K₁`, `K₂` only closedness (for the supports of the derivatives) and
disjointness are used.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace A5

variable {n₁ n₂ : ℕ}

/-! ## Permutations of the two blocks -/

/-- The permutations of `n₁ + n₂` electrons that preserve the first `n₁` electrons. -/
def blockPerms (n₁ n₂ : ℕ) : Finset (Equiv.Perm (Fin (n₁ + n₂))) :=
  Finset.univ.filter fun π => ∀ i, (π i : ℕ) < n₁ ↔ (i : ℕ) < n₁

theorem mem_blockPerms {π : Equiv.Perm (Fin (n₁ + n₂))} :
    π ∈ blockPerms n₁ n₂ ↔ ∀ i, (π i : ℕ) < n₁ ↔ (i : ℕ) < n₁ := by
  simp [blockPerms]

/-- A permutation that preserves the blocks is a pair of permutations of the blocks. -/
theorem exists_blocks {π : Equiv.Perm (Fin (n₁ + n₂))} (hπ : π ∈ blockPerms n₁ n₂) :
    ∃ (π₁ : Equiv.Perm (Fin n₁)) (π₂ : Equiv.Perm (Fin n₂)),
      (∀ i, π (Fin.castAdd n₂ i) = Fin.castAdd n₂ (π₁ i)) ∧
      (∀ i, π (Fin.natAdd n₁ i) = Fin.natAdd n₁ (π₂ i)) ∧ sg π = sg π₁ * sg π₂ := by
  have h1 : Set.MapsTo (finSumFinEquiv.symm.permCongr π) (Set.range Sum.inl)
      (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have h2 : (π (Fin.castAdd n₂ i) : ℕ) < n₁ := (mem_blockPerms.1 hπ _).2 (by simp)
    refine ⟨⟨π (Fin.castAdd n₂ i), h2⟩, ?_⟩
    rw [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, Equiv.eq_symm_apply,
      finSumFinEquiv_apply_left]
    rfl
  obtain ⟨⟨π₁, π₂⟩, h3⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h1
  have h4 : π = finSumFinEquiv.permCongr (Equiv.Perm.sumCongr π₁ π₂) := by
    have h5 : Equiv.Perm.sumCongr π₁ π₂ = finSumFinEquiv.symm.permCongr π := h3
    rw [h5]
    ext i
    simp [Equiv.permCongr_apply]
  refine ⟨π₁, π₂, fun i => ?_, fun i => ?_, ?_⟩
  · rw [h4, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [h4, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  · rw [sg, h4, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, sg, sg]
    push_cast
    rfl

/-- The configurations with the first block in `K₁` and the second in `K₂`. -/
def blockSet (n₁ n₂ : ℕ) (K₁ K₂ : Set E3) : Set (Pos (n₁ + n₂)) :=
  {x | (∀ i, x (Fin.castAdd n₂ i) ∈ K₁) ∧ ∀ i, x (Fin.natAdd n₁ i) ∈ K₂}

variable {f₁ : Wavefn n₁} {f₂ : Wavefn n₂} {K₁ K₂ : Set E3}

/-- In `blockSet` the position of an electron tells its block. -/
theorem mem_iff_of_mem_blockSet (hK : Disjoint K₁ K₂) {x : Pos (n₁ + n₂)}
    (hx : x ∈ blockSet n₁ n₂ K₁ K₂) (i : Fin (n₁ + n₂)) : x i ∈ K₁ ↔ (i : ℕ) < n₁ := by
  induction i using Fin.addCases with
  | left i => simp [hx.1 i]
  | right i => simp [Set.disjoint_right.1 hK (hx.2 i)]

/-- The terms of the antisymmetrised product are equal up to the sign, or have disjoint
supports. -/
theorem coset_prd (ha₁ : Antisymm f₁) (ha₂ : Antisymm f₂) (hc₁ : IsClosed K₁) (hc₂ : IsClosed K₂)
    (hK : Disjoint K₁ K₂) (hs₁ : SuppIn K₁ Finset.univ f₁) (hs₂ : SuppIn K₂ Finset.univ f₂) :
    Coset (blockPerms n₁ n₂) (blockSet n₁ n₂ K₁ K₂) (prd f₁ f₂) where
  anti π hπ s x := by
    obtain ⟨π₁, π₂, h1, h2, h3⟩ := exists_blocks hπ
    have h4 := antisymm_iff_forall_perm.1 ha₁ π₁ (fun i => s (Fin.castAdd n₂ i))
      fun i => x (Fin.castAdd n₂ i)
    have h5 := antisymm_iff_forall_perm.1 ha₂ π₂ (fun i => s (Fin.natAdd n₁ i))
      fun i => x (Fin.natAdd n₁ i)
    change f₁ (fun i => s (π (Fin.castAdd n₂ i))) (fun i => x (π (Fin.castAdd n₂ i)))
        * f₂ (fun i => s (π (Fin.natAdd n₁ i))) (fun i => x (π (Fin.natAdd n₁ i)))
      = sg π * (f₁ (fun i => s (Fin.castAdd n₂ i)) (fun i => x (Fin.castAdd n₂ i))
        * f₂ (fun i => s (Fin.natAdd n₁ i)) (fun i => x (Fin.natAdd n₁ i)))
    simp only [h1, h2, h3]
    refine (congrArg₂ (· * ·) h4 h5).trans ?_
    rw [sg, sg]
    ring
  closed := by
    simp only [blockSet, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => hc₁.preimage (continuous_apply (Fin.castAdd n₂ i))).inter
      (isClosed_iInter fun i => hc₂.preimage (continuous_apply (Fin.natAdd n₁ i)))
  supp s x h := ⟨fun i => hs₁ _ _ (left_ne_zero_of_mul h) i (Finset.mem_univ i),
    fun i => hs₂ _ _ (right_ne_zero_of_mul h) i (Finset.mem_univ i)⟩
  sep π σ x h1 h2 := mem_blockPerms.2 fun i => by
    have h3 := mem_iff_of_mem_blockSet hK h1 i
    have h4 := mem_iff_of_mem_blockSet hK h2 ((σ⁻¹ * π) i)
    rw [← h3, ← h4, Function.comp_apply, Function.comp_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

/-! ## The wedge product -/

/-- The normalisation constant `(|H| (n₁+n₂)!)^{-1/2}`. -/
noncomputable def nrmC (n₁ n₂ : ℕ) : ℝ :=
  (Real.sqrt ((blockPerms n₁ n₂).card * (n₁ + n₂).factorial))⁻¹

theorem nrmC_sq (n₁ n₂ : ℕ) :
    nrmC n₁ n₂ ^ 2 * ((blockPerms n₁ n₂).card * (n₁ + n₂).factorial) = 1 := by
  have h1 : 0 < (blockPerms n₁ n₂).card := Finset.card_pos.2 ⟨1, mem_blockPerms.2 fun i => by simp⟩
  have h2 : (0 : ℝ) < (blockPerms n₁ n₂).card * (n₁ + n₂).factorial := by positivity
  rw [nrmC, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']

/-- The normalised antisymmetric product of `f₁` and `f₂`. -/
noncomputable def wedge (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) : Wavefn (n₁ + n₂) :=
  fun s x => (nrmC n₁ n₂ : ℂ) * alt (prd f₁ f₂) s x

theorem smooth_wedge (h₁ : Smooth f₁) (h₂ : Smooth f₂) : Smooth (wedge f₁ f₂) := fun s =>
  ⟨contDiff_const.mul (smooth_alt (smooth_prd h₁ h₂) s).1,
    (smooth_alt (smooth_prd h₁ h₂) s).2.mul_left⟩

theorem antisymm_wedge (f₁ : Wavefn n₁) (f₂ : Wavefn n₂) : Antisymm (wedge f₁ f₂) :=
  fun π hπ s x => by
    rw [wedge, antisymm_alt _ π hπ, mul_left_comm]
    rfl

theorem suppIn_wedge (hs₁ : SuppIn K₁ Finset.univ f₁) (hs₂ : SuppIn K₂ Finset.univ f₂) :
    SuppIn (K₁ ∪ K₂) Finset.univ (wedge f₁ f₂) := fun s x h j _ => by
  obtain ⟨π, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h2 : f₁ _ _ * f₂ _ _ ≠ 0 := right_ne_zero_of_mul h1
  obtain ⟨i, rfl⟩ := π.surjective j
  induction i using Fin.addCases with
  | left i => exact Or.inl (hs₁ _ _ (left_ne_zero_of_mul h2) i (Finset.mem_univ i))
  | right i => exact Or.inr (hs₂ _ _ (right_ne_zero_of_mul h2) i (Finset.mem_univ i))

/-- Means of symmetric functions in the wedge product are those in the product. -/
theorem mean_wedge (hc : Coset (blockPerms n₁ n₂) (blockSet n₁ n₂ K₁ K₂) (prd f₁ f₂))
    {W : Pos (n₁ + n₂) → ℝ} (hW : ∀ (π : Equiv.Perm (Fin (n₁ + n₂))) x, W (x ∘ π) = W x)
    (hi : ∀ s, Integrable fun x => W x * ‖prd f₁ f₂ s x‖ ^ 2) :
    mean (wedge f₁ f₂) W = mean (prd f₁ f₂) W := by
  have h1 : mean (wedge f₁ f₂) W = nrmC n₁ n₂ ^ 2 * mean (alt (prd f₁ f₂)) W := by
    simp only [mean, wedge, StateOps.norm_mul_sq, mul_left_comm (W _), integral_const_mul,
      ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, mean_alt hc hW hi, ← mul_assoc, nrmC_sq, one_mul]

/-- The kinetic form of the wedge product is that of the product. -/
theorem kinOn_wedge (hc : Coset (blockPerms n₁ n₂) (blockSet n₁ n₂ K₁ K₂) (prd f₁ f₂))
    (h₁ : Smooth f₁) (h₂ : Smooth f₂) :
    kinOn Finset.univ (wedge f₁ f₂) = kinOn Finset.univ (prd f₁ f₂) := by
  have h1 : ∀ s j a x, partialDeriv (wedge f₁ f₂ s) j a x
      = (nrmC n₁ n₂ : ℂ) * partialDeriv (alt (prd f₁ f₂) s) j a x := fun s j a x =>
    partialDeriv_const_mul (smooth_alt (smooth_prd h₁ h₂) s) _ j a x
  have h2 : kinOn Finset.univ (wedge f₁ f₂)
      = nrmC n₁ n₂ ^ 2 * kinOn Finset.univ (alt (prd f₁ f₂)) := by
    simp only [kinOn, h1, StateOps.norm_mul_sq, integral_const_mul,
      ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h2, kinOn_alt hc (smooth_prd h₁ h₂), ← mul_assoc, nrmC_sq, one_mul]

end A5

open A5

/-- **A5, wedge product.**  Two normalised antisymmetric `C_c^∞` states `f₁`, `f₂` whose electrons
live in disjoint compact sets `K₁`, `K₂` have a normalised antisymmetric product `Ψ ∈ C_c^∞` with
electrons in `K₁ ∪ K₂`, `⟨∑_j F(x_j)⟩_Ψ = ⟨∑_j F(x_j)⟩_{f₁} + ⟨∑_j F(x_j)⟩_{f₂}` for bounded
measurable `F`, and `form_Y(Ψ) = form_Y(f₁) + form_Y(f₂) - nucRep(Y) + cross(f₁, f₂)` for every
finite set `Y` of protons. -/
theorem A5_Wedge_holds : A5_Wedge := by
  intro n₁ n₂ f₁ f₂ K₁ K₂ h₁ h₂ ha₁ ha₂ hc₁ hc₂ hK hs₁ hs₂ e₁ e₂
  have hc := coset_prd ha₁ ha₂ hc₁.isClosed hc₂.isClosed hK hs₁ hs₂
  have hΦ := smooth_prd h₁ h₂
  refine ⟨wedge f₁ f₂, smooth_wedge h₁ h₂, antisymm_wedge f₁ f₂, ?_, suppIn_wedge hs₁ hs₂,
    fun F hF hM => ?_, fun Y => ?_⟩
  · rw [nSq_eq_mean, mean_wedge hc (fun _ _ => rfl) fun s => ?_, ← nSq_eq_mean, nSq_prd, e₁, e₂,
      one_mul]
    simp only [one_mul]
    exact ((memLp_two_iff _).1 (hΦ s).memLp_two).2
  · have i₁ := integrable_prd_left (integrable_sum_mul_sq Finset.univ hF hM h₁.l2) h₂.l2
    have i₂ := integrable_prd_right h₁.l2 (integrable_sum_mul_sq Finset.univ hF hM h₂.l2)
    rw [mean_wedge hc (fun π x => Equiv.sum_comp π fun j => F (x j))
      (integrable_sum_mul_sq Finset.univ hF hM hΦ.l2)]
    simp only [Fin.sum_univ_add]
    refine (mean_add i₁ i₂).trans ?_
    rw [mean_prd_left f₁ f₂ fun y => ∑ j, F (y j), mean_prd_right f₁ f₂ fun y => ∑ j, F (y j), e₁,
      e₂, one_mul, mul_one]
  · rw [← formOn_prd h₁ h₂ e₁ e₂, formOn, formOn, kinOn_wedge hc h₁ h₂, mean_wedge hc
      (fun π x => by rw [← coulomb_ofFinset, ← coulomb_ofFinset, coulomb_comp_perm])
      (integrable_coulOn_mul_sq Y Finset.univ hΦ)]

end D69N
