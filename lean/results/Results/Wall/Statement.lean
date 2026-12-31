/-
Few Slater determinants cannot describe a low-energy state of a large molecule: checks of the definitions.
-/
module

public import Results.Wall.Definitions

/-! The definitions and the claim are in `Definitions.lean`. -/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory D69N

namespace Results.Wall

/-! ## Two weaker statements, without spectral projections -/

/-- Every trial state in the closed span of at most `exp (c N)` such spaces has energy at least
`inf H_N + c N`.  It follows from `Target` by the spectral theorem (not proved here). -/
def EnergyTarget : Prop :=
  ∀ (zmax : ℕ) (Q δ L : ℝ), 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ (K : ℕ) (u : Fin K → Fin N → Orbital) (r : Fin K → ℕ),
          (K : ℝ) ≤ Real.exp (c * N) → (∀ i, Orthonormal ℂ (u i)) → (∀ i, (r i : ℝ) ≤ c * N) →
            ∀ Φ : H1State N, Φ.toL2 ∈ listSpace u r →
              (E_hartree N mol + c * N) * Φ.normSq ≤ energy (1 / 2) 1 mol Φ

/-- The energy of a single Slater determinant is at least `inf H_N + c N`: an extensive lower bound
on the correlation energy. -/
def OneDeterminantTarget : Prop :=
  ∀ (zmax : ℕ) (Q δ L : ℝ), 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ mol : Molecule, InClass zmax Q δ L N mol →
        ∀ φ : Fin N → Orbital, Orthonormal ℂ φ → ∀ Φ : H1State N, Φ.toL2 = slater φ →
          E_hartree N mol + c * N ≤ energy (1 / 2) 1 mol Φ

/-! ## Checks of the definitions -/

section LowEnergyChecks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An eigenvector with eigenvalue in `[e − Λ, e + Λ]` is in the low-energy space. -/
theorem mem_lowEnergySpace_of_eigenvector {A : E →ₗ.[ℂ] E} {e Λ μ : ℝ} {f : E}
    (hf : f ∈ A.domain) (h : A ⟨f, hf⟩ = (μ : ℂ) • f) (hμ : |μ - e| ≤ Λ) :
    f ∈ lowEnergySpace A e Λ := by
  refine ⟨fun k => ((μ - e : ℝ) : ℂ) ^ k • f, ⟨by simp, fun k => ?_⟩, ‖f‖, fun k => ?_⟩
  · refine ⟨A.domain.smul_mem _ hf, ?_⟩
    have h1 : A ⟨((μ - e : ℝ) : ℂ) ^ k • f, A.domain.smul_mem _ hf⟩
        = ((μ - e : ℝ) : ℂ) ^ k • A ⟨f, hf⟩ := A.map_smul _ ⟨f, hf⟩
    rw [h1, h, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hμ k) (norm_nonneg f)

/-- Conversely the low-energy space of a symmetric operator consists of vectors with
`‖(A − e)^k f‖ ≤ Λ^k ‖f‖`: the constant `C` in the definition is not a loophole. -/
theorem norm_powerSeq_le {A : E →ₗ.[ℂ] E} (hA : A.IsFormalAdjoint A) {e Λ : ℝ} (hΛ : 0 ≤ Λ)
    {f : E} {v : ℕ → E} (hv : IsPowerSeq A e f v) {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C * Λ ^ k) (k : ℕ) :
    ‖v (k + 1)‖ ≤ Λ * ‖v k‖ := by
  have hconv : ∀ k, ‖v (k + 1)‖ ^ 2 ≤ ‖v k‖ * ‖v (k + 2)‖ := fun k => by
    obtain ⟨h0, e0⟩ := hv.succ k
    obtain ⟨h1, e1⟩ := hv.succ (k + 1)
    have hs : inner ℂ (A ⟨v k, h0⟩) (v (k + 1)) = inner ℂ (v k) (A ⟨v (k + 1), h1⟩) :=
      hA ⟨v k, h0⟩ ⟨v (k + 1), h1⟩
    have h : inner ℂ (v (k + 1)) (v (k + 1)) = inner ℂ (v k) (v (k + 2)) := by
      calc inner ℂ (v (k + 1)) (v (k + 1))
          = inner ℂ (A ⟨v k, h0⟩ - (e : ℂ) • v k) (v (k + 1)) := by rw [← e0]
        _ = inner ℂ (v k) (A ⟨v (k + 1), h1⟩ - (e : ℂ) • v (k + 1)) := by
          rw [inner_sub_left, inner_sub_right, hs, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal]
        _ = inner ℂ (v k) (v (k + 2)) := by rw [← e1]
    have h2 : ‖v (k + 1)‖ ^ 2 = ‖(inner ℂ (v k) (v (k + 2)) : ℂ)‖ := by
      rw [← h, inner_self_eq_norm_sq_to_K]
      simp
    rw [h2]
    exact norm_inner_le_norm _ _
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖v k‖ := by
    rcases (norm_nonneg (v k)).lt_or_eq with h | h
    · exact h
    · have h1 := hconv k
      rw [← h, zero_mul] at h1
      rw [← h, mul_zero] at hlt
      nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = ‖v (k + 1)‖ / ‖v k‖ := ⟨_, rfl⟩
  have hqΛ : Λ < q := by rw [hq, lt_div_iff₀ hpos]; exact hlt
  have hq0 : 0 < q := hΛ.trans_lt hqΛ
  have grow : ∀ n, 0 < ‖v (k + n)‖ ∧ q * ‖v (k + n)‖ ≤ ‖v (k + n + 1)‖ := fun n => by
    induction n with
    | zero => exact ⟨hpos, by rw [hq, add_zero, div_mul_cancel₀ _ hpos.ne']⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : 0 < ‖v (k + n + 1)‖ := (mul_pos hq0 h1).trans_le h2
      refine ⟨h3, ?_⟩
      have h4 := hconv (k + n)
      have h5 : ‖v (k + n)‖ * (q * ‖v (k + n + 1)‖) ≤ ‖v (k + n)‖ * ‖v (k + n + 2)‖ := by
        nlinarith
      exact le_of_mul_le_mul_left h5 h1
  have low : ∀ n, q ^ n * ‖v k‖ ≤ ‖v (k + n)‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc q ^ (n + 1) * ‖v k‖ = q * (q ^ n * ‖v k‖) := by ring
        _ ≤ q * ‖v (k + n)‖ := mul_le_mul_of_nonneg_left ih hq0.le
        _ ≤ _ := (grow n).2
  have hbd : ∀ n, ‖v k‖ ≤ (C * Λ ^ k) * (Λ / q) ^ n := fun n => by
    have h := (low n).trans (hC (k + n))
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hq0 n)]
    calc ‖v k‖ * q ^ n = q ^ n * ‖v k‖ := mul_comm _ _
      _ ≤ _ := h
      _ = _ := by rw [pow_add, mul_assoc]
  have ht : Filter.Tendsto (fun n => (C * Λ ^ k) * (Λ / q) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hΛ hq0.le)
      ((div_lt_one hq0).2 hqΛ)).const_mul (C * Λ ^ k)
  exact absurd (ge_of_tendsto' ht hbd) (not_le.2 hpos)

/-- The operator norm of a product of two projections is a bound on overlaps. -/
theorem norm_starProjection_comp_le_iff {F G : Submodule ℂ E} [F.HasOrthogonalProjection]
    [G.HasOrthogonalProjection] {t : ℝ} (ht : 0 ≤ t) :
    ‖F.starProjection ∘L G.starProjection‖ ≤ t ↔
      ∀ f ∈ F, ∀ g ∈ G, ‖(inner ℂ f g : ℂ)‖ ≤ t * ‖f‖ * ‖g‖ := by
  constructor
  · intro h f hf g hg
    have e : (inner ℂ f g : ℂ) = inner ℂ f ((F.starProjection ∘L G.starProjection) g) := by
      rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hg,
        ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hf]
    rw [e]
    calc _ ≤ ‖f‖ * ‖(F.starProjection ∘L G.starProjection) g‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (t * ‖g‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ h g) (norm_nonneg f)
      _ = _ := by ring
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
    obtain ⟨y, hy⟩ : ∃ y, y = (F.starProjection ∘L G.starProjection) x := ⟨_, rfl⟩
    have hyF : y ∈ F := by rw [hy]; exact Submodule.starProjection_apply_mem F _
    have h1 := h y hyF (G.starProjection x) (Submodule.starProjection_apply_mem G _)
    have e : (inner ℂ y (G.starProjection x) : ℂ) = inner ℂ y y := by
      calc (inner ℂ y (G.starProjection x) : ℂ)
          = inner ℂ (F.starProjection y) (G.starProjection x) := by
            rw [Submodule.starProjection_eq_self_iff.2 hyF]
        _ = inner ℂ y (F.starProjection (G.starProjection x)) :=
            Submodule.inner_starProjection_left_eq_right F _ _
        _ = inner ℂ y y := by rw [hy, ContinuousLinearMap.comp_apply]
    have h2 : ‖(inner ℂ y y : ℂ)‖ = ‖y‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [e, h2] at h1
    rw [← hy]
    have h3 : ‖G.starProjection x‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le G x
    rcases (norm_nonneg y).lt_or_eq with h0 | h0
    · have h4 : ‖y‖ * ‖y‖ ≤ ‖y‖ * (t * ‖G.starProjection x‖) := by nlinarith
      exact (le_of_mul_le_mul_left h4 h0).trans (mul_le_mul_of_nonneg_left h3 ht)
    · rw [← h0]; positivity

end LowEnergyChecks

/-- In the band `[0, Λ]` one has `‖(H_N − inf H_N) f‖ ≤ Λ ‖f‖`. -/
theorem norm_hamiltonian_sub_le {N : ℕ} {mol : Molecule} {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : AntisymL2 N}
    (hf : f ∈ lowEnergySpace (hamiltonian N mol) (E_hartree N mol) Λ) :
    ∃ h : f ∈ (hamiltonian N mol).domain,
      ‖hamiltonian N mol ⟨f, h⟩ - (E_hartree N mol : ℂ) • f‖ ≤ Λ * ‖f‖ := by
  obtain ⟨v, hv, C, hC⟩ := hf
  have hsa := (hamiltonian_spec N mol).selfAdjoint
  have hA : (hamiltonian N mol).IsFormalAdjoint (hamiltonian N mol) := by
    have h1 := LinearPMap.adjoint_isFormalAdjoint hsa.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hsa] at h1
  have h := norm_powerSeq_le hA hΛ hv hC 0
  obtain ⟨h0, e0⟩ := hv.succ 0
  rw [e0] at h
  obtain rfl := hv.zero
  exact ⟨h0, h⟩

/-- One spin-orbital integral: `Σ_t ∫ conj(φ(y,t)) χ(y,t) dy = ⟪φ, χ⟫`. -/
theorem sum_integral_component (φ χ : Orbital) :
    ∑ t : Fin 2, ∫ y, starRingEnd ℂ ((φ y) t) * (χ y) t = inner ℂ φ χ := by
  rw [L2.inner_def, ← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  · intro t _
    exact (memLp_component φ t).star.integrable_mul (memLp_component χ t)

/-- The Slater determinant of orthonormal orbitals has norm one. -/
theorem norm_slater {N : ℕ} {φ : Fin N → Orbital} (hφ : Orthonormal ℂ φ) : ‖slater φ‖ = 1 := by
  have key : (inner ℂ (slater φ) (slater φ) : ℂ) = 1 := by
    have hL : ∀ (σ : Equiv.Perm (Fin N)) (s : Spin N),
        MemLp (fun x : Pos N => ∏ j, (φ (σ j) (x j)) (s j)) 2 volume := fun σ s =>
      memLp_prod fun j => memLp_component (φ (σ j)) (s j)
    have h1 : ∀ s : Spin N, (inner ℂ ((slater φ : L2Spin N) s) ((slater φ : L2Spin N) s) : ℂ)
        = ((N.factorial : ℝ)⁻¹ : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ j, ∫ y, starRingEnd ℂ ((φ (σ j) y) (s j)) * (φ (τ j) y) (s j) := fun s => by
      have e := inner_toLp (memLp_slaterFun φ s) (memLp_slaterFun φ s)
      refine e.trans ?_
      have hsq : ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) * ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ)
          = (N.factorial : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have e2 : ∀ x : Pos N, starRingEnd ℂ (slaterFun φ s x) * slaterFun φ s x
          = ((N.factorial : ℝ)⁻¹ : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ∏ j, (starRingEnd ℂ ((φ (σ j) (x j)) (s j)) * (φ (τ j) (x j)) (s j)) := fun x => by
        rw [← hsq]
        simp only [slaterFun, Matrix.det_apply', Matrix.of_apply, map_mul, map_sum, map_prod,
          Complex.conj_ofReal, map_intCast, Finset.prod_mul_distrib, Complex.ofReal_mul]
        rw [mul_mul_mul_comm, Finset.sum_mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        ring
      simp only [e2]
      have hi : ∀ σ τ : Equiv.Perm (Fin N), Integrable fun x : Pos N =>
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ∏ j, (starRingEnd ℂ ((φ (σ j) (x j)) (s j)) * (φ (τ j) (x j)) (s j)) := fun σ τ => by
        refine Integrable.const_mul ?_ _
        simpa only [Finset.prod_mul_distrib, map_prod] using integrable_conj_mul (hL σ s) (hL τ s)
      rw [integral_const_mul, integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi σ τ]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_finsetSum _ fun τ _ => hi σ τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      congr 1
      exact integral_fintype_prod_volume_eq_prod
        (fun j y => starRingEnd ℂ ((φ (σ j) y) (s j)) * (φ (τ j) y) (s j))
    rw [Submodule.coe_inner, PiLp.inner_apply]
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ σ : Equiv.Perm (Fin N), ∑ s : Spin N, ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ j, ∫ y, starRingEnd ℂ ((φ (σ j) y) (s j)) * (φ (τ j) y) (s j) = 1 := fun σ => by
      rw [Finset.sum_comm]
      have h3 : ∀ τ : Equiv.Perm (Fin N), ∑ s : Spin N,
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ j, ∫ y, starRingEnd ℂ ((φ (σ j) y) (s j)) * (φ (τ j) y) (s j)
          = if σ = τ then 1 else 0 := fun τ => by
        rw [← Finset.mul_sum]
        have h4 := (Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
          (fun j t => ∫ y, starRingEnd ℂ ((φ (σ j) y) t) * (φ (τ j) y) t)).symm
        rw [Fintype.piFinset_univ] at h4
        rw [h4]
        simp only [sum_integral_component, orthonormal_iff_ite.1 hφ]
        split_ifs with h
        · subst h
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h5 | h5 <;> simp [h5]
        · obtain ⟨j, hj⟩ : ∃ j, σ j ≠ τ j := by
            by_contra hn
            push Not at hn
            exact h (Equiv.ext hn)
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]
      simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 N.factorial_ne_zero)
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (slater φ)
  rw [key] at h
  have h' : ‖slater φ‖ ^ 2 = 1 := by
    refine Complex.ofReal_eq_one.1 ?_
    rw [Complex.ofReal_pow]
    exact h.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'

/-- The statement about lists contains the statement about one determinant. -/
theorem EnergyTarget.oneDeterminant (h : EnergyTarget) : OneDeterminantTarget := by
  intro zmax Q δ L hδ
  obtain ⟨c, hc, N₀, H⟩ := h zmax Q δ L hδ
  refine ⟨c, hc, N₀, fun N hN mol hmol φ hφ Φ hΦ => ?_⟩
  have h1 := H N hN mol hmol 1 (fun _ => φ) (fun _ => 0)
    (by simpa using Real.one_le_exp (by positivity)) (fun _ => hφ)
    (fun _ => by simpa using (by positivity : 0 ≤ c * (N : ℝ))) Φ ?_
  · rwa [← Φ.norm_toL2_sq, hΦ, norm_slater hφ, one_pow, mul_one] at h1
  · refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 ?_)
    refine Submodule.subset_span ⟨φ, ?_, hΦ.symm⟩
    have e : {i | φ i ∉ Submodule.span ℂ (Set.range φ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi => hi (Submodule.subset_span ⟨i, rfl⟩)
    rw [e, Set.ncard_empty]

/-- The chain of `N` protons at distance `1`. -/
def chain (N : ℕ) : Molecule where
  M := N
  pos i := EuclideanSpace.single 0 ((i : ℕ) : ℝ)
  charge _ := 1

/-- The class is not empty: it contains neutral hydrogen chains of every length `N ≥ 1`. -/
theorem inClass_chain {N : ℕ} (hN : 1 ≤ N) : InClass 1 0 1 1 N (chain N) := by
  have hd : ∀ l m : Fin N, ‖(chain N).pos l - (chain N).pos m‖ = |((l : ℕ) : ℝ) - ((m : ℕ) : ℝ)| :=
    fun l m => by
      have e : (chain N).pos l - (chain N).pos m
          = EuclideanSpace.single 0 (((l : ℕ) : ℝ) - ((m : ℕ) : ℝ)) := by
        ext i
        by_cases hi : i = 0 <;> simp [chain, hi]
      rw [e, PiLp.norm_single, Real.norm_eq_abs]
  refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun l m hlm => ?_, ?_, SimpleGraph.pathGraph N, ?_, ?_⟩
  · refine le_of_le_of_eq ?_ (hd l m).symm
    have h : ((l : ℕ) : ℤ) - ((m : ℕ) : ℤ) ≠ 0 := by
      have := Fin.val_ne_of_ne hlm
      omega
    exact_mod_cast Int.one_le_abs h
  · have h : (chain N).totalCharge = N := by
      change ∑ _ : Fin N, 1 = N
      simp
    rw [h, sub_self, abs_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact SimpleGraph.connected_pathGraph_add_one n
  · have h1 : ∀ l m : Fin N, Set.indicator {m | (SimpleGraph.pathGraph N).Adj l m}
        (fun m => ‖(chain N).pos l - (chain N).pos m‖) m
        ≤ (if (l : ℕ) + 1 = m then 1 else 0) + (if (m : ℕ) + 1 = l then 1 else 0) := fun l m => by
      by_cases h : (SimpleGraph.pathGraph N).Adj l m
      · rw [Set.indicator_of_mem (show m ∈ {m | (SimpleGraph.pathGraph N).Adj l m} from h), hd]
        rcases SimpleGraph.pathGraph_adj.1 h with h | h
        · have h' : ((m : ℕ) : ℝ) = (l : ℕ) + 1 := by exact_mod_cast h.symm
          rw [h']; simp [h]; positivity
        · have h' : ((l : ℕ) : ℝ) = (m : ℕ) + 1 := by exact_mod_cast h.symm
          rw [h']; simp [h]; positivity
      · rw [Set.indicator_of_notMem (show m ∉ {m | (SimpleGraph.pathGraph N).Adj l m} from h)]
        positivity
    have h2 : ∀ l : Fin N, ∑ m : Fin N, (if (l : ℕ) + 1 = m then (1 : ℝ) else 0) ≤ 1 := fun l => by
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (ha.symm.trans hb)
    have h3 : ∑ l : Fin N, ∑ m : Fin N, Set.indicator {m | (SimpleGraph.pathGraph N).Adj l m}
        (fun m => ‖(chain N).pos l - (chain N).pos m‖) m ≤ N + N := by
      refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => h1 l m).trans ?_
      simp only [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · simpa using Finset.sum_le_sum fun (l : Fin N) (_ : l ∈ Finset.univ) => h2 l
      · rw [Finset.sum_comm]
        simpa using Finset.sum_le_sum fun (l : Fin N) (_ : l ∈ Finset.univ) => h2 l
    rw [one_mul]
    exact (div_le_iff₀ two_pos).2 (h3.trans (by linarith))

end Results.Wall
