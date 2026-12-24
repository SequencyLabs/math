module

public import NextOrder.OneTheorem.Stub.A3
public import NextOrder.OneTheorem.Results.CellTools
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Ground states as finite matrices in an eigenbasis

Node N14 (Lemma 10) of `notes/onetheorem/PROOF.md`; `notes/onetheorem/LEAN-ROUTE.md`, Section 5, D1.

There are no trace class operators here.  An operator `γ` on `L²` of the torus is given by its
matrix `G i j = ⟨φ_i, γφ_j⟩` in an eigenbasis `(e, φ)` of `K = -k²Δ - u`; `0 ≤ γ ≤ 1` means that `G`
and `1 - G` are positive semidefinite (Mathlib's notion for matrices with infinitely many rows: the
quadratic form on vectors with finite support).

* `D1.eig_rot`: a unitary rotation of the eigenfunctions with eigenvalue `0` is again an eigenbasis;
* `D1.exists_state` (**the core lemma**): if `0 ≤ G ≤ 1`, `G i i = 1` for `e_i < 0` and `G i i = 0`
  for `e_i > 0`, then `G` is the matrix of a ground state `∑ θ_i |φ'_i⟩⟨φ'_i|` for another
  eigenbasis `φ'` with the same eigenvalues.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian ComplexOrder

namespace NextOrder.OneTheorem.Upper.D1

variable {d : ℕ} {ℓ k : ℝ} {u : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ}

/-! ## 1. Coefficients -/

theorem tcell_subset (d : ℕ) (ℓ : ℝ) : tcell d ℓ ⊆ Metric.closedBall 0 (d * |ℓ|) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  refine (norm_le_sum x).trans
    ((Finset.sum_le_sum (g := fun _ => |ℓ|) fun i _ => ?_).trans (by simp))
  have h4 := hx i
  rw [abs_of_nonneg h4.1]
  exact h4.2.le.trans (le_abs_self ℓ)

theorem intC {E : Type*} [NormedAddCommGroup E] {F : Pos d → E} (hF : Continuous F) (ℓ : ℝ) :
    IntegrableOn F (tcell d ℓ) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set (tcell_subset d ℓ)

theorem memC {f : Pos d → ℂ} (hf : Continuous f) (ℓ : ℝ) :
    MemLp f 2 (volume.restrict (tcell d ℓ)) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 (intC (hf.norm.pow 2) ℓ)

theorem int_ec (hφ : ∀ i, Continuous (φ i)) {f : Pos d → ℂ}
    (hf : MemLp f 2 (volume.restrict (tcell d ℓ))) (i : ℕ) :
    IntegrableOn (fun x => conj (φ i x) * f x) (tcell d ℓ) :=
  (memC (hφ i) ℓ).star.integrable_mul hf

theorem ec_sum (hφ : ∀ i, Continuous (φ i)) {ι : Type*} (s : Finset ι) {f : ι → Pos d → ℂ}
    (hf : ∀ j, Continuous (f j)) (c : ι → ℂ) (i : ℕ) :
    ec ℓ φ (fun x => ∑ j ∈ s, c j * f j x) i = ∑ j ∈ s, c j * ec ℓ φ (f j) i := by
  simp only [ec, Finset.mul_sum, mul_left_comm _ (c _)]
  rw [integral_finsetSum _ fun j _ => (int_ec hφ (memC (hf j) ℓ) i).const_mul _]
  simp only [integral_const_mul]

theorem ec_self (hE : Eig ℓ k u e φ) (i j : ℕ) : ec ℓ φ (φ i) j = if j = i then 1 else 0 :=
  hE.orth j i

theorem conj_ec (ψ : ℕ → Pos d → ℂ) (i l : ℕ) :
    conj (ec ℓ φ (ψ l) i) = ec ℓ ψ (φ i) l := by
  simp only [ec]
  rw [← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

theorem hasSum_sq (hE : Eig ℓ k u e φ) {f : Pos d → ℂ} (hf : Continuous f) :
    HasSum (fun i => ‖ec ℓ φ f i‖ ^ 2) (∫ x in tcell d ℓ, ‖f x‖ ^ 2) :=
  hE.complete f (memC hf ℓ)

/-- A continuous periodic function is given by its coefficients. -/
theorem eq_of_ec (hE : Eig ℓ k u e φ) (hℓ : 0 < ℓ) {f g : Pos d → ℂ} (hf : Continuous f)
    (hfp : Geom.Invariant f (.periodic ℓ)) (hg : Continuous g)
    (hgp : Geom.Invariant g (.periodic ℓ)) (h : ∀ i, ec ℓ φ f i = ec ℓ φ g i) (x : Pos d) :
    f x = g x := by
  have hφ : ∀ i, Continuous (φ i) := fun i => (hE.smooth i).continuous
  have c1 : Continuous fun x => f x - g x := hf.sub hg
  have h1 := hasSum_sq hE c1
  have h2 : ∀ i, ec ℓ φ (fun x => f x - g x) i = 0 := fun i => by
    simp only [ec, mul_sub]
    rw [integral_sub (int_ec hφ (memC hf ℓ) i) (int_ec hφ (memC hg ℓ) i)]
    exact sub_eq_zero.2 (h i)
  simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  have h3 := hasSum_zero.unique h1
  have h4 : ∫⁻ x in tcell d ℓ, ENNReal.ofReal (‖f x - g x‖ ^ 2) = 0 := by
    have h7 : IntegrableOn (fun x => ‖f x - g x‖ ^ 2) (tcell d ℓ) := intC (c1.norm.pow 2) ℓ
    rw [← ofReal_integral_eq_lintegral_ofReal h7 (.of_forall fun x => sq_nonneg _), ← h3,
      ENNReal.ofReal_zero]
  have h5 : ∫⁻ x, ENNReal.ofReal (‖f x - g x‖ ^ 2) = 0 := by
    rw [(isTiling_iff_loc.1 (isTiling_statementCell (d := d) hℓ)).lintegral_eq]
    refine tsum_eq_zero_iff.2 fun a => ?_
    rw [← h4]
    refine lintegral_congr fun x => ?_
    have e1 : f (x + latt ℓ a) = f x := hfp a x
    have e2 : g (x + latt ℓ a) = g x := hgp a x
    rw [e1, e2]
  rw [lintegral_eq_zero_iff (by fun_prop)] at h5
  refine congrFun ((Continuous.ae_eq_iff_eq volume hf hg).1 (h5.mono fun x hx => ?_)) x
  have h6 : ‖f x - g x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h6 (sq_nonneg _))))

/-! ## 2. Rotations in the kernel -/

/-- The basis `φ`, rotated by the matrix `U` in the span of the `φ_z`, `z ∈ Z`. -/
noncomputable def rot (φ : ℕ → Pos d → ℂ) {Z : Finset ℕ} (U : Matrix Z Z ℂ) (i : ℕ) (x : Pos d) :
    ℂ := if h : i ∈ Z then ∑ z : Z, U z ⟨i, h⟩ * φ z x else φ i x

theorem rot_mem {Z : Finset ℕ} (U : Matrix Z Z ℂ) {i : ℕ} (h : i ∈ Z) :
    rot φ U i = fun x => ∑ z : Z, U z ⟨i, h⟩ * φ z x := by
  funext x; simp only [rot, h, dite_true]

theorem rot_notMem {Z : Finset ℕ} (U : Matrix Z Z ℂ) {i : ℕ} (h : i ∉ Z) : rot φ U i = φ i := by
  funext x; simp only [rot, h, dite_false]

theorem ec_rot_mem (hφ : ∀ i, Continuous (φ i)) {Z : Finset ℕ} (U : Matrix Z Z ℂ) {i : ℕ}
    (h : i ∈ Z) {f : Pos d → ℂ} (hf : MemLp f 2 (volume.restrict (tcell d ℓ))) :
    ec ℓ (rot φ U) f i = ∑ z : Z, conj (U z ⟨i, h⟩) * ec ℓ φ f z := by
  simp only [ec, rot_mem U h, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun j _ => (int_ec hφ hf _).const_mul _]
  simp only [integral_const_mul]

theorem ec_rot_notMem {Z : Finset ℕ} (U : Matrix Z Z ℂ) {i : ℕ} (h : i ∉ Z) (f : Pos d → ℂ) :
    ec ℓ (rot φ U) f i = ec ℓ φ f i := by
  simp only [ec, rot_notMem U h]

theorem unitary_col {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : star U * U = 1) (i j : n) :
    ∑ z, conj (U z i) * U z j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hU i) j
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

theorem unitary_norm {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U * star U = 1) (c : n → ℂ) :
    ∑ i, ‖∑ z, conj (U z i) * c z‖ ^ 2 = ∑ z, ‖c z‖ ^ 2 := by
  have h2 : ∀ (y : n → ℂ), ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = ∑ i, y i * conj (y i) := fun y => by
    push_cast
    exact Finset.sum_congr rfl fun i _ => (Complex.mul_conj' (y i)).symm
  have h3 : ∀ z w, ∑ i, conj (U z i) * U w i = if z = w then 1 else 0 := fun z w => by
    have := congrFun (congrFun hU w) z
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [eq_comm (a := z), ← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  apply Complex.ofReal_injective
  rw [h2, h2]
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  have : ∀ w, ∑ i, conj (U z i) * c z * (U w i * conj (c w)) =
      (if z = w then 1 else 0) * (c z * conj (c w)) := fun w => by
    rw [← h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [this]

theorem laplacian_sum {ι : Type*} (s : Finset ι) {f : ι → Pos d → ℂ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (c : ι → ℂ) (x : Pos d) :
    Δ (fun x => ∑ j ∈ s, c j * f j x) x = ∑ j ∈ s, c j * Δ (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 : ContDiffAt ℝ 2 (c a • f a) x :=
      ((hf a).of_le (by simp)).contDiffAt.const_smul (c a)
    have h2 : ContDiffAt ℝ 2 (fun x => ∑ j ∈ s, c j * f j x) x :=
      (ContDiff.sum fun j _ => contDiff_const.mul ((hf j).of_le (by simp))).contDiffAt
    have h3 := h1.laplacian_add h2
    rw [InnerProductSpace.laplacian_smul _ ((hf a).of_le (by simp)).contDiffAt, ih] at h3
    exact h3

/-- **Rotations.** The functions `φ_z`, `z ∈ Z`, with eigenvalue `0` may be rotated by a unitary
matrix. -/
theorem eig_rot (hE : Eig ℓ k u e φ) {Z : Finset ℕ} (hZ : ∀ i ∈ Z, e i = 0) {U : Matrix Z Z ℂ}
    (hU : star U * U = 1) (hU' : U * star U = 1) : Eig ℓ k u e (rot φ U) := by
  have hφ : ∀ i, Continuous (φ i) := fun i => (hE.smooth i).continuous
  have hs : ∀ i, ContDiff ℝ ∞ (rot φ U i) := fun i => by
    by_cases h : i ∈ Z
    · rw [rot_mem U h]
      exact ContDiff.sum fun j _ => contDiff_const.mul (hE.smooth _)
    · rw [rot_notMem U h]; exact hE.smooth i
  refine ⟨hs, fun i a x => ?_, fun i j => ?_, fun i x => ?_, fun f hf => ?_, hE.tendsto⟩
  · by_cases h : i ∈ Z
    · simp only [rot_mem U h, hE.per _ a x]
    · simp only [rot_notMem U h, hE.per i a x]
  · change ec ℓ (rot φ U) (rot φ U j) i = _
    by_cases hj : j ∈ Z
    · have h1 : ∀ m : Z, ec ℓ φ (rot φ U j) m = U m ⟨j, hj⟩ := fun m => by
        rw [rot_mem U hj, ec_sum hφ _ fun z : Z => hφ z]
        simp only [ec_self hE, Subtype.coe_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      by_cases hi : i ∈ Z
      · rw [ec_rot_mem hφ U hi (memC (hs j).continuous ℓ)]
        simp only [h1]
        rw [unitary_col hU]
        simp
      · have h2 : i ≠ j := fun h => hi (h ▸ hj)
        rw [ec_rot_notMem U hi, rot_mem U hj, ec_sum hφ _ fun z : Z => hφ z]
        simp only [ec_self hE, h2, ite_false]
        refine Finset.sum_eq_zero fun b _ => ?_
        have h3 : i ≠ b := fun h => hi (h ▸ b.2)
        simp only [h3, ite_false, mul_zero]
    · rw [rot_notMem U hj]
      by_cases hi : i ∈ Z
      · have h2 : i ≠ j := fun h => hj (h ▸ hi)
        rw [ec_rot_mem hφ U hi (memC (hφ j) ℓ)]
        simp only [ec_self hE, h2, ite_false]
        refine Finset.sum_eq_zero fun b _ => ?_
        have h3 : (b : ℕ) ≠ j := fun h => hj (h ▸ b.2)
        simp only [h3, ite_false, mul_zero]
      · rw [ec_rot_notMem U hi, ec_self hE]
  · by_cases h : i ∈ Z
    · rw [rot_mem U h, laplacian_sum _ fun j : Z => hE.smooth j, hZ i h, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Complex.ofReal_zero, zero_mul]
      refine Finset.sum_eq_zero fun z _ => ?_
      have h1 := hE.eig z x
      rw [hZ z z.2, Complex.ofReal_zero, zero_mul] at h1
      linear_combination U z ⟨i, h⟩ * h1
    · rw [rot_notMem U h]; exact hE.eig i x
  · have h1 := hE.complete f hf
    have h2 : HasSum (fun i => ‖ec ℓ (rot φ U) f i‖ ^ 2 - ‖ec ℓ φ f i‖ ^ 2)
        (∑ i ∈ Z, (‖ec ℓ (rot φ U) f i‖ ^ 2 - ‖ec ℓ φ f i‖ ^ 2)) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by rw [ec_rot_notMem U hi, sub_self]
    have h3 : ∑ i ∈ Z, (‖ec ℓ (rot φ U) f i‖ ^ 2 - ‖ec ℓ φ f i‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_coe_sort Z, ← Finset.sum_coe_sort Z,
        ← unitary_norm hU' fun z : Z => ec ℓ φ f z]
      exact Finset.sum_congr rfl fun i _ => by rw [ec_rot_mem hφ U i.2 hf]
    rw [h3] at h2
    have h4 := h1.add h2
    simpa [ec] using h4

/-! ## 3. The core lemma -/

theorem psd_apply_sq_le {n : Type*} {G : Matrix n n ℂ} (hG : G.PosSemidef) (i j : n) :
    ‖G i j‖ ^ 2 ≤ (G i i).re * (G j j).re := by
  have h1 := (hG.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h1
  have h2 : ∀ a, (G a a).im = 0 := fun a => (Complex.le_def.1 (hG.diag_nonneg (i := a))).2.symm
  have h3 : G j i = conj (G i j) := (hG.1.apply j i).symm
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h3] at h1
  have h4 := (Complex.le_def.1 h1).1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h4
  simpa [h2, ← Complex.ofReal_pow] using h4

theorem psd_apply_eq_zero {n : Type*} {G : Matrix n n ℂ} (hG : G.PosSemidef) {i j : n}
    (h : G i i = 0 ∨ G j j = 0) : G i j = 0 := by
  have h1 := psd_apply_sq_le hG i j
  have h2 : (G i i).re * (G j j).re = 0 := by rcases h with h | h <;> simp [h]
  rw [h2] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

/-- The diagonal form of a matrix `0 ≤ H ≤ 1`. -/
theorem exists_unitary {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (h0 : H.PosSemidef) (h1 : (1 - H).PosSemidef) : ∃ (U : Matrix n n ℂ) (t : n → ℝ),
      star U * U = 1 ∧ U * star U = 1 ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      ∀ i j, H i j = ∑ z, t z * U i z * conj (U j z) := by
  refine ⟨h0.1.eigenvectorUnitary, h0.1.eigenvalues, Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _, fun i => ⟨h0.eigenvalues_nonneg i, ?_⟩, fun i j => ?_⟩
  · have h2 := (Complex.le_def.1 (h1.dotProduct_mulVec_nonneg (h0.1.eigenvectorBasis i))).1
    have h3 := h0.1.eigenvalues_eq i
    have h4 : star ⇑(h0.1.eigenvectorBasis i) ⬝ᵥ ⇑(h0.1.eigenvectorBasis i) = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, h0.1.eigenvectorBasis.orthonormal.1 i]
      simp
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, h4] at h2
    simp only [Complex.zero_re, Complex.sub_re, Complex.one_re] at h2
    change h0.1.eigenvalues i = Complex.re _ at h3
    linarith
  · have h2 := congrFun (congrFun h0.1.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [Function.comp_apply, Matrix.star_apply]
    change _ * ((h0.1.eigenvalues z : ℝ) : ℂ) * conj _ = _
    ring

/-- **The core lemma.** Let `G` be the matrix of an operator `0 ≤ γ ≤ 1` in the eigenbasis `φ` of
`K`, with `⟨φ_i, γφ_i⟩ = 1` for `e_i < 0` and `= 0` for `e_i > 0`.  Then `γ` is a ground state of
`K`: there is an eigenbasis, with the same eigenvalues, which consists of eigenvectors of `γ`. -/
theorem exists_state (hE : Eig ℓ k u e φ) {F : Finset ℕ} (hF : ∀ i, i ∉ F → 0 < e i)
    {G : Matrix ℕ ℕ ℂ} (h0 : G.PosSemidef) (h1 : (1 - G).PosSemidef)
    (hneg : ∀ i, e i < 0 → G i i = 1) (hpos : ∀ i, 0 < e i → G i i = 0) :
    ∃ φ' θ, Eig ℓ k u e φ' ∧ Occ e θ ∧
      (∀ x, ((rhoT φ' θ x : ℝ) : ℂ) = ∑ i ∈ F, ∑ j ∈ F, G i j * φ i x * conj (φ j x)) ∧
      ((∑' i, θ i : ℝ) : ℂ) = ∑ i ∈ F, G i i := by
  classical
  set Z : Finset ℕ := F.filter fun i => e i = 0 with hZd
  have hZ : ∀ i ∈ Z, e i = 0 := fun i hi => (Finset.mem_filter.1 hi).2
  have hZ' : ∀ i, e i = 0 → i ∈ Z := fun i hi => Finset.mem_filter.2
    ⟨by by_contra h; exact (hF i h).ne' hi, hi⟩
  have h2 : (1 - G.submatrix (Subtype.val : Z → ℕ) Subtype.val).PosSemidef := by
    have := h1.submatrix (Subtype.val : Z → ℕ)
    convert this using 1
    ext i j
    simp [Matrix.one_apply]
  obtain ⟨U, t, hU, hU', ht, hH⟩ := exists_unitary (h0.submatrix (Subtype.val : Z → ℕ)) h2
  set θ : ℕ → ℝ := fun i => if h : i ∈ Z then t ⟨i, h⟩ else if e i < 0 then 1 else 0 with hθ
  have t1 : ∀ i (h : i ∈ Z), θ i = t ⟨i, h⟩ := fun i h => by simp only [hθ, h, dite_true]
  have t2 : ∀ i, e i < 0 → θ i = 1 := fun i h => by
    have : i ∉ Z := fun h' => h.ne (hZ i h')
    simp only [hθ, this, h, dite_false, ite_true]
  have t3 : ∀ i, 0 < e i → θ i = 0 := fun i h => by
    have : i ∉ Z := fun h' => h.ne' (hZ i h')
    simp only [hθ, this, not_lt.2 h.le, dite_false, ite_false]
  have hO : Occ e θ := by
    refine ⟨fun i => ?_, t2, t3⟩
    rcases lt_trichotomy (e i) 0 with h | h | h
    · rw [t2 i h]; norm_num
    · rw [t1 i (hZ' i h)]; exact ht _
    · rw [t3 i h]; norm_num
  have g1 : ∀ i j, 0 < e i ∨ 0 < e j → G i j = 0 := fun i j h =>
    psd_apply_eq_zero h0 (h.imp (hpos i) (hpos j))
  have g2 : ∀ i j, e i < 0 ∨ e j < 0 → G i j = if i = j then 1 else 0 := fun i j h => by
    have := psd_apply_eq_zero h1 (i := i) (j := j) (h.imp (fun h => by simp [hneg i h])
      fun h => by simp [hneg j h])
    rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply] at this
    exact this.symm
  have hZF : Z ⊆ F := Finset.filter_subset _ _
  have hsplit : ∀ L R : ℕ → ℂ, (∀ i, e i < 0 ∨ 0 < e i → i ∈ F → L i = R i) →
      ∑ i ∈ Z, L i = ∑ i ∈ Z, R i → ∑ i ∈ F, L i = ∑ i ∈ F, R i := fun L R h h' => by
    rw [← Finset.sum_sdiff hZF, ← Finset.sum_sdiff hZF, h']
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_sdiff] at hi
    exact h i (lt_or_gt_of_ne fun h => hi.2 (hZ' i h)) hi.1
  have hsum : ∀ a : ℕ → ℝ, ∑' i, θ i * a i = ∑ i ∈ F, θ i * a i := fun a =>
    tsum_eq_sum fun i hi => by rw [t3 i (hF i hi), zero_mul]
  refine ⟨rot φ U, θ, eig_rot hE hZ hU hU', hO, fun x => ?_, ?_⟩
  · rw [rhoT, hsum, Complex.ofReal_sum]
    refine hsplit _ _ (fun i hi hiF => ?_) ?_
    · rcases hi with h | h
      · have : i ∉ Z := fun h' => h.ne (hZ i h')
        simp only [t2 i h, g2 i _ (.inl h), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hiF,
          ite_true, rot_notMem U this, Complex.mul_conj']
        push_cast; rfl
      · simp only [t3 i h, g1 i _ (.inl h), zero_mul, Finset.sum_const_zero, Complex.ofReal_zero]
    · have h3 : ∀ i ∈ Z, ∑ j ∈ F, G i j * φ i x * conj (φ j x) =
          ∑ j ∈ Z, G i j * φ i x * conj (φ j x) := fun i hi => by
        refine (Finset.sum_subset hZF fun j hj hj' => ?_).symm
        have h3 : e j ≠ 0 := fun h => hj' (hZ' j h)
        rcases lt_or_gt_of_ne h3 with h4 | h4
        · have h5 : i ≠ j := fun h5 => hj' (h5 ▸ hi)
          rw [g2 i j (.inr h4)]; simp [h5]
        · rw [g1 i j (.inr h4)]; simp
      rw [Finset.sum_congr rfl h3, ← Finset.sum_coe_sort Z, ← Finset.sum_coe_sort Z]
      have h4 : ∀ i : Z, ((θ i * ‖rot φ U i x‖ ^ 2 : ℝ) : ℂ) =
          ∑ z : Z, ∑ w : Z, t i * U z i * conj (U w i) * φ z x * conj (φ w x) := fun i => by
        rw [t1 i i.2, rot_mem U i.2, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
          map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul]; ring
      simp only [h4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_coe_sort Z]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [show G z w = _ from hH z w, Finset.sum_mul, Finset.sum_mul]
  · have h3 := hsum fun _ => 1
    simp only [mul_one] at h3
    rw [h3, Complex.ofReal_sum]
    refine hsplit _ _ (fun i hi hiF => ?_) ?_
    · rcases hi with h | h
      · rw [t2 i h, hneg i h, Complex.ofReal_one]
      · rw [t3 i h, hpos i h, Complex.ofReal_zero]
    · rw [← Finset.sum_coe_sort Z, ← Finset.sum_coe_sort Z]
      have h4 : ∀ i : Z, G i i = ∑ z, t z * U i z * conj (U i z) := fun i => hH i i
      simp only [h4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h5 := unitary_col hU z z
      simp only [ite_true] at h5
      rw [t1 z z.2]
      calc ((t z : ℝ) : ℂ) = t z * ∑ w, conj (U w z) * U w z := by rw [h5, mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring

end NextOrder.OneTheorem.Upper.D1
