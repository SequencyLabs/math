/-
D69N formalization, the route to `WitnessHartree`: general lemmas for the node C1 of `BLUEPRINT.md`
(`D69N/Route/UnionMargins.lean`) and for `D69N/Route/UnionFrame.lean`.  Nothing is assumed, except
that `C1.gsE_array_ge` has the conclusion of M6 as a visible hypothesis.
-/
module

public import D69N.Route.StatementsStage2
public import D69N.Route.CoreEnergy
public import D69N.Route.Localisation
public import D69N.Spectrum.FormSpace

/-!
# Lemmas for node C1: Bessel's inequality, crude bounds for arrays

* `C1.toHilb` is the element of the Hilbert space `L2Spin k` given by an `L²` wavefunction.  With
  it, `C1.defect_nonneg` is Bessel's inequality `‖f‖² ≥ ∑_i |⟨u_i, f⟩|²` for an orthonormal frame,
  and `C1.excOn_nonneg` is its integral over the electrons outside a group.
* `C1.abs_refPot_le`, `C1.abs_B_le`, `C1.abs_v_le`: the potentials and interactions of the mean
  charges of an array, with a kernel `w ≤ c₀/s`, are at most a constant times `1/s`.
* `C1.le_misplaced`: the misplaced charge of a labelling of `n` electrons is at least `|n - Z|`.
* `C1.gsE_array_ge`: M6 without the excited mass, as a lower bound for the ground state energy of
  `n` electrons in the field of an array.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N

variable {n k r : ℕ}

namespace C1

/-! ## Wavefunctions in the Hilbert space, Bessel's inequality -/

theorem nSq_nonneg (Ψ : Wavefn n) : 0 ≤ nSq Ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- An `L²` wavefunction as an element of the Hilbert space `L²((ℝ³)^k; ℂ^(2^k))`. -/
noncomputable def toHilb (f : Wavefn k) (hf : L2 f) : L2Spin k :=
  WithLp.toLp 2 fun s => (hf s).toLp (f s)

/-- The inner product of the Hilbert space is `ovl`. -/
theorem inner_toHilb {f g : Wavefn k} (hf : L2 f) (hg : L2 g) :
    inner ℂ (toHilb f hf) (toHilb g hg) = ovl f g := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hf s).coeFn_toLp, (hg s).coeFn_toLp] with x h1 h2
  simp only [toHilb, h1, h2, RCLike.inner_apply]
  ring

/-- The square of the norm of the Hilbert space is `nSq`. -/
theorem norm_toHilb_sq {f : Wavefn k} (hf : L2 f) : ‖toHilb f hf‖ ^ 2 = nSq f := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => norm_toLp_sq (hf s)

/-- The inner product of two states is `ovl`. -/
theorem inner_toL2 (Φ Ψ : H1State n) : inner ℂ Φ.toL2 Ψ.toL2 = ovl Φ.ψ Ψ.ψ :=
  inner_toHilb Φ.ψ_memLp Ψ.ψ_memLp

/-- The elements of a frame are normalised. -/
theorem nSq_eq_one_of_frame {u : Fin r → Wavefn k} (hu : Frame u) (i : Fin r) :
    nSq (u i) = 1 := by
  have h := hu.2 i i
  rw [ovl_self, ite_eq_left rfl] at h
  exact_mod_cast h

/-- **Bessel's inequality** `∑_i |⟨u_i, f⟩|² ≤ ‖f‖²` for an orthonormal frame: the defect is
nonnegative. -/
theorem defect_nonneg {u : Fin r → Wavefn k} (hu : Frame u) {f : Wavefn k} (hf : L2 f) :
    0 ≤ defect u f := by
  have ho : Orthonormal ℂ fun i => toHilb (u i) (hu.1 i) :=
    orthonormal_iff_ite.2 fun i j => by rw [inner_toHilb, hu.2]
  have h := ho.sum_inner_products_le (toHilb f hf) (s := Finset.univ)
  simp only [inner_toHilb, norm_toHilb_sq] at h
  exact sub_nonneg.2 h

/-- The fibres of a test function over the electrons outside a group are in `L²`. -/
theorem fibre_L2 {S : Finset (Fin n)} (h : S.card = k) {J : Wavefn n} (hJ : Smooth J)
    (t' : {j // j ∉ S} → Fin 2) (z : {j // j ∉ S} → E3) : L2 (fibre S h J t' z) := fun s => by
  have hc : Continuous fun y : Pos k => glue S h y z := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ S
    · simp only [glue_of_mem h _ _ hj]
      exact continuous_apply _
    · simp only [glue_of_notMem h _ _ hj]
      exact continuous_const
  have hl : Function.LeftInverse (fun (x : Pos n) i => x (S.orderIsoOfFin h i))
      fun y : Pos k => glue S h y z := fun y => by
    funext i
    have h1 := glue_of_mem h y z (S.orderIsoOfFin h i).2
    exact h1.trans (congrArg y ((S.orderIsoOfFin h).symm_apply_apply i))
  have he := hl.isClosedEmbedding (by fun_prop) hc
  exact ((hJ (glue S h s t')).1.continuous.comp hc).memLp_of_hasCompactSupport
    ((hJ (glue S h s t')).2.comp_isClosedEmbedding he)

/-- The excited mass of a test function is nonnegative. -/
theorem excOn_nonneg {u : Fin r → Wavefn k} (hu : Frame u) {S : Finset (Fin n)}
    (h : S.card = k) {J : Wavefn n} (hJ : Smooth J) : 0 ≤ excOn u S h J :=
  Finset.sum_nonneg fun t' _ => integral_nonneg fun z => defect_nonneg hu (fibre_L2 h hJ t' z)

/-! ## Crude bounds for the mean charges of an array -/

/-- The mean of a function bounded by `M` in a normalised state is at most `M`. -/
theorem abs_mean_le {v : Wavefn k} (hv : L2 v) (h1 : nSq v = 1) {F : Pos k → ℝ} {M : ℝ}
    (hF : ∀ x, |F x| ≤ M) : |mean v F| ≤ M := by
  have h : ∀ s, |∫ x, F x * ‖v s x‖ ^ 2| ≤ M * ∫ x, ‖v s x‖ ^ 2 := fun s => by
    have hi : Integrable fun x => ‖v s x‖ ^ 2 := (hv s).integrable_norm_pow two_ne_zero
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.const_mul M) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hF x) (sq_nonneg _)
  calc |mean v F| ≤ ∑ s, |∫ x, F x * ‖v s x‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, M * ∫ x, ‖v s x‖ ^ 2 := Finset.sum_le_sum fun s _ => h s
    _ = M := by rw [← Finset.mul_sum]; exact (congrArg _ h1).trans (mul_one M)

/-- For a function bounded by `M`, the difference of its sum over the protons of a cell and its mean
over the electrons in the reference state is at most `2 Z₀ M`. -/
theorem abs_sum_sub_mean_le {q : Quality} {b η e : ℝ} {y : E3} {Y : Finset E3} {Z : ℕ}
    {u : Fin (r + 1) → Wavefn Z} (hc : IsCell q b η y Y Z u e) {F G : E3 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ x, |F x| ≤ M) (hG : ∀ x, |G x| ≤ M) :
    |∑ a ∈ Y, F a - mean (u 0) fun x => ∑ j, G (x j)| ≤ 2 * (q.Z₀ * M) := by
  have hZ : (Z : ℝ) ≤ q.Z₀ := by exact_mod_cast hc.card_le
  have h1 : |∑ a ∈ Y, F a| ≤ q.Z₀ * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ M fun a _ => hF a).trans ?_)
    rw [hc.card_eq, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hZ hM
  have h2 : |mean (u 0) fun x => ∑ j, G (x j)| ≤ q.Z₀ * M := by
    refine abs_mean_le (hc.frame.1 0) (nSq_eq_one_of_frame hc.frame 0) fun x => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ M fun j _ => hG (x j)).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hZ hM
  exact (abs_sub _ _).trans (by linarith)

section Array
variable {A : Arr} {q : Quality} {b η d row s : ℝ} {w : E3 → ℝ}

/-- The potential of the mean charge of a site is at most `2 Z₀ c₀/s`. -/
theorem abs_refPot_le (hA : A.Ok q b η d row) (hw : IsKernel q.c₀ s w) (i : Fin A.m) (z : E3) :
    |A.refPot w i z| ≤ 2 * (q.Z₀ * (q.c₀ / s)) := by
  have h : ∀ x, |w (z - x)| ≤ q.c₀ / s := fun x => by
    rw [abs_of_nonneg (hw.nonneg _)]
    exact hw.le_const _
  exact abs_sum_sub_mean_le (F := fun x => w (z - x)) (G := fun x => w (z - x)) (hA.cell i)
    ((hw.nonneg 0).trans (hw.le_const 0)) h h

/-- The mean potential of `m` sites is at most `m` times `2 Z₀ c₀/s`. -/
theorem abs_B_le (hA : A.Ok q b η d row) (hw : IsKernel q.c₀ s w) (z : E3) :
    |A.B w z| ≤ A.m * (2 * (q.Z₀ * (q.c₀ / s))) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => abs_refPot_le hA hw i z).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The interaction of the mean charges of two sites is at most `4 Z₀² c₀/s`. -/
theorem abs_v_le (hA : A.Ok q b η d row) (hw : IsKernel q.c₀ s w) (i l : Fin A.m) :
    |A.v w i l| ≤ 2 * (q.Z₀ * (2 * (q.Z₀ * (q.c₀ / s)))) := by
  have h0 : 0 ≤ q.c₀ / s := (hw.nonneg 0).trans (hw.le_const 0)
  exact abs_sum_sub_mean_le (F := A.refPot w l) (G := A.refPot w l) (hA.cell i) (by positivity)
    (abs_refPot_le hA hw l) (abs_refPot_le hA hw l)

end Array

/-! ## The energy of an array for any number of electrons -/

/-- The misplaced charge of a labelling of `n` electrons is at least `|n - Z|`. -/
theorem le_misplaced (A : Arr) (lab : Fin n → Option (Fin A.m)) :
    |(n : ℝ) - A.Ztot| ≤ A.misplaced lab := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := lab) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at h1
  have h2 : (n : ℝ) = (grp lab none).card + ∑ i, ((grp lab (some i)).card : ℝ) := by
    exact_mod_cast h1
  have h3 : (n : ℝ) - A.Ztot = (grp lab none).card
      + ∑ i, (((grp lab (some i)).card : ℝ) - A.Z i) := by
    rw [Finset.sum_sub_distrib, h2, Arr.Ztot]
    push_cast
    ring
  rw [h3, Arr.misplaced]
  refine (abs_add_le _ _).trans (add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _))
  rw [Nat.abs_cast]

/-- **The energy of `n` electrons in the field of an array.**  If the conclusion of M6 holds for the
array `A` with the constants `C`, `c₁`, then
`W - C m (b⁴ row² + η) + c₁ |n - Z| ≤ E_{tot}(n) + μ (n - Z)` for every `n`. -/
theorem gsE_array_ge {q : Quality} {A : Arr} {b η d row μ C c₁ : ℝ}
    {w : E3 → ℝ} {χ : Option (Fin A.m) → E3 → ℝ} (hc : 0 < c₁)
    (hA : ArrayHyp q C A b η d row μ w χ)
    (h6 : ∀ (n : ℕ) (Ψ : Wavefn n), Smooth Ψ → Antisymm Ψ →
      (A.W w - C * A.m * (b ^ 4 * row ^ 2 + η)) * nSq Ψ + c₁ * (A.exc χ Ψ + A.mis χ Ψ)
        ≤ formOn A.tot Finset.univ Ψ + μ * ((n : ℝ) - A.Ztot) * nSq Ψ) (n : ℕ) :
    A.W w - C * A.m * (b ^ 4 * row ^ 2 + η) + c₁ * |(n : ℝ) - A.Ztot|
      ≤ gsE n A.tot + μ * ((n : ℝ) - A.Ztot) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Ψ, hs, ha, hn, he⟩ := exists_formOn_le_gsE_add n A.tot hε
  have h := h6 n Ψ hs ha
  obtain ⟨e1, -, e3⟩ := A4_Localisation_holds.2 A.m q.A₀ b A.y χ hA.part n Ψ hs
  have hexc : 0 ≤ A.exc χ Ψ := by
    refine Finset.sum_nonneg fun lab _ => Finset.sum_nonneg fun i _ => ?_
    split_ifs with hk
    · exact excOn_nonneg (hA.ok.cell i).frame hk (e3 lab).1
    · exact le_rfl
  have hmis : |(n : ℝ) - A.Ztot| ≤ A.mis χ Ψ := by
    calc |(n : ℝ) - A.Ztot| = ∑ lab, |(n : ℝ) - A.Ztot| * nSq (branch χ lab Ψ) := by
          rw [← Finset.mul_sum, ← e1, hn, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun lab _ =>
          mul_le_mul_of_nonneg_right (le_misplaced A lab) (nSq_nonneg _)
  rw [hn, mul_one, mul_one] at h
  nlinarith [mul_le_mul_of_nonneg_left hmis hc.le, mul_nonneg hc.le hexc]

end C1

end D69N
