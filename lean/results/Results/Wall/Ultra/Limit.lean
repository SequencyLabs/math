import Results.Wall.Defs

/-! Package A51 "Ultra": consequences of the two algebraic properties of the limit map `cl`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology

noncomputable section

namespace Results.Wall

namespace UltraAux

variable {H : ℕ → Type} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
  {𝒦 : Type} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]

/-- A uniformly bounded sequence. -/
def Bdd (x : ∀ k, H k) : Prop := ∃ C, ∀ k, ‖x k‖ ≤ C

/-- The properties of the limit map of `ultraproduct` that are used. -/
structure IsLim (𝒰 : Ultrafilter ℕ) (cl : (∀ k, H k) → 𝒦) : Prop where
  lin : ∀ x y : ∀ k, H k, Bdd x → Bdd y → ∀ c : ℂ, cl (c • x + y) = c • cl x + cl y
  inn : ∀ x y : ∀ k, H k, Bdd x → Bdd y →
    Tendsto (fun k => (inner ℂ (x k) (y k) : ℂ)) 𝒰 (𝓝 (inner ℂ (cl x) (cl y)))

variable {𝒰 : Ultrafilter ℕ} {cl : (∀ k, H k) → 𝒦}

omit [∀ k, InnerProductSpace ℂ (H k)] in
/-- The zero sequence is bounded. -/
lemma bdd_zero : Bdd (0 : ∀ k, H k) := ⟨0, fun k => by simp⟩

omit [∀ k, InnerProductSpace ℂ (H k)] in
/-- Sums of bounded sequences. -/
lemma Bdd.add {x y : ∀ k, H k} (hx : Bdd x) (hy : Bdd y) : Bdd (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, fun k => (norm_add_le _ _).trans (add_le_add (hC k) (hD k))⟩

/-- Multiples of bounded sequences. -/
lemma Bdd.smul {x : ∀ k, H k} (hx : Bdd x) (c : ℂ) : Bdd (c • x) := by
  obtain ⟨C, hC⟩ := hx
  refine ⟨‖c‖ * C, fun k => ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg c)

omit [∀ k, InnerProductSpace ℂ (H k)] in
/-- Finite sums of bounded sequences. -/
lemma Bdd.sum {ι : Type} (s : Finset ι) {x : ι → ∀ k, H k} (hx : ∀ i, Bdd (x i)) :
    Bdd (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i).add ih

/-- The limit of zero. -/
lemma IsLim.zero (h : IsLim 𝒰 cl) : cl 0 = 0 := by
  have h1 := h.lin 0 0 bdd_zero bdd_zero 1
  rw [one_smul, one_smul, add_zero] at h1
  exact left_eq_add.1 h1

/-- The limit map is additive. -/
lemma IsLim.add (h : IsLim 𝒰 cl) {x y : ∀ k, H k} (hx : Bdd x) (hy : Bdd y) :
    cl (x + y) = cl x + cl y := by
  have h1 := h.lin x y hx hy 1
  rwa [one_smul, one_smul] at h1

/-- The limit map is homogeneous. -/
lemma IsLim.smul (h : IsLim 𝒰 cl) {x : ∀ k, H k} (hx : Bdd x) (c : ℂ) :
    cl (c • x) = c • cl x := by
  have h1 := h.lin x 0 hx bdd_zero c
  rwa [add_zero, h.zero, add_zero] at h1

/-- The limit map and finite sums. -/
lemma IsLim.sum (h : IsLim 𝒰 cl) {ι : Type} (s : Finset ι) {x : ι → ∀ k, H k}
    (hx : ∀ i, Bdd (x i)) : cl (∑ i ∈ s, x i) = ∑ i ∈ s, cl (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add (hx i) (Bdd.sum s hx), ih]

/-- Norms converge to the norm of the limit. -/
lemma IsLim.tendsto_norm (h : IsLim 𝒰 cl) {x : ∀ k, H k} (hx : Bdd x) :
    Tendsto (fun k => ‖x k‖) 𝒰 (𝓝 ‖cl x‖) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (h.inn x x hx hx)
  have e : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E),
      (inner ℂ v v : ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : Tendsto (fun k => ‖x k‖ ^ 2) 𝒰 (𝓝 (‖cl x‖ ^ 2)) := by
    rw [← e (cl x)]
    exact h1.congr fun k => e (x k)
  have h3 := h2.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

/-- A uniform bound passes to the limit. -/
lemma IsLim.norm_le (h : IsLim 𝒰 cl) {x : ∀ k, H k} {B : ℝ} (hx : ∀ k, ‖x k‖ ≤ B) :
    ‖cl x‖ ≤ B :=
  le_of_tendsto (h.tendsto_norm ⟨B, hx⟩) (Eventually.of_forall hx)

/-- Two sequences whose difference tends to `0` have the same limit. -/
lemma IsLim.eq_of_tendsto (h : IsLim 𝒰 cl) {x y : ∀ k, H k} (hx : Bdd x) (hy : Bdd y)
    {b : ℕ → ℝ} (hb : ∀ k, ‖x k - y k‖ ≤ b k) (hb0 : Tendsto b 𝒰 (𝓝 0)) : cl x = cl y := by
  have e : x - y = (-1 : ℂ) • y + x := by
    rw [neg_one_smul]
    abel
  have hxy : Bdd (x - y) := e ▸ (hy.smul _).add hx
  have h1 : cl (x - y) = cl x - cl y := by
    rw [e, h.lin y x hy hx, neg_one_smul]
    abel
  have h2 : Tendsto (fun k => ‖(x - y) k‖) 𝒰 (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hb hb0
  have h3 := tendsto_nhds_unique (h.tendsto_norm hxy) h2
  rw [h1, norm_eq_zero, sub_eq_zero] at h3
  exact h3

end UltraAux

end Results.Wall
