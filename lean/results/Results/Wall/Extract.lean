import Results.Wall.Extract.Conj
import Results.Wall.Extract.Sit
import Results.Wall.Cells
import Results.Wall.Minimax
import Results.Wall.Filters
import Results.Wall.Forms

/-! Package A24: from a failure of (4.4) to one window.  Translations are in `Extract/Shift` and
`Extract/Conj`, the assembly of the situation in `Extract/Sit`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- The parameters of the situation seen from one window with corner `q`. -/
def CellData.par {c : Cls} (X : CellData c) (σ : Smear) (h1 : σ.η ≤ X.ρ / 16)
    (h2 : σ.η ≤ c.δ / 16) (q : E3) (hq : q ∈ X.qs) : Par where
  c := c
  ρ := X.ρ
  s₀ := X.s₀
  q := q
  σ := σ
  ρ0 := X.ρ0
  ρ1 := X.ρ1
  s1 := X.s1
  ball := X.ball q hq
  ηρ := h1
  ηδ := h2

namespace ExtractAux

variable {n r : ℕ}

/-- The expectation of an operator in a state. -/
def ex (B : Sec n →L[ℂ] Sec n) (Φ : H1State n) : ℝ := (inner ℂ Φ.toL2 (B Φ.toL2) : ℂ).re

/-- The energy of `H + γM`. -/
theorem en_smul (mol : Molecule) (γ : ℝ) (B : Sec n →L[ℂ] Sec n) (Φ : H1State n) :
    (molHam mol n ((γ : ℂ) • B)).en Φ = energy (1 / 2) 1 mol Φ + γ * ex B Φ := by
  rw [molHam_en]
  congr 1
  unfold ex
  change (inner ℂ Φ.toL2 ((γ : ℂ) • B Φ.toL2) : ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul]

/-- The expectation of `M = Σ_j Σ_α w_{jα} 𝖬_{jα}` term by term. -/
theorem ex_siteOp {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3)
    (w : Fin m → Fin k → ℝ) (Φ : H1State n) :
    ex (siteOp T p w n) Φ = ∑ j, ∑ α, w j α * ex ((T α).op (p j) n) Φ := by
  have h : ∀ x : Sec n, siteOp T p w n x = ∑ j, ∑ α, (w j α : ℂ) • (T α).op (p j) n x := by
    intro x
    unfold siteOp
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_apply]
    rfl
  unfold ex
  rw [h, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_smul_right, Complex.re_ofReal_mul]

/-- Change of the expectation of a contraction under a change of the state. -/
theorem abs_re_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) (hB : ‖B‖ ≤ 1) (x y : E) :
    |(inner ℂ x (B x) : ℂ).re - (inner ℂ y (B y) : ℂ).re| ≤ ‖x - y‖ * ‖x‖ + ‖x - y‖ * ‖y‖ := by
  have h : (inner ℂ x (B x) : ℂ) - inner ℂ y (B y)
      = inner ℂ (x - y) (B x) + inner ℂ y (B (x - y)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hb : ∀ z, ‖B z‖ ≤ ‖z‖ := fun z =>
    (B.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hB)
  rw [← Complex.sub_re, h]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

/-- Cauchy-Schwarz for the memory. -/
theorem sum_mul_le (f g : Fin r → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hf : ∑ a, f a ^ 2 ≤ ξ ^ 2)
    (hg : ∑ a, g a ^ 2 = 1) : ∑ a, f a * g a ≤ ξ := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ f g).trans ?_
  rw [hg, Real.sqrt_one, mul_one]
  exact (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq hξ)

/-- Change of the expectation of a contraction, summed over the memory. -/
theorem sum_ex_close (B : Sec n →L[ℂ] Sec n) (hB : ‖B‖ ≤ 1) (ψ ψ₀ : Fin r → H1State n)
    (h1 : ∑ a, (ψ a).normSq = 1) (h0 : ∑ a, (ψ₀ a).normSq = 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hd : ∑ a, ‖(ψ a).toL2 - (ψ₀ a).toL2‖ ^ 2 ≤ ξ ^ 2) :
    |(∑ a, ex B (ψ a)) - ∑ a, ex B (ψ₀ a)| ≤ 2 * ξ := by
  have e1 : ∑ a, ‖(ψ a).toL2‖ ^ 2 = 1 := by simpa only [H1State.norm_toL2_sq] using h1
  have e0 : ∑ a, ‖(ψ₀ a).toL2‖ ^ 2 = 1 := by simpa only [H1State.norm_toL2_sq] using h0
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => abs_re_sub_le B hB (ψ a).toL2 (ψ₀ a).toL2).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  exact add_le_add (sum_mul_le _ _ hξ hd e1) (sum_mul_le _ _ hξ hd e0)

/-- The energy of an almost-eigenvector. -/
theorem sum_en_le (h : Ham n) (ψ ζ : Fin r → H1State n) (h1 : ∑ a, (ψ a).normSq = 1)
    (heq : ∀ (a : Fin r) (v : H1State n), h.form v (ψ a) - (h.inf : ℂ) * inner ℂ v.toL2 (ψ a).toL2
      = inner ℂ v.toL2 (ζ a).toL2)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hz : ∑ a, (ζ a).normSq ≤ ξ ^ 2) :
    ∑ a, h.en (ψ a) ≤ h.inf + ξ := by
  have e : ∀ a, h.en (ψ a)
      = h.inf * (ψ a).normSq + (inner ℂ (ψ a).toL2 (ζ a).toL2 : ℂ).re := by
    intro a
    have h2 := congrArg Complex.re (heq a (ψ a))
    rw [Complex.sub_re, Complex.re_ofReal_mul] at h2
    have h3 : (inner ℂ (ψ a).toL2 (ψ a).toL2 : ℂ).re = (ψ a).normSq := by
      rw [← H1State.norm_toL2_sq]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h3] at h2
    unfold Ham.en
    linarith
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_one]
  refine add_le_add le_rfl ?_
  have e1 : ∑ a, ‖(ψ a).toL2‖ ^ 2 = 1 := by simpa only [H1State.norm_toL2_sq] using h1
  have ez : ∑ a, ‖(ζ a).toL2‖ ^ 2 ≤ ξ ^ 2 := by simpa only [H1State.norm_toL2_sq] using hz
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (sum_mul_le _ _ hξ ez e1)
  rw [mul_comm]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The number of electrons in the cell, seen from its window. -/
theorem cnt_shift (K : Set E3) (v : E3) (x : Pos n) :
    cnt {y | y - v ∈ K} (x + av n v) = cnt K x := by
  unfold cnt
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (x + av n v) i - v = x i := by simp [av]
  by_cases h : x i ∈ K
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
    change (x + av n v) i - v ∈ K
    rwa [e]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
    change (x + av n v) i - v ∉ K
    rwa [e]

end ExtractAux

open ExtractAux in
theorem extract {c : Cls} (X : CellData c) (σ : Smear) (h1 : σ.η ≤ X.ρ / 16)
    (h2 : σ.η ≤ c.δ / 16) (T : ℕ → Test X.ρ) {k N : ℕ} (hk : 4 ≤ k) (hN : X.N₁ ≤ N)
    (hN' : k ^ 2 ≤ N) {mol : Molecule} (hmol : c.Mem N mol) :
    (∃ (m : ℕ) (p : Fin m → E3) (w : Fin m → Fin k → ℝ), (m : ℝ) ≤ X.C₀ * N ∧
      (∀ i j, i ≠ j → 20 * X.ρ ≤ ‖p i - p j‖) ∧ (∀ j l, 10 * X.ρ ≤ ‖mol.pos l - p j‖) ∧
      IsWeight w ∧ ∀ Φ : H1State N, 1 / (k : ℝ) * (1 / k) * N * Φ.normSq
        ≤ energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq
          + 1 / k * (inner ℂ Φ.toL2 (siteOp (fun α : Fin k => T α) p w N Φ.toL2) : ℂ).re) ∨
    ∃ (q : E3) (hq : q ∈ X.qs) (S : Sit (X.par σ h1 h2 q hq)), S.γ = 1 / k ∧ S.ξ ≤ 1 / k ∧
      2 ≤ S.mean (cnt (X.par σ h1 h2 q hq).K) ∧ ∀ α < k, S.test (T α) ≤ 4 / (X.c₁ * k) := by
  have hk16 : 16 ≤ k ^ 2 := by nlinarith
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hNk : (k : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hN'
  have hN16 : (16 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hk16.trans hN'
  obtain ⟨m, p, q, hm, hq, hdisj, hsep, hfar, hsites⟩ := X.sites _ mol hN hmol
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγk : γ * k = 1 := by rw [hγ]; field_simp
  have hγ4 : γ ≤ 1 / 4 := by rw [hγ]; exact one_div_le_one_div_of_le (by norm_num) hkR
  obtain ⟨w, hw, hmm⟩ := minimax (fun α : Fin k => T α) p (n + 2) mol γ
  have hnice : ∀ v : Fin m → Fin k → ℝ,
      (molHam mol (n + 2) ((γ : ℂ) • siteOp (fun α : Fin k => T α) p v (n + 2))).Nice := fun v =>
    molHam_nice mol (IsSelfAdjoint.smul (Complex.conj_ofReal γ) (siteOp_sa _ _ _ _))
  have hen : ∀ (v : Fin m → Fin k → ℝ) (Φ : H1State (n + 2)),
      (molHam mol (n + 2) ((γ : ℂ) • siteOp (fun α : Fin k => T α) p v (n + 2))).en Φ
        = energy (1 / 2) 1 mol Φ
          + γ * ∑ j, ∑ α : Fin k, v j α * ex ((T α).op (p j) (n + 2)) Φ := fun v Φ => by
    rw [en_smul, ex_siteOp]
  obtain ⟨E, hE⟩ : ∃ E, E = E_hartree (n + 2) mol := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I,
      I = (molHam mol (n + 2) ((γ : ℂ) • siteOp (fun α : Fin k => T α) p w (n + 2))).inf :=
    ⟨_, rfl⟩
  by_cases hV : ((n + 2 : ℕ) : ℝ) / (k : ℝ) ^ 2 ≤ I - E
  · refine Or.inl ⟨m, p, w, hm, hsep, hfar, hw, fun Φ => ?_⟩
    have h3 := (hnice w).inf_le Φ
    rw [← hI, en_smul] at h3
    have h0 : (0 : ℝ) ≤ Φ.normSq := by
      rw [← Φ.norm_toL2_sq]; positivity
    have h4 := mul_le_mul_of_nonneg_right hV h0
    have e : 1 / (k : ℝ) * (1 / k) * ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
      field_simp
    rw [e, ← hE, ← hγ]
    unfold ex at h3
    linarith only [h3, h4]
  right
  rw [not_le] at hV
  have h00 : IsWeight (fun (_ : Fin m) (_ : Fin k) => (0 : ℝ)) :=
    ⟨fun _ _ => le_rfl, fun _ => by simp⟩
  -- every state has energy at least `E`
  have hlow : ∀ (r : ℕ) (χ : Fin r → H1State (n + 2)), ∑ a, (χ a).normSq = 1 →
      E ≤ ∑ a, energy (1 / 2) 1 mol (χ a) := by
    intro r χ hχ
    have h3 : ∀ Φ : H1State (n + 2), E * Φ.normSq ≤ energy (1 / 2) 1 mol Φ := by
      intro Φ
      have hn : (molHam mol (n + 2) 0).Nice := molHam_nice mol (IsSelfAdjoint.zero _)
      have h4 := hn.inf_le Φ
      rw [molHam_inf_zero, ← hE, molHam_en] at h4
      have e : (inner ℂ Φ.toL2 ((0 : Sec (n + 2) →L[ℂ] Sec (n + 2)) Φ.toL2) : ℂ) = 0 :=
        inner_zero_right _
      rwa [e, Complex.zero_re, add_zero] at h4
    calc E = ∑ a, E * (χ a).normSq := by rw [← Finset.mul_sum, hχ, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun a _ => h3 (χ a)
  have hzero : ∀ (ε : ℝ) (r : ℕ) (χ : Fin r → H1State (n + 2)),
      (∀ v : Fin m → Fin k → ℝ, IsWeight v →
        ∑ a, (molHam mol (n + 2) ((γ : ℂ) • siteOp (fun α : Fin k => T α) p v (n + 2))).en (χ a)
          ≤ I + ε) → ∑ a, energy (1 / 2) 1 mol (χ a) ≤ I + ε := by
    intro ε r χ hχ
    have h3 := hχ _ h00
    simpa only [hen, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] using h3
  have hV0 : 0 ≤ I - E := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, χ, hχ1, hχ⟩ := hmm ε hε
    rw [← hI] at hχ
    have := (hlow r χ hχ1).trans (hzero ε r χ hχ)
    linarith only [this]
  -- the almost-eigenvector
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 1 / (4 * (m : ℝ) + 2 * k + 2) := ⟨_, rfl⟩
  have hden : (0 : ℝ) < 4 * (m : ℝ) + 2 * k + 2 := by positivity
  have hξ0 : 0 < ξ := by rw [hξ]; positivity
  have hξ1 : ξ * (4 * (m : ℝ) + 2 * k + 2) = 1 := by rw [hξ]; field_simp
  have hξm : 0 ≤ ξ * m := by positivity
  have hξk : 4 * ξ ≤ ξ * k := by
    rw [mul_comm ξ]; exact mul_le_mul_of_nonneg_right hkR hξ0.le
  obtain ⟨ε₀, hε₀, hpur⟩ := (hnice w).purify hξ0
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ε₀ (1 / (2 * k)) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact lt_min hε₀ (by positivity)
  have hεk : ε * k ≤ 1 / 2 := by
    have h3 : ε ≤ 1 / (2 * k) := hε ▸ min_le_right _ _
    refine (mul_le_mul_of_nonneg_right h3 hk0.le).trans_eq ?_
    field_simp
  obtain ⟨r, ψ₀, hψ₀, hmin⟩ := hmm ε hεpos
  rw [← hI] at hmin
  have hεε : ε ≤ ε₀ := hε ▸ min_le_left _ _
  have hw0 := hmin w hw
  obtain ⟨ψ, ζ, hψ, heq, hz1, hz2, hd⟩ := hpur r ψ₀ hψ₀
    (by rw [← hI]; exact hw0.trans (add_le_add le_rfl hεε))
  obtain ⟨A, hA⟩ : ∃ A : Fin m → Fin k → (Fin r → H1State (n + 2)) → ℝ,
      A = fun (j : Fin m) (α : Fin k) (χ : Fin r → H1State (n + 2)) =>
        ∑ a, ex ((T α).op (p j) (n + 2)) (χ a) := ⟨_, rfl⟩
  have hsum : ∀ (v : Fin m → Fin k → ℝ) (χ : Fin r → H1State (n + 2)),
      ∑ a, (molHam mol (n + 2) ((γ : ℂ) • siteOp (fun α : Fin k => T α) p v (n + 2))).en (χ a)
        = (∑ a, energy (1 / 2) 1 mol (χ a)) + γ * ∑ j, ∑ α, v j α * A j α χ := by
    intro v χ
    rw [Finset.sum_congr rfl fun a _ => hen v (χ a), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hA, ← Finset.mul_sum]
  have hclose : ∀ j α, |A j α ψ - A j α ψ₀| ≤ 2 * ξ := fun j α => by
    rw [hA]
    exact sum_ex_close _ (Test.norm_op_le _ _ _) ψ ψ₀ hψ hψ₀ hξ0.le hd
  have hE0 := hlow r ψ₀ hψ₀
  have hX0 := hzero ε r ψ₀ hmin
  -- the largest test at every site
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hmax : ∀ j, ∃ α, ∀ β, A j β ψ₀ ≤ A j α ψ₀ := fun j => by
    obtain ⟨α, _, h⟩ := Finset.exists_max_image Finset.univ (fun α => A j α ψ₀)
      Finset.univ_nonempty
    exact ⟨α, fun β => h β (Finset.mem_univ _)⟩
  choose αs hαs using hmax
  obtain ⟨M0, hM0⟩ : ∃ M0 : Fin m → ℝ, M0 = fun j => max 0 (A j (αs j) ψ₀) := ⟨_, rfl⟩
  have hM00 : ∀ j, 0 ≤ M0 j := fun j => by rw [hM0]; exact le_max_left _ _
  have hMsum : γ * ∑ j, M0 j ≤ I - E + ε := by
    obtain ⟨v, hv⟩ : ∃ v : Fin m → Fin k → ℝ,
        v = fun j α => if α = αs j then (if 0 < A j (αs j) ψ₀ then 1 else 0) else 0 := ⟨_, rfl⟩
    have hvw : IsWeight v := by
      refine ⟨fun j α => ?_, fun j => ?_⟩
      · rw [hv]; dsimp only; split_ifs <;> norm_num
      · rw [hv]; dsimp only
        rw [Finset.sum_ite_eq' Finset.univ (αs j), ite_eq_left (Finset.mem_univ _)]
        split_ifs <;> norm_num
    have e : ∀ j, ∑ α, v j α * A j α ψ₀ = M0 j := by
      intro j
      rw [hv, hM0]
      dsimp only
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ (αs j), ite_eq_left (Finset.mem_univ _)]
      split_ifs with h
      · rw [one_mul, max_eq_right h.le]
      · rw [max_eq_left (not_lt.1 h)]
    have h3 := hmin v hvw
    rw [hsum, Finset.sum_congr rfl fun j _ => e j] at h3
    linarith only [h3, hE0]
  have hMψ : ∀ j α, A j α ψ ≤ M0 j + 2 * ξ := fun j α => by
    have h3 := (abs_le.1 (hclose j α)).2
    have h4 : A j α ψ₀ ≤ M0 j := by
      rw [hM0]; exact (hαs j α).trans (le_max_right _ _)
    linarith only [h3, h4]
  have hMtot : ∑ j, (M0 j + 2 * ξ) ≤ 2 * ((n + 2 : ℕ) : ℝ) / k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, le_div_iff₀ hk0]
    have h3 : ∑ j, M0 j ≤ k * (I - E + ε) := by
      have h4 := mul_le_mul_of_nonneg_left hMsum hk0.le
      rwa [← mul_assoc, mul_comm (k : ℝ) γ, hγk, one_mul] at h4
    have h5 : (I - E) * (k : ℝ) ^ 2 < ((n + 2 : ℕ) : ℝ) := (lt_div_iff₀ (by positivity)).1 hV
    have h6 : (m : ℝ) * (2 * ξ) * k ≤ ((n + 2 : ℕ) : ℝ) / 2 := by
      have h7 : (m : ℝ) * (2 * ξ) ≤ 1 / 2 := by linarith only [hξ1, hξk, hξ0, hξm]
      have h8 := mul_le_mul_of_nonneg_right h7 hk0.le
      nlinarith only [h8, hNk, hkR]
    have h9 : ε * (k : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) / 2 := by
      have h10 := mul_le_mul_of_nonneg_right hεk hk0.le
      nlinarith only [h10, hNk, hkR]
    have h11 := mul_le_mul_of_nonneg_right h3 hk0.le
    nlinarith only [h11, h5, h9, h6]
  -- the energy of the almost-eigenvector
  have hXψ : ∑ a, (energy (1 / 2) 1 mol (ψ a) - E_hartree (n + 2) mol * (ψ a).normSq)
      ≤ ((n + 2 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hψ, mul_one, ← hE]
    have hlo : -ε ≤ γ * ∑ j, ∑ α, w j α * A j α ψ₀ := by
      have h3 : I ≤ ∑ a, (molHam mol (n + 2)
          ((γ : ℂ) • siteOp (fun α : Fin k => T α) p w (n + 2))).en (ψ₀ a) := by
        calc I = ∑ a, I * (ψ₀ a).normSq := by rw [← Finset.mul_sum, hψ₀, mul_one]
          _ ≤ _ := Finset.sum_le_sum fun a _ => hI ▸ (hnice w).inf_le (ψ₀ a)
      rw [hsum] at h3
      linarith only [h3, hX0]
    have hpert : (∑ j, ∑ α, w j α * A j α ψ₀) - m * (2 * ξ)
        ≤ ∑ j, ∑ α, w j α * A j α ψ := by
      have h3 : ∀ j, (∑ α, w j α * A j α ψ₀) - 2 * ξ ≤ ∑ α, w j α * A j α ψ := by
        intro j
        have h4 : ∑ α, w j α * (A j α ψ₀ - 2 * ξ) ≤ ∑ α, w j α * A j α ψ := by
          refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hw.1 j α)
          have := (abs_le.1 (hclose j α)).1
          linarith only [this]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h4
        have h5 := mul_le_of_le_one_left (show 0 ≤ 2 * ξ by positivity) (hw.2 j)
        linarith only [h4, h5]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => h3 j)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hup := sum_en_le _ ψ ζ hψ heq hξ0.le hz1
    rw [hsum, ← hI] at hup
    have h6 := mul_le_mul_of_nonneg_left hpert hγ0.le
    rw [mul_sub] at h6
    have h7 : γ * (m * (2 * ξ)) ≤ 1 * (m * (2 * ξ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hγ4]) (by positivity)
    have h8 : I - E < ((n + 2 : ℕ) : ℝ) / 16 := by
      refine hV.trans_le (div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_)
      nlinarith only [hkR]
    have h9 : ε ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hkR hεpos.le
      linarith only [this, hεk]
    linarith only [hup, h6, h7, hlo, h8, h9, hξ1, hξk, hξ0, hξm, hN16]
  have hcount := hsites r ψ hψ hXψ
  -- one window with two electrons and small tests
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin m), J = Finset.univ.filter fun j =>
      2 ≤ ∑ a, avg (cnt {y | y - p j ∈ cell X.s₀ (q j)}) (ψ a).ψ := ⟨_, rfl⟩
  have hJc : X.c₁ * ((n + 2 : ℕ) : ℝ) ≤ (J.card : ℝ) := by
    refine hcount.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset, hJ, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
  have hc₁ := X.c₁0
  have hJne : J.Nonempty := by
    have : (0 : ℝ) < J.card := lt_of_lt_of_le (mul_pos hc₁ (by positivity)) hJc
    exact Finset.card_pos.1 (by exact_mod_cast this)
  have hex : ∃ j ∈ J, M0 j + 2 * ξ ≤ 2 / (X.c₁ * k) := by
    refine Finset.exists_le_of_sum_le hJne ?_
    have h3 : ∑ j ∈ J, (M0 j + 2 * ξ) ≤ ∑ j, (M0 j + 2 * ξ) :=
      Finset.sum_le_univ_sum_of_nonneg fun j => add_nonneg (hM00 j) (by positivity)
    refine h3.trans (hMtot.trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have e : 2 * ((n + 2 : ℕ) : ℝ) / k = X.c₁ * ((n + 2 : ℕ) : ℝ) * (2 / (X.c₁ * k)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hJc (by positivity)
  obtain ⟨j₀, hj₀, hsmall⟩ := hex
  have htwo : 2 ≤ ∑ a, avg (cnt {y | y - p j₀ ∈ cell X.s₀ (q j₀)}) (ψ a).ψ := by
    rw [hJ] at hj₀
    exact (Finset.mem_filter.1 hj₀).2
  -- move the window to the origin
  have hsep' : ∀ i j, i ≠ j → 20 * X.ρ ≤ ‖(p i - p j₀) - (p j - p j₀)‖ := fun i j h => by
    rw [sub_sub_sub_cancel_right]; exact hsep i j h
  obtain ⟨W, e, hWp, -, hWt⟩ :=
    exists_wins (fun α : Fin k => T α) (fun j => p j - p j₀) hsep' hw
  have hint : ∀ x : Sec (n + 2), ((γ : ℂ) • W.tot (n + 2)) (tr (p j₀) (n + 2) x)
      = tr (p j₀) (n + 2) (((γ : ℂ) • siteOp (fun α : Fin k => T α) p w (n + 2)) x) := by
    rw [hWt]
    exact Int.smul _ (int_siteOp _ p w (p j₀) (n + 2))
  have hfarW : ∀ i, i ≠ Fin.cast e.symm j₀ →
      Disjoint (win X.ρ (W.p i)) (cell X.s₀ (q j₀)) := by
    intro i hi
    have hi' : Fin.cast e i ≠ j₀ := fun h => hi (by rw [← h]; rfl)
    rw [Set.disjoint_left]
    intro y hy hyK
    have h3 : y + p j₀ - p (Fin.cast e i) ∈ cell X.s₀ (q (Fin.cast e i)) := by
      refine X.ball _ (hq _) ?_
      rw [win, hWp, Metric.mem_ball, dist_eq_norm] at hy
      have e1 : y - (p (Fin.cast e i) - p j₀) = y + p j₀ - p (Fin.cast e i) := by abel
      rw [e1] at hy
      rw [mem_ball_zero_iff]
      exact hy.trans_le (mul_le_mul_of_nonneg_right (by norm_num) X.ρ0.le)
    have h4 : y + p j₀ - p j₀ ∈ cell X.s₀ (q j₀) := by rwa [add_sub_cancel_right]
    exact Set.disjoint_left.1 (hdisj _ _ hi') h3 h4
  have hξ2 : ξ ≤ 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 4 * (m : ℝ) + 2 * k + 2 by linarith only [this, hkR]) hξ0.le
    linarith only [h3, hξ1]
  have hξk' : ξ ≤ 1 / (k : ℝ) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left
      (show (k : ℝ) ≤ 4 * (m : ℝ) + 2 * k + 2 by linarith only [this, hkR]) hξ0.le
    rw [le_div_iff₀ hk0]
    linarith only [h3, hξ1]
  obtain ⟨ψ', hψ'⟩ : ∃ χ : Fin r → H1State (n + 2), χ = fun a => trH (p j₀) (ψ a) := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ χ : Fin r → H1State (n + 2), χ = fun a => trH (p j₀) (ζ a) := ⟨_, rfl⟩
  have hψa : ∀ a, ψ' a = trH (p j₀) (ψ a) := fun a => congrFun hψ' a
  have hζa : ∀ a, ζ' a = trH (p j₀) (ζ a) := fun a => congrFun hζ' a
  have hunit : ∑ a, (ψ' a).normSq = 1 := by simpa only [hψa, normSq_trH] using hψ
  have heq' : ∀ (a : Fin r) (v : H1State (n + 2)),
      (molHam (trMol mol (p j₀)) (n + 2) ((γ : ℂ) • W.tot (n + 2))).form v (ψ' a)
        - ((molHam (trMol mol (p j₀)) (n + 2) ((γ : ℂ) • W.tot (n + 2))).inf : ℂ)
          * inner ℂ v.toL2 (ψ' a).toL2 = inner ℂ v.toL2 (ζ' a).toL2 := fun a => by
    rw [hψa, hζa]
    exact eq_tr mol (p j₀) hint (ψ a) (ζ a) (heq a)
  have hz1' : ∑ a, (ζ' a).normSq ≤ ξ ^ 2 := by simpa only [hζa, normSq_trH] using hz1
  have hz2' : ∑ a, ((molHam (trMol mol (p j₀)) (n + 2) ((γ : ℂ) • W.tot (n + 2))).en (ζ' a)
      - (molHam (trMol mol (p j₀)) (n + 2) ((γ : ℂ) • W.tot (n + 2))).inf * (ζ' a).normSq)
      ≤ ξ ^ 2 := by
    simp only [hζa]
    exact (excess_tr mol (p j₀) hint ζ).trans_le hz2
  have hmean : 2 ≤ ∑ a, avg (cnt (cell X.s₀ (q j₀))) (ψ' a).ψ := by
    refine htwo.trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    rw [hψa, ← avg_trH (p j₀) _ (ψ a)]
    simp only [cnt_shift]
  have htest : ∀ α < k, ∑ a, (inner ℂ (ψ' a).toL2
      ((T α).op 0 (n + 2) (ψ' a).toL2) : ℂ).re ≤ 4 / (X.c₁ * k) := by
    intro α hα
    simp only [hψa]
    rw [sum_test (T α) (p j₀) ψ]
    have h5 := (hMψ j₀ ⟨α, hα⟩).trans hsmall
    simp only [hA, ex] at h5
    have h6 : 2 / (X.c₁ * k) ≤ 4 / (X.c₁ * k) :=
      div_le_div_of_nonneg_right (by norm_num) (mul_pos hc₁ hk0).le
    -- at default transparency the unifier unfolds the inner product for a very long time
    with_reducible exact le_trans h5 h6
  obtain ⟨S, hSγ, hSξ, hSm, hSt⟩ := exists_sit (X.par σ h1 h2 (q j₀) (hq j₀)) (n := n) (r := r)
    (k := k) (trMol mol (p j₀)) (inClass_trMol _ hmol) (fun l => hfar j₀ l) γ hγ0.le hγ4 W
    (Fin.cast e.symm j₀) ((hWp _).trans (sub_self (p j₀))) hfarW ξ hξ0.le hξ2
    ψ' ζ' hunit heq' hz1' hz2' hmean T (4 / (X.c₁ * k))
      (by unfold CellData.par; with_reducible exact htest)
  exact ⟨q j₀, hq j₀, S, hSγ.trans hγ, hSξ.trans_le hξk', hSm, hSt⟩

end Results.Wall
