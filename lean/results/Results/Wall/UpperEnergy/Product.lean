import Results.Wall.Defs
import D69N.Route.Wedge

/-! The antisymmetrized product of one-electron orbitals with disjoint supports. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff
open D69N (E3 Pos Spin Wavefn IsTestFunction partialDeriv nSq mean formOn coulOn nucRep cross
  Smooth Antisymm)

noncomputable section

namespace Results.Wall.UE

/-- One electron with spin up in the orbital `v`. -/
def orbW (v : E3 → ℝ) : Wavefn 1 := fun s x => if s 0 = 0 then ((v (x 0) : ℝ) : ℂ) else 0

/-- Integrals over the configurations of one electron. -/
theorem integral_pos_one (g : E3 → ℝ) : ∫ x : Pos 1, g (x 0) = ∫ y, g y :=
  (volume_preserving_funUnique (Fin 1) E3).integral_comp' g

/-- Only the spin configuration "up" contributes to a mean. -/
theorem mean_orbW (v : E3 → ℝ) (F : Pos 1 → ℝ) :
    mean (orbW v) F = ∫ x : Pos 1, F x * v (x 0) ^ 2 := by
  rw [mean, Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · simp [orbW, Complex.norm_real]
  · intro s _ hs
    have h : s 0 ≠ 0 := fun h => hs (funext fun i => by rw [Subsingleton.elim i 0, h])
    simp [orbW, h]
  · simp

/-- Means of one-electron functions. -/
theorem mean_orbW_one (v F : E3 → ℝ) :
    (mean (orbW v) fun x => ∑ j, F (x j)) = ∫ y, F y * v y ^ 2 := by
  rw [mean_orbW]
  simp only [Fin.sum_univ_one]
  exact integral_pos_one fun y => F y * v y ^ 2

/-- The norm of a one-electron state. -/
theorem nSq_orbW (v : E3 → ℝ) : nSq (orbW v) = ∫ y, v y ^ 2 := by
  have h := mean_orbW_one v fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, one_mul] at h
  rw [← h]
  simp [mean, nSq]

/-- The one-electron state is smooth. -/
theorem smooth_orbW {v : E3 → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Smooth (orbW v) := by
  intro s
  unfold orbW
  split_ifs with h
  · refine ⟨Complex.ofRealCLM.contDiff.comp (hv.comp (contDiff_pi.1 contDiff_id (0 : Fin 1))), ?_⟩
    refine HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin 1 => hc) fun x hx => ?_
    have h0 : x 0 ∉ tsupport v := fun h0 => hx fun i _ => by rwa [Subsingleton.elim i 0]
    rw [image_eq_zero_of_notMem_tsupport h0, Complex.ofReal_zero]
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩

/-- A one-electron state is antisymmetric. -/
theorem antisymm_orbW (v : E3 → ℝ) : Antisymm (orbW v) := by
  intro π _ s x
  have h : π = 1 := Subsingleton.elim _ _
  subst h
  simp

/-- The support of a one-electron state. -/
theorem suppIn_orbW {v : E3 → ℝ} {K : Set E3} (h : ∀ y, v y ≠ 0 → y ∈ K) :
    D69N.SuppIn K Finset.univ (orbW v) := by
  intro s x hx j _
  rw [Subsingleton.elim j 0]
  refine h _ fun h0 => hx ?_
  simp [orbW, h0]

/-- The kinetic energy does not change under translations. -/
theorem kinOn_orbW_sub (v : E3 → ℝ) (R : E3) :
    D69N.kinOn Finset.univ (orbW fun y => v (y - R)) = D69N.kinOn Finset.univ (orbW v) := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  have e : orbW (fun y => v (y - R)) s = fun x => orbW v s (x - fun _ => R) := rfl
  have e' : ∀ x, partialDeriv (orbW (fun y => v (y - R)) s) j a x
      = partialDeriv (orbW v s) j a (x - fun _ => R) := fun x => by
    rw [e]
    unfold partialDeriv
    rw [fderiv_comp_sub]
  simp only [e']
  exact integral_sub_right_eq_self (fun x => ‖partialDeriv (orbW v s) j a x‖ ^ 2) _

/-- The energy form of one electron without nuclei is the kinetic energy. -/
theorem formOn_orbW (v : E3 → ℝ) :
    formOn ∅ Finset.univ (orbW v) = 1 / 2 * D69N.kinOn Finset.univ (orbW v) := by
  have h : coulOn ∅ (Finset.univ : Finset (Fin 1)) = fun _ => 0 := by
    funext x
    have e : ∀ j : Fin 1, (Finset.univ.filter fun l => j < l) = ∅ := fun j =>
      Finset.filter_eq_empty_iff.2 fun l _ => by
        rw [Subsingleton.elim l j]; exact lt_irrefl j
    have hn : nucRep ∅ = 0 := by simp [nucRep]
    unfold coulOn
    simp only [e, hn, Finset.sum_empty, Finset.sum_const_zero, neg_zero, add_zero]
  rw [formOn, h]
  simp [mean]

/-- The interaction of a cluster with one further electron. -/
theorem cross_orbW {n : ℕ} (f : Wavefn n) (v : E3 → ℝ)
    (hi : ∀ z : E3, Integrable fun y => v y ^ 2 * (1 / ‖z - y‖)) :
    cross f (orbW v) = mean f fun x => ∑ j, ∫ y, v y ^ 2 * (1 / ‖x j - y‖) := by
  unfold cross
  congr 1
  funext x
  have e : (fun y : Pos 1 => ∑ j : Fin n, ∑ l : Fin 1, 1 / ‖x j - y l‖)
      = fun y => ∑ _l : Fin 1, ∑ j : Fin n, 1 / ‖x j - y _l‖ := by
    funext y
    simp
  rw [e, mean_orbW_one v fun z => ∑ j, 1 / ‖x j - z‖]
  have e2 : (fun z => (∑ j, 1 / ‖x j - z‖) * v z ^ 2)
      = fun z => ∑ j, v z ^ 2 * (1 / ‖x j - z‖) := by
    funext z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e2, integral_finsetSum _ fun j _ => hi (x j)]

/-- A half of the sum over the pairs of different indices, when one index is added. -/
theorem sum_ne_castSucc {m : ℕ} (b : Fin (m + 1) → Fin (m + 1) → ℝ) (hb : ∀ i j, b i j = b j i) :
    (∑ i, ∑ j, if i = j then 0 else b i j) / 2
      = (∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else b i.castSucc j.castSucc) / 2
        + ∑ i : Fin m, b i.castSucc (Fin.last m) := by
  have h1 : ∀ i : Fin m, i.castSucc ≠ Fin.last m := fun i => (Fin.castSucc_lt_last i).ne
  have h2 : ∀ i : Fin m, Fin.last m ≠ i.castSucc := fun i => (h1 i).symm
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_inj, h1, h2, ite_true, ite_false,
    Finset.sum_add_distrib, add_zero]
  have h3 : ∑ i : Fin m, b (Fin.last m) i.castSucc = ∑ i : Fin m, b i.castSucc (Fin.last m) :=
    Finset.sum_congr rfl fun i _ => hb _ _
  rw [h3]
  ring

/-- **The trial state.**  For normalized orbitals with disjoint compact supports there is a
normalized antisymmetric `C_c^∞` state whose density is the sum of the densities and whose energy
without nuclei is at most the kinetic energies plus the classical repulsion of the densities. -/
theorem exists_prod (m : ℕ) (v : Fin (m + 1) → E3 → ℝ) (K : Fin (m + 1) → Set E3)
    (b : Fin (m + 1) → Fin (m + 1) → ℝ) (hb : ∀ i j, b i j = b j i)
    (hs : ∀ i, ContDiff ℝ ∞ (v i)) (hc : ∀ i, HasCompactSupport (v i))
    (hK : ∀ i, IsCompact (K i)) (hsub : ∀ i y, v i y ≠ 0 → y ∈ K i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (h1 : ∀ i, ∫ y, v i y ^ 2 = 1)
    (hi : ∀ i (z : E3), Integrable fun y => v i y ^ 2 * (1 / ‖z - y‖))
    (hV : ∀ i, Measurable (fun z => ∫ y, v i y ^ 2 * (1 / ‖z - y‖)) ∧
      ∃ M, ∀ z, |∫ y, v i y ^ 2 * (1 / ‖z - y‖)| ≤ M)
    (hB : ∀ i j, i ≠ j → ∫ z, (∫ y, v j y ^ 2 * (1 / ‖z - y‖)) * v i z ^ 2 ≤ b i j) :
    ∃ Ψ : Wavefn (m + 1), Smooth Ψ ∧ Antisymm Ψ ∧ nSq Ψ = 1 ∧
      D69N.SuppIn (⋃ i, K i) Finset.univ Ψ ∧
      (∀ F : E3 → ℝ, Measurable F → (∃ M, ∀ x, |F x| ≤ M) →
        (mean Ψ fun x => ∑ j, F (x j)) = ∑ i, ∫ y, F y * v i y ^ 2) ∧
      formOn ∅ Finset.univ Ψ ≤ (∑ i, 1 / 2 * D69N.kinOn Finset.univ (orbW (v i)))
        + (∑ i, ∑ j, if i = j then 0 else b i j) / 2 := by
  induction m with
  | zero =>
    refine ⟨orbW (v 0), smooth_orbW (hs 0) (hc 0), antisymm_orbW _, by rw [nSq_orbW, h1], ?_, ?_,
      ?_⟩
    · exact suppIn_orbW fun y hy => Set.mem_iUnion.2 ⟨0, hsub 0 y hy⟩
    · intro F _ _
      rw [Fin.sum_univ_one, mean_orbW_one]
    · rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, formOn_orbW]
      simp
  | succ m ih =>
    obtain ⟨Ψ, g1, g2, g3, g4, g5, g6⟩ := ih (fun i => v i.castSucc) (fun i => K i.castSucc)
      (fun i j => b i.castSucc j.castSucc) (fun i j => hb _ _) (fun i => hs _) (fun i => hc _)
      (fun i => hK _) (fun i => hsub _) (fun i j h => hdisj _ _ (by simpa using h))
      (fun i => h1 _) (fun i => hi _) (fun i => hV _) (fun i j h => hB _ _ (by simpa using h))
    set l : Fin (m + 2) := Fin.last (m + 1) with hl
    have hd : Disjoint (⋃ i : Fin (m + 1), K i.castSucc) (K l) :=
      Set.disjoint_iUnion_left.2 fun i => hdisj _ _ (Fin.castSucc_lt_last i).ne
    obtain ⟨Φ, k1, k2, k3, k4, k5, k6⟩ := D69N.A5_Wedge_holds (m + 1) 1 Ψ (orbW (v l))
      (⋃ i : Fin (m + 1), K i.castSucc) (K l) g1 (smooth_orbW (hs l) (hc l)) g2 (antisymm_orbW _)
      (isCompact_iUnion fun i => hK _) (hK l) hd g4 (suppIn_orbW (hsub l)) g3
      (by rw [nSq_orbW, h1])
    refine ⟨Φ, k1, k2, k3, ?_, ?_, ?_⟩
    · intro s x hx j hj
      rcases k4 s x hx j hj with h | h
      · obtain ⟨i, hi'⟩ := Set.mem_iUnion.1 h
        exact Set.mem_iUnion.2 ⟨_, hi'⟩
      · exact Set.mem_iUnion.2 ⟨_, h⟩
    · intro F hF hM
      rw [k5 F hF hM, g5 F hF hM, mean_orbW_one, Fin.sum_univ_castSucc (n := m + 1)]
    · have h6 := k6 ∅
      have hn : nucRep ∅ = 0 := by simp [nucRep]
      have hcr : cross Ψ (orbW (v l)) ≤ ∑ i : Fin (m + 1), b i.castSucc l := by
        rw [cross_orbW Ψ (v l) (hi l), g5 _ (hV l).1 (hV l).2]
        exact Finset.sum_le_sum fun i _ => hB _ _ (Fin.castSucc_lt_last i).ne
      rw [h6, hn, sum_ne_castSucc b hb, formOn_orbW,
        Fin.sum_univ_castSucc (f := fun i => 1 / 2 * D69N.kinOn Finset.univ (orbW (v i))), ← hl]
      linarith

end Results.Wall.UE
