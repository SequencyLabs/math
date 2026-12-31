import Results.Wall.UpperEnergy.Orbital
import Results.Wall.UpperEnergy.Product
import Results.Wall.UpperEnergy.Sum
import D69N.Foundations.SmoothState
import D69N.Foundations.StateOps
import D69N.Foundations.BoundedBelow
import D69N.StatementSanity0
import D69N.Route.BranchInequalityAuxMean

/-! Package A9: the ground state energy is at most `C N`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace UE

/-- A state with disjoint one-electron supports bounds the energy: its kinetic energy, the
classical repulsion, the attraction cut off at height `H` and the repulsion of the nuclei. -/
theorem energy_le_of_prod {N : ℕ} (mol : Molecule) {Ψ : Wavefn N} (hs : D69N.Smooth Ψ)
    (ha : D69N.Antisymm Ψ) (h1 : D69N.nSq Ψ = 1) {H : ℝ} (hH : 0 ≤ H) :
    E_hartree N mol ≤ D69N.formOn ∅ Finset.univ Ψ
      - (D69N.mean Ψ fun x => ∑ j,
          ∑ m, (mol.charge m : ℝ) * min (1 / ‖x j - mol.pos m‖) H)
      + nuclearRepulsion mol := by
  have hanti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
      Ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Ψ s x :=
    fun π s x => ha π (fun j hj => absurd (Finset.mem_univ j) hj) s x
  set Φ : H1State N := H1State.ofTestFunction Ψ hs hanti with hΦ
  have hn : Φ.normSq = 1 := h1
  have hE : E_hartree N mol ≤ energy (1 / 2) 1 mol Φ := by
    have h := D69N.groundEnergy_le_energy_div_normSq
      (D69N.S2_holds (1 / 2) 1 one_half_pos zero_le_one N mol) Φ (by rw [hn]; exact one_pos)
    rwa [hn, div_one] at h
  refine hE.trans ?_
  have hk : Φ.kinetic = D69N.kinOn Finset.univ Ψ := rfl
  have hp : Φ.potential mol = D69N.mean Ψ (coulomb mol N) := rfl
  set G : E3 → ℝ := fun z => ∑ m, (mol.charge m : ℝ) * min (1 / ‖z - mol.pos m‖) H with hG
  have hGm : Measurable G := by
    refine Finset.measurable_fun_sum _ fun m _ => ?_
    fun_prop
  have hGb : D69N.M5.BM G := by
    refine ⟨hGm, ∑ m, (mol.charge m : ℝ) * H, fun z => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have h0 : 0 ≤ min (1 / ‖z - mol.pos m‖) H := le_min (by positivity) hH
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h0)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
  have i1 : D69N.M5.MInt Ψ (D69N.coulOn ∅ Finset.univ) := D69N.M5.mInt_coulOn hs _ _
  have i2 : D69N.M5.MInt Ψ fun x : Pos N => ∑ j, G (x j) :=
    D69N.M5.BM.mInt hs
      (D69N.M5.BM.sum _ fun j _ => hGb.comp (measurable_pi_apply j))
  have i3 : D69N.M5.MInt Ψ fun _ => nuclearRepulsion mol := D69N.M5.mInt_const hs _
  have i0 : D69N.M5.MInt Ψ (coulomb mol N) := fun s => Φ.integrable_coulomb_mul mol s
  have hm : D69N.mean Ψ (coulomb mol N) ≤ D69N.mean Ψ fun x =>
      D69N.coulOn ∅ Finset.univ x - (∑ j, G (x j)) + nuclearRepulsion mol := by
    refine D69N.M5.mean_mono i0 ((i1.sub i2).add i3) (Eventually.of_forall fun x _ _ => ?_)
    have h2 : ∑ j, G (x j) ≤ ∑ j : Fin N, ∑ m, (mol.charge m : ℝ) / ‖x j - mol.pos m‖ := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans_eq
        (mul_one_div _ _)
    have h3 : D69N.nucRep ∅ = 0 := by simp [D69N.nucRep]
    simp only [coulomb, D69N.coulOn, h3, Finset.sum_empty, Finset.sum_const_zero, neg_zero,
      zero_add, add_zero]
    linarith
  rw [D69N.M5.mean_add (i1.sub i2) i3, D69N.M5.mean_sub i1 i2, D69N.M5.mean_const, h1,
    mul_one] at hm
  rw [energy, hk, hp, one_mul, D69N.formOn]
  linarith

end UE

/-- The ground state energy is at most `C N`. -/
theorem energy_upper (c : Cls) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (mol : Molecule), 1 ≤ N →
    c.Mem N mol → E_hartree N mol ≤ C * N := by
  have hδ := c.δ0
  set a : ℝ := c.δ / 4 with ha
  have ha0 : 0 < a := by positivity
  set w : ℝ := a ^ 2 / ((c.z : ℝ) + 2) with hw'
  have hw : 0 < w := by positivity
  have hrad : ∀ l : Fin (c.z + 1), Sm.Rad a fun x => UE.shell w hw l x ^ 2 := fun l => by
    refine UE.shell_rad ha0 ?_
    have h1 : ((l : ℕ) : ℝ) ≤ c.z := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    calc (((l : ℕ) : ℝ) + 2) * w ≤ ((c.z : ℝ) + 2) * w :=
          mul_le_mul_of_nonneg_right (by linarith) hw.le
      _ = a ^ 2 := by rw [hw']; field_simp
  have hB := fun l => UE.pot_bounded (hrad l) (fun _ => sq_nonneg _) UE.shell_norm
  choose B hB0 hB using hB
  set Bt : ℝ := ∑ l, B l with hBt
  have hBt0 : 0 ≤ Bt := Finset.sum_nonneg fun l _ => hB0 l
  set T : Fin (c.z + 1) → ℝ := fun l => D69N.kinOn Finset.univ (UE.orbW (UE.shell w hw l)) with hT
  have hT0 : ∀ l, 0 ≤ T l := fun l => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  set Tt : ℝ := ∑ l, T l with hTt
  have hTt0 : 0 ≤ Tt := Finset.sum_nonneg fun l _ => hT0 l
  set C : ℝ := Tt / 2 + ((c.z : ℝ) + 1) * Bt / 2 + c.Q ^ 2 / (2 * c.δ) with hC
  have hQ0 : 0 ≤ c.Q ^ 2 / (2 * c.δ) := by positivity
  refine ⟨C, by positivity, fun N mol hN hmol => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  -- the sites: the nuclei, and far points for the electrons beyond the total charge
  set k : ℕ := m + 1 - mol.totalCharge with hk
  set T0 : ℝ := (∑ i, ‖mol.pos i‖) + 1 with hT0'
  set R : Fin mol.M ⊕ Fin k → E3 := Sum.elim mol.pos
    fun j => (T0 + (j : ℕ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hR
  have hT0n : ∀ i, ‖mol.pos i‖ + 1 ≤ T0 := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖mol.pos i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    rw [hT0']; linarith
  have hfar : ∀ (i : Fin mol.M) (j : Fin k), c.δ ≤ ‖mol.pos i - R (.inr j)‖ := fun i j => by
    have h1 : ‖R (.inr j)‖ = T0 + (j : ℕ) := by
      have h0 : 0 ≤ T0 := by linarith [hT0n i, norm_nonneg (mol.pos i)]
      simp only [hR, Sum.elim_inr, Sm.norm_axis]
      exact abs_of_nonneg (add_nonneg h0 (Nat.cast_nonneg _))
    have h2 := norm_sub_norm_le (R (.inr j)) (mol.pos i)
    rw [norm_sub_rev] at h2
    have h3 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    linarith [hT0n i, c.δ1]
  have hsep : ∀ i j, i ≠ j → c.δ ≤ ‖R i - R j‖ := by
    rintro (i | i) (j | j) h
    · exact hmol.separated i j fun e => h (congrArg _ e)
    · exact hfar i j
    · rw [norm_sub_rev]; exact hfar j i
    · have h' : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
        have : (i : ℕ) ≠ (j : ℕ) := fun e => h (congrArg _ (Fin.ext e))
        omega
      have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs h'
      have e : R (.inr i) - R (.inr j)
          = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        simp only [hR, Sum.elim_inr]
        rw [← sub_smul]
        congr 1
        ring
      rw [e, Sm.norm_axis]
      exact c.δ1.trans h1
  -- the slots and the distribution of the electrons over them
  set cap : Fin mol.M ⊕ Fin k → ℕ := Sum.elim mol.charge fun _ => 1 with hcap
  have hcapz : ∀ i, cap i ≤ c.z + 1 := by
    rintro (i | i)
    · exact (hmol.charge_le i).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (Nat.zero_le _)
  have hcard : Fintype.card (Fin (m + 1)) ≤ Fintype.card (Σ i, Fin (cap i)) := by
    have h : ∑ i, cap i = mol.totalCharge + k := by
      rw [Fintype.sum_sum_type]
      simp [hcap, Molecule.totalCharge]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [h]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  set s : Fin (m + 1) → Fin mol.M ⊕ Fin k := fun e => (f e).1 with hs
  set l : Fin (m + 1) → Fin (c.z + 1) := fun e =>
    ⟨(f e).2.val, (f e).2.2.trans_le (hcapz _)⟩ with hl
  set v : Fin (m + 1) → E3 → ℝ := fun e y => UE.shell w hw (l e) (y - R (s e)) with hv
  set K : Fin (m + 1) → Set E3 := fun e => UE.shellSet w (l e) (R (s e)) with hK
  set D : Fin mol.M ⊕ Fin k → Fin mol.M ⊕ Fin k → ℝ := fun i j => 1 / ‖R i - R j‖ with hD
  have hDs : ∀ i j, D i j = D j i := fun i j => by simp only [hD, norm_sub_rev]
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j => by simp only [hD]; positivity
  have hDδ : ∀ i j, D i j ≤ 1 / c.δ := fun i j => by
    by_cases h : i = j
    · have e : D i j = 0 := by simp [hD, h]
      rw [e]; positivity
    · exact one_div_le_one_div_of_le hδ (hsep i j h)
  set b : Fin (m + 1) → Fin (m + 1) → ℝ := fun e e' =>
    D (s e) (s e') + if s e = s e' then Bt else 0 with hb
  -- facts on one orbital
  have hsm : ∀ e, ContDiff ℝ ∞ (v e) := fun e =>
    UE.shell_smooth.comp (contDiff_id.sub contDiff_const)
  have hsub : ∀ e y, v e y ≠ 0 → y ∈ K e := fun e y h => (UE.shell_supp h).le
  have hnear : ∀ e y, y ∈ K e → ‖y - R (s e)‖ < a := fun e y hy => by
    have h1 := (abs_le.1 (show |‖y - R (s e)‖ ^ 2 - UE.mid w (l e)| ≤ w / 4 from hy)).2
    have h2 : ((l e : ℕ) : ℝ) ≤ c.z := by exact_mod_cast Nat.lt_succ_iff.1 (l e).2
    have h3 : ((c.z : ℝ) + 2) * w = a ^ 2 := by rw [hw']; field_simp
    have h4 : ((l e : ℕ) : ℝ) * w ≤ c.z * w := mul_le_mul_of_nonneg_right h2 hw.le
    have h5 : ‖y - R (s e)‖ ^ 2 < a ^ 2 := by
      unfold UE.mid at h1
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 ha0.le h5
  have hcomp : ∀ e, HasCompactSupport (v e) := fun e =>
    HasCompactSupport.intro (UE.isCompact_shellSet (w := w) (l := l e) (R (s e))) fun y hy => by
      by_contra h
      exact hy (hsub e y h)
  have hdisj : ∀ e e', e ≠ e' → Disjoint (K e) (K e') := by
    intro e e' hee
    rw [Set.disjoint_left]
    intro y hy hy'
    by_cases h : s e = s e'
    · have hne : (l e : ℕ) ≠ (l e' : ℕ) := fun h' =>
        hee (f.injective (Sigma.ext h ((Fin.heq_ext_iff (congrArg cap h)).2 h')))
      have h1 : |‖y - R (s e)‖ ^ 2 - UE.mid w (l e)| ≤ w / 4 := hy
      have h2 : |‖y - R (s e')‖ ^ 2 - UE.mid w (l e')| ≤ w / 4 := hy'
      rw [← h] at h2
      have h3 : (1 : ℝ) ≤ |((l e : ℕ) : ℝ) - ((l e' : ℕ) : ℝ)| := by
        have : ((l e : ℕ) : ℤ) - ((l e' : ℕ) : ℤ) ≠ 0 := by omega
        exact_mod_cast Int.one_le_abs this
      have h4 : UE.mid w (l e) - UE.mid w (l e')
          = (((l e : ℕ) : ℝ) - ((l e' : ℕ) : ℝ)) * w := by
        unfold UE.mid; ring
      have h5 : w ≤ |UE.mid w (l e) - UE.mid w (l e')| := by
        rw [h4, abs_mul, abs_of_pos hw]
        exact le_mul_of_one_le_left hw.le h3
      have h6 := abs_sub_le (UE.mid w (l e)) (‖y - R (s e)‖ ^ 2) (UE.mid w (l e'))
      rw [abs_sub_comm (UE.mid w (l e)) (‖y - R (s e)‖ ^ 2)] at h6
      linarith
    · have h1 := hnear e y hy
      have h2 := hnear e' y hy'
      have h3 := hsep _ _ h
      have h4 := norm_sub_le_norm_sub_add_norm_sub (R (s e)) y (R (s e'))
      rw [norm_sub_rev (R (s e)) y] at h4
      linarith
  have hnorm : ∀ e, ∫ y, v e y ^ 2 = 1 := fun e => by
    simp only [hv]
    rw [integral_sub_right_eq_self (fun y => UE.shell w hw (l e) y ^ 2) (R (s e))]
    exact UE.shell_norm
  have hi : ∀ e (z : E3), Integrable fun y => v e y ^ 2 * (1 / ‖z - y‖) := fun e z => by
    refine (((hrad (l e)).pot_integrable (z - R (s e))).comp_sub_right (R (s e))).congr
      (Eventually.of_forall fun y => ?_)
    simp only [hv, sub_sub_sub_cancel_right]
  have hpot : ∀ e (z : E3), ∫ y, v e y ^ 2 * (1 / ‖z - y‖)
      = Sm.pot (fun x => UE.shell w hw (l e) x ^ 2) (z - R (s e)) := fun e z => by
    rw [Sm.pot, ← integral_sub_right_eq_self
      (fun y => UE.shell w hw (l e) y ^ 2 * (1 / ‖z - R (s e) - y‖)) (R (s e))]
    simp only [hv, sub_sub_sub_cancel_right]
  have hVB : ∀ e (z : E3), |∫ y, v e y ^ 2 * (1 / ‖z - y‖)| ≤ Bt := fun e z => by
    rw [hpot, abs_of_nonneg (UE.pot_nonneg (fun _ => sq_nonneg _) _)]
    exact (hB (l e) _).trans
      (Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_univ _))
  have hVm : ∀ e, Measurable fun z => ∫ y, v e y ^ 2 * (1 / ‖z - y‖) := fun e => by
    simp only [hpot]
    exact ((hrad (l e)).pot_smooth.continuous.comp (continuous_id.sub continuous_const)).measurable
  -- the potential of an orbital at another site
  have hat : ∀ e i, s e ≠ i → ∫ y, v e y ^ 2 * (1 / ‖R i - y‖) = D (s e) i := fun e i h => by
    have h1 : a ≤ ‖R i - R (s e)‖ := by
      rw [norm_sub_rev]
      exact le_trans (by rw [ha]; linarith) (hsep _ _ h)
    rw [hpot, UE.pot_eq (hrad (l e)) UE.shell_norm h1, norm_sub_rev]
  have hint : ∀ e (g : E3 → ℝ), Measurable g → (∃ M, ∀ z, |g z| ≤ M) →
      Integrable fun z => g z * v e z ^ 2 := fun e g hg ⟨M, hM⟩ => by
    have h2 : Integrable fun z => v e z ^ 2 := by
      refine ((hsm e).continuous.pow 2).integrable_of_hasCompactSupport ?_
      exact (hcomp e).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    exact h2.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hM)
  have hrep : ∀ e e', e ≠ e' →
      ∫ z, (∫ y, v e' y ^ 2 * (1 / ‖z - y‖)) * v e z ^ 2 ≤ b e e' := by
    intro e e' _
    have h0 := hint e _ (hVm e') ⟨Bt, hVB e'⟩
    by_cases h : s e = s e'
    · have h1 : D (s e) (s e') = 0 := by simp [hD, h]
      have h2 : b e e' = Bt := by simp only [hb, h1]; rw [ite_eq_left h, zero_add]
      rw [h2]
      have h3 := hint e (fun _ => Bt) measurable_const ⟨|Bt|, fun _ => le_rfl⟩
      refine (integral_mono h0 h3 fun z => ?_).trans_eq (by rw [integral_const_mul, hnorm, mul_one])
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hVB e' z)) (sq_nonneg _)
    · have h2 : b e e' = D (s e) (s e') := by simp only [hb]; rw [ite_eq_right h, add_zero]
      rw [h2, ← hat e (s e') h]
      refine integral_mono h0 (hi e (R (s e'))) fun z => ?_
      by_cases hz : v e z = 0
      · simp [hz]
      have h3 : z - R (s e') ≠ 0 := by
        intro h4
        have h5 := sub_eq_zero.1 h4
        have h6 := hnear e z (hsub e z hz)
        have h7 := hsep _ _ h
        rw [norm_sub_rev, ← h5] at h7
        have : a < c.δ := by rw [ha]; linarith
        linarith
      simp only
      rw [hpot e' z, mul_comm (v e z ^ 2), norm_sub_rev (R (s e')) z]
      exact mul_le_mul_of_nonneg_right
        (UE.pot_le (hrad (l e')) (fun _ => sq_nonneg _) UE.shell_norm h3) (sq_nonneg _)
  have hbs : ∀ e e', b e e' = b e' e := fun e e' => by
    simp only [hb, hDs (s e), eq_comm (a := s e)]
  -- the trial state
  obtain ⟨Ψ, g1, g2, g3, _, g5, g6⟩ := UE.exists_prod m v K b hbs hsm hcomp
    (fun e => UE.isCompact_shellSet _) hsub hdisj hnorm hi
    (fun e => ⟨hVm e, Bt, hVB e⟩) hrep
  have hE := UE.energy_le_of_prod mol g1 g2 g3 (H := 2 / c.δ) (by positivity)
  set G : E3 → ℝ := fun z => ∑ i, (mol.charge i : ℝ) * min (1 / ‖z - mol.pos i‖) (2 / c.δ) with hG
  have hGm : Measurable G := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    fun_prop
  have hGb : ∃ M, ∀ z, |G z| ≤ M := by
    refine ⟨∑ i, (mol.charge i : ℝ) * (2 / c.δ), fun z => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h0 : 0 ≤ min (1 / ‖z - mol.pos i‖) (2 / c.δ) := le_min (by positivity) (by positivity)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h0)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
  rw [show (D69N.mean Ψ fun x => ∑ j, ∑ i, (mol.charge i : ℝ)
      * min (1 / ‖x j - mol.pos i‖) (2 / c.δ)) = ∑ e, ∫ y, G y * v e y ^ 2 from g5 G hGm hGb] at hE
  -- attraction
  set Z : Fin mol.M ⊕ Fin k → ℝ := Sum.elim (fun i => (mol.charge i : ℝ)) fun _ => 0 with hZ
  have hatt : ∑ e, ∑ i, Z i * D (s e) i ≤ ∑ e, ∫ y, G y * v e y ^ 2 := by
    refine Finset.sum_le_sum fun e _ => ?_
    have hmin : ∀ i : Fin mol.M, Integrable fun y =>
        (mol.charge i : ℝ) * min (1 / ‖y - mol.pos i‖) (2 / c.δ) * v e y ^ 2 := fun i => by
      refine hint e _ (by fun_prop) ⟨(mol.charge i : ℝ) * (2 / c.δ), fun z => ?_⟩
      have h0 : 0 ≤ min (1 / ‖z - mol.pos i‖) (2 / c.δ) := le_min (by positivity) (by positivity)
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h0)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
    have e1 : ∫ y, G y * v e y ^ 2 = ∑ i : Fin mol.M, ∫ y,
        (mol.charge i : ℝ) * min (1 / ‖y - mol.pos i‖) (2 / c.δ) * v e y ^ 2 := by
      rw [← integral_finsetSum _ fun i _ => hmin i]
      simp only [hG, Finset.sum_mul]
    have e2 : ∑ i, Z i * D (s e) i = ∑ i : Fin mol.M, (mol.charge i : ℝ) * D (s e) (.inl i) := by
      rw [Fintype.sum_sum_type]
      simp [hZ]
    rw [e1, e2]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : s e = .inl i
    · have h0 : D (s e) (.inl i) = 0 := by simp [hD, h]
      rw [h0, mul_zero]
      refine integral_nonneg fun y => ?_
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_min (by positivity) (by positivity)))
        (sq_nonneg _)
    have h1 : ∫ y, (mol.charge i : ℝ) * min (1 / ‖y - mol.pos i‖) (2 / c.δ) * v e y ^ 2
        = ∫ y, (mol.charge i : ℝ) * (v e y ^ 2 * (1 / ‖R (.inl i) - y‖)) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : v e y = 0
      · simp [hy]
      have h2 := hnear e y (hsub e y hy)
      have h3 := hsep _ _ h
      have h4 := norm_sub_le_norm_sub_add_norm_sub (R (s e)) y (R (.inl i))
      rw [norm_sub_rev (R (s e)) y] at h4
      have h5 : c.δ / 2 ≤ ‖y - R (.inl i)‖ := by rw [ha] at h2; linarith
      have h6 : 1 / ‖y - R (.inl i)‖ ≤ 2 / c.δ :=
        (one_div_le_one_div_of_le (by positivity) h5).trans_eq (one_div_div _ _)
      have h7 : mol.pos i = R (.inl i) := rfl
      simp only
      rw [h7, min_eq_left h6, norm_sub_rev y]
      ring
    rw [h1, integral_const_mul, hat e _ h]
  -- nuclear repulsion
  have hnr : nuclearRepulsion mol = (∑ i, ∑ j, Z i * Z j * D i j) / 2 := by
    have h1 : ∑ i, ∑ j, Z i * Z j * D i j
        = ∑ i : Fin mol.M, ∑ j : Fin mol.M,
          (mol.charge i : ℝ) * (mol.charge j : ℝ) / ‖mol.pos i - mol.pos j‖ := by
      simp only [Fintype.sum_sum_type, hZ, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact mul_one_div _ _
    rw [h1, nuclearRepulsion]
    refine UE.sum_lt_eq_half _ (fun i j => ?_) fun i => by simp
    rw [norm_sub_rev, mul_comm]
  -- the net charges
  have hocc : ∀ i, UE.occ s i ≤ cap i := fun i => by
    have h1 : (Finset.univ.filter fun e => s e = i).card
        ≤ (Finset.univ.image fun j : Fin (cap i) => (⟨i, j⟩ : Σ i, Fin (cap i))).card := by
      refine Finset.card_le_card_of_injOn f (fun e he => ?_) f.injective.injOn
      have h : (f e).1 = i := (Finset.mem_filter.1 he).2
      subst h
      exact Finset.mem_image.2 ⟨(f e).2, Finset.mem_univ _, rfl⟩
    have h2 := h1.trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [UE.occ, Finset.sum_boole]
    exact_mod_cast h2
  have hocc0 : ∀ i, 0 ≤ UE.occ s i := fun i =>
    Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
  have hQ : ∑ i, |Z i - UE.occ s i| ≤ c.Q := by
    have h1 : ∑ i : Fin mol.M, |Z (.inl i) - UE.occ s (.inl i)|
        = (mol.totalCharge : ℝ) - ∑ i : Fin mol.M, UE.occ s (.inl i) := by
      rw [Molecule.totalCharge, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.2 (hocc (.inl i)))
    have h2 : ∑ i : Fin k, |Z (.inr i) - UE.occ s (.inr i)| = ∑ i : Fin k, UE.occ s (.inr i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hZ, Sum.elim_inr, zero_sub, abs_neg]
      exact abs_of_nonneg (hocc0 _)
    have h3 : ∑ i : Fin k, UE.occ s (.inr i) ≤ k := by
      refine (Finset.sum_le_sum fun i _ => hocc (.inr i)).trans ?_
      simp [hcap]
    have h4 := UE.sum_occ s
    rw [Fintype.sum_sum_type, Fintype.card_fin] at h4
    have h5 := abs_le.1 hmol.net_charge
    rw [Fintype.sum_sum_type, h1, h2]
    rcases Nat.le_total (m + 1) mol.totalCharge with h | h
    · have hk0 : k = 0 := by omega
      have h6 : (k : ℝ) = 0 := by exact_mod_cast hk0
      have h7 : ∑ i : Fin k, UE.occ s (.inr i) = 0 :=
        le_antisymm (h6 ▸ h3) (Finset.sum_nonneg fun i _ => hocc0 _)
      linarith [h5.2]
    · have h6 : (k : ℝ) = (m + 1 : ℕ) - (mol.totalCharge : ℝ) := by rw [hk, Nat.cast_sub h]
      linarith [h5.1]
  have hel := UE.electrostatic s Z D hδ hDs hD0 hDδ hQ
  -- kinetic energy
  have hkin : ∑ e, 1 / 2 * D69N.kinOn Finset.univ (UE.orbW (v e)) ≤ (m + 1 : ℕ) * (Tt / 2) := by
    have h : ∀ e, 1 / 2 * D69N.kinOn Finset.univ (UE.orbW (v e)) ≤ Tt / 2 := fun e => by
      have h1 : D69N.kinOn Finset.univ (UE.orbW (v e)) = T (l e) := UE.kinOn_orbW_sub _ _
      have h2 : T (l e) ≤ Tt :=
        Finset.single_le_sum (f := T) (fun i _ => hT0 i) (Finset.mem_univ _)
      linarith
    refine (Finset.sum_le_sum fun e _ => h e).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- repulsion
  have hrepsum : (∑ e, ∑ e', if e = e' then 0 else b e e')
      ≤ (∑ e, ∑ e', D (s e) (s e')) + (m + 1 : ℕ) * (((c.z : ℝ) + 1) * Bt) := by
    have h : ∀ e, (∑ e', if e = e' then 0 else b e e')
        ≤ (∑ e', D (s e) (s e')) + ((c.z : ℝ) + 1) * Bt := fun e => by
      have h1 : ∀ e', (if e = e' then 0 else b e e')
          ≤ D (s e) (s e') + (if s e' = s e then 1 else 0) * Bt := fun e' => by
        have h2 : b e e' = D (s e) (s e') + (if s e' = s e then 1 else 0) * Bt := by
          simp only [hb, ite_mul, one_mul, zero_mul, eq_comm (a := s e)]
        rw [← h2]
        split_ifs with h
        · rw [h2]
          exact add_nonneg (hD0 _ _) (mul_nonneg (by split_ifs <;> norm_num) hBt0)
        · exact le_rfl
      refine (Finset.sum_le_sum fun e' _ => h1 e').trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have h3 : UE.occ s (s e) ≤ (c.z : ℝ) + 1 :=
        (hocc _).trans (by exact_mod_cast hcapz (s e))
      have h4 := mul_le_mul_of_nonneg_right h3 hBt0
      exact add_le_add le_rfl h4
    refine (Finset.sum_le_sum fun e _ => h e).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hN1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hN
  have hQN := le_mul_of_one_le_right hQ0 hN1
  have hfin : C * (m + 1 : ℕ) = (m + 1 : ℕ) * (Tt / 2)
      + (m + 1 : ℕ) * (((c.z : ℝ) + 1) * Bt) / 2 + c.Q ^ 2 / (2 * c.δ) * (m + 1 : ℕ) := by
    rw [hC]; ring
  rw [hfin]
  rw [hnr] at hE
  linarith

end Results.Wall
