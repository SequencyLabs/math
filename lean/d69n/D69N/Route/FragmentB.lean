/-
D69N formalization, node S7 (`S7_FragmentB`): the inward shell with an empty cavity.  Proved from
the nodes S1, S2, S3, which are visible hypotheses, and from the nodes A1, A4, A5, A12, K1, S4b,
which are proved.
-/
module

public import D69N.Route.FragmentBAux
public import D69N.Route.FragmentBAuxOrbital
public import D69N.Route.ReadingAverage

/-!
# S7: fragment B

`𝒜` is the shell of inward dipoles (`σ = -1`) without cavity atoms, `S` its protons, `Z = |S|`.

1. A near-minimiser `Ψ` of `Z` electrons has `𝓜(Ψ) = O(b⁵)` (S3), and there are at least `b⁴⁸/C`
   cavity sites, so in the ball of radius `d/4` about some cavity site `z₀` there are on average at
   most `1/2` electrons (`S7.exists_empty_ball`).
2. A12 changes `Ψ` into a near-minimiser `Ψ'` without electrons in `B(z₀, d/8)`
   (`S7.exists_emptied`).  S3 applies to `Ψ'` as well.
3. One electron with an orbital `η` in `B(z₀, d/16)` is added.  The kinetic energy is `O(d⁻²)`, the
   Coulomb energy is `-∫ η² ⟨Θ⟩_{Ψ'}` (`S7.gsE_add_one_le`).
4. By S2 the mean potential in the cavity is `B_w ≥ V - ε/16`, and `V → 3/10`; by S4b the average of
   `⟨Θ⟩` over `η²` is at least this, up to `O(1/b)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

open S5 S7 in
/-- **S7, fragment B**: the inward shell with an empty cavity, from the nodes S1, S2, S3.  If a
polar unit exists, then for every `ε > 0` there is a nonempty finite proton set `S` with
`E_S(|S| + 1) - E_S(|S|) ≤ -3/10 + ε`: an additional electron in the cavity gains the voltage `3/10`
of the shell. -/
theorem S7_of (hS1 : S1_ShellArray) (hS2 : S2_ShellPotential) (hS3 : S3_ShellHyp) :
    S7_FragmentB := by
  intro hP ε hε
  obtain ⟨q, p, C₀, hs, hker, hpart, hcells⟩ := exists_setup hP hS1.1
  obtain ⟨Cs, hCs, hsize⟩ := hS1.2 q p C₀ hs
  obtain ⟨b₂, hpot⟩ := hS2 q p C₀ hs (ε / 16) (by positivity)
  obtain ⟨C₃, hC₃, b₃, hnear⟩ := hS3.2 q p C₀ hs
  obtain ⟨C₄, hC₄, hread⟩ := S4b_ReadingAverage_holds q hs.ok
  obtain ⟨M, hM, horb⟩ := exists_orbital
  obtain ⟨C₅, hC₅, hball⟩ := exists_emptied
  -- the choice of `b`
  obtain ⟨b, hb⟩ : ∃ b : ℕ, max (max (max C₀ Cs) (max (max b₂ b₃) 2))
      (max (max (max (16 * (C₄ * (1 + 2 * C₃)) / ε) (16 * (C₄ * (M * 8 * C₃)) / ε))
        (max (16 * (4 * Real.pi * ‖p‖) / ε) (16 * (64 * C₅) / ε)))
        (max (max (128 * C₅) (2 * (C₃ * Cs))) (16 * (96 * M) / ε))) ≤ b := exists_nat_ge _
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb6⟩, ⟨⟨hb7, hb8⟩, hb9, hb10⟩, ⟨hb11, hb12⟩, hb13⟩ := hb
  have hb1' : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have small : ∀ X : ℝ, 16 * X / ε ≤ b → X / b ≤ ε / 16 := fun X hX => by
    rw [div_le_iff₀ hε] at hX
    rw [div_le_div_iff₀ hb0 (by norm_num)]
    linarith
  have h16 := sixteen_mul_le hb6
  have hd0 : 0 < shD b := by linarith
  have hsq : ∀ X : ℝ, 0 ≤ X → X / (shD b / 8) ^ 2 ≤ 64 * X / b := fun X hX => by
    have h : X / (shD b / 8) ^ 2 = 64 * X / shD b ^ 2 := by field_simp; norm_num
    rw [h]
    exact div_le_div_of_nonneg_left (by positivity) hb0 (le_shD_sq hb1')
  -- the cells, the kernel, the array
  obtain ⟨P, H, hc⟩ := hcells b hb1
  obtain ⟨w, hw⟩ := hker (shD b / 4) (by positivity)
  obtain ⟨hK2, -, hK', harr⟩ := hsize b hb2
  have hok := (harr P H hc (-1) 0 (Nat.zero_le _)).2
  replace hpot := hpot b (by exact_mod_cast hb3) P H hc w hw (-1) 0 (Nat.zero_le _)
  have hlat := onLattice_shellArr (-1) p b P H (Nat.zero_le (cavity (shK p b)).card)
  obtain ⟨χ, hχ⟩ : ∃ χ, IsPartition q.A₀ b (shellArr (-1) p b P H 0).y χ :=
    hpart _ _ b hb0 fun i l hil => by linarith [hok.sep i l hil]
  obtain ⟨hcard, -, hnear⟩ := hnear b (by exact_mod_cast hb4) P H hc w hw (-1) 0 (Nat.zero_le _)
    χ hχ
  have hK0 := card_pos hb0 hK'
  have hfar := fun i c hc => dist_shell_cavity (-1) p b P H hd0.le hK2 i (c := c) hc
  have hne := shellArr_tot_nonempty hok (by omega)
  generalize shellArr (-1) p b P H 0 = A at *
  -- 1. a near-minimiser and a ball with few electrons
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ε / 32) (1 / 8) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ ε / 32 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 / 8 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨Ψ, hS, ha, hn, hE⟩ := A1_CoreEnergy_holds.2.2 A.Ztot A.tot δ hδ0
  obtain ⟨c, hcm, hct⟩ := exists_empty_ball hχ hd0 (by linarith) hfar (Finset.card_pos.1 hK0)
    (smooth_branch hχ hS)
  have ht : A.mis χ Ψ / (cavity (shK p b)).card ≤ 1 / 2 := by
    have h1 : A.mis χ Ψ ≤ C₃ * (b : ℝ) ^ 5 := by
      linarith [S1.exc_nonneg hok (smooth_branch hχ hS), hnear Ψ hS ha hn (by linarith)]
    have h2 : C₃ * (b : ℝ) ^ 5 * (2 * Cs) ≤ (b : ℝ) ^ 48 :=
      calc C₃ * (b : ℝ) ^ 5 * (2 * Cs) = 2 * (C₃ * Cs) * (b : ℝ) ^ 5 := by ring
        _ ≤ b * (b : ℝ) ^ 5 := by gcongr
        _ = (b : ℝ) ^ 6 := by ring
        _ ≤ _ := pow_le_pow_right₀ hb1' (by norm_num)
    rw [div_le_iff₀ (by exact_mod_cast hK0)]
    nlinarith
  -- 2. a near-minimiser without electrons in the ball of radius `d/8`
  obtain ⟨Φ, g1, g2, g3, g4, g5⟩ := hball A.Ztot A.tot Ψ (shD b • ctr c) (shD b / 8) δ
    (by positivity) hδ0.le hS ha hn hE (hct.trans ht)
  have err₅ := hsq C₅ hC₅.le
  have hN := hnear Φ g1 g2 g3 (by
    have : 64 * C₅ / b ≤ 1 / 2 := by rw [div_le_iff₀ hb0]; linarith
    linarith)
  have hex := S1.exc_nonneg hok (smooth_branch hχ g1)
  have hmi := S1.mis_nonneg A χ Φ
  -- 3. the additional electron
  obtain ⟨η, o1, o2, o3, o4, o5⟩ := horb (shD b • ctr c) (shD b / 8) (by positivity)
  have hup := gsE_add_one_le A.tot g1 g2 g3 o1 (by positivity) o2 o3 g4
  -- 4. reading the potential
  have hβ : ∀ z, ‖z - shD b • ctr c‖ ≤ shD b / 8 / 2 →
      (∀ i, shD b / 2 ≤ ‖z - A.y i‖) ∧ shV p b - ε / 16 ≤ A.B w z := by
    intro z hz
    refine ⟨fun i => ?_, ?_⟩
    · have h3 := norm_sub_le_norm_sub_add_norm_sub (shD b • ctr c) z (A.y i)
      rw [norm_sub_rev (shD b • ctr c) z] at h3
      linarith [hfar i c hcm]
    · have h2 := (abs_le.1 (hpot z)).1
      rw [profile_eq_one (by omega) fun a => ?_] at h2
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2
        linarith
      · have h4 : (shD b)⁻¹ • z = ctr c + (shD b)⁻¹ • (z - shD b • ctr c) := by
          rw [smul_sub, inv_smul_smul₀ hd0.ne', add_sub_cancel]
        have h5 : |((shD b)⁻¹ • (z - shD b • ctr c)) a| ≤ 1 / 16 := by
          refine (PiLp.norm_apply_le ((shD b)⁻¹ • (z - shD b • ctr c)) a).trans ?_
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le, inv_mul_le_iff₀ hd0]
          linarith
        have h7 : (2 : ℝ) ≤ shK p b := by exact_mod_cast hK2
        rw [h4, PiLp.add_apply]
        linarith [ctr_abs_le hcm a, abs_add_le (ctr c a) (((shD b)⁻¹ • (z - shD b • ctr c)) a)]
  have hrd := hread A b _ _ _ w χ hok hlat hb0 h16 hw hχ _ Φ g1 g2 g3 (fun z => η z ^ 2) M
    (shD b / 8) (shV p b - ε / 16) (shD b • ctr c) (by positivity)
    (o1.continuous.pow 2).measurable (fun z => ⟨sq_nonneg _, o4 z⟩) o3 fun z hz => by
      have hz1 := o2 z fun h => hz (by simp [h])
      exact ⟨by linarith, hβ z hz1⟩
  have err₁ : C₄ * (b / shD b ^ 2 * (1 + A.exc χ Φ) + A.mis χ Φ / shD b) ≤ ε / 16 :=
    (read_err hC₄ hC₃ hb1' hex hmi hN).trans (small _ hb7)
  have err₂ : C₄ * (M * A.mis χ Φ / (shD b / 8)) ≤ ε / 16 := by
    refine le_trans ?_ (small _ hb8)
    have h2 : M * A.mis χ Φ / (shD b / 8) ≤ M * 8 * C₃ / b := by
      calc _ = M * 8 * A.mis χ Φ / shD b := by field_simp
        _ ≤ M * 8 * (C₃ * (b : ℝ) ^ 5) / shD b := by gcongr; linarith
        _ = M * 8 * C₃ * (b : ℝ) ^ 5 / (b : ℝ) ^ 8 := by rw [shD]; ring
        _ ≤ _ := S1.div_pow_le (by positivity) hb1' (by norm_num)
    calc _ ≤ C₄ * (M * 8 * C₃ / b) := by gcongr
      _ = _ := by ring
  have err₃ : 3 / 2 * (∫ z, ‖fderiv ℝ η z‖ ^ 2) ≤ ε / 16 := by
    refine le_trans ?_ (small _ hb13)
    have h3 : 96 * M / b = 3 / 2 * (64 * M / b) := by ring
    linarith [hsq M hM.le]
  refine ⟨A.tot, hne, ?_⟩
  rw [hcard]
  linarith [small _ hb9, small _ hb10, le_voltage hs.dip_ne hb1']

end D69N
