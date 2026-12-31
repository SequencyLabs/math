/-
D69N formalization, node S5 (`S5_FragmentA`): the outward shell with hydrogen atoms in its cavity.
Proved from the nodes S1, S2, S3, which are visible hypotheses, and from the nodes A1, A4, K1, K10,
S4a, which are proved.
-/
module

public import D69N.Route.FragmentAAux

/-!
# S5: fragment A

`𝒜_j` is the shell of outward dipoles (`σ = 1`) with hydrogen atoms at the first `j` cavity sites,
`S_j` its protons, `Z_j = |S_j|` its neutral electron number, `E_j = E_{S_j}(Z_j)`, and `z_j` is the
next cavity site, so `S_{j+1} = S_j ∪ {z_j}`.

1. By S2 the mean potential in the cavity is `B_w(z_j) ≤ -V + ε/8`, and `V → 3/10`.  Every
   near-minimiser for `S_j` has few excited and charged sites (S3), so `⟨Θ(z_j)⟩ ≤ B_w(z_j) + ε/8`
   by S4a.  With the same wavefunction `E_{S_{j+1}}(Z_j) ≤ E_j - 3/10 + 3 ε/8` for every `j`.
2. `W(𝒜_{j+1}) - W(𝒜_j) ≥ -1/2 - ε/8` by K10, and `|E_j - W(𝒜_j)| ≤ b⁵` by S3.  There are at least
   `b⁴⁸/C` cavity sites, so for some `j` the average gives `E_{j+1} - E_j ≥ -1/2 - ε/4`.

For this `j` the set `S = S_{j+1}` has `E_S(|S| - 1) - E_S(|S|) ≤ 1/2 - 3/10 + 5 ε/8`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

open S5 in
/-- **S5, fragment A**: the outward shell with some hydrogen atoms in the cavity, from the nodes S1,
S2, S3.  If a polar unit exists, then for every `ε > 0` there is a nonempty finite proton set `S`
with `E_S(|S| - 1) - E_S(|S|) ≤ 1/2 - 3/10 + ε`: removing an electron costs at most the energy `1/2`
of a hydrogen atom minus the voltage `3/10` of the shell. -/
theorem S5_of (hS1 : S1_ShellArray) (hS2 : S2_ShellPotential) (hS3 : S3_ShellHyp) :
    S5_FragmentA := by
  intro hP ε hε
  obtain ⟨q, p, C₀, hs, hker, hpart, hcells⟩ := exists_setup hP hS1.1
  obtain ⟨Cs, hCs, hsize⟩ := hS1.2 q p C₀ hs
  obtain ⟨Ck, hCk, hk⟩ := K10_MeanField_holds q hs.ok
  obtain ⟨b₂, hpot⟩ := hS2 q p C₀ hs (ε / 8) (by positivity)
  obtain ⟨b₃, hhyp⟩ := hS3.1 q p C₀ hs (max 16 (8 * Ck / ε))
  obtain ⟨C₃, hC₃, b₃', hnear⟩ := hS3.2 q p C₀ hs
  obtain ⟨C₄, hC₄, hread⟩ := S4a_Reading_holds q hs.ok
  -- the choice of `b`
  obtain ⟨b, hb⟩ : ∃ b : ℕ, max (max (max (max C₀ Cs) (max b₂ b₃)) (max b₃' 2))
      (max (max (8 * (C₄ * (1 + 2 * C₃)) / ε) (8 * (2 * Cs) / ε))
        (8 * (4 * Real.pi * ‖p‖) / ε)) ≤ b := exists_nat_ge _
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5, hb6⟩, ⟨hb7, hb8⟩, hb9⟩ := hb
  have hb1' : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have small : ∀ X : ℝ, 8 * X / ε ≤ b → X / b ≤ ε / 8 := fun X hX => by
    rw [div_le_iff₀ hε] at hX
    rw [div_le_div_iff₀ hb0 (by norm_num)]
    linarith
  have h16 := sixteen_mul_le hb6
  have hd0 : 0 < shD b := by linarith
  -- the cells, the kernel, the arrays
  obtain ⟨P, H, hc⟩ := hcells b hb1
  obtain ⟨w, hw⟩ := hker (shD b / 4) (by positivity)
  obtain ⟨hK2, -, hK', harr⟩ := hsize b hb2
  replace harr := harr P H hc 1
  replace hpot := hpot b (by exact_mod_cast hb3) P H hc w hw 1
  replace hhyp := hhyp b (by exact_mod_cast hb4) P H hc w hw 1
  replace hnear := hnear b (by exact_mod_cast hb5) P H hc w hw 1
  have hK0 := card_pos hb0 hK'
  have htot := fun j => shellArr_tot_succ 1 p b P hc.atom_protons j
  have hZt := fun j => shellArr_Ztot_succ 1 p b P H j
  have hHZ : H.Z = 1 := by rw [← hc.atom.card_eq, hc.atom_protons, Finset.card_singleton]
  have hχ : ∀ j ≤ (cavity (shK p b)).card,
      ∃ χ, IsPartition q.A₀ b (shellArr 1 p b P H j).y χ := fun j hj =>
    hpart _ _ b hb0 fun i l hil => by linarith [(harr j hj).2.sep i l hil]
  -- 1. the next site with one electron less
  have ion : ∀ j < (cavity (shK p b)).card,
      gsE (shellArr 1 p b P H j).Ztot (shellArr 1 p b P H (j + 1)).tot
        ≤ gsE (shellArr 1 p b P H j).Ztot (shellArr 1 p b P H j).tot
          + (-(3 / 10) + 3 * (ε / 8)) := by
    intro j hj
    obtain ⟨χ, hχj⟩ := hχ j hj.le
    obtain ⟨χ', hχj'⟩ := hχ (j + 1) hj
    obtain ⟨c1, -, c3⟩ := hnear j hj.le χ hχj
    have hz : shD b • ctr (cavPt (shK p b) j) ∉ (shellArr 1 p b P H j).tot := fun hz => by
      have c1' := (hnear (j + 1) hj χ' hχj').1
      rw [htot, Finset.insert_eq_of_mem hz, hZt, hHZ, c1] at c1'
      omega
    have hdist : ∀ i, shD b / 2
        ≤ ‖shD b • ctr (cavPt (shK p b) j) - (shellArr 1 p b P H j).y i‖ := fun i =>
      (half_le_self hd0.le).trans (shellArr_dist_next (harr (j + 1) hj).2 i)
    have hBz := (abs_le.1 (hpot j hj.le (shD b • ctr (cavPt (shK p b) j)))).2
    rw [inv_smul_smul₀ hd0.ne', profile_eq_one (by omega) fun a =>
      (ctr_abs_le (cavPt_mem hj) a).trans (half_le_self (Nat.cast_nonneg _))] at hBz
    simp only [Units.val_one, Int.cast_one, one_mul, mul_one] at hBz
    rw [htot]
    refine gsE_insert_le hz fun Ψ hS ha hn hE => ?_
    have hR := (abs_le.1 (hread _ b _ _ _ w χ (harr j hj.le).2 (onLattice_shellArr 1 p b P H hj.le)
      hb0 h16 hw hχj _ Ψ hS ha hn _ hdist)).2
    have herr : C₄ * (b / shD b ^ 2 * (1 + (shellArr 1 p b P H j).exc χ Ψ)
        + (shellArr 1 p b P H j).mis χ Ψ / shD b) ≤ C₄ * (1 + 2 * C₃) / b :=
      read_err hC₄ hC₃ hb1' (S1.exc_nonneg (harr j hj.le).2 (smooth_branch hχj hS))
        (S1.mis_nonneg _ χ Ψ) (c3 Ψ hS ha hn hE)
    linarith [small _ hb7, small _ hb9, le_voltage hs.dip_ne hb1',
      extPot_nonneg (shellArr 1 p b P H j) χ Ψ (shD b • ctr (cavPt (shK p b) j))]
  -- 2. the energies on average
  have hWstep : ∀ j < (cavity (shK p b)).card, -(1 / 2 + ε / 8)
      ≤ (shellArr 1 p b P H (j + 1)).W w - (shellArr 1 p b P H j).W w := by
    intro j hj
    obtain ⟨χ', hχj'⟩ := hχ (j + 1) hj
    obtain ⟨row, hrow, -⟩ := hhyp (j + 1) hj
    have hh := hrow χ' hχj'
    have h1 := W_succ_ge hCk.le hh.ok fun i l hil =>
      ((hk _ b _ _ row w hh.ok hb0 h16 hw).1 i l hil).1
    have hr0 := hh.ok.row_nonneg
    have h2 : 8 * Ck / ε * (b : ℝ) ^ 2 * row ≤ 1 :=
      le_trans (by gcongr; exact le_max_right _ _) hh.row_small
    have h3 : 8 * Ck / ε * (b : ℝ) ^ 2 * row = 8 * (Ck * (b : ℝ) ^ 2 * row) / ε := by ring
    rw [h3, div_le_one hε] at h2
    rw [hc.atom_energy] at h1
    linarith
  obtain ⟨χ₀, hχ₀⟩ := hχ 0 hK0.le
  obtain ⟨χ₁, hχ₁⟩ := hχ _ le_rfl
  have hE0 := (abs_le.1 (hnear 0 hK0.le χ₀ hχ₀).2.1).2
  have hE1 := (abs_le.1 (hnear _ le_rfl χ₁ hχ₁).2.1).1
  obtain ⟨j, hj, hav⟩ := averaging
    (fun j => gsE (shellArr 1 p b P H j).Ztot (shellArr 1 p b P H j).tot)
    (fun j => (shellArr 1 p b P H j).W w) (Λ := (b : ℝ) ^ 5) hK0 (by linarith) (by linarith) hWstep
  have hav2 : 2 * (b : ℝ) ^ 5 / (cavity (shK p b)).card ≤ ε / 8 := by
    refine le_trans ?_ (small _ hb8)
    rw [div_le_div_iff₀ (by exact_mod_cast hK0) hb0]
    have : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 48 := pow_le_pow_right₀ hb1' (by norm_num)
    nlinarith
  -- the array with `j + 1` atoms
  obtain ⟨χ', hχj'⟩ := hχ (j + 1) hj
  have hcard := (hnear (j + 1) hj χ' hχj').1
  have hN : (shellArr 1 p b P H j).Ztot + 1 = (shellArr 1 p b P H (j + 1)).tot.card := by
    rw [hcard, hZt, hHZ]
  refine ⟨(shellArr 1 p b P H (j + 1)).tot, Finset.card_pos.1 (by omega), _, hN, ?_⟩
  rw [hcard]
  linarith [ion j hj]

end D69N
