import Results.Wall.PairLower.Sides
import Results.Wall.Carleman

/-! Package A45: Proposition 11.1, the lower bound for the pair amplitude. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- Proposition 11.1: the pair amplitude of a pair system cannot vanish fast at `x = 0`. -/
theorem pair_lower {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) (hC : 0 ≤ C₁) (hR : 6 * ρ ≤ R) :
    ∃ d : ℝ, 0 < d ∧ d < ρ / 2 ∧ ∀ p > 0, ∃ (c C s₀ : ℝ) (A₀ : ℕ), 0 < c ∧ 0 ≤ C ∧ 0 < s₀ ∧
      ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ), PairSys ρ R C₁ K₀ ε u → |ε| ≤ 1 →
        p ≤ mass u (isolated ρ d n) → ∀ s : ℝ, 0 < s → s ≤ s₀ →
          c * s ^ A₀ - C * ε ^ 2
            ≤ mass u {z | 0 < ell ρ z ∧ s / 2 ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ 4 * s} := by
  obtain ⟨δ, τ₀, c₂, δ0, δρ, δ1, -, c0, carl⟩ := carleman hρ hK hC hR
  refine ⟨δ / 100, by positivity, by linarith, fun p hp => ?_⟩
  -- the constants, none of which depends on `s`, `n` or `u`
  obtain ⟨B1, n1, st1⟩ := PL.th1_step
  obtain ⟨B2, n2, st2⟩ := PL.th2_step δ0
  obtain ⟨B3, n3, st3⟩ := PL.al_step
  obtain ⟨B4, n4, st4⟩ := PL.be_step δ0
  set B : ℝ := B1 + B2 + B3 + B4 with hB
  have B0 : 0 ≤ B := by positivity
  have m1 : PL.Step PL.th1 B := st1.mono (by linarith)
  have m2 : PL.Step (PL.th2 δ) B := st2.mono (by linarith)
  have m3 : PL.Step PL.al B := st3.mono (by linarith)
  have m4 : PL.Step (PL.be δ) B := st4.mono (by linarith)
  obtain ⟨Bl, EB⟩ := PL.exists_ellB hρ
  have Bl0 := EB.nonneg
  obtain ⟨G0, G00, hG0⟩ := PL.fix_gradSq hρ
  set KK : ℝ := PL.kk B Bl with hKK
  have KK0 : 0 ≤ KK := by
    rw [hKK]; unfold PL.kk
    have h1 : 0 ≤ PL.kc B := by
      have := sq_nonneg B; unfold PL.kc; linarith
    positivity
  set K1 : ℝ := 4 * PL.kc B ^ 2 * (1 + Bl) + C₁ + 1 with hK1
  have K10 : 0 ≤ K1 := by
    have : 0 ≤ 4 * PL.kc B ^ 2 * (1 + Bl) := mul_nonneg (by positivity) (by linarith)
    linarith
  set K2 : ℝ := (G0 + C₁ + 1) * K₀ + 1 with hK2
  have K20 : 0 ≤ K2 := by
    have : 0 ≤ (G0 + C₁ + 1) * K₀ := mul_nonneg (by linarith) hK.le
    linarith
  set C0 : ℝ := 3 + 2 * KK * (5 + K₀) * (K1 + 1) + 2 * KK * (5 + K₀) * K2 with hC0
  have p1 : 0 ≤ 2 * KK * (5 + K₀) := mul_nonneg (by positivity) (by linarith)
  have p2 : 0 ≤ 2 * KK * (5 + K₀) * (K1 + 1) := mul_nonneg p1 (by linarith)
  have p3 : 0 ≤ 2 * KK * (5 + K₀) * K2 := mul_nonneg p1 K20
  have C00 : 0 < C0 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max τ₀ 1) (2 * C0 * (δ / 100) / (c₂ * p)))
  have Nτ : τ₀ ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have N1 : (1 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have Np : 2 * C0 * (δ / 100) / (c₂ * p) ≤ N := le_trans (le_max_right _ _) hN
  refine ⟨Real.exp (-(2 * N)), 1, δ / 400, 2 * N + 2, Real.exp_pos _, zero_le_one,
    by positivity, fun ε r n u A hε hp' s s0 hs => ?_⟩
  rw [one_mul]
  have s1 : s ≤ 1 := by linarith
  have ε2 : ε ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hε
  set shell : Set (Pos (n + 2)) := {z | 0 < ell ρ z ∧ s / 2 ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ 4 * s} with hsh
  set M : ℝ := mass u shell with hM
  have m0 : ∀ (v : Lab r n → Pos (n + 2) → ℂ) (t : Set (Pos (n + 2))), 0 ≤ mass v t :=
    fun v t => Finset.sum_nonneg fun l _ => integral_nonneg fun _ => sq_nonneg _
  have M0 : 0 ≤ M := m0 _ _
  have f2 : mass A.f (pairJ ρ n) ≤ ε ^ 2 := A.mass_f
  have mx : Measurable fun z : Pos (n + 2) => ‖z 0‖ := (measurable_pi_apply 0).norm
  have ml : Measurable fun z : Pos (n + 2) => ell ρ z := (Wts.ell_cd hρ).continuous.measurable
  have mshell : MeasurableSet shell := by
    have a : MeasurableSet {z : Pos (n + 2) | 0 < ell ρ z} := measurableSet_lt measurable_const ml
    have b : MeasurableSet {z : Pos (n + 2) | s / 2 ≤ ‖z 0‖} :=
      measurableSet_le measurable_const mx
    have c : MeasurableSet {z : Pos (n + 2) | ‖z 0‖ ≤ 4 * s} :=
      measurableSet_le mx measurable_const
    exact a.inter (b.inter c)
  have mJ : MeasurableSet (pairJ ρ n) := by
    have a : Measurable fun z : Pos (n + 2) => z 1 + (1 / 2 : ℝ) • z 0 :=
      (measurable_pi_apply 1).add ((measurable_pi_apply 0).const_smul (1 / 2 : ℝ))
    have b : Measurable fun z : Pos (n + 2) => z 1 - (1 / 2 : ℝ) • z 0 :=
      (measurable_pi_apply 1).sub ((measurable_pi_apply 0).const_smul (1 / 2 : ℝ))
    exact (measurableSet_lt a.norm measurable_const).inter
      (measurableSet_lt b.norm measurable_const)
  -- membership in `J`
  have inJ : ∀ z : Pos (n + 2), 0 < ell ρ z → ‖z 0‖ < ρ / 2 → z ∈ pairJ ρ n := by
    intro z hl hx
    have hc := (Wts.ell_pos_facts hρ z hl).2.1
    have e : ‖(1 / 2 : ℝ) • z 0‖ = 1 / 2 * ‖z 0‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    constructor
    · refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [e]; linarith
    · refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      rw [e]; linarith
  -- the two cut-offs that depend on `s`
  have H : PL.CutHyp PL.th1 (PL.th2 δ) B ρ s (3 * δ / 4) :=
    ⟨hρ, s0, by positivity, by linarith, B0, m1, m2,
      fun t ht => PL.th1_zero (by linarith), fun q hq => PL.th2_zero δ0 hq⟩
  have HI : PL.CutHyp PL.al (PL.be δ) B ρ s (2 * δ) :=
    ⟨hρ, s0, by positivity, by linarith, B0, m3, m4,
      fun t ht => PL.al_zero ht, fun q hq => PL.be_zero δ0 hq⟩
  have h4th : ∀ t : ℝ, 4 < t → deriv PL.th1 t = 0 ∧ deriv (deriv PL.th1) t = 0 := fun t ht =>
    PL.deriv_zero_right (c := 1) (b := 2) (fun _ h => PL.th1_one h) (by linarith)
  have h4al : ∀ t : ℝ, 4 < t → deriv PL.al t = 0 ∧ deriv (deriv PL.al) t = 0 := fun t ht =>
    PL.deriv_zero_right (c := 0) (b := 4) (fun _ h => PL.al_zero' h) ht
  -- where `θ` is not zero
  have θJ : ∀ z : Pos (n + 2), PL.theta ρ s δ z ≠ 0 → z ∈ pairJ ρ n := by
    intro z h
    obtain ⟨-, -, hl, h2⟩ := PL.theta_ne hρ s0 δ0 H h
    exact inJ z hl (by linarith)
  obtain ⟨W, a, Wanti, ea, Wu, hop⟩ :=
    PL.op_cut A (PL.cut_sb H) (PL.cut_blind hρ _ _ _ _) θJ
  have supp : ∃ r₀ > 0, ∀ l z, (W l).u z ≠ 0 → r₀ ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ δ * ell ρ z := by
    refine ⟨s, s0, fun l z h => ?_⟩
    rw [Wu] at h
    have : PL.theta ρ s δ z ≠ 0 := fun h0 => h (by
      change ((PL.theta ρ s δ z : ℝ) : ℂ) * u l z = 0
      rw [h0]; simp)
    obtain ⟨b1, b2, hl, -⟩ := PL.theta_ne hρ s0 δ0 H this
    exact ⟨b1.le, b2.le.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)⟩
  have main := carl ε r n u A W a Wanti ea supp N Nτ
  set Es : ℝ := Real.exp (2 * N * (-Real.log s + s)) with hEs
  set Ed : ℝ := Real.exp (2 * N * (-Real.log (δ / 2) + δ / 2)) with hEd
  have Es0 : 0 < Es := Real.exp_pos _
  have Ed0 : 0 < Ed := Real.exp_pos _
  -- the energy estimates
  set I : Set (Pos (n + 2)) := PL.regI ρ s δ n with hI
  set O : Set (Pos (n + 2)) := PL.regO ρ s δ n with hO
  have mI : MeasurableSet I := PL.meas_regI hρ s δ
  have mO : MeasurableSet O := PL.meas_regO hρ s δ
  have enI := PL.energy (T := I) A hK hC (PL.cut_sb HI) (PL.cut_blind hρ PL.al (PL.be δ) s (2 * δ))
    (S := shell) (G := 4 * PL.kc B ^ 2 * (1 + Bl) / s ^ 2)
    (by
      intro z h
      obtain ⟨-, b⟩ := PL.cut_ne HI h
      have hl : 0 < ell ρ z := by
        by_contra hl
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * δ by positivity) (le_of_not_gt hl)
        linarith [norm_nonneg (z 0)]
      have hl1 := (Wts.ell_pos_facts hρ z hl).1
      have h2 : ‖z 0‖ ≤ 2 * δ := b.le.trans (mul_le_of_le_one_right (by positivity) hl1)
      have hc := (Wts.ell_pos_facts hρ z hl).2.1
      exact ⟨inJ z hl (by linarith), by linarith, by linarith⟩)
    (fun _ => PL.cut_nn HI) (fun _ => PL.cut_le HI) mshell
    (by
      intro z hz
      refine inJ z hz.1 ?_
      have := hz.2.2
      linarith)
    (by
      intro z h
      obtain ⟨a1, b⟩ := PL.cut_ne HI h
      have hl : 0 < ell ρ z := by
        by_contra hl
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * δ by positivity) (le_of_not_gt hl)
        linarith [norm_nonneg (z 0)]
      refine ⟨hl, a1.le, le_of_not_gt fun h4 => h ?_⟩
      rw [PL.cutC, PL.al_zero' (by rw [le_div_iff₀ s0]; exact h4.le), zero_mul])
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _))
    (by
      intro z
      by_cases hz : z ∈ shell
      swap
      · exact Or.inr hz
      refine Or.inl ((PL.cut_gradSq HI h4al Bl0 (EB.grad n) z).trans ?_)
      have h1 : s / 2 ≤ PL.rad z := hz.2.1
      have h2 : (s / 2) ^ 2 ≤ PL.rad z ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      refine (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by linarith))
        (by positivity) h2).trans (le_of_eq ?_)
      field_simp
      ring)
    mI
    (by
      intro z hz
      obtain ⟨hl, b1, b2, b3⟩ := hz
      have hU : z ∈ PL.Uset ρ s (2 * δ) n :=
        PL.T_sub_U HI ⟨by linarith, b3.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)⟩
      rw [PL.cut_eq_U HI hU, PL.cutF0]
      have t1 : PL.al (PL.rad z / s) = 1 := by
        refine PL.al_one ?_ ?_
        · rw [le_div_iff₀ s0, one_mul]; exact b1
        · rw [div_le_iff₀ s0]; exact b2
      have t2 : PL.be δ (PL.qr ρ z) = 1 := by
        refine PL.be_one δ0 ?_
        rw [PL.qr, ← div_eq_mul_inv, div_le_iff₀ hl]
        exact b3.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
      rw [t1, t2, one_mul])
  have enO := PL.energy (T := O) A hK hC (PL.fix_sb hρ) (PL.fix_blind ρ)
    (S := pairJ ρ n) (G := G0)
    (by
      intro z h
      obtain ⟨b1, b2⟩ := PL.fix_ne hρ h
      have e : ‖(1 / 2 : ℝ) • z 0‖ = 1 / 2 * ‖z 0‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine ⟨⟨?_, ?_⟩, b1.le, b2.le⟩
      · refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [e]; linarith
      · refine lt_of_le_of_lt (norm_sub_le _ _) ?_
        rw [e]; linarith)
    (PL.fix_nn ρ) (PL.fix_le ρ) mJ subset_rfl
    (by
      intro z h
      obtain ⟨b1, b2⟩ := PL.fix_ne hρ h
      have e : ‖(1 / 2 : ℝ) • z 0‖ = 1 / 2 * ‖z 0‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      constructor
      · refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [e]; linarith
      · refine lt_of_le_of_lt (norm_sub_le _ _) ?_
        rw [e]; linarith)
    G00 (fun z => Or.inl (hG0 n z)) mO
    (by
      intro z hz
      obtain ⟨hl, -, -, b3⟩ := hz
      have hl1 := (Wts.ell_pos_facts hρ z hl).1
      have hc := (Wts.ell_pos_facts hρ z hl).2.1
      have : ‖z 0‖ ≤ 3 * δ / 4 := b3.trans (mul_le_of_le_one_right (by positivity) hl1)
      exact PL.fix_one hρ (by linarith) hc.le)
  set EI : ℝ := (4 * PL.kc B ^ 2 * (1 + Bl) / s ^ 2 + C₁ + 1) * mass u shell
    + mass A.f (pairJ ρ n) with hEI
  set EO : ℝ := (G0 + C₁ + 1) * mass u (pairJ ρ n) + mass A.f (pairJ ρ n) with hEO
  have s2 : 0 < s ^ 2 := pow_pos s0 2
  have EIle : EI ≤ K1 * (M / s ^ 2) + ε ^ 2 := by
    refine add_le_add ?_ f2
    rw [← hM]
    have a : (C₁ + 1) ≤ (C₁ + 1) / s ^ 2 := by
      rw [le_div_iff₀ s2]
      exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ s0.le s1)
    have e : K1 * (M / s ^ 2)
        = (4 * PL.kc B ^ 2 * (1 + Bl) / s ^ 2 + (C₁ + 1) / s ^ 2) * M := by
      rw [hK1]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ M0
    linarith
  have EOle : EO ≤ K2 := by
    rw [hEO, hK2]
    exact add_le_add (mul_le_mul_of_nonneg_left A.mass_u (by linarith)) (f2.trans ε2)
  -- collecting
  have L : c₂ * (N : ℝ) ^ 3 * (Ed / (δ / 100) * p) ≤ C0 * Es * (M / s ^ 2 + ε ^ 2) + C0 * Ed := by
    have l1 : Ed / (δ / 100) * p
        ≤ ∑ l, ∫ z, qq ρ z * Real.exp (2 * N * phi ρ z) / ‖z 0‖ ^ 2 * ‖(W l).u z‖ ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left hp' (div_nonneg Ed0.le (by positivity))) ?_
      unfold mass
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => PL.lhs_le (τ := N) hρ s0 δ0 δ1 (Nat.cast_nonneg N) hs H l
        (PL.u_memLp A l) (W l).u (W l).u_memLp (Wu l)
    refine (mul_le_mul_of_nonneg_left l1 (by positivity)).trans (main.trans ?_)
    refine (Finset.sum_le_sum fun l _ => PL.rhs_le (τ := N) (Bl := Bl) A hρ hR s0 δ0 δ1
      (Nat.cast_nonneg N) H h4th EB θJ mJ l (A.op W a l) (hop l) (enI.2.1 l) (enO.2.1 l)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    set X : ℝ := M / s ^ 2 + ε ^ 2 with hX
    have X0 : 0 ≤ X := add_nonneg (div_nonneg M0 s2.le) (sq_nonneg _)
    have Ms : 0 ≤ M / s ^ 2 := div_nonneg M0 s2.le
    have EIX : EI ≤ (K1 + 1) * X := by
      refine EIle.trans ?_
      rw [hX]
      have a := mul_nonneg K10 (sq_nonneg ε)
      linarith [show (K1 + 1) * (M / s ^ 2 + ε ^ 2)
        = K1 * (M / s ^ 2) + ε ^ 2 + (M / s ^ 2 + K1 * ε ^ 2) by ring]
    have sI : (∑ l, ∫ z in I, PL.dens A l z) + (∑ l, ∫ z in I, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2)
        ≤ (5 + K₀) * ((K1 + 1) * X) := by
      refine (add_le_add enI.1 enI.2.2).trans ?_
      have := mul_le_mul_of_nonneg_left EIX (show (0 : ℝ) ≤ 5 + K₀ by linarith)
      linarith
    have sO : (∑ l, ∫ z in O, PL.dens A l z) + (∑ l, ∫ z in O, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2)
        ≤ (5 + K₀) * K2 := by
      refine (add_le_add enO.1 enO.2.2).trans ?_
      have := mul_le_mul_of_nonneg_left EOle (show (0 : ℝ) ≤ 5 + K₀ by linarith)
      linarith
    have sf : (∑ l, ∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2) ≤ X := by
      refine f2.trans ?_
      rw [hX]; linarith
    have t1 := mul_le_mul_of_nonneg_left sf (show 0 ≤ 2 * Es by positivity)
    have t2 := mul_le_mul_of_nonneg_left sI (show 0 ≤ 2 * KK * Es by positivity)
    have t3 := mul_le_mul_of_nonneg_left sO (show 0 ≤ 2 * KK * Ed by positivity)
    have u1 : 2 * Es * X + 2 * KK * Es * ((5 + K₀) * ((K1 + 1) * X)) ≤ C0 * Es * X := by
      have e : 2 * Es * X + 2 * KK * Es * ((5 + K₀) * ((K1 + 1) * X))
          = (2 + 2 * KK * (5 + K₀) * (K1 + 1)) * (Es * X) := by ring
      rw [e, mul_assoc C0]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg Es0.le X0)
    have u2 : 2 * KK * Ed * ((5 + K₀) * K2) ≤ C0 * Ed := by
      have e : 2 * KK * Ed * ((5 + K₀) * K2) = (2 * KK * (5 + K₀) * K2) * Ed := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) Ed0.le
    linarith
  have big : 2 * C0 ≤ c₂ * (N : ℝ) ^ 3 / (δ / 100) * p := by
    have a : 2 * C0 * (δ / 100) ≤ N * (c₂ * p) := (div_le_iff₀ (mul_pos c0 hp)).1 Np
    have b : (N : ℝ) ≤ N ^ 3 := le_self_pow₀ N1 (by norm_num)
    have c := mul_le_mul_of_nonneg_right b (mul_pos c0 hp).le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have one : 1 ≤ Es * (M / s ^ 2 + ε ^ 2) := by
    have Ed1 : 1 ≤ Ed := by
      refine Real.one_le_exp (mul_nonneg (by positivity) (add_nonneg ?_ (by positivity)))
      exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by linarith))
    have a := mul_le_mul_of_nonneg_right big Ed0.le
    have e : c₂ * (N : ℝ) ^ 3 / (δ / 100) * p * Ed = c₂ * (N : ℝ) ^ 3 * (Ed / (δ / 100) * p) := by
      ring
    have b : C0 * Ed ≤ C0 * (Es * (M / s ^ 2 + ε ^ 2)) := by
      rw [mul_assoc] at L
      linarith
    exact Ed1.trans (le_of_mul_le_mul_left b C00)
  have Esle : Es ≤ Real.exp (2 * N) / s ^ (2 * N) := by
    have e : Es = Real.exp (2 * N * s) / s ^ (2 * N) := by
      have p : s ^ (2 * N) = Real.exp ((2 * N : ℕ) * Real.log s) := by
        rw [Real.exp_natCast_mul, Real.exp_log s0]
      rw [hEs, p, ← Real.exp_sub]
      congr 1
      push_cast; ring
    rw [e]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (pow_nonneg s0.le _)
    exact mul_le_of_le_one_right (by positivity) s1
  have fin : s ^ (2 * N + 2) ≤ Real.exp (2 * N) * (M + ε ^ 2) := by
    have X0 : 0 ≤ M / s ^ 2 + ε ^ 2 := add_nonneg (div_nonneg M0 s2.le) (sq_nonneg _)
    have a := one.trans (mul_le_mul_of_nonneg_right Esle X0)
    rw [div_mul_eq_mul_div, one_le_div (pow_pos s0 _)] at a
    have b := mul_le_mul_of_nonneg_right a s2.le
    rw [← pow_add] at b
    have c : (M / s ^ 2 + ε ^ 2) * s ^ 2 ≤ M + ε ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ s2.ne']
      exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ s0.le s1))
    refine b.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left c (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left fin (Real.exp_pos (-(2 * (N : ℝ)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  linarith

end Results.Wall
