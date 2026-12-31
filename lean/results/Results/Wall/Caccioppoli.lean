import Results.Wall.Caccioppoli.Identity
import Results.Wall.Caccioppoli.Cut

/-! Package A40: the energy identity with a cut-off and the bound (11.3). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

theorem caccioppoli {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}
    (A : PairSys ρ R C₁ K₀ ε u) {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ) (h2 : Blind ρ ϖ)
    (h3 : ∀ z, ϖ z ≠ 0 → z ∈ pairJ ρ n ∧ ‖z 0‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ) :
    ∃ w : ZState r n, (∀ l z, w.w l z = (ϖ z : ℂ) * u l z) ∧
      (∑ l, ∑ i, ∫ z, ‖(pd ϖ 0 i z : ℂ) * u l z + (ϖ z : ℂ) * (A.h2 l).d 0 i z‖ ^ 2)
        + (∑ l, ∫ z, cou (z 0) * ‖w.w l z‖ ^ 2) + A.q id w
      = ∑ l, ∫ z, ((gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
          + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re) := by
  refine ⟨Cacc.cutZ A h1 h2, fun l z => Cacc.cutH_u A h1 l z, ?_⟩
  have e : ∀ l i z, (pd ϖ 0 i z : ℂ) * u l z + (ϖ z : ℂ) * (A.h2 l).d 0 i z
      = (Cacc.cutH A h1 l).d 0 i z := fun l i z => by
    rw [Cacc.cutH_d, add_comm]
  simp only [e]
  exact Cacc.cut_identity A h1 h2 fun z hz => (h3 z hz).1

/-- (11.3). -/
theorem pair_bound {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u), |ε| ≤ 1 →
      ∑ l, ∫ z in {z : Pos (n + 2) | ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 27 / 10 * ρ},
        ((∑ i, (‖(A.h2 l).d 0 i z‖ ^ 2 + ‖(A.h2 l).d 1 i z‖ ^ 2))
          + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 + ‖u l z‖ ^ 2) ≤ C := by
  obtain ⟨B, B0, cut⟩ := Cacc.exists_cut hρ
  set M : ℝ := (B + |C₁| + 1 / 2) * K₀ + 1 / 2 with hM
  have M0 : 0 ≤ M := by positivity
  refine ⟨(5 + K₀) * M, by positivity, fun ε r n u A hε => ?_⟩
  obtain ⟨ϖ, h1, h2, h3, sq1, gB, gz, one⟩ := cut n
  set w := Cacc.cutZ A h1 h2 with hw
  set D : Lab r n → H2Fun (n + 2) := fun l => Cacc.cutH A h1 l with hD
  have ew : ∀ l, w.w l = (D l).u := fun _ => rfl
  have eg : ∀ j i l, w.g j i l = (D l).d j.succ i := fun _ _ _ => rfl
  have um : ∀ l, MemLp (u l) 2 volume := fun l => A.h2u l ▸ (A.h2 l).u_memLp
  have sqi : ∀ {f : Pos (n + 2) → ℂ}, MemLp f 2 volume → Integrable fun z => ‖f z‖ ^ 2 :=
    fun hf => (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have id1 := Cacc.cut_identity A h1 h2 fun z hz => (h3 z hz).1
  set P := ∑ l, ∑ i, ∫ z, ‖(D l).d 0 i z‖ ^ 2 with hP
  set Q := ∑ l, ∫ z, cou (z 0) * ‖w.w l z‖ ^ 2 with hQ
  -- the right side
  have Jm : MeasurableSet (pairJ ρ n) := by
    have c1 : Continuous fun z : Pos (n + 2) => ‖z 1 + (1 / 2 : ℝ) • z 0‖ := by fun_prop
    have c2 : Continuous fun z : Pos (n + 2) => ‖z 1 - (1 / 2 : ℝ) • z 0‖ := by fun_prop
    exact ((isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)).measurableSet
  have rhs : (∑ l, ∫ z, ((gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
      + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re)) ≤ M := by
    set c := B + |C₁| + 1 / 2 with hc
    have one_l : ∀ l, (∫ z, ((gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
          + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re))
        ≤ c * (∫ z in pairJ ρ n, ‖u l z‖ ^ 2) + 1 / 2 * ∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2 := by
      intro l
      have iu : Integrable fun z => ‖u l z‖ ^ 2 := sqi (um l)
      have if' : Integrable fun z => ‖A.f l z‖ ^ 2 := sqi (A.f_memLp l)
      have iu' : Integrable fun z => (pairJ ρ n).indicator (fun z => c * ‖u l z‖ ^ 2) z :=
        (iu.const_mul c).indicator Jm
      have if'' : Integrable fun z => (pairJ ρ n).indicator (fun z => 1 / 2 * ‖A.f l z‖ ^ 2) z :=
        (if'.const_mul (1 / 2)).indicator Jm
      have le : ∀ z, (gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
            + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re
          ≤ (pairJ ρ n).indicator (fun z => c * ‖u l z‖ ^ 2) z
            + (pairJ ρ n).indicator (fun z => 1 / 2 * ‖A.f l z‖ ^ 2) z := by
        intro z
        by_cases hz : z ∈ pairJ ρ n
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          have a1 : (starRingEnd ℂ (u l z) * A.f l z).re
              ≤ 1 / 2 * ‖u l z‖ ^ 2 + 1 / 2 * ‖A.f l z‖ ^ 2 := by
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, RCLike.norm_conj]
            nlinarith [sq_nonneg (‖u l z‖ - ‖A.f l z‖)]
          have a2 : ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re
              ≤ 1 / 2 * ‖u l z‖ ^ 2 + 1 / 2 * ‖A.f l z‖ ^ 2 := by
            refine (mul_le_mul_of_nonneg_left a1 (sq_nonneg _)).trans ?_
            exact mul_le_of_le_one_left (by positivity) (sq1 z)
          have a3 : C₁ * ϖ z ^ 2 ≤ |C₁| :=
            (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg _)).trans
              (mul_le_of_le_one_right (abs_nonneg _) (sq1 z))
          have a4 : (gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2 ≤ (B + |C₁|) * ‖u l z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (add_le_add (gB z) a3) (sq_nonneg _)
          rw [hc]
          linarith
        · have p0 : ϖ z = 0 := by
            by_contra h
            exact hz (h3 z h).1
          rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, gz z hz, p0]
          simp
      by_cases hi : Integrable fun z => (gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
          + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re
      · refine (integral_mono hi (iu'.add if'') le).trans (le_of_eq ?_)
        simp only [Pi.add_apply]
        rw [integral_add iu' if'', integral_indicator Jm, integral_indicator Jm,
          integral_const_mul, integral_const_mul]
      · rw [integral_undef hi]
        have c0 : 0 ≤ c := by positivity
        have x1 : 0 ≤ ∫ z in pairJ ρ n, ‖u l z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have x2 : 0 ≤ ∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        positivity
    refine (Finset.sum_le_sum fun l _ => one_l l).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have m1 : (∑ l, ∫ z in pairJ ρ n, ‖u l z‖ ^ 2) ≤ K₀ := A.mass_u
    have m2 : (∑ l, ∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2) ≤ ε ^ 2 := A.mass_f
    have e1 : ε ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one ε).2 hε
    have c0 : 0 ≤ c := by positivity
    have := mul_le_mul_of_nonneg_left m1 c0
    rw [hM]
    linarith
  -- positivity
  have pos := A.pos id measurable_id w fun l z hz => by
    have p : ϖ z ≠ 0 := by
      intro h
      apply hz
      rw [ew]
      change (Cacc.cutH A h1 l).u z = 0
      rw [Cacc.cutH_u, h]
      simp
    exact (h3 z p).2
  change w.nrm R ≤ K₀ * A.q id w at pos
  have nnm : Measurable fun z : Pos (n + 2) => nn R z := by
    have m : Measurable fun z : Pos (n + 2) => cnt (Metric.ball (0 : E3) R) (spec z) := by
      unfold cnt
      refine Finset.measurable_sum _ fun a _ => ?_
      exact (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp
        (measurable_pi_apply a.succ.succ)
    exact measurable_const.add m
  have nn1 : ∀ z : Pos (n + 2), 1 ≤ nn R z ∧ nn R z ≤ 1 + n := by
    intro z
    have a1 : 0 ≤ cnt (Metric.ball (0 : E3) R) (spec z) :=
      Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have a2 : cnt (Metric.ball (0 : E3) R) (spec z) ≤ n := by
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
    exact ⟨le_add_of_nonneg_right a1, by unfold nn; linarith⟩
  have nrm : (∑ l, ∑ i, ∫ z, ‖(D l).d 1 i z‖ ^ 2) + (∑ l, ∫ z, ‖(D l).u z‖ ^ 2) ≤ w.nrm R := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [eg, Fin.succ_zero_eq_one]
      exact le_add_of_nonneg_right <| Finset.sum_nonneg fun j _ => integral_nonneg fun z =>
        mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    · rw [ew]
      have iw : Integrable fun z => ‖(D l).u z‖ ^ 2 := sqi (D l).u_memLp
      have inn : Integrable fun z => nn R z ^ 2 * ‖(D l).u z‖ ^ 2 := by
        refine iw.bdd_mul (c := (1 + n) ^ 2) (nnm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (zero_le_one.trans (nn1 z).1) (nn1 z).2 2
      exact integral_mono iw inn fun z =>
        le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (nn1 z).1)
  have P0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => integral_nonneg fun z =>
    mul_nonneg (by unfold cou; positivity) (sq_nonneg _)
  have N0 : 0 ≤ (∑ l, ∑ i, ∫ z, ‖(D l).d 1 i z‖ ^ 2) + ∑ l, ∫ z, ‖(D l).u z‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have q0 : 0 ≤ A.q id w :=
    nonneg_of_mul_nonneg_right (N0.trans (nrm.trans pos)) hK
  have total : P + Q + A.q id w ≤ M := id1.le.trans rhs
  have PM : P ≤ M := by linarith
  have NM : (∑ l, ∑ i, ∫ z, ‖(D l).d 1 i z‖ ^ 2) + (∑ l, ∫ z, ‖(D l).u z‖ ^ 2) ≤ K₀ * M :=
    nrm.trans (pos.trans (mul_le_mul_of_nonneg_left (by linarith) hK.le))
  -- the inner region
  set S : Set (Pos (n + 2)) := {z | ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 27 / 10 * ρ} with hS
  have Sm : MeasurableSet S := by
    have c0 : Continuous fun z : Pos (n + 2) => ‖z 0‖ := by fun_prop
    have c1 : Continuous fun z : Pos (n + 2) => ‖z 1‖ := by fun_prop
    exact ((isClosed_le c0 continuous_const).inter (isClosed_le c1 continuous_const)).measurableSet
  have inner : ∀ l, (∫ z in S, ((∑ i, (‖(A.h2 l).d 0 i z‖ ^ 2 + ‖(A.h2 l).d 1 i z‖ ^ 2))
        + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 + ‖u l z‖ ^ 2))
      ≤ 5 * (∑ i, ∫ z, ‖(D l).d 0 i z‖ ^ 2)
        + ((∑ i, ∫ z, ‖(D l).d 1 i z‖ ^ 2) + ∫ z, ‖(D l).u z‖ ^ 2) := by
    intro l
    have i0 : ∀ i, Integrable fun z => ‖(D l).d 0 i z‖ ^ 2 := fun i => sqi ((D l).d_memLp 0 i)
    have i1 : ∀ i, Integrable fun z => ‖(D l).d 1 i z‖ ^ 2 := fun i => sqi ((D l).d_memLp 1 i)
    have iw : Integrable fun z => ‖(D l).u z‖ ^ 2 := sqi (D l).u_memLp
    have H := Cacc.hardy_x (D l).toH1Fun
    set F : Pos (n + 2) → ℝ := fun z => (∑ i, (‖(D l).d 0 i z‖ ^ 2 + ‖(D l).d 1 i z‖ ^ 2))
        + ‖(D l).u z‖ ^ 2 / ‖z 0‖ ^ 2 + ‖(D l).u z‖ ^ 2 with hF
    have s1 : Integrable fun z => ∑ i, (‖(D l).d 0 i z‖ ^ 2 + ‖(D l).d 1 i z‖ ^ 2) :=
      integrable_finsetSum _ fun i _ => (i0 i).add (i1 i)
    have s2 : Integrable fun z => (∑ i, (‖(D l).d 0 i z‖ ^ 2 + ‖(D l).d 1 i z‖ ^ 2))
        + ‖(D l).u z‖ ^ 2 / ‖z 0‖ ^ 2 := s1.add H.1
    have iF : Integrable F := s2.add iw
    have eq : ∫ z in S, ((∑ i, (‖(A.h2 l).d 0 i z‖ ^ 2 + ‖(A.h2 l).d 1 i z‖ ^ 2))
          + ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2 + ‖u l z‖ ^ 2) = ∫ z in S, F z := by
      refine setIntegral_congr_fun Sm fun z hz => ?_
      obtain ⟨p1, pd0⟩ := one z hz.1 hz.2
      have eu : (D l).u z = u l z := by
        rw [hD]
        simp only [Cacc.cutH_u, p1, Complex.ofReal_one, one_mul]
      have ed : ∀ j i, (D l).d j i z = (A.h2 l).d j i z := by
        intro j i
        rw [hD]
        simp only [Cacc.cutH_d, p1, pd0, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
          zero_mul, add_zero]
      simp only [hF, eu, ed]
    rw [eq]
    refine (setIntegral_le_integral iF (ae_of_all _ fun z => by
      simp only [hF, Pi.zero_apply]; positivity)).trans ?_
    simp only [hF]
    rw [integral_add s2 iw, integral_add s1 H.1,
      integral_finsetSum _ fun i _ => show Integrable
        (fun z => ‖(D l).d 0 i z‖ ^ 2 + ‖(D l).d 1 i z‖ ^ 2) from (i0 i).add (i1 i),
      Finset.sum_congr rfl fun i _ => integral_add (i0 i) (i1 i), Finset.sum_add_distrib]
    linarith [H.2]
  refine (Finset.sum_le_sum fun l _ => inner l).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  change 5 * P + _ ≤ _
  linarith

end Results.Wall
