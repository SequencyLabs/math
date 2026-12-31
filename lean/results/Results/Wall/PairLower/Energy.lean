import Results.Wall.PairLower.Bounds
import Results.Wall.Caccioppoli
import D69N.Route.OperatorCoreAuxHardy

/-! The energy estimate with a cut-off, as used in the proof of Proposition 11.1. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Molecule HasWeakPartial partialDeriv IsTestFunction)

noncomputable section

namespace Results.Wall.PL

/-- Weak derivatives in `L²` are unique. -/
theorem weak_unique {m : ℕ} {f g g' : Pos m → ℂ} {j : Fin m} {a : Fin 3}
    (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume) (h : HasWeakPartial f g j a)
    (h' : HasWeakPartial f g' j a) : g =ᵐ[volume] g' := by
  refine ae_eq_of_integral_contDiff_smul_eq (hg.locallyIntegrable one_le_two)
    (hg'.locallyIntegrable one_le_two) fun φ hφ hc => ?_
  have t : IsTestFunction fun x => (φ x : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp hφ, hc.comp_left Complex.ofReal_zero⟩
  have e := neg_inj.1 ((h _ t).symm.trans (h' _ t))
  simp only [Complex.real_smul]
  simp only [mul_comm ((φ _ : ℂ))]
  exact e

/-- The square of an `L²` function is integrable. -/
theorem int_sq {m : ℕ} {f : Pos m → ℂ} (hf : MemLp f 2 volume) :
    Integrable fun z => ‖f z‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- A bound for an integral whose majorant is nonnegative in total. -/
theorem integral_le_of_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g : α → ℝ}
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, f x ≤ g x) (h0 : 0 ≤ ∫ x, g x ∂μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono_ae hf hg h
  · rwa [integral_undef hf]

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The indicator of the ball for the spectator `j`. -/
def indR (R : ℝ) {n : ℕ} (j : Fin n) (z : Pos (n + 2)) : ℝ :=
  (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z j)

/-- The indicator is between `0` and `1`. -/
theorem indR_bounds (R : ℝ) (j : Fin n) (z : Pos (n + 2)) : 0 ≤ indR R j z ∧ indR R j z ≤ 1 :=
  ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _,
    Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩

/-- The indicator is measurable. -/
theorem meas_indR (R : ℝ) (j : Fin n) : Measurable (indR R j : Pos (n + 2) → ℝ) :=
  (measurable_const.indicator measurableSet_ball).comp (measurable_pi_apply j.succ.succ)

/-- `𝗇` in terms of the indicators. -/
theorem nn_eq' (R : ℝ) (z : Pos (n + 2)) : nn R z = 1 + ∑ j : Fin n, indR R j z := rfl

/-- `𝗇 ≥ 1`. -/
theorem one_le_nn' (R : ℝ) (z : Pos (n + 2)) : 1 ≤ nn R z := by
  rw [nn_eq']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (indR_bounds R j z).1)

/-- `𝗇² |w|²` is integrable. -/
theorem int_nn (R : ℝ) {f : Pos (n + 2) → ℂ} (hf : MemLp f 2 volume) :
    Integrable fun z => nn R z ^ 2 * ‖f z‖ ^ 2 := by
  refine (int_sq hf).bdd_mul (c := ((n : ℝ) + 1) ^ 2) ?_ (ae_of_all _ fun z => ?_)
  · have h : Measurable fun z : Pos (n + 2) => ∑ j : Fin n, indR R j z :=
      Finset.measurable_sum _ fun j _ => meas_indR R j
    have h' : Measurable fun z : Pos (n + 2) => nn R z := by
      simp only [nn_eq']
      exact measurable_const.add h
    exact (h'.pow_const 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (zero_le_one.trans (one_le_nn' R z)) ?_ 2
    rw [nn_eq', add_comm]
    refine add_le_add ((Finset.sum_le_sum fun j _ => (indR_bounds R j z).2).trans ?_) le_rfl
    simp

/-- The indicator times a square. -/
theorem int_ind (R : ℝ) (j : Fin n) {f : Pos (n + 2) → ℂ} (hf : MemLp f 2 volume) :
    Integrable fun z => indR R j z * ‖f z‖ ^ 2 := by
  refine (int_sq hf).bdd_mul (c := 1) (meas_indR R j).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (indR_bounds R j z).1]
  exact (indR_bounds R j z).2

/-- The local energy density of a pair system. -/
def dens (A : PairSys ρ R C₁ K₀ ε u) (l : Lab r n) (z : Pos (n + 2)) : ℝ :=
  (∑ a, ‖(A.h2 l).d 0 a z‖ ^ 2)
    + ((∑ a, (‖(A.h2 l).d 1 a z‖ ^ 2
        + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2))
      + nn R z ^ 2 * ‖u l z‖ ^ 2)

/-- The components of `u` are in `L²`. -/
theorem u_memLp (A : PairSys ρ R C₁ K₀ ε u) (l : Lab r n) : MemLp (u l) 2 volume :=
  A.h2u l ▸ (A.h2 l).u_memLp

/-- The density is integrable. -/
theorem int_dens (A : PairSys ρ R C₁ K₀ ε u) (l : Lab r n) : Integrable (dens A l) := by
  have d := fun j a => (A.h2 l).d_memLp j a
  have i1 : Integrable fun z => ∑ a, ‖(A.h2 l).d 0 a z‖ ^ 2 :=
    integrable_finsetSum _ fun a _ => int_sq (d 0 a)
  have i3 : ∀ a, Integrable fun z => ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2 :=
    fun a => integrable_finsetSum _ fun j _ => int_ind R j (d j.succ.succ a)
  have i4 : ∀ a, Integrable fun z => ‖(A.h2 l).d 1 a z‖ ^ 2
      + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2 :=
    fun a => Integrable.add (int_sq (d 1 a)) (i3 a)
  have i2 : Integrable fun z => ∑ a, (‖(A.h2 l).d 1 a z‖ ^ 2
      + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2) :=
    integrable_finsetSum _ fun a _ => i4 a
  have i5 := int_nn R (u_memLp A l)
  exact Integrable.add i1 (Integrable.add i2 i5)

/-- The density is nonnegative. -/
theorem dens_nonneg (A : PairSys ρ R C₁ K₀ ε u) (l : Lab r n) (z : Pos (n + 2)) :
    0 ≤ dens A l z :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg
    (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (indR_bounds R j z).1 (sq_nonneg _)))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- **The energy estimate**: on the set where the cut-off is one, the density and `|u|²/|x|²`
are controlled by the masses of `u` and `f` on the support of the cut-off. -/
theorem energy (A : PairSys ρ R C₁ K₀ ε u) (hK : 0 < K₀) (hC : 0 ≤ C₁)
    {ϖ : Pos (n + 2) → ℝ} (h1 : SmoothBdd ϖ) (h2 : Blind ρ ϖ)
    (h3 : ∀ z, ϖ z ≠ 0 → z ∈ pairJ ρ n ∧ ‖z 0‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ)
    (hn : ∀ z, 0 ≤ ϖ z) (hle : ∀ z, ϖ z ≤ 1)
    {S : Set (Pos (n + 2))} (hS : MeasurableSet S) (hSJ : S ⊆ pairJ ρ n)
    (hsupp : ∀ z, ϖ z ≠ 0 → z ∈ S) {G : ℝ} (hG : 0 ≤ G) (hg : ∀ z, gradSq ϖ z ≤ G ∨ z ∉ S)
    {T : Set (Pos (n + 2))} (hT : MeasurableSet T) (h1T : ∀ z ∈ T, ϖ z = 1) :
    (∑ l, ∫ z in T, dens A l z)
        ≤ (1 + K₀) * ((G + C₁ + 1) * mass u S + mass A.f (pairJ ρ n)) ∧
      (∀ l, IntegrableOn (fun z => ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) T) ∧
      (∑ l, ∫ z in T, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2)
        ≤ 4 * ((G + C₁ + 1) * mass u S + mass A.f (pairJ ρ n)) := by
  set E : ℝ := (G + C₁ + 1) * mass u S + mass A.f (pairJ ρ n) with hE
  have m0 : ∀ (v : Lab r n → Pos (n + 2) → ℂ) (s : Set (Pos (n + 2))), 0 ≤ mass v s :=
    fun v s => Finset.sum_nonneg fun l _ => integral_nonneg fun _ => sq_nonneg _
  have E0 : 0 ≤ E := add_nonneg (mul_nonneg (by linarith) (m0 _ _)) (m0 _ _)
  have hJ : MeasurableSet (pairJ ρ n) := by
    have p0 : Continuous fun z : Pos (n + 2) => z 0 := continuous_apply 0
    have p1 : Continuous fun z : Pos (n + 2) => z 1 := continuous_apply 1
    have ph : Continuous fun z : Pos (n + 2) => (1 / 2 : ℝ) • z 0 :=
      Continuous.smul (f := fun _ : Pos (n + 2) => (1 / 2 : ℝ)) (g := fun z => z 0)
        continuous_const p0
    have c1 : Continuous fun z : Pos (n + 2) => ‖z 1 + (1 / 2 : ℝ) • z 0‖ :=
      Continuous.norm (Continuous.add (f := fun z : Pos (n + 2) => z 1) p1 ph)
    have c2 : Continuous fun z : Pos (n + 2) => ‖z 1 - (1 / 2 : ℝ) • z 0‖ :=
      Continuous.norm (Continuous.sub (f := fun z : Pos (n + 2) => z 1) p1 ph)
    exact ((isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)).measurableSet
  -- the identity
  obtain ⟨w, hw, hid⟩ := caccioppoli A h1 h2 h3
  choose V Vu Vd _ using fun l => H2Fun.exists_mul (A.h2 l) h1
  have Vu' : ∀ l, (V l).u = w.w l := by
    intro l
    funext z
    rw [Vu, A.h2u, hw]
  set RHS : ℝ := ∑ l, ∫ z, ((gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2
          + ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re) with hRHS
  have hRE : RHS ≤ E := by
    have key : E = ∑ l, ((G + C₁ + 1) * (∫ z in S, ‖u l z‖ ^ 2)
        + ∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [key]
    refine Finset.sum_le_sum fun l _ => ?_
    have i1 : Integrable (S.indicator fun z => (G + C₁ + 1) * ‖u l z‖ ^ 2) :=
      ((int_sq (u_memLp A l)).const_mul _).indicator hS
    have i2 : Integrable ((pairJ ρ n).indicator fun z => ‖A.f l z‖ ^ 2) :=
      (int_sq (A.f_memLp l)).indicator hJ
    have e : (G + C₁ + 1) * (∫ z in S, ‖u l z‖ ^ 2) + (∫ z in pairJ ρ n, ‖A.f l z‖ ^ 2)
        = ∫ z, (S.indicator (fun z => (G + C₁ + 1) * ‖u l z‖ ^ 2) z
            + (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z) := by
      rw [integral_add i1 i2, integral_indicator hS, integral_indicator hJ, integral_const_mul]
    rw [e]
    have pos : ∀ z, 0 ≤ S.indicator (fun z => (G + C₁ + 1) * ‖u l z‖ ^ 2) z
        + (pairJ ρ n).indicator (fun z => ‖A.f l z‖ ^ 2) z := fun z =>
      add_nonneg
        (Set.indicator_nonneg (fun _ _ => mul_nonneg (by linarith) (sq_nonneg _)) _)
        (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    refine integral_le_of_le (i1.add i2) (ae_of_all _ fun z => ?_) (integral_nonneg pos)
    by_cases h0 : ϖ z = 0
    · have : gradSq ϖ z = 0 := by
        unfold gradSq
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Finset.sum_eq_zero fun a _ => ?_, mul_zero]
        rw [pd_eq_zero_of_min (F := ϖ) (z := z) hn h0, zero_pow two_ne_zero]
      rw [this, h0]
      simpa using pos z
    · have zS := hsupp z h0
      have gG : gradSq ϖ z ≤ G := (hg z).resolve_right (not_not_intro zS)
      rw [Set.indicator_of_mem zS, Set.indicator_of_mem (hSJ zS)]
      have w1 : ϖ z ^ 2 ≤ 1 := pow_le_one₀ (hn z) (hle z)
      have re : (starRingEnd ℂ (u l z) * A.f l z).re ≤ ‖u l z‖ ^ 2 + ‖A.f l z‖ ^ 2 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
        have := two_mul_le_add_sq ‖u l z‖ ‖A.f l z‖
        have := mul_nonneg (norm_nonneg (u l z)) (norm_nonneg (A.f l z))
        linarith
      have a : ϖ z ^ 2 * (starRingEnd ℂ (u l z) * A.f l z).re
          ≤ ‖u l z‖ ^ 2 + ‖A.f l z‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left re (sq_nonneg _)).trans
          (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) w1)
      have b : (gradSq ϖ z + C₁ * ϖ z ^ 2) * ‖u l z‖ ^ 2 ≤ (G + C₁) * ‖u l z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (add_le_add gG (mul_le_of_le_one_right hC w1)) (sq_nonneg _)
      linarith
  -- the three nonnegative terms
  set X : ℝ := ∑ l, ∑ a, ∫ z, ‖(V l).d 0 a z‖ ^ 2 with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
    integral_nonneg fun _ => sq_nonneg _
  have eX : (∑ l, ∑ i, ∫ z, ‖(pd ϖ 0 i z : ℂ) * u l z + (ϖ z : ℂ) * (A.h2 l).d 0 i z‖ ^ 2)
      = X := by
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Vd, A.h2u, add_comm]
  have c0 : 0 ≤ ∑ l, ∫ z, cou (z 0) * ‖w.w l z‖ ^ 2 :=
    Finset.sum_nonneg fun l _ => integral_nonneg fun z =>
      mul_nonneg (div_nonneg zero_le_one (norm_nonneg _)) (sq_nonneg _)
  have hpos : w.nrm R ≤ K₀ * A.q id w := by
    refine A.pos id measurable_id w fun l z h => ?_
    rw [hw] at h
    have : ϖ z ≠ 0 := fun h0 => h (by rw [h0]; simp)
    exact (h3 z this).2
  have nrm0 : 0 ≤ w.nrm R := by
    refine Finset.sum_nonneg fun l _ => add_nonneg (Finset.sum_nonneg fun a _ =>
      add_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (Finset.sum_nonneg fun j _ => integral_nonneg fun z => ?_))
      (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  have q0 : 0 ≤ A.q id w := by
    by_contra h
    have := mul_neg_of_pos_of_neg hK (lt_of_not_ge h)
    linarith
  rw [eX] at hid
  have XE : X ≤ E := by linarith
  have nE : w.nrm R ≤ K₀ * E :=
    hpos.trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)
  -- on `T` the derivatives of `u` are those of `ϖ u`
  have p0 : ∀ z ∈ T, ∀ j a, pd ϖ j a z = 0 := fun z hz j a =>
    pd_eq_zero_of_max (F := ϖ) (z := z) hle (h1T z hz) j a
  have dV : ∀ l j a, ∀ z ∈ T, (V l).d j a z = (A.h2 l).d j a z := by
    intro l j a z hz
    rw [Vd, h1T z hz, p0 z hz]
    simp
  have uV : ∀ l, ∀ z ∈ T, ‖u l z‖ = ‖w.w l z‖ := by
    intro l z hz
    rw [hw, h1T z hz]; simp
  have wg : ∀ l (k : Fin (n + 1)) a, w.g k a l =ᵐ[volume] (V l).d k.succ a := by
    intro l k a
    refine weak_unique (w.g_memLp k a l) ((V l).d_memLp k.succ a) (w.weak k a l) ?_
    rw [← Vu' l]
    exact (V l).weak k.succ a
  refine ⟨?_, ?_⟩
  · have one : ∀ l, (∫ z in T, dens A l z)
        ≤ (∑ a, ∫ z, ‖(V l).d 0 a z‖ ^ 2)
          + ((∑ a, ((∫ z, ‖w.g 0 a l z‖ ^ 2) + ∑ j : Fin n,
              ∫ z, (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℝ)) (spec z j)
                * ‖w.g j.succ a l z‖ ^ 2))
            + ∫ z, nn R z ^ 2 * ‖w.w l z‖ ^ 2) := by
      intro l
      have d := fun j a => (A.h2 l).d_memLp j a
      have iA : ∀ a, Integrable fun z => ‖(A.h2 l).d 0 a z‖ ^ 2 := fun a => int_sq (d 0 a)
      have iB : ∀ a, Integrable fun z => ‖(A.h2 l).d 1 a z‖ ^ 2
          + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2 := fun a =>
        (int_sq (d 1 a)).add (integrable_finsetSum _ fun j _ => int_ind R j (d j.succ.succ a))
      have iN := int_nn R (u_memLp A l)
      have iA' : Integrable fun z => ∑ a, ‖(A.h2 l).d 0 a z‖ ^ 2 :=
        integrable_finsetSum _ fun a _ => iA a
      have iB' : Integrable fun z => ∑ a, (‖(A.h2 l).d 1 a z‖ ^ 2
          + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2) :=
        integrable_finsetSum _ fun a _ => iB a
      have iC : Integrable fun z => (∑ a, (‖(A.h2 l).d 1 a z‖ ^ 2
          + ∑ j : Fin n, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2))
          + nn R z ^ 2 * ‖u l z‖ ^ 2 := iB'.add iN
      unfold dens
      rw [integral_add iA'.integrableOn iC.integrableOn,
        integral_add iB'.integrableOn iN.integrableOn,
        integral_finsetSum _ (fun a _ => (iA a).integrableOn),
        integral_finsetSum _ (fun a _ => (iB a).integrableOn)]
      refine add_le_add (Finset.sum_le_sum fun a _ => ?_)
        (add_le_add (Finset.sum_le_sum fun a _ => ?_) ?_)
      · rw [setIntegral_congr_fun (g := fun z => ‖(V l).d 0 a z‖ ^ 2) hT
          (fun z hz => by simp only [dV l 0 a z hz])]
        exact setIntegral_le_integral (int_sq ((V l).d_memLp 0 a))
          (ae_of_all _ fun _ => sq_nonneg _)
      · rw [integral_add (int_sq (d 1 a)).integrableOn
          (integrable_finsetSum _ fun j _ => int_ind R j (d j.succ.succ a)).integrableOn,
          integral_finsetSum _ (fun j _ => (int_ind R j (d j.succ.succ a)).integrableOn)]
        refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
        · have e : ∫ z in T, ‖(A.h2 l).d 1 a z‖ ^ 2 = ∫ z in T, ‖w.g 0 a l z‖ ^ 2 := by
            refine setIntegral_congr_ae hT ?_
            filter_upwards [wg l 0 a] with z h hz
            rw [h]
            exact congrArg (fun c => ‖c‖ ^ 2) (dV l 1 a z hz).symm
          rw [e]
          exact setIntegral_le_integral (int_sq (w.g_memLp 0 a l))
            (ae_of_all _ fun _ => sq_nonneg _)
        · have e : ∫ z in T, indR R j z * ‖(A.h2 l).d j.succ.succ a z‖ ^ 2
              = ∫ z in T, indR R j z * ‖w.g j.succ a l z‖ ^ 2 := by
            refine setIntegral_congr_ae hT ?_
            filter_upwards [wg l j.succ a] with z h hz
            rw [h, dV l _ a z hz]
          rw [e]
          exact setIntegral_le_integral (int_ind R j (w.g_memLp j.succ a l))
            (ae_of_all _ fun z => mul_nonneg (indR_bounds R j z).1 (sq_nonneg _))
      · rw [setIntegral_congr_fun (g := fun z => nn R z ^ 2 * ‖w.w l z‖ ^ 2) hT
          (fun z hz => by simp only [uV l z hz])]
        exact setIntegral_le_integral (int_nn R (w.w_memLp l))
          (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    refine (Finset.sum_le_sum fun l _ => one l).trans ?_
    rw [Finset.sum_add_distrib, ← hX]
    change X + w.nrm R ≤ _
    linarith
  · have hardy : ∀ l, Integrable (fun z : Pos (n + 2) => ‖(V l).u z‖ ^ 2 / ‖z 0‖ ^ 2) ∧
        ∫ z, ‖(V l).u z‖ ^ 2 / ‖z 0‖ ^ 2 ≤ 4 * ∑ a, ∫ z, ‖(V l).d 0 a z‖ ^ 2 := by
      intro l
      refine D69N.integral_norm_sq_div_norm_sq_le_of_hasWeakPartial (V l).u
        (fun a => (V l).d 0 a) 0 (V l).u_memLp (fun a => (V l).d_memLp 0 a)
        (fun a => (V l).weak 0 a) (r := fun z => z 0) (differentiable_apply 0) fun x a => ?_
      rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
      simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    have eq : ∀ l, Set.EqOn (fun z => ‖(V l).u z‖ ^ 2 / ‖z 0‖ ^ 2)
        (fun z => ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2) T := by
      intro l z hz
      simp only [Vu' l, uV l z hz]
    refine ⟨fun l => (hardy l).1.integrableOn.congr_fun (eq l) hT, ?_⟩
    have one : ∀ l, (∫ z in T, ‖u l z‖ ^ 2 / ‖z 0‖ ^ 2)
        ≤ 4 * ∑ a, ∫ z, ‖(V l).d 0 a z‖ ^ 2 := by
      intro l
      rw [← setIntegral_congr_fun hT (eq l)]
      exact (setIntegral_le_integral (hardy l).1
        (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hardy l).2
    refine (Finset.sum_le_sum fun l _ => one l).trans ?_
    rw [← Finset.mul_sum, ← hX]
    linarith

end Results.Wall.PL
