import Results.Wall.SmoothStep.Basis

/-! Package A58: the smooth step of Section 13.4.  The amplitude, cut off by `ζ_i`, has small mass
in `|x| < h` if it is close to a polynomial in `x` of degree `< 2m` there.  The cut-offs `lam2`,
`zet` and `zet_props` come from the imported files. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open SS

/-- The smooth step: `mass(ζ_i u, |x| < h)` is at most
`C (h · mass(ζ_{i+1} u, |x| < 2h) + κ² h⁻⁶ + ε² h⁻ᵏ)`. -/
theorem smooth_step {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) (hC : 0 ≤ C₁) (hR : 6 * ρ ≤ R)
    (I m : ℕ) : ∃ (C h₀ : ℝ) (k : ℕ), 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ), PairSys ρ R C₁ K₀ ε u → |ε| ≤ 1 →
        ∀ i < I, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ κ : ℝ, 0 ≤ κ → PolyApprox ρ u m h κ →
          mass (fun l z => (zet ρ I i z : ℂ) * u l z) {z | ‖z 0‖ < h}
            ≤ C * (h * mass (fun l z => (zet ρ I (i + 1) z : ℂ) * u l z) {z | ‖z 0‖ < 2 * h}
              + κ ^ 2 / h ^ 6 + ε ^ 2 / h ^ k) := by
  obtain ⟨K, e, θ, he, horthe, hexp, hθs, hθsupp, hbio, hθo⟩ := exists_testFns (2 * m)
  have hθc : ∀ β, HasCompactSupport (θ β) := fun β => compact_of_supp (hθsupp β)
  have h0θ : ∀ β, (0 : E3) ∉ tsupport (θ β) := fun β h => (hθsupp β h).2 rfl
  set θ2 : Fin K → Fin 3 → E3 → ℂ := fun β b t => fderiv ℝ (fun s =>
    fderiv ℝ (θ β) s (EuclideanSpace.single b 1)) t (EuclideanSpace.single b 1) with hθ2
  set t0 : ℝ := ∑ β, ∫ x, ‖θ β x‖ ^ 2 with ht0
  set t1 : ℝ := ∑ β, ∫ x, ‖θ β x * (cou x : ℂ)‖ ^ 2 with ht1
  set t2 : ℝ := ∑ β, ∑ b, ∫ x, ‖θ2 β b x‖ ^ 2 with ht2
  have i0 : ∀ f : E3 → ℂ, 0 ≤ ∫ x, ‖f x‖ ^ 2 := fun f => integral_nonneg fun x => sq_nonneg _
  have t00 : 0 ≤ t0 := Finset.sum_nonneg fun β _ => i0 _
  have t10 : 0 ≤ t1 := Finset.sum_nonneg fun β _ => i0 _
  have t20 : 0 ≤ t2 := Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun b _ => i0 _
  have b0 : ∀ β, ∫ x, ‖θ β x‖ ^ 2 ≤ Real.sqrt t0 ^ 2 := fun β => by
    rw [Real.sq_sqrt t00]
    exact Finset.single_le_sum (f := fun β => ∫ x, ‖θ β x‖ ^ 2) (fun β _ => i0 _)
      (Finset.mem_univ β)
  have b1 : ∀ β, ∫ x, ‖θ β x * (cou x : ℂ)‖ ^ 2 ≤ Real.sqrt t1 ^ 2 := fun β => by
    rw [Real.sq_sqrt t10]
    exact Finset.single_le_sum (f := fun β => ∫ x, ‖θ β x * (cou x : ℂ)‖ ^ 2) (fun β _ => i0 _)
      (Finset.mem_univ β)
  have b2 : ∀ β b, ∫ x, ‖θ2 β b x‖ ^ 2 ≤ Real.sqrt t2 ^ 2 := fun β b => by
    rw [Real.sq_sqrt t20]
    refine le_trans ?_ (Finset.single_le_sum (f := fun β => ∑ b, ∫ x, ‖θ2 β b x‖ ^ 2)
      (fun β _ => Finset.sum_nonneg fun b _ => i0 _) (Finset.mem_univ β))
    exact Finset.single_le_sum (f := fun b => ∫ x, ‖θ2 β b x‖ ^ 2) (fun b _ => i0 _)
      (Finset.mem_univ b)
  obtain ⟨CK, h₀, hCK, hh0, hh1, hkey⟩ := key (R := R) (C₁ := C₁) hρ hK hC hR I m
    (Real.sqrt_nonneg t0) (Real.sqrt_nonneg t1) (Real.sqrt_nonneg t2)
  refine ⟨4 * (K : ℝ) * CK + 4 * K + 2, h₀, 0, by positivity, hh0, hh1,
    fun ε r n u A _ i hi h h0 hh κ hκ hp => ?_⟩
  obtain ⟨p, pm, ppoly, pmem, pmass⟩ := hp
  have h1 : h ≤ 1 := hh.trans hh1
  obtain ⟨sZ, _, pZ⟩ := zet_props hρ (le_of_lt hi) n
  have mZ : Measurable (zet ρ I i : Pos (n + 2) → ℝ) := sZ.1.continuous.measurable
  have aZ : ∀ z : Pos (n + 2), |zet ρ I i z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have um : ∀ l, MemLp (u l) 2 volume := fun l => (uz A).w_memLp l
  have hee := memLp_bb h
  have meb : ∀ β, MemLp (eh h (e β)) 2 volume := fun β => memLp_eh h0 (he β)
  have nb : ∀ β, ∫ x, ‖eh h (e β) x‖ ^ 2 = 1 := by
    intro β
    have h2 := int_eh_eh h0 (g := e β) (g' := e β)
    rw [int_conj_self3, horthe β β, ite_eq_left rfl] at h2
    exact_mod_cast h2
  set M := mass (fun l z => (zet ρ I (i + 1) z : ℂ) * u l z) {z | ‖z 0‖ < 2 * h} with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun l _ => integral_nonneg fun z => sq_nonneg _
  set Q : ℝ := CK * (h * M + κ ^ 2 * h⁻¹ ^ 4 + ε ^ 2) with hQ
  -- every coefficient is small
  have coef : ∀ β, ∑ l, ∫ z, ‖ten (bb h) (fun x => conj (eh h (e β) x))
      (fun z => (zet ρ I i z : ℂ) * u l z) z‖ ^ 2 ≤ Q := by
    intro β
    have hs := hθsupp β
    have mθ : MemLp (θ β) 2 volume := (hθs β).continuous.memLp_of_hasCompactSupport (hθc β)
    have ecou : (fun x => sc h (θ β) x * (cou x : ℂ))
        = fun x => ((h⁻¹ : ℝ) : ℂ) * sc h (fun t => θ β t * (cou t : ℂ)) x :=
      funext fun x => sc_mul_cou h0 _ x
    refine hkey ε r n u A i hi h h0 hh κ hκ p pm ppoly pmem pmass (sc h (θ β)) (eh h (e β))
      (sc_smooth h (hθs β)) (sc_compactSupport h0 hs) (sc_tsupport h0 hs)
      (fun F hF => sc_orth h0 (hθo β) hF) ?_ ?_ ?_ ?_ (meb β) (nb β) (fun x hx => eh_supp hx) ?_
    · rw [sq_sc h0]
      exact b0 β
    · rw [ecou]
      exact (memLp_sc h0 (memLp_cou (hθs β).continuous hs)).const_mul _
    · rw [sq_sc_cou h0, mul_pow]
      exact mul_le_mul_of_nonneg_left (b1 β) (sq_nonneg _)
    · intro b
      have e2 := congrFun (fderiv2_sc (h := h) (hθs β) b)
      have e3 : ∀ x, ‖fderiv ℝ (fun y => fderiv ℝ (sc h (θ β)) y (EuclideanSpace.single b 1)) x
          (EuclideanSpace.single b 1)‖ ^ 2 = (h⁻¹ ^ 2) ^ 2 * ‖sc h (θ2 β b) x‖ ^ 2 := by
        intro x
        rw [e2 x]
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le), hθ2]
        ring
      simp only [e3]
      rw [integral_const_mul, sq_sc h0, mul_pow]
      exact mul_le_mul_of_nonneg_left (b2 β b) (sq_nonneg _)
    · intro F hF
      have mc : MemLp (fun x => sc h (θ β) x * (cou x : ℂ)) 2 volume := by
        rw [ecou]
        exact (memLp_sc h0 (memLp_cou (hθs β).continuous hs)).const_mul _
      set c : Fin K → ℂ := fun γ => ∫ y, conj (eh h (e γ) y) * F y with hc
      have e1 : ∫ x, conj (sc h (θ β) x * (cou x : ℂ)) * F x
          = ∫ x, ∑ γ, c γ * (conj (sc h (θ β) x * (cou x : ℂ)) * eh h (e γ) x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hx : sc h (θ β) x = 0
        · simp [hx]
        have h2 := eh_expand (e := e) hexp h0 hF (sc_ne h0 hs hx)
        rw [h2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by simp only [hc]; ring
      have e4 : ∀ γ, ∫ x, conj (sc h (θ β) x * (cou x : ℂ)) * eh h (e γ) x
          = ((h⁻¹ : ℝ) : ℂ) * if β = γ then 1 else 0 := fun γ => by
        rw [sc_cou_orth h0 hs, hbio]
      rw [e1, integral_finsetSum _ fun γ _ => (int_conj_mul mc (meb γ)).const_mul _]
      simp only [integral_const_mul, e4, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [mul_comm]
  -- Parseval
  obtain ⟨r1m, r1n⟩ := rem_facts (I := I) (j := i) hρ (le_of_lt hi) um pm pmem pmass
  set r1 : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * (u l z - p l z)) with hr1
  set H : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * p l z) with hH
  set G : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * u l z) with hG
  have mG : ∀ l, MemLp (G l) 2 volume := by
    intro l
    have mix : Measurable fun z : Pos (n + 2) => ix h (z 0) :=
      (measurable_ix h).comp (measurable_pi_apply 0)
    refine memLp_rmul mix (B := 1) (fun z => ?_) (memLp_rmul mZ aZ (um l))
    rcases ix_cases h (z 0) with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e]
  have GH : ∀ l z, G l z = H l z + r1 l z := fun l z => by
    simp only [hG, hH, hr1]
    ring
  have mH : ∀ l, MemLp (H l) 2 volume := by
    intro l
    have e : H l = fun z => G l z - r1 l z := funext fun z => by rw [GH]; ring
    rw [e]
    exact (mG l).sub (r1m l)
  have goal1 : mass (fun l z => (zet ρ I i z : ℂ) * u l z) {z | ‖z 0‖ < h}
      = ∑ l, ∫ z, ‖G l z‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hS : MeasurableSet {z : Pos (n + 2) | ‖z 0‖ < h} :=
      measurableSet_lt (measurable_pi_apply 0).norm measurable_const
    rw [← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    rcases ix_cases h (z 0) with ⟨hx, e1⟩ | ⟨hx, e1⟩
    · dsimp only
      rw [Set.indicator_of_mem (show z ∈ {z : Pos (n + 2) | ‖z 0‖ < h} from hx)]
      simp only [hG, e1, Complex.ofReal_one, one_mul]
    · dsimp only
      rw [Set.indicator_of_notMem (show z ∉ {z : Pos (n + 2) | ‖z 0‖ < h} from hx)]
      simp [hG, e1]
  -- the coefficients of the polynomial part
  have hcoef : ∀ β, ∑ l, ∫ z, ‖ten (bb h) (fun x => conj (eh h (e β) x)) (H l) z‖ ^ 2
      ≤ 2 * Q + 2 * κ ^ 2 := by
    intro β
    set V : Lab r n → Pos (n + 2) → ℂ := fun l => ten (bb h) (fun x => conj (eh h (e β) x))
      (fun z => (zet ρ I i z : ℂ) * u l z) with hV
    set W : Lab r n → Pos (n + 2) → ℂ := fun l =>
      ten (bb h) (fun x => conj (eh h (e β) x)) (r1 l) with hW
    have mV : ∀ l, MemLp (V l) 2 volume := fun l =>
      (ten_bound hee (memLp_conj (meb β)) (memLp_rmul mZ aZ (um l))).1
    have mW : ∀ l, MemLp (W l) 2 volume := fun l =>
      (ten_bound hee (memLp_conj (meb β)) (r1m l)).1
    have nW : ∑ l, ∫ z, ‖W l z‖ ^ 2 ≤ (1 * κ) ^ 2 :=
      ten_sum h0 (meb β) (by rw [nb, one_pow]) r1m r1n
    have eq : ∀ l, ∀ᵐ z, ten (bb h) (fun x => conj (eh h (e β) x)) (H l) z = V l z - W l z := by
      intro l
      have s := ten_split (χ := bb h) (θ := fun x => conj (eh h (e β) x)) (P := H l) (R := r1 l)
        (memLp_conj (meb β)) (mG l) (r1m l) (fun z _ => GH l z)
      filter_upwards [s] with z hz
      have h2 : ten (bb h) (fun x => conj (eh h (e β) x)) (G l) z = V l z :=
        ten_ix (h := h) (fun x hx => eh_supp (g := e β) (by simpa using hx)) _ z
      rw [← h2, hz]
      simp only [hW]
      ring
    have one : ∀ l, ∫ z, ‖ten (bb h) (fun x => conj (eh h (e β) x)) (H l) z‖ ^ 2
        ≤ 2 * (∫ z, ‖V l z‖ ^ 2) + 2 * ∫ z, ‖W l z‖ ^ 2 := by
      intro l
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((sq_int (mV l)).const_mul _) ((sq_int (mW l)).const_mul _)]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
        (((sq_int (mV l)).const_mul _).add ((sq_int (mW l)).const_mul _)) ?_
      filter_upwards [eq l] with z hz
      rw [hz]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (V l z) (W l z)) 2
      nlinarith [sq_nonneg (‖V l z‖ - ‖W l z‖)]
    refine (Finset.sum_le_sum fun l _ => one l).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [one_mul] at nW
    exact add_le_add (mul_le_mul_of_nonneg_left (coef β) zero_le_two)
      (mul_le_mul_of_nonneg_left nW zero_le_two)
  have nH : ∑ l, ∫ z, ‖H l z‖ ^ 2 ≤ (K : ℝ) * (2 * Q + 2 * κ ^ 2) := by
    have e1 : ∀ l, ∫ z, ‖H l z‖ ^ 2
        = ∑ β, ∫ z, ‖ten (bb h) (fun x => conj (eh h (e β) x)) (H l) z‖ ^ 2 := fun l =>
      parseval he hexp h0 (Z := fun z => (zet ρ I i z : ℂ)) (p := p l)
        (fun z x => by simp only [zet_update]) (ppoly l) (fun z => rfl) (mH l)
    simp only [e1]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun β _ => hcoef β).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have nG : ∑ l, ∫ z, ‖G l z‖ ^ 2 ≤ 2 * (∑ l, ∫ z, ‖H l z‖ ^ 2) + 2 * κ ^ 2 := by
    have one : ∀ l, ∫ z, ‖G l z‖ ^ 2 ≤ 2 * (∫ z, ‖H l z‖ ^ 2) + 2 * ∫ z, ‖r1 l z‖ ^ 2 := by
      intro l
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((sq_int (mH l)).const_mul _) ((sq_int (r1m l)).const_mul _)]
      refine integral_mono (sq_int (mG l))
        (((sq_int (mH l)).const_mul _).add ((sq_int (r1m l)).const_mul _)) fun z => ?_
      rw [GH]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (H l z) (r1 l z)) 2
      nlinarith [sq_nonneg (‖H l z‖ - ‖r1 l z‖)]
    refine (Finset.sum_le_sum fun l _ => one l).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left r1n zero_le_two)
  -- conclusion
  rw [goal1, pow_zero, div_one]
  have hi1 : 1 ≤ h⁻¹ := one_le_inv_iff₀.2 ⟨h0, h1⟩
  have k4 : κ ^ 2 * h⁻¹ ^ 4 ≤ κ ^ 2 / h ^ 6 := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi1 (by norm_num)) (sq_nonneg _)
  have k0 : κ ^ 2 ≤ κ ^ 2 / h ^ 6 := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hi1)
  set S : ℝ := h * M + κ ^ 2 / h ^ 6 + ε ^ 2 with hS
  have S0 : 0 ≤ h * M := mul_nonneg h0.le hM0
  have κS : κ ^ 2 ≤ S := by
    rw [hS]
    linarith [sq_nonneg ε]
  have QS : Q ≤ CK * S := by
    rw [hQ, hS]
    exact mul_le_mul_of_nonneg_left (by linarith) hCK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have f1 := mul_le_mul_of_nonneg_left QS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK0)
  have f2 := mul_le_mul_of_nonneg_left κS (show (0 : ℝ) ≤ 4 * K + 2 by positivity)
  have f3 := mul_le_mul_of_nonneg_left nH zero_le_two
  linarith

end Results.Wall
