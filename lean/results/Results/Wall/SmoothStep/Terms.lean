import Results.Wall.SmoothStep.Comm

/-! The terms of (13.4) that are estimated by Cauchy–Schwarz. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.SS

variable {ρ R C₁ K₀ ε : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- `ψ = ζ_i a(x) ∫ b₀ Ξ`. -/
def Psi (ρ : ℝ) (I i : ℕ) (h : ℝ) (a : E3 → ℂ) (Ξ : ZState r n) (l : Lab r n)
    (z : Pos (n + 2)) : ℂ :=
  (zet ρ I i z : ℂ) * ten a (bb h) (Ξ.w l) z

/-- `ψ` lives where the equation holds. -/
theorem psi_supp (hρ : 0 < ρ) {I i : ℕ} (hi : i ≤ I) {h : ℝ} (hhρ : h ≤ ρ / 2) {a : E3 → ℂ}
    (has : ∀ x, a x ≠ 0 → ‖x‖ < h) {Ξ : ZState r n} {l : Lab r n} {z : Pos (n + 2)}
    (hz : Psi ρ I i h a Ξ l z ≠ 0) : ‖z 0‖ < h ∧ zet ρ I i z ≠ 0 ∧ z ∈ pairJ ρ n := by
  obtain ⟨_, _, pZ⟩ := zet_props hρ hi n
  have h1 : zet ρ I i z ≠ 0 := fun e => hz (by simp [Psi, e])
  have h2 : a (z 0) ≠ 0 := fun e => hz (by simp [Psi, ten, e])
  have h3 := has _ h2
  refine ⟨h3, h1, ?_⟩
  have h5 := ((pZ z).2.2.2 h1).2.1
  have h6 : ‖(1 / 2 : ℝ) • z 0‖ < ρ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  exact ⟨(norm_add_le _ _).trans_lt (by linarith), (norm_sub_le _ _).trans_lt (by linarith)⟩

/-- A function orthogonal to the polynomials only sees `u - p`. -/
theorem orth_rem {h : ℝ} {m : ℕ} {b : E3 → ℂ} (mb : MemLp b 2 volume)
    (bs : ∀ x, b x ≠ 0 → ‖x‖ < h) (bo : ∀ F, IsPoly (2 * m) F → ∫ x, conj (b x) * F x = 0)
    {S : Pos (n + 2) → ℝ} (Sx : ∀ z x, S (Function.update z 0 x) = S z) (mS : Measurable S)
    (aS : ∀ z, |S z| ≤ 1) {v p : Pos (n + 2) → ℂ} (um : MemLp v 2 volume)
    (ppoly : ∀ z, IsPoly (2 * m) fun x => p (Function.update z 0 x))
    (mr : MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ) * ((S z : ℂ) * (v z - p z))) 2 volume) :
    ten (bb h) (fun x => conj (b x)) (fun z => (S z : ℂ) * v z) =ᵐ[volume]
      ten (bb h) (fun x => conj (b x))
        (fun z => ((ix h (z 0) : ℝ) : ℂ) * ((S z : ℂ) * (v z - p z))) := by
  have mixu : MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ) * ((S z : ℂ) * v z)) 2 volume := by
    have mix : Measurable fun z : Pos (n + 2) => ix h (z 0) :=
      (measurable_ix h).comp (measurable_pi_apply 0)
    refine memLp_rmul mix (B := 1) (fun z => ?_) (memLp_rmul mS aS um)
    rcases ix_cases h (z 0) with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e]
  have s := ten_split (χ := bb h) (θ := fun x => conj (b x))
    (P := fun z => ((ix h (z 0) : ℝ) : ℂ) * ((S z : ℂ) * p z))
    (R := fun z => ((ix h (z 0) : ℝ) : ℂ) * ((S z : ℂ) * (v z - p z)))
    (memLp_conj mb) mixu mr (fun z _ => by ring)
  filter_upwards [s] with z hz
  rw [← ten_ix (h := h) (fun x hx => bs x (by simpa using hx)), hz,
    ten_orth (h := h) (Z := fun z => (S z : ℂ)) (p := p) bs bo (bb h)
      (fun z x => by simp only [Sx]) ppoly, zero_add]

/-- The norm of `ten` over all labels. -/
theorem ten_sum {h : ℝ} (h0 : 0 < h) {b : E3 → ℂ} {T κ : ℝ} (mb : MemLp b 2 volume)
    (nb : (∫ x, ‖b x‖ ^ 2) ≤ T ^ 2) {F : Lab r n → Pos (n + 2) → ℂ}
    (mF : ∀ l, MemLp (F l) 2 volume) (nF : (∑ l, ∫ z, ‖F l z‖ ^ 2) ≤ κ ^ 2) :
    ∑ l, ∫ z, ‖ten (bb h) (fun x => conj (b x)) (F l) z‖ ^ 2 ≤ (T * κ) ^ 2 := by
  have h1 : ∀ l, ∫ z, ‖ten (bb h) (fun x => conj (b x)) (F l) z‖ ^ 2
      ≤ T ^ 2 * ∫ z, ‖F l z‖ ^ 2 := by
    intro l
    refine (ten_bound (memLp_bb h) (memLp_conj mb) (mF l)).2.trans ?_
    simp only [sq_bb h0, one_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right nb (integral_nonneg fun z => sq_nonneg _)
  refine (Finset.sum_le_sum fun l _ => h1 l).trans ?_
  rw [← Finset.mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left nF (sq_nonneg _)

/-- The term with `f`. -/
theorem bound_f (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) {I i : ℕ} (hi : i ≤ I) {h : ℝ}
    (h0 : 0 < h) (hhρ : h ≤ ρ / 2) {a : E3 → ℂ} (ma : MemLp a 2 volume)
    (has : ∀ x, a x ≠ 0 → ‖x‖ < h) {T₀ N : ℝ} (hT0 : 0 ≤ T₀) (hN0 : 0 ≤ N)
    (hn0 : (∫ x, ‖a x‖ ^ 2) ≤ T₀ ^ 2) (Ξ : ZState r n)
    (ΞnN : ∑ l, ∫ z, ‖Ξ.w l z‖ ^ 2 ≤ N ^ 2) :
    ‖∑ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * A.f l z‖ ≤ N * (T₀ * |ε|) := by
  obtain ⟨sZ, _, pZ⟩ := zet_props hρ hi n
  have mZ : Measurable (zet ρ I i : Pos (n + 2) → ℝ) := sZ.1.continuous.measurable
  have aZ : ∀ z : Pos (n + 2), |zet ρ I i z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have hJ : MeasurableSet (pairJ ρ n) := by
    have m1 : Measurable fun z : Pos (n + 2) => z 1 + (1 / 2 : ℝ) • z 0 := by fun_prop
    have m2 : Measurable fun z : Pos (n + 2) => z 1 - (1 / 2 : ℝ) • z 0 := by fun_prop
    exact (measurableSet_lt m1.norm measurable_const).inter
      (measurableSet_lt m2.norm measurable_const)
  set f1 : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    (zet ρ I i z : ℂ) * (pairJ ρ n).indicator (A.f l) z with hf1
  have mf1 : ∀ l, MemLp (f1 l) 2 volume := fun l =>
    memLp_rmul mZ aZ ((A.f_memLp l).indicator hJ.nullMeasurableSet)
  have nf1 : ∑ l, ∫ z, ‖f1 l z‖ ^ 2 ≤ |ε| ^ 2 := by
    rw [sq_abs]
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) A.mass_f
    rw [← integral_indicator hJ]
    refine integral_mono (sq_int (mf1 l)) ((sq_int (A.f_memLp l)).indicator hJ) fun z => ?_
    by_cases hz : z ∈ pairJ ρ n
    · simp only [hf1, Set.indicator_of_mem hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (aZ z)) 2
    · simp [hf1, hz]
  have e : ∀ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * A.f l z
      = ∫ z, conj (ten a (bb h) (Ξ.w l) z) * f1 l z := by
    intro l
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases h1 : Psi ρ I i h a Ξ l z = 0
    · rw [h1]
      rcases mul_eq_zero.1 h1 with h2 | h2
      · simp [hf1, h2]
      · simp [h2]
    · rw [hf1]
      dsimp only
      rw [Set.indicator_of_mem (psi_supp hρ hi hhρ has h1).2.2, Psi, map_mul, Complex.conj_ofReal]
      ring
  simp only [e]
  exact pair_bound ma h0 Ξ.w_memLp mf1 hN0 hT0 (abs_nonneg _) ΞnN hn0 nf1

/-- The term `∫ conj ψ Δ_x u`. -/
theorem bound_lap (A : PairSys ρ R C₁ K₀ ε u) (hρ : 0 < ρ) {I i m : ℕ} (hi : i ≤ I) {h : ℝ}
    (h0 : 0 < h) {a : E3 → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hsupp : tsupport a ⊆ Metric.ball 0 h)
    (horth : ∀ F, IsPoly (2 * m) F → ∫ x, conj (a x) * F x = 0) {T₂ N κ : ℝ} (hT2 : 0 ≤ T₂)
    (hN0 : 0 ≤ N) (hκ : 0 ≤ κ)
    (hn2 : ∀ b : Fin 3, (∫ x, ‖fderiv ℝ (fun y => fderiv ℝ a y (EuclideanSpace.single b 1)) x
      (EuclideanSpace.single b 1)‖ ^ 2) ≤ (h⁻¹ ^ 2 * T₂) ^ 2)
    (Ξ : ZState r n) (ΞnN : ∑ l, ∫ z, ‖Ξ.w l z‖ ^ 2 ≤ N ^ 2)
    {p : Lab r n → Pos (n + 2) → ℂ}
    (ppoly : ∀ l z, IsPoly (2 * m) fun x => p l (Function.update z 0 x))
    (r1m : ∀ l, MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ)
      * ((zet ρ I i z : ℂ) * (u l z - p l z))) 2 volume)
    (r1n : ∑ l, ∫ z, ‖((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * (u l z - p l z))‖ ^ 2
      ≤ κ ^ 2) :
    ‖∑ l, ∑ b, ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd 0 b 0 b z‖
      ≤ 3 * (N * ((h⁻¹ ^ 2 * T₂) * κ)) := by
  obtain ⟨sZ, _, pZ⟩ := zet_props hρ hi n
  have mZ : Measurable (zet ρ I i : Pos (n + 2) → ℝ) := sZ.1.continuous.measurable
  have aZ : ∀ z : Pos (n + 2), |zet ρ I i z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have um : ∀ l, MemLp (u l) 2 volume := fun l => (uz A).w_memLp l
  have hee := memLp_bb h
  set a2 : Fin 3 → E3 → ℂ := fun b x =>
    fderiv ℝ (fun y => fderiv ℝ a y (EuclideanSpace.single b 1)) x (EuclideanSpace.single b 1)
    with ha2
  have c1 : ∀ b : Fin 3, ContDiff ℝ ∞ fun x => fderiv ℝ a x (EuclideanSpace.single b 1) :=
    fun b => (ha.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have c2 : ∀ b, ContDiff ℝ ∞ (a2 b) := fun b =>
    ((c1 b).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have cc1 : ∀ b : Fin 3, HasCompactSupport fun x => fderiv ℝ a x (EuclideanSpace.single b 1) :=
    fun b => hac.fderiv_apply ℝ _
  have cc2 : ∀ b, HasCompactSupport (a2 b) := fun b => (cc1 b).fderiv_apply ℝ _
  have m2 : ∀ b, MemLp (a2 b) 2 volume := fun b =>
    (c2 b).continuous.memLp_of_hasCompactSupport (cc2 b)
  have s2 : ∀ b x, a2 b x ≠ 0 → ‖x‖ < h := by
    intro b x hx
    have h1 : x ∈ tsupport a := by
      have h2 := support_fderiv_subset ℝ
        (f := fun y => fderiv ℝ a y (EuclideanSpace.single b 1)) (show x ∈ Function.support
          (fderiv ℝ fun y => fderiv ℝ a y (EuclideanSpace.single b 1)) from fun e => hx (by
            simp only [ha2, e]
            rfl))
      exact tsupport_fderiv_apply_subset ℝ _ h2
    simpa using hsupp h1
  have o2 : ∀ b, ∀ F, IsPoly (2 * m) F → ∫ x, conj (a2 b x) * F x = 0 := fun b =>
    orth_deriv (c1 b) (cc1 b) (orth_deriv ha hac horth b) b
  have p0 : ∀ (b : Fin 3) (z : Pos (n + 2)), pd (zet ρ I i) 0 b z = 0 := fun b z => by
    rw [zet_eq]
    exact pd_cut_zero hρ flat_st z b
  have e : ∑ l, ∑ b, ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd 0 b 0 b z
      = ∑ b, ∑ l, ∫ z, conj (ten (a2 b) (bb h) (Ξ.w l) z)
        * (((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * (u l z - p l z))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 := lap_x (A.h2 l) sZ aZ b (p0 b) ha hac hee (Ξ.w_memLp l)
    have h2 : ∫ z, conj (Psi ρ I i h a Ξ l z) * (A.h2 l).dd 0 b 0 b z
        = ∫ z, conj ((zet ρ I i z : ℂ) * ten (a2 b) (bb h) (Ξ.w l) z) * (A.h2 l).u z := h1
    have hZu : MemLp (fun z => (zet ρ I i z : ℂ) * u l z) 2 volume := memLp_rmul mZ aZ (um l)
    have h3 : ∫ z, conj ((zet ρ I i z : ℂ) * ten (a2 b) (bb h) (Ξ.w l) z) * (A.h2 l).u z
        = ∫ z, conj (ten (a2 b) (bb h) (Ξ.w l) z) * ((zet ρ I i z : ℂ) * u l z) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [A.h2u, map_mul, Complex.conj_ofReal]
      ring
    rw [h2, h3, pair_move (m2 b) hee (conj_bb h) (Ξ.w_memLp l) hZu,
      pair_move (m2 b) hee (conj_bb h) (Ξ.w_memLp l) (r1m l)]
    refine integral_congr_ae ?_
    filter_upwards [orth_rem (h := h) (m2 b) (s2 b) (o2 b) (S := zet ρ I i)
      (fun z x => zet_update I i z x) mZ aZ (um l) (ppoly l) (r1m l)] with z hz
    rw [hz]
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => pair_bound (m2 b) h0 Ξ.w_memLp
    r1m hN0 (mul_nonneg (sq_nonneg _) hT2) hκ ΞnN (hn2 b) r1n).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The term `C₁ ∫ conj ψ u`. -/
theorem bound_u (hρ : 0 < ρ) {I i m : ℕ} (hi : i ≤ I) {h : ℝ} (h0 : 0 < h) {a : E3 → ℂ}
    (ma : MemLp a 2 volume) (has : ∀ x, a x ≠ 0 → ‖x‖ < h)
    (horth : ∀ F, IsPoly (2 * m) F → ∫ x, conj (a x) * F x = 0) {T₀ N κ : ℝ} (hT0 : 0 ≤ T₀)
    (hN0 : 0 ≤ N) (hκ : 0 ≤ κ) (hn0 : (∫ x, ‖a x‖ ^ 2) ≤ T₀ ^ 2) (Ξ : ZState r n)
    (ΞnN : ∑ l, ∫ z, ‖Ξ.w l z‖ ^ 2 ≤ N ^ 2) (um : ∀ l, MemLp (u l) 2 volume)
    {p : Lab r n → Pos (n + 2) → ℂ}
    (ppoly : ∀ l z, IsPoly (2 * m) fun x => p l (Function.update z 0 x))
    (r1m : ∀ l, MemLp (fun z => ((ix h (z 0) : ℝ) : ℂ)
      * ((zet ρ I i z : ℂ) * (u l z - p l z))) 2 volume)
    (r1n : ∑ l, ∫ z, ‖((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * (u l z - p l z))‖ ^ 2
      ≤ κ ^ 2) :
    ‖∑ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * u l z‖ ≤ N * (T₀ * κ) := by
  obtain ⟨sZ, _, pZ⟩ := zet_props hρ hi n
  have mZ : Measurable (zet ρ I i : Pos (n + 2) → ℝ) := sZ.1.continuous.measurable
  have aZ : ∀ z : Pos (n + 2), |zet ρ I i z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (pZ z).1]
    exact (pZ z).2.1
  have hee := memLp_bb h
  have e : ∀ l, ∫ z, conj (Psi ρ I i h a Ξ l z) * u l z
      = ∫ z, conj (ten a (bb h) (Ξ.w l) z)
        * (((ix h (z 0) : ℝ) : ℂ) * ((zet ρ I i z : ℂ) * (u l z - p l z))) := by
    intro l
    have hZu : MemLp (fun z => (zet ρ I i z : ℂ) * u l z) 2 volume := memLp_rmul mZ aZ (um l)
    have h3 : ∫ z, conj (Psi ρ I i h a Ξ l z) * u l z
        = ∫ z, conj (ten a (bb h) (Ξ.w l) z) * ((zet ρ I i z : ℂ) * u l z) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Psi, map_mul, Complex.conj_ofReal]
      ring
    rw [h3, pair_move ma hee (conj_bb h) (Ξ.w_memLp l) hZu,
      pair_move ma hee (conj_bb h) (Ξ.w_memLp l) (r1m l)]
    refine integral_congr_ae ?_
    filter_upwards [orth_rem (h := h) ma has horth (S := zet ρ I i)
      (fun z x => zet_update I i z x) mZ aZ (um l) (ppoly l) (r1m l)] with z hz
    rw [hz]
  simp only [e]
  exact pair_bound ma h0 Ξ.w_memLp r1m hN0 hT0 hκ ΞnN hn0 r1n

end Results.Wall.SS
