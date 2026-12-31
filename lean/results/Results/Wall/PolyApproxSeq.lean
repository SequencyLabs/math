import Results.Wall.PolyApproxSeq.Step
import Results.Wall.PolyApproxSeq.Grid
import Results.Wall.MakePair
import Results.Wall.Ultra
import Results.Wall.AmpSmall

/-! Package A55: Lemma 12.2 and (13.1) of the paper proof, at finite `k`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open PolyApx

/-- The arithmetic of the powers of `h`. -/
theorem PolyApx.final_arith {h C' CP CH K Jr Lr S1 S2 : ℝ} {M : ℕ} (h0 : 0 < h) (h1 : h ≤ 1)
    (hCP : 0 ≤ CP) (hCH : 0 ≤ CH) (hK0 : 0 ≤ K) (hK : K * h ^ 3 ≤ 64) (hL0 : 0 < Lr)
    (hL1 : 1 ≤ Lr * h ^ (M + 2)) (hL2 : Lr * h ^ (M + 2) ≤ 2) (hJ : Jr ≤ Lr ^ 3)
    (s1 : S1 ≤ 27 * (2 * CH))
    (s2 : S2 ≤ K * (Jr * (Lr ^ 3 * (4 * ((C' * (3 * h) ^ (4 * (M + 2))) ^ 2
      + (h ^ (4 * (M + 2))) ^ 2))))) :
    72 * (CP * (3 * h / Lr) ^ 2 * S1) + 16 * S2
      ≤ (72 * CP * 9 * (27 * (2 * CH))
          + 262144 * (C' ^ 2 * 3 ^ (8 * (M + 2)) + 1)) * (h ^ M) ^ 2 := by
  set t := M + 2 with ht
  set X := C' ^ 2 * 3 ^ (8 * t) + 1 with hX
  have hX0 : 0 ≤ X := by positivity
  have low : ∀ a, 2 * M ≤ a → h ^ a ≤ (h ^ M) ^ 2 := fun a ha => by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one h0.le h1 (by omega)
  have q : 3 * h / Lr ≤ 3 * h ^ (t + 1) := by
    rw [div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ 3 * h)
    rw [mul_one] at this
    refine this.trans_eq ?_
    ring
  have first : 72 * (CP * (3 * h / Lr) ^ 2 * S1)
      ≤ 72 * CP * 9 * (27 * (2 * CH)) * (h ^ M) ^ 2 := by
    have a : (3 * h / Lr) ^ 2 ≤ 9 * (h ^ M) ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) q 2).trans ?_
      rw [mul_pow, ← pow_mul]
      exact (mul_le_mul_of_nonneg_left (low _ (by omega)) (by positivity)).trans_eq (by ring)
    have b : CP * (3 * h / Lr) ^ 2 * S1 ≤ CP * (9 * (h ^ M) ^ 2) * (27 * (2 * CH)) :=
      (mul_le_mul_of_nonneg_left s1 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a hCP) (by positivity))
    exact (mul_le_mul_of_nonneg_left b (by norm_num)).trans_eq (by ring)
  have second : 16 * S2 ≤ 262144 * X * (h ^ M) ^ 2 := by
    have e : (C' * (3 * h) ^ (4 * t)) ^ 2 + (h ^ (4 * t)) ^ 2 = X * h ^ (8 * t) := by
      rw [hX, mul_pow C', mul_pow (3 : ℝ) h, show 8 * t = 4 * t * 2 by ring,
        pow_mul (3 : ℝ) (4 * t) 2, pow_mul h (4 * t) 2]
      ring
    rw [e] at s2
    have a : S2 ≤ K * (Lr ^ 3 * (Lr ^ 3 * (4 * (X * h ^ (8 * t))))) := by
      refine s2.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      exact mul_le_mul_of_nonneg_right hJ (by positivity)
    have split : h ^ (8 * t) = (h ^ t) ^ 6 * h ^ 3 * h ^ (2 * t - 3) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    have b : K * (Lr ^ 3 * (Lr ^ 3 * (4 * (X * h ^ (8 * t)))))
        = 4 * X * ((K * h ^ 3) * (Lr * h ^ t) ^ 6 * h ^ (2 * t - 3)) := by
      rw [split]
      ring
    have c : (K * h ^ 3) * (Lr * h ^ t) ^ 6 * h ^ (2 * t - 3) ≤ 64 * 2 ^ 6 * (h ^ M) ^ 2 := by
      refine mul_le_mul (mul_le_mul hK (pow_le_pow_left₀ (by positivity) hL2 6) (by positivity)
        (by norm_num)) (low _ (by omega)) (by positivity) (by positivity)
    have d := a.trans (b.le.trans (mul_le_mul_of_nonneg_left c (by positivity)))
    exact (mul_le_mul_of_nonneg_left d (by norm_num)).trans_eq (by ring)
  exact (add_le_add first second).trans_eq (by ring)

/-- Lemma 12.2 and (13.1): along the ultrafilter the pair amplitude is nearly polynomial in `x`. -/
theorem poly_approx_seq {P : Par} (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (S : ℕ → Sit P)
    (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0)) (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0))
    {T : ℕ → Test P.ρ} (hT : DenseTests T)
    (h : ∀ α, ∀ ε > 0, ∀ᶠ k in atTop, (S k).test (T α) ≤ ε) (M : ℕ) :
    ∃ (m : ℕ) (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ᶠ k in 𝒰,
      PolyApprox P.ρ (S k).amp m h (C * h ^ M) := by
  obtain ⟨C₁, K₀, -, hK₀, hmp⟩ := make_pair P
  obtain ⟨CH, hCH, hpb⟩ := pair_bound (R := P.R) (C₁ := C₁) P.ρ0 hK₀
  obtain ⟨C, r₂, c₃, hC, hr, hr1, hc, 𝒦, i1, i2, i3, LL, hlim⟩ :=
    exists_limAmp 𝒰 h𝒰 S hγ hξ hT h
  have hρ := P.ρ0
  have hρ1 := P.ρ1
  set t := M + 2 with ht
  set m := 4 * t + 1 with hm
  obtain ⟨C', h₁, -, hh₁, hsmall⟩ := amp_small (m := m) P.ρ0 (by linarith) hC hr hr1 hc
    (by omega : 2 ≤ m)
  obtain ⟨CP, hCP, hdata⟩ := exists_cubeData
  set Ct : ℝ := 72 * CP * 9 * (27 * (2 * CH)) + 262144 * (C' ^ 2 * 3 ^ (8 * t) + 1) with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  refine ⟨m, Real.sqrt Ct, min (h₁ / 3) (min (P.ρ / 40) (1 / 2)), Real.sqrt_nonneg _,
    lt_min (by positivity) (lt_min (by positivity) (by norm_num)), fun h h0 hh => ?_⟩
  have hh1 : h ≤ h₁ / 3 := hh.trans (min_le_left _ _)
  have hh2 : h ≤ P.ρ / 40 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : h ≤ 1 / 2 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the number of subcubes
  set L := ⌈(1 / h) ^ t⌉₊ with hL
  have hL0 : 0 < L := Nat.ceil_pos.2 (by positivity)
  have hpow : (1 / h) ^ t * h ^ t = 1 := by
    rw [← mul_pow, one_div_mul_cancel h0.ne', one_pow]
  have hL1 : 1 ≤ (L : ℝ) * h ^ t := by
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hL2 : (L : ℝ) * h ^ t ≤ 2 := by
    have a := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / h) ^ t)).le
    have b : h ^ t ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have c := mul_le_mul_of_nonneg_right a (by positivity : (0 : ℝ) ≤ h ^ t)
    rw [add_mul, hpow, one_mul] at c
    linarith
  have h3 : 0 < 3 * h := by positivity
  let D : ∀ k : Fin 3 → ℤ, CubeData m L CP (3 * h) (qk h k) := fun k =>
    Classical.choice (hdata m L (by omega) hL0 (3 * h) (qk h k) h3)
  set U : Set E3 := win P.ρ 0 with hUdef
  have hU : MeasurableSet U := measurableSet_ball
  have hcube : ∀ k ∈ grid P.ρ h, cell (3 * h) (qk h k) ⊆ Metric.ball 0 (27 / 10 * P.ρ) :=
    fun k hk => cube_ball h0 hh2 hk
  have hcubeU : ∀ k ∈ grid P.ρ h, cell (3 * h) (qk h k) ⊆ U := fun k hk =>
    (hcube k hk).trans (Metric.ball_subset_ball (by linarith))
  -- almost all `k`
  have E1 : ∀ᶠ j in 𝒰, |K₀ * ((S j).γ + (S j).ξ)| ≤ 1 := by
    have a : Tendsto (fun j => |K₀ * ((S j).γ + (S j).ξ)|) atTop (𝓝 |K₀ * (0 + 0)|) :=
      ((hγ.add hξ).const_mul K₀).abs
    rw [add_zero, mul_zero, abs_zero] at a
    exact (a.mono_left h𝒰).eventually_le_const one_pos
  have E2 : ∀ᶠ j in 𝒰, ∀ k ∈ grid P.ρ h, ∀ (γ : Fin (D k).J) (β : Fin 3 → Fin L)
      (σ₁ σ₂ : Fin 2),
      ∑ a, ‖out U (S j).n (two (orbQ σ₁ ((D k).f γ)) (orbQ σ₂ ((D k).χ β))
          ((S j).ψ a).toL2)‖ ^ 2
        ≤ (C' * (3 * h) ^ (4 * t)) ^ 2 + (h ^ (4 * t)) ^ 2 := by
    refine (eventually_all_finset _).2 fun k hk => ?_
    refine eventually_all.2 fun γ => eventually_all.2 fun β => eventually_all.2 fun σ₁ =>
      eventually_all.2 fun σ₂ => ?_
    set f := orbQ σ₁ ((D k).f γ) with hf
    set g := orbQ σ₂ ((D k).χ β) with hg
    have nf : ‖f‖ = 1 := by rw [hf, norm_orbQ]; exact (D k).hf.1 γ
    have ng : ‖g‖ = 1 := by rw [hg, norm_orbQ]; exact (D k).hχ.1 β
    have sf : SuppIn (cell (3 * h) (qk h k)) f := suppIn_orbQ subset_rfl _ _
    have sg : SuppIn (cell (3 * h) (qk h k)) g := suppIn_orbQ subset_rfl _ _
    have lim := hlim f g (suppIn_orbQ (hcubeU k hk) _ _) (suppIn_orbQ (hcubeU k hk) _ _)
    have small := hsmall 𝒦 LL (3 * h) (qk h k) f g h3 (by linarith) (hcube k hk) sf sg
      (fun F hF s => by
        obtain ⟨q', hq, hF'⟩ := hF
        have e : F = pe q' := funext hF'
        rw [hf, integral_orbQ, e]
        split_ifs
        · exact (D k).orth γ q' hq
        · rfl)
    rw [nf, ng, mul_one, mul_one, show m - 1 = 4 * t by omega] at small
    have lt : ‖LL.U f g‖ ^ 2 < (C' * (3 * h) ^ (4 * t)) ^ 2 + (h ^ (4 * t)) ^ 2 :=
      lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) small 2)
        (lt_add_of_pos_right _ (by positivity))
    exact lim.eventually_le_const lt
  filter_upwards [E1, E2] with j hε hsm
  set n := (S j).n with hn
  set r := (S j).r with hr'
  set κ : ℝ := Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 1)) with hκ
  have hκ2 : κ ^ 2 = ((n : ℝ) + 2) * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  set Ψ : Fin r → H1State (n + 2) := (S j).ψ with hΨ
  -- the pair bound in the variables `x₁, x₂`
  obtain ⟨A⟩ := hmp (S j)
  set V := toPairL n '' {z : Pos (n + 2) | ‖z 0‖ ≤ P.ρ ∧ ‖z 1‖ ≤ 27 / 10 * P.ρ} with hV
  have H1 : ∑ l : Lab r n, ∑ b, ∫ X in V, ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2
      ≤ 2 * CH :=
    pair_grad A Ψ (fun l z => rfl) (hpb _ _ _ (S j).amp A hε)
  -- measurable representatives
  have mF0 : ∀ l : Lab r n, AEStronglyMeasurable
      (fun w => (κ : ℂ) * (Ψ l.1).ψ l.2 (eT n w)) (volume.prod (volume.prod volume)) :=
    fun l => (((Ψ l.1).ψ_memLp l.2).comp_measurePreserving
      (mp_eT n)).aestronglyMeasurable.const_mul _
  have mG0 : ∀ (b : Fin 3) (l : Lab r n), AEStronglyMeasurable
      (fun w => (κ : ℂ) * (Ψ l.1).grad 0 b l.2 (eT n w)) (volume.prod (volume.prod volume)) :=
    fun b l => (((Ψ l.1).grad_memLp 0 b l.2).comp_measurePreserving
      (mp_eT n)).aestronglyMeasurable.const_mul _
  set F : Lab r n → E3 × E3 × Pos n → ℂ := fun l => (mF0 l).mk _ with hF
  set G : Fin 3 → Lab r n → E3 × E3 × Pos n → ℂ := fun b l => (mG0 b l).mk _ with hG
  have Fe : ∀ l, F l =ᵐ[volume.prod (volume.prod volume)]
      fun w => (κ : ℂ) * (Ψ l.1).ψ l.2 (eT n w) := fun l => (mF0 l).ae_eq_mk.symm
  have Ge : ∀ b l, G b l =ᵐ[volume.prod (volume.prod volume)]
      fun w => (κ : ℂ) * (Ψ l.1).grad 0 b l.2 (eT n w) := fun b l => (mG0 b l).ae_eq_mk.symm
  have step := fun k : Fin 3 → ℤ => cube_step (by omega : 1 ≤ m) (D k) hU Ψ κ hκ2 F G
    (fun l => (mF0 l).stronglyMeasurable_mk) Fe Ge
  choose Q Qm Qp Qmem Qb using step
  -- the polynomial
  set p : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ∑ k ∈ grid P.ρ h, if kidx h (z 1) = k then Q k l (toPair z) else 0 with hp
  have mpair : Measurable fun z : Pos (n + 2) => toPair z := (toPairL n).continuous.measurable
  have mkidx : Measurable fun z : Pos (n + 2) => kidx h (z 1) := by
    refine Measurable.of_eval fun i => Int.measurable_floor.comp (Measurable.div_const ?_ _)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable).comp
      (measurable_pi_apply 1)
  have pm : ∀ l, Measurable (p l) := fun l =>
    Finset.measurable_sum _ fun k _ => Measurable.ite (mkidx (measurableSet_singleton k))
      ((Qm k l).comp mpair) measurable_const
  have pp : ∀ (l : Lab r n) (z : Pos (n + 2)),
      IsPoly (2 * m) fun x => p l (Function.update z 0 x) := by
    intro l z
    have u1 : ∀ x : E3, Function.update z 0 x 1 = z 1 := fun x =>
      Function.update_of_ne one_ne_zero x z
    simp only [hp, u1]
    refine isPoly_sum (by omega) _ fun k _ => ?_
    split_ifs
    · exact Qp k l z
    · exact isPoly_zero _ (by omega)
  -- the error
  set Qd : Set (Pos (n + 2)) := quiet P.ρ h n with hQd
  have mQd : MeasurableSet Qd := by
    have e : Qd = {z | ‖z 0‖ < h} ∩ ({z | ‖z 1‖ < 13 / 5 * P.ρ}
        ∩ ⋂ a : Fin n, {z | 4 * P.ρ ≤ ‖spec z a‖}) := by
      ext z
      simp [hQd, quiet]
    rw [e]
    refine (measurableSet_lt (measurable_pi_apply 0).norm measurable_const).inter
      ((measurableSet_lt (measurable_pi_apply 1).norm measurable_const).inter
        (MeasurableSet.iInter fun a => ?_))
    exact measurableSet_le measurable_const (measurable_pi_apply a.succ.succ).norm
  set E : (Fin 3 → ℤ) → Lab r n → Pos (n + 2) → ℝ := fun k l X =>
    ‖(κ : ℂ) * (Ψ l.1).ψ l.2 X - Q k l X‖ ^ 2 with hE
  set gg : (Fin 3 → ℤ) → Lab r n → Pos (n + 2) → ℝ := fun k l z =>
    (toPairL n ⁻¹' reg U h k n).indicator (fun z => E k l (toPairL n z)) z with hgg
  have near : ∀ k l, (fun w => F l w - Q k l (eT n w)) =ᵐ[rhoc U h k n]
      fun w => (κ : ℂ) * (Ψ l.1).ψ l.2 (eT n w) - Q k l (eT n w) := by
    intro k l
    filter_upwards [ae_mono (rhoc_le U h k) (Fe l)] with w hw
    rw [hw]
  have IE : ∀ k l, IntegrableOn (E k l) (reg U h k n) volume := fun k l =>
    integrableOn_reg U h k (E k l) (int_sq ((Qmem k l).ae_eq (near k l)))
  have vE : ∀ k l, ∫ X in reg U h k n, E k l X
      = sq (rhoc U h k n) (fun w => F l w - Q k l (eT n w)) := by
    intro k l
    rw [← integral_rhoc U h k (E k l), sq_congr (near k l)]
    rfl
  have Igg : ∀ k l, Integrable (gg k l) volume := by
    intro k l
    refine IntegrableOn.integrable_indicator ?_ ((toPairL n).continuous.measurable
      (measurableSet_reg hU h k))
    exact ((mp_toPair n).integrableOn_comp_preimage
      (toPairL n).toHomeomorph.measurableEmbedding).2 (IE k l)
  have vgg : ∀ k l, ∫ z, gg k l z = ∫ X in reg U h k n, E k l X := by
    intro k l
    rw [hgg]
    dsimp only
    rw [integral_indicator ((toPairL n).continuous.measurable (measurableSet_reg hU h k))]
    exact (mp_toPair n).setIntegral_preimage_emb
      (toPairL n).toHomeomorph.measurableEmbedding (E k l) _
  have gg0 : ∀ k l z, 0 ≤ gg k l z := fun k l z =>
    Set.indicator_nonneg (fun _ _ => by rw [hE]; positivity) _
  have point : ∀ (l : Lab r n), ∀ z ∈ Qd,
      ‖(S j).amp l z - p l z‖ ^ 2 ≤ ∑ k ∈ grid P.ρ h, gg k l z := by
    intro l z hz
    obtain ⟨z0, z1, zs⟩ := hz
    set k := kidx h (z 1) with hk
    have kg : k ∈ grid P.ρ h := mem_grid h0 z1
    have pz : p l z = Q k l (toPair z) := by
      rw [hp]
      dsimp only
      rw [← hk, Finset.sum_ite_eq, ite_eq_left kg]
    have inr : toPairL n z ∈ reg U h k n := by
      refine ⟨?_, ?_, fun a ha => ?_⟩
      · exact mem_cube h0 hk.symm z0 (a := 1 / 2) (by norm_num)
      · have e : toPairL n z 1 = z 1 + (-(1 / 2) : ℝ) • z 0 := by
          rw [neg_smul, ← sub_eq_add_neg]
          rfl
        rw [e]
        exact mem_cube h0 hk.symm z0 (by norm_num)
      · exact absurd (mem_ball_zero_iff.1 ha) (not_lt.2 (zs a))
    have val : ‖(S j).amp l z - p l z‖ ^ 2 = gg k l z := by
      rw [pz, hgg]
      dsimp only
      rw [Set.indicator_of_mem (show z ∈ toPairL n ⁻¹' reg U h k n from inr)]
      rfl
    rw [val]
    exact Finset.single_le_sum (f := fun k => gg k l z) (fun k _ => gg0 k l z) kg
  have Isum : ∀ l, Integrable (fun z => ∑ k ∈ grid P.ρ h, gg k l z) volume := fun l =>
    integrable_finsetSum _ fun k _ => Igg k l
  have mu : ∀ l, MemLp ((S j).amp l) 2 volume := fun l =>
    (((Ψ l.1).ψ_memLp l.2).comp_measurePreserving (mp_toPair n)).const_mul (κ : ℂ)
  have md : ∀ l, MemLp (fun z => (S j).amp l z - p l z) 2 (volume.restrict Qd) := by
    intro l
    have am : AEStronglyMeasurable (fun z => (S j).amp l z - p l z) (volume.restrict Qd) :=
      ((mu l).restrict _).aestronglyMeasurable.sub (pm l).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm am]
    refine (Isum l).integrableOn.mono' (am.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem mQd] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact point l z hz
  have pmem : ∀ l, MemLp (p l) 2 (volume.restrict Qd) := fun l => by
    refine (((mu l).restrict Qd).sub (md l)).ae_eq (Eventually.of_forall fun z => ?_)
    exact sub_sub_cancel _ _
  refine ⟨p, pm, pp, pmem, ?_⟩
  have mass_le : mass (fun l z => (S j).amp l z - p l z) Qd
      ≤ ∑ k ∈ grid P.ρ h, ∑ l, sq (rhoc U h k n) (fun w => F l w - Q k l (eT n w)) := by
    unfold mass
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    have a : ∫ z in Qd, ‖(S j).amp l z - p l z‖ ^ 2 ≤ ∫ z, ∑ k ∈ grid P.ρ h, gg k l z := by
      refine (integral_mono_ae (int_sq (md l)) (Isum l).integrableOn ?_).trans
        (setIntegral_le_integral (Isum l)
          (Eventually.of_forall fun z => Finset.sum_nonneg fun k _ => gg0 k l z))
      filter_upwards [ae_restrict_mem mQd] with z hz
      exact point l z hz
    refine a.trans_eq ?_
    rw [integral_finsetSum _ fun k _ => Igg k l]
    exact Finset.sum_congr rfl fun k _ => by rw [vgg, vE]
  -- the sum over the cubes
  have eR : (Real.sqrt Ct * h ^ M) ^ 2 = Ct * (h ^ M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCt0]
  rw [eR]
  refine mass_le.trans ?_
  refine (Finset.sum_le_sum fun k _ => Qb k).trans ?_
  set S1 := ∑ k ∈ grid P.ρ h, ∑ l, ∑ b, sq (rhoc U h k n) (G b l) with hS1
  set S2 := ∑ k ∈ grid P.ρ h, ∑ γ, ∑ β, ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ a,
    ‖out U n (two (orbQ σ₁ ((D k).f γ)) (orbQ σ₂ ((D k).χ β)) (Ψ a).toL2)‖ ^ 2 with hS2
  have total : ∑ k ∈ grid P.ρ h,
      (72 * (CP * (3 * h / L) ^ 2 * ∑ l, ∑ b, sq (rhoc U h k n) (G b l))
        + 16 * ∑ γ, ∑ β, ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ a,
          ‖out U n (two (orbQ σ₁ ((D k).f γ)) (orbQ σ₂ ((D k).χ β)) (Ψ a).toL2)‖ ^ 2)
      = 72 * (CP * (3 * h / L) ^ 2 * S1) + 16 * S2 := by
    rw [Finset.sum_add_distrib, hS1, hS2]
    simp only [Finset.mul_sum]
  refine total.le.trans ?_
  have s1 : S1 ≤ 27 * (2 * CH) := by
    have Ig : ∀ (l : Lab r n) (b : Fin 3),
        Integrable (fun X => ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2) volume := fun l b =>
      int_sq (((Ψ l.1).grad_memLp 0 b l.2).const_mul _)
    have e : ∀ k (l : Lab r n) (b : Fin 3), sq (rhoc U h k n) (G b l)
        = ∫ X in reg U h k n, ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2 := by
      intro k l b
      rw [← integral_rhoc U h k (fun X => ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2)]
      exact sq_congr (ae_mono (rhoc_le U h k) (Ge b l))
    have swap : S1 = ∑ l : Lab r n, ∑ b, ∑ k ∈ grid P.ρ h,
        ∫ X in reg U h k n, ‖(κ : ℂ) * (Ψ l.1).grad 0 b l.2 X‖ ^ 2 := by
      rw [hS1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      simp only [e]
    rw [swap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left H1 (by norm_num : (0 : ℝ) ≤ 27))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ =>
      sum_reg_le h0 hh2 hU (Ig l b) fun X => by positivity
  have s2 : S2 ≤ ((grid P.ρ h).card : ℝ) * (((L : ℝ) ^ 3) * ((L : ℝ) ^ 3 * (4 *
      ((C' * (3 * h) ^ (4 * t)) ^ 2 + (h ^ (4 * t)) ^ 2)))) := by
    set X := (C' * (3 * h) ^ (4 * t)) ^ 2 + (h ^ (4 * t)) ^ 2 with hX
    have hX0 : 0 ≤ X := by positivity
    rw [← nsmul_eq_mul, ← Finset.sum_const, hS2]
    refine Finset.sum_le_sum fun k hk => ?_
    have inner : ∀ γ : Fin (D k).J, ∑ β, ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ a,
        ‖out U n (two (orbQ σ₁ ((D k).f γ)) (orbQ σ₂ ((D k).χ β)) (Ψ a).toL2)‖ ^ 2
          ≤ (L : ℝ) ^ 3 * (4 * X) := by
      intro γ
      have each : ∀ β, ∑ σ₁ : Fin 2, ∑ σ₂ : Fin 2, ∑ a,
          ‖out U n (two (orbQ σ₁ ((D k).f γ)) (orbQ σ₂ ((D k).χ β)) (Ψ a).toL2)‖ ^ 2
            ≤ 4 * X := by
        intro β
        refine (Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ =>
          hsm k hk γ β σ₁ σ₂).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      refine (Finset.sum_le_sum fun β _ => each β).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    refine (Finset.sum_le_sum fun γ _ => inner γ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (D k).card
  exact final_arith (M := M) (K := ((grid P.ρ h).card : ℝ)) (Jr := (L : ℝ) ^ 3) h0
    (by linarith) hCP hCH (Nat.cast_nonneg _) (card_grid hρ.le hρ1.le h0 hh3)
    (Nat.cast_pos.2 hL0) hL1 hL2 le_rfl s1 s2

end Results.Wall
