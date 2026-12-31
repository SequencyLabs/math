import Results.Wall.MakePair.H2
import Results.Wall.MakePair.Link
import Results.Wall.MakePair.Count
import Results.Wall.MakePair.Integrated
import Results.Wall.MakePair.Coulomb
import Results.Wall.Coercive
import Results.Wall.PairPositive
import Results.Wall.Regularity
import Results.Wall.Lift

/-! Package A39: the pair amplitude of a situation.

The contracts of `Coercive` and `PairPositive` import the contracts of `Fields`, `Locality`,
`Forms` and `Slices`, so no finished package can be imported as long as these two are open.
Only declarations of the contracts are used: the imports can be replaced by the real files. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

open MakePairAux

/-- `√((n+2)(n+1))` as the product of the factors of two fields. -/
theorem MakePairAux.sqrt_pair (n : ℕ) :
    (Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 1)) : ℂ)
      = (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ) := by
  have h : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by
    push_cast
    ring
  rw [h, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), mul_comm]

/-- The sum of the other windows is local in their union. -/
theorem MakePairAux.rem_local {ρ : ℝ} (W : Wins ρ) (j : Fin W.m) :
    LocalIn (⋃ i ∈ Finset.univ.filter fun i => i ≠ j, win ρ (W.p i)) (W.rem j) := by
  have h : ∀ t : Finset (Fin W.m), t ⊆ Finset.univ.filter (fun i => i ≠ j) →
      LocalIn (⋃ i ∈ Finset.univ.filter fun i => i ≠ j, win ρ (W.p i))
        (fun n => ∑ i ∈ t, W.M i n) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      have h0 := (LocalIn.one (⋃ i ∈ Finset.univ.filter fun i => i ≠ j, win ρ (W.p i))).smul 0
      simpa only [zero_smul, Finset.sum_empty] using h0
    | insert i t hi ih =>
      intro hs
      have h1 : LocalIn (⋃ i ∈ Finset.univ.filter fun i => i ≠ j, win ρ (W.p i)) (W.M i) :=
        (W.loc i).mono
          (Set.subset_biUnion_of_mem (u := fun i => win ρ (W.p i))
            (hs (Finset.mem_insert_self i t)))
      have h2 := h1.add (ih ((Finset.subset_insert i t).trans hs))
      simpa only [Finset.sum_insert hi] using h2
  exact h _ (subset_refl _)

/-- `∫_A |u|²` counts ordered pairs. -/
theorem mass_amp {P : Par} (S : Sit P) {A : Set (Pos (S.n + 2))} (hA : MeasurableSet A) :
    mass S.amp A = ((S.n : ℝ) + 2) * ((S.n : ℝ) + 1) *
      ∑ a, avg ({x | ∃ z ∈ A, toPair z = x}.indicator fun _ => (1 : ℝ)) (S.ψ a).ψ := by
  have hset : {x : Pos (S.n + 2) | ∃ z ∈ A, toPair z = x} = (pairL S.n).symm ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (pairL S.n).symm (pairL S.n z) ∈ A
      rwa [(pairL S.n).symm_apply_apply]
    · intro hx
      exact ⟨_, hx, (pairL S.n).apply_symm_apply x⟩
  have hm : MeasurableSet {x : Pos (S.n + 2) | ∃ z ∈ A, toPair z = x} := by
    rw [hset]
    exact (pairL S.n).symm.continuous.measurable hA
  have hpre : (pairL S.n) ⁻¹' {x : Pos (S.n + 2) | ∃ z ∈ A, toPair z = x} = A := by
    rw [hset]
    ext z
    change (pairL S.n).symm (pairL S.n z) ∈ A ↔ z ∈ A
    rw [(pairL S.n).symm_apply_apply]
  have key : ∀ (a : Fin S.r) (s : Spin (S.n + 2)),
      ∫ z in A, ‖S.amp (a, s) z‖ ^ 2
        = ((S.n : ℝ) + 2) * ((S.n : ℝ) + 1) * ∫ x, {x | ∃ z ∈ A, toPair z = x}.indicator
          (fun _ => (1 : ℝ)) x * ‖(S.ψ a).ψ s x‖ ^ 2 := by
    intro a s
    have e1 : ∀ z, ‖S.amp (a, s) z‖ ^ 2
        = ((S.n : ℝ) + 2) * ((S.n : ℝ) + 1) * ‖(S.ψ a).ψ s (toPair z)‖ ^ 2 := by
      intro z
      simp only [Sit.amp]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have e2 : ∫ x, {x | ∃ z ∈ A, toPair z = x}.indicator (fun _ => (1 : ℝ)) x
          * ‖(S.ψ a).ψ s x‖ ^ 2
        = ∫ x in {x | ∃ z ∈ A, toPair z = x}, ‖(S.ψ a).ψ s x‖ ^ 2 := by
      rw [← integral_indicator hm]
      congr 1
      funext x
      by_cases hx : x ∈ {x : Pos (S.n + 2) | ∃ z ∈ A, toPair z = x}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    have e3 := (mp_pairL S.n).setIntegral_preimage_emb
      (pairL S.n).toHomeomorph.measurableEmbedding (fun x => ‖(S.ψ a).ψ s x‖ ^ 2)
      {x | ∃ z ∈ A, toPair z = x}
    rw [hpre] at e3
    simp only [e1]
    rw [integral_const_mul, e2, ← e3]
    rfl
  unfold mass avg
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => key a s

/-- The pair amplitude of a situation is a pair system, with constants depending on `P` only. -/
theorem make_pair (P : Par) : ∃ C₁ K₀ : ℝ, 0 ≤ C₁ ∧ 0 < K₀ ∧ ∀ S : Sit P,
    Nonempty (PairSys P.ρ P.R C₁ K₀ (K₀ * (S.γ + S.ξ)) S.amp) := by
  obtain ⟨Cb, hCb0, hCb⟩ := sit_bounds P
  obtain ⟨cp, Cp, hcp, hCp0, hpp⟩ := pair_positive P
  set K : ℝ := 4 + 2 / cp + 2 * Cb with hK
  have h2c : 0 ≤ 2 / cp := by positivity
  have hK4 : 4 ≤ K := by linarith
  have hKC : Cb ≤ K := by linarith
  have hKC2 : 2 * Cb ≤ K ^ 2 := by nlinarith
  have hKc : 2 ≤ K * cp := by
    have h : 2 / cp * cp = 2 := div_mul_cancel₀ 2 hcp.ne'
    have h' : 0 ≤ (4 + 2 * Cb) * cp := by positivity
    have e : K * cp = 2 / cp * cp + (4 + 2 * Cb) * cp := by
      rw [hK]
      ring
    linarith
  refine ⟨Cp, K, hCp0, by linarith, fun S => ?_⟩
  obtain ⟨𝔇, h𝔇, hlift⟩ := exists_lift P.ρ0 S.W S.j S.pj S.γ S.r S.n
  choose H hHu _ hHeq using fun (a : Fin S.r) (s : Spin (S.n + 2)) => sit_h2 S a s
  set κ : ℂ := (Real.sqrt (((S.n : ℝ) + 2) * ((S.n : ℝ) + 1)) : ℂ) with hκ
  have hκ2 : κ = (Real.sqrt ((S.n : ℝ) + 1) : ℂ) * (Real.sqrt (((S.n + 1 : ℕ) : ℝ) + 1) : ℂ) :=
    MakePairAux.sqrt_pair S.n
  have hκn : ‖κ‖ ^ 2 = ((S.n : ℝ) + 2) * ((S.n : ℝ) + 1) := by
    rw [hκ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  set J : Set E3 := win P.ρ 0 with hJ
  have hJm : MeasurableSet J := measurableSet_ball
  set M : Sec (S.n + 2) →L[ℂ] Sec (S.n + 2) := S.W.M S.j (S.n + 2) with hM
  set Mψ : Fin S.r → Sec (S.n + 2) := fun a => M (S.ψ a).toL2 with hMψ
  set f : Lab S.r S.n → Pos (S.n + 2) → ℂ := fun l =>
    (pairJ P.ρ S.n).indicator fun z =>
      κ * ((S.ζ l.1).ψ l.2 (toPair z) - (S.γ : ℂ) * wf (Mψ l.1) l.2 (toPair z)) with hf
  -- the pair region
  have hpJ : pairJ P.ρ S.n = (pairL S.n) ⁻¹' {x : Pos (S.n + 2) | x 0 ∈ J ∧ x 1 ∈ J} := by
    ext z
    have e0 : pairL S.n z 0 = z 1 + (1 / 2 : ℝ) • z 0 := rfl
    have e1 : pairL S.n z 1 = z 1 - (1 / 2 : ℝ) • z 0 := rfl
    simp only [pairJ, hJ, win, Set.mem_preimage, Set.mem_ofPred_eq, mem_ball_zero_iff, e0, e1]
  have hJ2 : MeasurableSet {x : Pos (S.n + 2) | x 0 ∈ J ∧ x 1 ∈ J} := by
    have m0 : MeasurableSet {x : Pos (S.n + 2) | x 0 ∈ J} :=
      measurable_pi_apply (0 : Fin (S.n + 2)) hJm
    have m1 : MeasurableSet {x : Pos (S.n + 2) | x 1 ∈ J} :=
      measurable_pi_apply (1 : Fin (S.n + 2)) hJm
    exact m0.inter m1
  have hpJm : MeasurableSet (pairJ P.ρ S.n) := by
    rw [hpJ]
    exact (pairL S.n).continuous.measurable hJ2
  have hchange : ∀ g : Pos (S.n + 2) → ℝ,
      ∫ z in pairJ P.ρ S.n, g (toPair z)
        = ∫ x in {x : Pos (S.n + 2) | x 0 ∈ J ∧ x 1 ∈ J}, g x := by
    intro g
    rw [hpJ]
    exact (mp_pairL S.n).setIntegral_preimage_emb
      (pairL S.n).toHomeomorph.measurableEmbedding g _
  have hJD : J ⊆ P.D := by
    refine Metric.ball_subset_ball ?_
    have h1 := P.ρ1
    have h2 := P.s1
    unfold Par.R
    linarith
  have hDm : MeasurableSet P.D := measurableSet_ball
  -- the amplitude
  have hu : ∀ l, (pairH2 κ (H l.1 l.2)).u = S.amp l := by
    intro l
    funext z
    change κ * (H l.1 l.2).u (toPair z) = κ * (S.ψ l.1).ψ l.2 (toPair z)
    rw [hHu]
  have hanti : TailAnti S.amp := by
    intro π a s
    refine Eventually.of_forall fun z => ?_
    have h := (S.ψ a).antisymm (liftE π) s (toPair z)
    rw [coe_liftE, sign_liftE] at h
    change κ * (S.ψ a).ψ (s ∘ liftP π) (toPair (z ∘ liftP π))
      = ((Equiv.Perm.sign π : ℤ) : ℂ) * (κ * (S.ψ a).ψ s (toPair z))
    rw [toPair_liftP, h]
    ring
  have hfm : ∀ l, MemLp (f l) 2 volume := by
    intro l
    refine MemLp.indicator hpJm.nullMeasurableSet ?_
    exact ((memLp_pair ((S.ζ l.1).ψ_memLp l.2)).sub
      ((memLp_pair (memLp_wf (Mψ l.1) l.2)).const_mul _)).const_mul _
  -- the equation
  have heq : ∀ a : ZL S.r S.n, (∀ l, (a l : Pos (S.n + 2) → ℂ) =ᵐ[volume] S.amp l) →
      ∀ l, ∀ᵐ z, z ∈ pairJ P.ρ S.n →
        -(∑ i, (pairH2 κ (H l.1 l.2)).dd 0 i 0 i z)
          - (1 / 4 : ℂ) * (∑ i, (pairH2 κ (H l.1 l.2)).dd 1 i 1 i z)
          - (1 / 2 : ℂ) * (∑ j : Fin S.n, ∑ i,
              (pairH2 κ (H l.1 l.2)).dd j.succ.succ i j.succ.succ i z)
          + ((cou (z 0) + zpot S.mol S.E (z 0) (z 1) (spec z) : ℝ) : ℂ) * S.amp l z
          + 𝔇 a l z = f l z := by
    intro a ha l
    obtain ⟨i, t⟩ := l
    set σ₁ : Fin 2 := t 0 with hσ₁
    set σ₂ : Fin 2 := Fin.tail t 0 with hσ₂
    set s : Spin S.n := Fin.tail (Fin.tail t) with hs
    have ht : t = Fin.cons σ₁ (Fin.cons σ₂ s) := by
      rw [hσ₂, hs, Fin.cons_self_tail, hσ₁, Fin.cons_self_tail]
    have taa : TailAnti (fun l => (a l : Pos (S.n + 2) → ℂ)) := by
      intro π b v
      have mp := D69N.measurePreserving_comp_perm (liftE π)
      rw [coe_liftE] at mp
      filter_upwards [hanti π b v, ha (b, v),
        mp.quasiMeasurePreserving.ae (ha (b, v ∘ liftP π))] with z h1 h2 h3
      rw [h3, h2]
      exact h1
    have hJU : ∀ x ∈ J, x ∉ ⋃ k ∈ Finset.univ.filter fun k => k ≠ S.j, win P.ρ (S.W.p k) := by
      intro x hx hU
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hU
      obtain ⟨k, hk, hxk⟩ := hU
      have h1 := S.W.sep k S.j hk
      rw [S.pj, sub_zero] at h1
      have h2 : ‖x‖ < 4 * P.ρ := mem_ball_zero_iff.1 hx
      have h3 : ‖x - S.W.p k‖ < 4 * P.ρ := mem_ball_iff_norm.1 hxk
      have h4 : ‖S.W.p k‖ ≤ ‖x‖ + ‖x - S.W.p k‖ := by
        have := norm_sub_le x (x - S.W.p k)
        rwa [sub_sub_cancel] at this
      linarith [P.ρ0]
    have hUm : MeasurableSet (⋃ k ∈ Finset.univ.filter fun k => k ≠ S.j, win P.ρ (S.W.p k)) :=
      Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball
    have lk := link (S.ψ i).toL2 (S.W.rem S.j) S.γ hJm hJU
      (fun m Φ σ v => fld_ae Φ σ v)
      (fun m Φ σ => LocalIn.fld hUm (MakePairAux.rem_local S.W S.j) Φ σ) σ₁ σ₂
      (fun v => (a (i, Fin.cons σ₁ (Fin.cons σ₂ v)) : Pos (S.n + 2) → ℂ))
      (fun v => (𝔇 a (i, Fin.cons σ₁ (Fin.cons σ₂ v)) : Pos (S.n + 2) → ℂ))
      (fun v => Lp.stronglyMeasurable _)
      (fun v => by
        have h1 := (mp_pairL S.n).quasiMeasurePreserving.ae
          ((S.ψ i).coeFn_toL2 (Fin.cons σ₁ (Fin.cons σ₂ v)))
        filter_upwards [ha (i, Fin.cons σ₁ (Fin.cons σ₂ v)), h1] with z h2 h3
        have h4 : wf (S.ψ i).toL2 (Fin.cons σ₁ (Fin.cons σ₂ v)) (toPair z)
            = (S.ψ i).ψ (Fin.cons σ₁ (Fin.cons σ₂ v)) (toPair z) := h3
        rw [h2, h4, ← hκ2]
        rfl)
      (hlift a taa i σ₁ σ₂) s
    have htot : S.W.tot (S.n + 2) (S.ψ i).toL2
        = S.W.rem S.j (S.n + 2) (S.ψ i).toL2 + Mψ i := by
      have e : S.W.tot (S.n + 2) = S.W.rem S.j (S.n + 2) + M := by
        unfold Wins.tot Wins.rem
        rw [Finset.filter_ne', Finset.sum_erase_add _ _ (Finset.mem_univ S.j)]
      rw [e, add_apply]
    have hadd : ∀ᵐ x, wf (S.W.tot (S.n + 2) (S.ψ i).toL2) t x
        = wf (S.W.rem S.j (S.n + 2) (S.ψ i).toL2) t x + wf (Mψ i) t x := by
      rw [htot]
      exact Lp.coeFn_add _ _
    have h1 := (mp_pairL S.n).quasiMeasurePreserving.ae (hHeq i t)
    have h2 := (mp_pairL S.n).quasiMeasurePreserving.ae hadd
    filter_upwards [lk, h1, h2] with z hl hH hsum
    intro hz
    have hz' : toPair z 0 ∈ J ∧ toPair z 1 ∈ J := by
      rw [hpJ] at hz
      exact hz
    have hl' := hl hz'.1 hz'.2
    beta_reduce at hl'
    rw [← hκ2, ← ht] at hl'
    have hH' : -(1 / 2 : ℂ) * (∑ j, ∑ b, (H i t).dd j b j b (toPair z))
          + (coulomb S.mol (S.n + 2) (toPair z) : ℂ) * (S.ψ i).ψ t (toPair z)
          + (S.γ : ℂ) * wf (S.W.tot (S.n + 2) (S.ψ i).toL2) t (toPair z)
        = (S.E : ℂ) * (S.ψ i).ψ t (toPair z) + (S.ζ i).ψ t (toPair z) := hH
    have hsum' : wf (S.W.tot (S.n + 2) (S.ψ i).toL2) t (toPair z)
        = wf (S.W.rem S.j (S.n + 2) (S.ψ i).toL2) t (toPair z) + wf (Mψ i) t (toPair z) := hsum
    have hfz : f (i, t) z
        = κ * ((S.ζ i).ψ t (toPair z) - (S.γ : ℂ) * wf (Mψ i) t (toPair z)) :=
      Set.indicator_of_mem hz _
    have hamp : S.amp (i, t) z = κ * (S.ψ i).ψ t (toPair z) := rfl
    have hDa : (𝔇 a (i, t) : Pos (S.n + 2) → ℂ) z
        = (S.γ : ℂ) * κ * wf (S.W.rem S.j (S.n + 2) (S.ψ i).toL2) t (toPair z) := hl'
    have hco : ((cou (z 0) + zpot S.mol S.E (z 0) (z 1) (spec z) : ℝ) : ℂ)
        = (coulomb S.mol (S.n + 2) (toPair z) : ℂ) - (S.E : ℂ) := by
      rw [coulomb_pair]
      unfold zpot
      push_cast
      ring
    rw [laplace_pair, hco, hamp, hDa, hfz]
    rw [hsum'] at hH'
    linear_combination κ * hH'
  -- the bounds
  have hcount : ∀ (Φ : Wavefn (S.n + 2)), (∀ s, MemLp (Φ s) 2 volume) →
      (∀ (π : Equiv.Perm (Fin (S.n + 2))) (s : Spin (S.n + 2)),
        ∀ᵐ x : Pos (S.n + 2), Φ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * Φ s x) →
      ‖κ‖ ^ 2 * ∑ s, ∫ z in pairJ P.ρ S.n, ‖Φ s (toPair z)‖ ^ 2
        ≤ avg (fun x => cnt J x ^ 2) Φ := by
    intro Φ hm ha
    have e : ∀ s, ∫ z in pairJ P.ρ S.n, ‖Φ s (toPair z)‖ ^ 2
        = ∫ x in {x : Pos (S.n + 2) | x 0 ∈ J ∧ x 1 ∈ J}, ‖Φ s x‖ ^ 2 :=
      fun s => hchange fun x => ‖Φ s x‖ ^ 2
    simp only [e, hκn]
    exact count_pairs Φ hm ha hJm
  have hsq : ∀ x : Pos (S.n + 2), cnt J x ^ 2 ≤ cnt P.D x ^ 2 := fun x =>
    pow_le_pow_left₀ (cnt_nonneg _ _) (cnt_mono hJD x) 2
  have hmono : ∀ Φ : Wavefn (S.n + 2), (∀ s, MemLp (Φ s) 2 volume) →
      avg (fun x => cnt J x ^ 2) Φ ≤ avg (fun x => cnt P.D x ^ 2) Φ := by
    intro Φ hm
    refine Finset.sum_le_sum fun s _ => ?_
    exact integral_mono (integrable_cnt_sq hJm (hm s)) (integrable_cnt_sq hDm (hm s))
      fun x => mul_le_mul_of_nonneg_right (hsq x) (sq_nonneg _)
  have hkin : ∀ a, 0 ≤ kinOn P.D (S.ψ a) := by
    intro a
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun b _ => integral_nonneg fun x => ?_
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  obtain ⟨hb1, hb2⟩ := hCb S
  have hψD : ∑ a, avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ ≤ Cb := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) hb1
    exact le_add_of_nonneg_left (hkin a)
  have hmu : mass S.amp (pairJ P.ρ S.n) ≤ K := by
    have h : ∀ a, ∑ s, ∫ z in pairJ P.ρ S.n, ‖S.amp (a, s) z‖ ^ 2
        ≤ avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ := by
      intro a
      have e : ∀ s, ∫ z in pairJ P.ρ S.n, ‖S.amp (a, s) z‖ ^ 2
          = ‖κ‖ ^ 2 * ∫ z in pairJ P.ρ S.n, ‖(S.ψ a).ψ s (toPair z)‖ ^ 2 := by
        intro s
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change ‖κ * (S.ψ a).ψ s (toPair z)‖ ^ 2 = _
        rw [norm_mul, mul_pow]
      simp only [e, ← Finset.mul_sum]
      exact (hcount (S.ψ a).ψ (S.ψ a).ψ_memLp fun π s =>
        Eventually.of_forall fun x => (S.ψ a).antisymm π s x).trans (hmono _ (S.ψ a).ψ_memLp)
    unfold mass
    rw [Fintype.sum_prod_type]
    exact ((Finset.sum_le_sum fun a _ => h a).trans hψD).trans hKC
  have hMψb : ∀ a, avg (fun x => cnt J x ^ 2) (wf (Mψ a))
      ≤ avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ := by
    intro a
    have hloc : LocalIn J (S.W.M S.j) := by
      have h := S.W.loc S.j
      rwa [S.pj] at h
    have h1 : avg (fun x => cnt J x ^ 2) (wf (Mψ a))
        ≤ ‖M‖ ^ 2 * avg (fun x => cnt J x ^ 2) (wf (S.ψ a).toL2) :=
      LocalIn.avg_cnt_le hJm hloc (S.ψ a).toL2 2
    have h2 : avg (fun x => cnt J x ^ 2) (wf (S.ψ a).toL2)
        = avg (fun x => cnt J x ^ 2) (S.ψ a).ψ := by
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
      filter_upwards [(S.ψ a).coeFn_toL2 s] with x hx
      have hx' : wf (S.ψ a).toL2 s x = (S.ψ a).ψ s x := hx
      rw [hx']
    have h3 : ‖M‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (S.W.norm _ _)
    have h4 : 0 ≤ avg (fun x => cnt J x ^ 2) (S.ψ a).ψ :=
      Finset.sum_nonneg fun s _ => integral_nonneg fun x =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [h2] at h1
    exact (h1.trans (mul_le_of_le_one_left h4 h3)).trans (hmono _ (S.ψ a).ψ_memLp)
  have hmf : mass f (pairJ P.ρ S.n) ≤ (K * (S.γ + S.ξ)) ^ 2 := by
    have h : ∀ a, ∑ s, ∫ z in pairJ P.ρ S.n, ‖f (a, s) z‖ ^ 2
        ≤ 2 * avg (fun x => cnt P.D x ^ 2) (S.ζ a).ψ
          + 2 * S.γ ^ 2 * avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ := by
      intro a
      have i1 : ∀ s, Integrable fun z => ‖(S.ζ a).ψ s (toPair z)‖ ^ 2 := fun s =>
        integrable_sq (memLp_pair ((S.ζ a).ψ_memLp s))
      have i2 : ∀ s, Integrable fun z => ‖wf (Mψ a) s (toPair z)‖ ^ 2 := fun s =>
        integrable_sq (memLp_pair (memLp_wf (Mψ a) s))
      have e : ∀ s, ∫ z in pairJ P.ρ S.n, ‖f (a, s) z‖ ^ 2
          ≤ 2 * (‖κ‖ ^ 2 * ∫ z in pairJ P.ρ S.n, ‖(S.ζ a).ψ s (toPair z)‖ ^ 2)
            + 2 * S.γ ^ 2
              * (‖κ‖ ^ 2 * ∫ z in pairJ P.ρ S.n, ‖wf (Mψ a) s (toPair z)‖ ^ 2) := by
        intro s
        have j1 : Integrable (fun z => 2 * ‖κ‖ ^ 2 * ‖(S.ζ a).ψ s (toPair z)‖ ^ 2)
            (volume.restrict (pairJ P.ρ S.n)) := ((i1 s).const_mul _).integrableOn
        have j2 : Integrable (fun z => 2 * S.γ ^ 2 * ‖κ‖ ^ 2 * ‖wf (Mψ a) s (toPair z)‖ ^ 2)
            (volume.restrict (pairJ P.ρ S.n)) := ((i2 s).const_mul _).integrableOn
        have j3 : Integrable (fun z => 2 * ‖κ‖ ^ 2 * ‖(S.ζ a).ψ s (toPair z)‖ ^ 2
            + 2 * S.γ ^ 2 * ‖κ‖ ^ 2 * ‖wf (Mψ a) s (toPair z)‖ ^ 2)
            (volume.restrict (pairJ P.ρ S.n)) := j1.add j2
        have e2 : 2 * (‖κ‖ ^ 2 * ∫ z in pairJ P.ρ S.n, ‖(S.ζ a).ψ s (toPair z)‖ ^ 2)
              + 2 * S.γ ^ 2
                * (‖κ‖ ^ 2 * ∫ z in pairJ P.ρ S.n, ‖wf (Mψ a) s (toPair z)‖ ^ 2)
            = ∫ z in pairJ P.ρ S.n, (2 * ‖κ‖ ^ 2 * ‖(S.ζ a).ψ s (toPair z)‖ ^ 2
              + 2 * S.γ ^ 2 * ‖κ‖ ^ 2 * ‖wf (Mψ a) s (toPair z)‖ ^ 2) := by
          rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
          ring
        rw [e2]
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) j3 ?_
        refine (ae_restrict_iff' hpJm).2 (Eventually.of_forall fun z hz => ?_)
        have hfz : f (a, s) z
            = κ * ((S.ζ a).ψ s (toPair z) - (S.γ : ℂ) * wf (Mψ a) s (toPair z)) :=
          Set.indicator_of_mem hz _
        have hg : ‖(S.γ : ℂ) * wf (Mψ a) s (toPair z)‖ = S.γ * ‖wf (Mψ a) s (toPair z)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S.γ0]
        have h1 := norm_sub_le ((S.ζ a).ψ s (toPair z))
          ((S.γ : ℂ) * wf (Mψ a) s (toPair z))
        rw [hg] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        simp only [hfz]
        rw [norm_mul, mul_pow]
        have h3 : ‖(S.ζ a).ψ s (toPair z) - (S.γ : ℂ) * wf (Mψ a) s (toPair z)‖ ^ 2
            ≤ 2 * ‖(S.ζ a).ψ s (toPair z)‖ ^ 2
              + 2 * S.γ ^ 2 * ‖wf (Mψ a) s (toPair z)‖ ^ 2 := by
          refine h2.trans ?_
          nlinarith [sq_nonneg (‖(S.ζ a).ψ s (toPair z)‖ - S.γ * ‖wf (Mψ a) s (toPair z)‖)]
        refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖κ‖)).trans (le_of_eq ?_)
        ring
      refine (Finset.sum_le_sum fun s _ => e s).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have c1 := (hcount (S.ζ a).ψ (S.ζ a).ψ_memLp fun π s =>
        Eventually.of_forall fun x => (S.ζ a).antisymm π s x).trans (hmono _ (S.ζ a).ψ_memLp)
      have c2 := (hcount (wf (Mψ a)) (memLp_wf (Mψ a)) fun π s => (Mψ a).2 π s).trans (hMψb a)
      exact add_le_add (mul_le_mul_of_nonneg_left c1 (by norm_num))
        (mul_le_mul_of_nonneg_left c2 (by positivity))
    unfold mass
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun a _ => h a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : 2 * ∑ a, avg (fun x => cnt P.D x ^ 2) (S.ζ a).ψ ≤ 2 * (Cb * S.ξ ^ 2) :=
      mul_le_mul_of_nonneg_left hb2 (by norm_num)
    have h2 : 2 * S.γ ^ 2 * ∑ a, avg (fun x => cnt P.D x ^ 2) (S.ψ a).ψ
        ≤ 2 * S.γ ^ 2 * Cb := mul_le_mul_of_nonneg_left hψD (by positivity)
    have h3 : 2 * Cb * (S.γ ^ 2 + S.ξ ^ 2) ≤ K ^ 2 * (S.γ + S.ξ) ^ 2 := by
      refine mul_le_mul hKC2 ?_ (by positivity) (sq_nonneg _)
      nlinarith [mul_nonneg S.γ0 S.ξ0]
    rw [mul_pow]
    linarith
  -- positivity
  have hpos : ∀ T : E3 → E3, Measurable T → ∀ w : ZState S.r S.n,
      (∀ l z, w.w l z ≠ 0 → ‖T (z 0)‖ ≤ 2 * P.ρ ∧ ‖z 1‖ ≤ 3 * P.ρ) →
        w.nrm P.R ≤ K * w.q 𝔇 fun z => zpot S.mol S.E (T (z 0)) (z 1) (spec z) + Cp := by
    intro T hT w hw
    refine positivity S.mol S.E S.γ cp Cp P.ρ P.R K P.ρ0.le hcp hK4 hKc (S.W.rem S.j S.n) 𝔇
      ?_ (fun a ha i σ₁ σ₂ => hlift a ha i σ₁ σ₂) T w hw
      (fun l => zpot_integrable S.mol S.E hT w l)
    intro x₁ x₂ h1 h2 Φ
    have h := hpp S x₁ x₂ h1 h2 Φ
    have e : (S.flat S.n).en Φ = energy (1 / 2) 1 S.mol Φ
        + (inner ℂ Φ.toL2 (((S.γ : ℂ) • S.W.rem S.j S.n) Φ.toL2) : ℂ).re :=
      molHam_en S.mol S.n _ Φ
    rw [e] at h
    exact h
  exact ⟨{
    mol := S.mol
    E := S.E
    free := S.free
    h2 := fun l => pairH2 κ (H l.1 l.2)
    h2u := hu
    anti := hanti
    𝔇 := 𝔇
    remote := h𝔇
    f := f
    f_memLp := hfm
    eq := heq
    mass_u := hmu
    mass_f := hmf
    pos := hpos }⟩

end Results.Wall
