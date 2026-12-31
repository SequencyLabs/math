import Results.Wall.Defs
import Results.Wall.Regularity
import Results.Wall.MakePair
import Results.Wall.PairLower
import Results.Wall.UltraProd
import Results.Wall.Base
import Results.Wall.Isolated
import Results.Wall.Dense
import Results.Wall.Ultra
import Results.Wall.PolyApproxSeq
import Results.Wall.SmoothIter

/-! Package A60 "Contradiction" of `notes/A/PLAN.md`: assembled from the packages it imports. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

theorem PolyApprox.mono {ρ : ℝ} {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ} {m : ℕ} {h κ κ' : ℝ}
    (h0 : 0 ≤ κ) (h1 : κ ≤ κ') (hp : PolyApprox ρ u m h κ) : PolyApprox ρ u m h κ' := by
  obtain ⟨p, h2, h3, h4, h5⟩ := hp
  exact ⟨p, h2, h3, h4, h5.trans (pow_le_pow_left₀ h0 h1 2)⟩

theorem mass_mono {r n : ℕ} {u : Lab r n → Pos (n + 2) → ℂ} (hu : ∀ l, MemLp (u l) 2 volume)
    {A B : Set (Pos (n + 2))} (hAB : A ⊆ B) : mass u A ≤ mass u B := by
  refine Finset.sum_le_sum fun l _ => ?_
  refine setIntegral_mono_set ?_ (Eventually.of_forall fun z => by positivity)
    (Eventually.of_forall hAB)
  exact ((memLp_two_iff_integrable_sq_norm (hu l).aestronglyMeasurable).1 (hu l)).integrableOn

theorem Par.six_le (P : Par) : 6 * P.ρ ≤ P.R := by
  have h1 := P.ρ1
  have h2 := P.s1
  unfold Par.R
  linarith

theorem no_seq {P : Par} (S : ℕ → Sit P) (hγ : Tendsto (fun k => (S k).γ) atTop (𝓝 0))
    (hξ : Tendsto (fun k => (S k).ξ) atTop (𝓝 0)) (h2 : ∀ k, 2 ≤ (S k).mean (cnt P.K))
    {T : ℕ → Test P.ρ} (hT : DenseTests T)
    (ht : ∀ α, ∀ ε > 0, ∀ᶠ k in atTop, (S k).test (T α) ≤ ε) : False := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨hyperfilter ℕ, Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite⟩
  have hρ := P.ρ0
  have hR := P.six_le
  obtain ⟨C₁, K₀, hC₁, hK₀, hpair⟩ := make_pair P
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun k => K₀ * ((S k).γ + (S k).ξ) := ⟨_, rfl⟩
  have hε0 : Tendsto ε 𝒰 (𝓝 0) := by
    have h := ((hγ.add hξ).const_mul K₀).mono_left h𝒰
    rw [hε]
    simpa using h
  have hA : ∀ k, Nonempty (PairSys P.ρ P.R C₁ K₀ (ε k) (S k).amp) := fun k => by
    rw [hε]; exact hpair (S k)
  have hε1 : ∀ᶠ k in 𝒰, |ε k| ≤ 1 := by
    have h := hε0.abs
    rw [abs_zero] at h
    exact h.eventually_le_const one_pos
  obtain ⟨d, d0, d1, hlow⟩ := pair_lower hρ hK₀ hC₁ hR
  obtain ⟨p, p0, hp⟩ := exists_isolated 𝒰 h𝒰 S hγ hξ h2 d0 d1
  obtain ⟨c, C, s₀, A₀, c0, C0, hs₀, hlow⟩ := hlow p p0
  obtain ⟨I, hI⟩ : ∃ I, I = A₀ + 1 := ⟨_, rfl⟩
  obtain ⟨m, C₂, h₁, hC₂, hh₁, hpoly⟩ := poly_approx_seq 𝒰 h𝒰 S hγ hξ hT ht (I + 3)
  obtain ⟨C₃, h₂, k₀, hC₃, hh₂, hh₂1, hsm⟩ := smooth_iter (R := P.R) (C₁ := C₁) hρ hK₀ hC₁ hR I m
  obtain ⟨B, hB⟩ : ∃ B, B = C₃ * (5 ^ I + (C₂ * (2 ^ I) ^ (I + 3)) ^ 2 * 5 ^ I) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  -- the inequality for every small `s`
  have key : ∀ s : ℝ, 0 < s → s ≤ s₀ → 5 * s ≤ h₂ → 2 ^ I * (5 * s) ≤ h₁ →
      c * s ^ A₀ ≤ B * s ^ I := by
    intro s hs h3 h4 h5
    have hh : 0 < 5 * s := by linarith
    have hh1 : 5 * s ≤ 1 := h4.trans hh₂1
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = C₂ * (2 ^ I * (5 * s)) ^ (I + 3) := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
    have hle : ∀ i < I, (2 : ℝ) ^ i * (5 * s) ≤ 2 ^ I * (5 * s) := fun i hi =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le) hh.le
    have hP : ∀ᶠ k in 𝒰, ∀ i < I, PolyApprox P.ρ (S k).amp m (2 ^ i * (5 * s)) κ := by
      have h : ∀ i ∈ Finset.range I, ∀ᶠ k in (𝒰 : Filter ℕ),
          PolyApprox P.ρ (S k).amp m (2 ^ i * (5 * s)) κ := fun i hi => by
        have hi := Finset.mem_range.1 hi
        filter_upwards [hpoly (2 ^ i * (5 * s)) (by positivity) ((hle i hi).trans h5)] with k hk
        refine hk.mono (by positivity) ?_
        rw [hκ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hle i hi) _) hC₂
      filter_upwards [(Finset.eventually_all (Finset.range I)).2 h] with k hk i hi
      exact hk i (Finset.mem_range.2 hi)
    have hev : ∀ᶠ k in 𝒰, c * s ^ A₀ - C * ε k ^ 2
        ≤ C₃ * ((5 * s) ^ I + κ ^ 2 / (5 * s) ^ 6 + ε k ^ 2 / (5 * s) ^ k₀) := by
      filter_upwards [hP, hε1, hp] with k h6 h7 h8
      obtain ⟨A⟩ := hA k
      refine (hlow (ε k) (S k).r (S k).n (S k).amp A h7 h8 s hs h3).trans
        (le_trans ?_ (hsm (ε k) (S k).r (S k).n (S k).amp A h7 (5 * s) hh h4 κ hκ0 h6))
      refine mass_mono (fun l => ?_) fun z hz => ⟨hz.1, by have := hz.2.2; linarith⟩
      rw [← A.h2u l]
      exact (A.h2 l).u_memLp
    have hl : Tendsto (fun k => c * s ^ A₀ - C * ε k ^ 2) 𝒰 (𝓝 (c * s ^ A₀ - C * 0 ^ 2)) :=
      ((hε0.pow 2).const_mul C).const_sub _
    have hr : Tendsto (fun k => C₃ * ((5 * s) ^ I + κ ^ 2 / (5 * s) ^ 6 + ε k ^ 2 / (5 * s) ^ k₀))
        𝒰 (𝓝 (C₃ * ((5 * s) ^ I + κ ^ 2 / (5 * s) ^ 6 + 0 ^ 2 / (5 * s) ^ k₀))) :=
      (((hε0.pow 2).div_const _).const_add _).const_mul C₃
    have h9 := le_of_tendsto_of_tendsto hl hr hev
    have h10 : κ ^ 2 / (5 * s) ^ 6
        = (C₂ * (2 ^ I) ^ (I + 3)) ^ 2 * ((5 * s) ^ I * (5 * s) ^ I) := by
      rw [hκ, div_eq_iff (by positivity)]
      ring
    have h11 : (5 * s) ^ I * (5 * s) ^ I ≤ (5 * s) ^ I * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hh.le hh1) (by positivity)
    have h12 : κ ^ 2 / (5 * s) ^ 6 ≤ (C₂ * (2 ^ I) ^ (I + 3)) ^ 2 * (5 * s) ^ I := by
      rw [h10]
      refine mul_le_mul_of_nonneg_left (h11.trans_eq (mul_one _)) (by positivity)
    calc c * s ^ A₀ = c * s ^ A₀ - C * 0 ^ 2 := by ring
      _ ≤ _ := h9
      _ = C₃ * ((5 * s) ^ I + κ ^ 2 / (5 * s) ^ 6) := by ring
      _ ≤ C₃ * ((5 * s) ^ I + (C₂ * (2 ^ I) ^ (I + 3)) ^ 2 * (5 * s) ^ I) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₃
      _ = B * s ^ I := by rw [hB, mul_pow]; ring
  -- a small `s` contradicts it
  obtain ⟨s, hs, h3, h4, h5, h6⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ 5 * s ≤ h₂ ∧ 2 ^ I * (5 * s) ≤ h₁ ∧
      B * s < c := by
    have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ s₀ :=
      (eventually_le_nhds hs₀).filter_mono nhdsWithin_le_nhds
    have t2 : Tendsto (fun s : ℝ => 5 * s) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => 5 * s) (𝓝 0) (𝓝 (5 * 0)) := tendsto_id.const_mul 5
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have t3 : Tendsto (fun s : ℝ => 2 ^ I * (5 * s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using t2.const_mul (2 ^ I : ℝ)
    have t4 : Tendsto (fun s : ℝ => B * s) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => B * s) (𝓝 0) (𝓝 (B * 0)) := tendsto_id.const_mul B
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h⟩ := (eventually_mem_nhdsWithin.and (e1.and ((t2.eventually_le_const hh₂).and
      ((t3.eventually_le_const hh₁).and (t4.eventually_lt_const c0))))).exists
    exact ⟨s, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have h7 := key s hs h3 h4 h5
  have h8 : B * s ^ I < c * s ^ A₀ := by
    rw [hI, pow_succ]
    have := mul_lt_mul_of_pos_right h6 (pow_pos hs A₀)
    linarith [this, show B * (s ^ A₀ * s) = B * s * s ^ A₀ by ring]
  exact absurd h7 (not_le.2 h8)

end Results.Wall
