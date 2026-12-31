import Results.Wall.Defs
import Results.Wall.Fields
import Results.Wall.Stability
import Results.Wall.Cells
import Results.Wall.TwoSided
import Results.Wall.LowBand
import Results.Wall.TraceRank
import Results.Wall.ListBound
import Results.Wall.ListAverage
import Results.Wall.Minimax
import Results.Wall.Extract
import Results.Wall.Locality
import Results.Wall.Filters
import Results.Wall.Forms
import Results.Wall.PairTheorem
import Results.Wall.Smear

/-! Package A62 "Main" of `notes/A/PLAN.md`: assembled from the packages it imports. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- `e^{−A} e^{A} = 1` and `‖e^{A}g‖² = ⟨g, e^{2A}g⟩` for self-adjoint `A`. -/
theorem abs_inner_le_exp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (t : ℝ) (f g : E) :
    ‖(inner ℂ f g : ℂ)‖ ^ 2 ≤ ‖NormedSpace.exp (((-t : ℝ) : ℂ) • A) f‖ ^ 2
      * (inner ℂ g (NormedSpace.exp (((2 * t : ℝ) : ℂ) • A) g) : ℂ).re := by
  have hs : ∀ s : ℝ, IsSelfAdjoint (NormedSpace.exp ((s : ℂ) • A)) := fun s => by
    refine IsSelfAdjoint.exp ?_
    rw [isSelfAdjoint_iff, star_smul, hA.star_eq]
    simp
  have hmul : ∀ s s' : ℝ, NormedSpace.exp ((s : ℂ) • A) * NormedSpace.exp ((s' : ℂ) • A)
      = NormedSpace.exp (((s + s' : ℝ) : ℂ) • A) := fun s s' => by
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute
      (((Commute.refl A).smul_left (s : ℂ)).smul_right (s' : ℂ)), ← add_smul, Complex.ofReal_add]
  have hap : ∀ (s s' : ℝ) (x : E), NormedSpace.exp ((s : ℂ) • A) (NormedSpace.exp ((s' : ℂ) • A) x)
      = NormedSpace.exp (((s + s' : ℝ) : ℂ) • A) x := fun s s' x => by rw [← hmul]; rfl
  have h1 : (inner ℂ f g : ℂ) = inner ℂ (NormedSpace.exp (((-t : ℝ) : ℂ) • A) f)
      (NormedSpace.exp ((t : ℂ) • A) g) := by
    have h := ContinuousLinearMap.adjoint_inner_right (NormedSpace.exp (((-t : ℝ) : ℂ) • A)) f
      (NormedSpace.exp ((t : ℂ) • A) g)
    rw [← ContinuousLinearMap.star_eq_adjoint, (hs (-t)).star_eq, hap,
      neg_add_cancel] at h
    rw [← h]
    simp
  have h2 : (inner ℂ g (NormedSpace.exp (((2 * t : ℝ) : ℂ) • A) g) : ℂ)
      = inner ℂ (NormedSpace.exp ((t : ℂ) • A) g) (NormedSpace.exp ((t : ℂ) • A) g) := by
    have h := ContinuousLinearMap.adjoint_inner_right (NormedSpace.exp ((t : ℂ) • A)) g
      (NormedSpace.exp ((t : ℂ) • A) g)
    rw [← ContinuousLinearMap.star_eq_adjoint, (hs t).star_eq, hap,
      ← two_mul] at h
    exact h
  rw [h2, h1]
  have h3 : (inner ℂ (NormedSpace.exp ((t : ℂ) • A) g) (NormedSpace.exp ((t : ℂ) • A) g) : ℂ).re
      = ‖NormedSpace.exp ((t : ℂ) • A) g‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h3, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem target : Target := by
  intro zmax Q δ L hδ
  -- the class
  obtain ⟨c, hc⟩ : ∃ c : Cls, ∀ N mol, InClass zmax Q δ L N mol → c.Mem N mol :=
    ⟨⟨zmax, max Q 0, min δ 1, max L 1, le_max_right _ _, lt_min hδ one_pos, min_le_right _ _,
      le_max_right _ _⟩, fun N mol h =>
        h.mono (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)⟩
  obtain ⟨ρ, C₀, k, T, γ, a, N₀, hC₀, hC₀1, hγ, ha, hpair⟩ := pair_operator c
  obtain ⟨t₀, ht₀, b, hb, hlow⟩ := low_band c T hC₀ hγ ha
  obtain ⟨C₄, hC₄, hlist⟩ := list_average
  -- the choice of `t`
  obtain ⟨t, ht, ht1, ht2, ht3⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ t₀ ∧ 2 * t ≤ 1 ∧
      C₄ * C₀ * (2 * t) ^ 2 ≤ t * a / 4 := by
    refine ⟨min t₀ (min (1 / 2) (a / (16 * (C₄ * C₀ + 1)))), ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min ht₀ (lt_min (by norm_num) (by positivity))
    · have := (min_le_right t₀ (min (1 / 2) (a / (16 * (C₄ * C₀ + 1))))).trans (min_le_left _ _)
      linarith
    · obtain ⟨t, ht⟩ : ∃ t, t = min t₀ (min (1 / 2) (a / (16 * (C₄ * C₀ + 1)))) := ⟨_, rfl⟩
      have h0 : 0 < t := by
        rw [ht]; exact lt_min ht₀ (lt_min (by norm_num) (by positivity))
      have h1 : t ≤ a / (16 * (C₄ * C₀ + 1)) := by
        rw [ht]; exact (min_le_right _ _).trans (min_le_right _ _)
      rw [← ht]
      have h2 : t * (16 * (C₄ * C₀ + 1)) ≤ a := (le_div_iff₀ (by positivity)).1 h1
      have h3 : 0 ≤ C₄ * C₀ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h0.le, mul_pos h0 h0]
  -- the choice of `c`
  obtain ⟨c', hc', N₁, hsmall⟩ := exists_small (C₀ := C₀) (ε := t * a / 4) hC₀1 (by positivity)
  -- large `N`
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → 4 * C₀ / a ≤ Real.exp (t * a * N / 4) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (4 * C₀ / a / (t * a / 4))
    refine ⟨n, fun N hN => ?_⟩
    have h1 : 4 * C₀ / a ≤ N * (t * a / 4) :=
      (div_le_iff₀ (by positivity)).1 (hn.trans (by exact_mod_cast hN))
    have h2 := Real.add_one_le_exp (t * a * N / 4)
    linarith
  refine ⟨b, c', t * a / 8, hb, hc', by positivity, max (max N₀ N₁) (max N₂ 1), ?_⟩
  intro N hN mol hmol K u r hK hu hr
  have hNa : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNb : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNc : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNd : 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨m, p, w, hm, hsep, hfree, hw, hbound⟩ := hpair N mol hNa (hc N mol hmol)
  obtain ⟨R, hR1, hR2, hR3, hR4⟩ := hsmall N hNb
  have hrR : ∀ i, r i ≤ R := fun i => by exact_mod_cast (hr i).trans hR2
  rw [norm_starProjection_comp_le_iff (Real.exp_pos _).le]
  intro f hf g hg
  -- the bound for vectors of the low-energy space
  have key : ∀ f ∈ lowEnergySpace (hamiltonian N mol) (E_hartree N mol) (b * N),
      ‖(inner ℂ f g : ℂ)‖ ≤ Real.exp (-(t * a / 8 * N)) * ‖f‖ * ‖g‖ := by
    intro f hf
    have h1 := hlow t ht ht1 N mol hNd (hc N mol hmol) m p hm hsep hfree w hw hbound f hf
    have h2 := hlist T p hsep w hw (2 * t) (by positivity) ht2 N K R u hu r hrR (C₀ * N) hR1 hm hR3
      g hg
    have h3 := abs_inner_le_exp (siteOp_sa T p w N) t f g
    have h4 : (K : ℝ) * rk R (C₀ * N) ≤ Real.exp (t * a / 4 * N) :=
      (mul_le_mul_of_nonneg_right hK (zero_le_one.trans (one_le_rk hR1 hR3))).trans hR4
    have h5 : C₄ * (C₀ * N) * (2 * t) ^ 2 ≤ t * a / 4 * N := by
      have := mul_le_mul_of_nonneg_right ht3 (Nat.cast_nonneg (α := ℝ) N)
      linarith [this, show C₄ * (C₀ * N) * (2 * t) ^ 2 = C₄ * C₀ * (2 * t) ^ 2 * N by ring]
    have h6 : (inner ℂ g (expOp (2 * t) (siteOp T p w) N g) : ℂ).re
        ≤ Real.exp (t * a / 4 * N) * Real.exp (t * a / 4 * N) * ‖g‖ ^ 2 := by
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact mul_le_mul (Real.exp_le_exp.2 h5) h4
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_rk hR1 hR3))) (Real.exp_pos _).le
    have h7 : ‖expOp (-t) (siteOp T p w) N f‖ ^ 2
        ≤ Real.exp (t * a * N / 4) * Real.exp (-(t * a * N)) * ‖f‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hN₂ N hNc) (Real.exp_pos _).le) (sq_nonneg _))
    have h8 : ‖(inner ℂ f g : ℂ)‖ ^ 2
        ≤ (Real.exp (-(t * a / 8 * N)) * ‖f‖ * ‖g‖) ^ 2 := by
      refine h3.trans ?_
      refine (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right h7 (by positivity)).trans (le_of_eq ?_)
      have e : Real.exp (t * a * N / 4) * Real.exp (-(t * a * N))
          * (Real.exp (t * a / 4 * N) * Real.exp (t * a / 4 * N))
          = Real.exp (-(t * a / 8 * N)) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, ← e]
      ring
    exact le_of_sq_le_sq h8 (by positivity)
  -- the closure
  have hcl : IsClosed {f : AntisymL2 N |
      ‖(inner ℂ f g : ℂ)‖ ≤ Real.exp (-(t * a / 8 * N)) * ‖f‖ * ‖g‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (fun f hf => key f hf) hcl hf

end Results.Wall
