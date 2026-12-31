import Results.Wall.PairDeriv.Family

/-! The derivative in `x` of the potential (Lemma 9.1 (i)). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ}

/-- Only `x` moves, with the scalar `t`. -/
def bx (n : ℕ) (t : ℝ) : Fin (n + 2) → ℝ := Pi.single 0 t

/-- Shift of `x`: the argument of a pair-spectator kernel. -/
theorem lin_bx_inl {mol : Molecule} (t : ℝ) (p : Fin n × Bool) :
    lin (mol := mol) (bx n t) (.inl p) = sg p.2 / 2 * t := by
  simp [lin, bx, Fin.succ_ne_zero]

/-- Shift of `x`: the argument of a nuclear kernel. -/
theorem lin_bx_nuc {mol : Molecule} (t : ℝ) (p : Fin mol.M × Bool) :
    lin (mol := mol) (bx n t) (.inr (.inl p)) = sg p.2 / 2 * t := by
  simp [lin, bx]

/-- Shift of `x` leaves spectator-nucleus kernels. -/
theorem lin_bx_sn {mol : Molecule} (t : ℝ) (p : Fin n × Fin mol.M) :
    lin (mol := mol) (bx n t) (.inr (.inr (.inl p))) = 0 := by
  simp [lin, bx, Fin.succ_ne_zero]

/-- Shift of `x` leaves spectator-spectator kernels. -/
theorem lin_bx_ss {mol : Molecule} (t : ℝ) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    lin (mol := mol) (bx n t) (.inr (.inr (.inr p))) = 0 := by
  simp [lin, bx, Fin.succ_ne_zero]

/-- The support condition of `pair_dx`. -/
def Supp (ρ X : ℝ) (w : ZState r n) : Prop :=
  ∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ X ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖

/-- The support condition where `|w|² ≠ 0`. -/
theorem Supp.at {ρ X : ℝ} {w : ZState r n} (h : Supp ρ X w) {z : Pos (n + 2)}
    (hz : wsq w z ≠ 0) : ‖z 0‖ ≤ X ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖ := by
  obtain ⟨l, hl⟩ := of_wsq hz
  exact h l z hl

/-- The shifts are measurable. -/
theorem measurable_lin_bx {mol : Molecule} {t : Pos (n + 2) → ℝ} (ht : Measurable t)
    (i : Tm mol n) : Measurable fun z => lin (mol := mol) (bx n (t z)) i := by
  rcases i with p | p | p | p
  · simp only [lin_bx_inl]; exact ht.const_mul _
  · simp only [lin_bx_nuc]; exact ht.const_mul _
  · simp only [lin_bx_sn]; exact measurable_const
  · simp only [lin_bx_ss]; exact measurable_const

/-- The components of `v (z 0)` are measurable. -/
theorem measurable_coord {v : E3 → E3} (hv : Measurable v) (c : Fin 3) :
    Measurable fun z : Pos (n + 2) => v (z 0) c := by
  have h1 : Measurable fun x : E3 => x c := (PiLp.continuous_apply 2 _ c).measurable
  exact h1.comp (hv.comp (measurable_pi_apply 0))

/-- The `i`th component of `∇ₓ W`, integrated (Lemma 9.1 (i)). -/
theorem dx_bound {ρ R C₁ K₀ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℝ) (r n : ℕ) (u : Lab r n → Pos (n + 2) → ℂ) (A : PairSys ρ R C₁ K₀ ε u) (v : E3 → E3),
      Measurable v → (∀ x, ‖v x‖ ≤ 1) → ∀ w : ZState r n,
        (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
          |∑ l, ∫ z, deriv (fun t : ℝ => wpot A.mol (z 0 + t • v (z 0)) (z 1) (spec z)) 0
            * ‖w.w l z‖ ^ 2| ≤ C * A.q id w := by
  obtain ⟨C₀, hC₀, h₀⟩ := sum_bound
  refine ⟨6 * C₀ / ρ, by positivity, fun ε r n u A v hv hv1 w hsupp => ?_⟩
  have hs : (0 : ℝ) < ρ / 2 := by positivity
  have hS : Supp ρ ρ w := hsupp
  set lam : Fin 3 → Tm A.mol n → Pos (n + 2) → ℝ :=
    fun c i z => lin (mol := A.mol) (bx n (v (z 0) c)) i with hlam
  have hvc : ∀ (x : E3) (c : Fin 3), |v x c| ≤ 1 := fun x c => by
    have := PiLp.norm_apply_le (v x) c
    rw [Real.norm_eq_abs] at this
    exact this.trans (hv1 x)
  have hhalf : ∀ (b : Bool) (x : E3) (c : Fin 3), |sg b / 2 * v x c| ≤ 1 / 2 := by
    intro b x c
    rw [abs_mul, abs_div, abs_sg, abs_two]
    nlinarith [hvc x c]
  have hnuc : ∀ m, 10 * ρ ≤ ‖A.mol.pos m‖ := A.free
  have hfar : ∀ z, wsq w z ≠ 0 → ∀ i : Tm A.mol n, ∀ c, lam c i z ≠ 0 →
      |lam c i z| ≤ 1 / 2 ∧ 9 / 10 * ρ ≤ ‖arg A.mol i z‖ := by
    intro z hz i c h0
    obtain ⟨h1, h2, h3⟩ := hS.at hz
    rcases i with p | p | p | p
    · refine ⟨?_, dist_pair_spec p (h3 p.1) (by linarith)⟩
      simp only [hlam, lin_bx_inl]; exact hhalf _ _ _
    · refine ⟨?_, dist_pair_nuc p (hnuc p.1) (by linarith)⟩
      simp only [hlam, lin_bx_nuc]; exact hhalf _ _ _
    · exact absurd (by simp only [hlam, lin_bx_sn]) h0
    · exact absurd (by simp only [hlam, lin_bx_ss]) h0
  have hgood : ∀ c, Good volume (arg A.mol) (lam c) (wsq w) (ρ / 2) := by
    intro c
    have hm : ∀ i, Measurable (lam c i) := fun i =>
      measurable_lin_bx (measurable_coord hv c) i
    refine ⟨measurable_arg A.mol, hm, int_wsq w, wsq_nonneg w, fun z hz i => ?_, fun i => ?_⟩
    · rcases eq_or_ne (lam c i z) 0 with h0 | h0
      · rw [h0, abs_zero, zero_mul]; positivity
      obtain ⟨h1, h2⟩ := hfar z hz i c h0
      nlinarith [abs_nonneg (lam c i z)]
    · exact int_cou_bdd w (measurable_arg A.mol i) (hm i) (δ := 9 / 10 * ρ) (by positivity)
        fun z hz h0 => (hfar z hz i c h0).2
  have hH : ∀ c, ∀ τ ∈ Metric.ball (0 : E3) (ρ / 2),
      0 ≤ A.q id w + ∫ z, Fc (kT A.mol n) (arg A.mol) (lam c) z τ * wsq w z := by
    intro c τ hτ
    have hT' : Measurable fun x : E3 => x + (v x c) • τ := by
      have h1 : Measurable fun x : E3 => x c := (PiLp.continuous_apply 2 _ c).measurable
      exact measurable_id.add ((h1.comp hv).smul_const τ)
    refine pos_of_shift A hK (T := id) (T' := fun x => x + (v x c) • τ) measurable_id hT'
      (hgood c) hs hτ (fun z _ => ?_) (fun l z hl => ?_)
    · have h := zp_shift A.mol A.E z (bx n (v (z 0) c)) τ
      have e : zp A.mol A.E (z + fun j => bx n (v (z 0) c) j • τ)
          = zpot A.mol A.E (z 0 + v (z 0) c • τ) (z 1) (spec z) := by
        have e1 : (z + fun j => bx n (v (z 0) c) j • τ) 0 = z 0 + v (z 0) c • τ := by simp [bx]
        have e2 : (z + fun j => bx n (v (z 0) c) j • τ) 1 = z 1 := by simp [bx]
        have e3 : spec (z + fun j => bx n (v (z 0) c) j • τ) = spec z := by
          funext a; simp [spec, bx, Fin.succ_ne_zero]
        unfold zp
        rw [e1, e2, e3]
      rw [e] at h
      exact h
    · obtain ⟨h1, h2, _⟩ := hsupp l z hl
      refine ⟨?_, by linarith⟩
      have h3 : ‖(v (z 0) c) • τ‖ ≤ ρ / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have h4 : ‖τ‖ ≤ ρ / 2 := le_of_lt (by simpa using hτ)
        calc |v (z 0) c| * ‖τ‖ ≤ 1 * (ρ / 2) :=
              mul_le_mul (hvc _ _) h4 (norm_nonneg _) zero_le_one
          _ = ρ / 2 := one_mul _
      exact (norm_add_le _ _).trans (by linarith)
  set f : Pos (n + 2) → ℝ :=
    fun z => ∑ c, Dc (kT A.mol n) (arg A.mol) (lam c) (EuclideanSpace.single c 1) z with hf
  have hfm : Measurable f := by
    refine Finset.measurable_sum _ fun c _ => ?_
    unfold Dc dcou
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul
      (Measurable.mul ((hgood c).lam_meas i) (Measurable.div ?_ ?_)) _
    · exact ((measurable_arg A.mol i).inner_const
        (c := EuclideanSpace.single c (1 : ℝ))).neg
    · exact (measurable_arg A.mol i).norm.pow_const 3
  have h1 := h₀ r n (Tm A.mol n) (kT A.mol n) (arg A.mol) lam w (ρ / 2) (A.q id w) f hs hfm
    hgood hH (fun _ _ => rfl)
  have h2 : ∀ l, ∫ z, deriv (fun t : ℝ => wpot A.mol (z 0 + t • v (z 0)) (z 1) (spec z)) 0
      * ‖w.w l z‖ ^ 2 = ∫ z, f z * ‖w.w l z‖ ^ 2 := by
    intro l
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rcases eq_or_ne (w.w l z) 0 with h0 | h0
    · simp [h0]
    congr 1
    obtain ⟨g1, g2, g3⟩ := hsupp l z h0
    set d : Pos (n + 2) := Pi.single 0 (v (z 0)) with hd
    have hcoord : ∀ c : Fin 3, (fun j => d j c) = bx n (v (z 0) c) := by
      intro c; funext j
      by_cases hj : j = 0
      · subst hj; simp [hd, bx]
      · simp [hd, bx, hj]
    have hder := zp_deriv A.mol A.E z d (fun i hi => by
      have hi' : ∃ c, lam c i z ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hi ?_
        rw [lin_coord d i]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hcoord c]
        exact (congrArg (fun t : ℝ => t • EuclideanSpace.single c (1 : ℝ)) (hc c)).trans
          (zero_smul _ _)
      obtain ⟨c, hc⟩ := hi'
      have h3 := (hfar z (wsq_ne h0) i c hc).2
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h3))
    have e : (fun t : ℝ => wpot A.mol (z 0 + t • v (z 0)) (z 1) (spec z))
        = fun t : ℝ => zp A.mol A.E (z + t • d) - (D69N.coulomb A.mol n (spec z) - A.E) := by
      funext t
      have e1 : (z + t • d) 0 = z 0 + t • v (z 0) := by simp [hd]
      have e2 : (z + t • d) 1 = z 1 := by simp [hd]
      have e3 : spec (z + t • d) = spec z := by
        funext a; simp [spec, hd, Fin.succ_ne_zero]
      unfold zp zpot
      rw [e1, e2, e3]
      ring
    rw [e, (hder.sub_const _).deriv]
    simp only [hf, Dc, hlam, hcoord]
  rw [Finset.sum_congr rfl fun l _ => h2 l]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

end Results.Wall.PD
