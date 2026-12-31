import Results.Wall.PairDeriv.Terms

/-! Positivity of the shifted form and the derivative bound for the pair system. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.PD

variable {r n : ℕ} {ρ R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- Where `|w_l|² ≠ 0`, also `|w|² ≠ 0`. -/
theorem wsq_ne {w : ZState r n} {l : Lab r n} {z : Pos (n + 2)} (h : w.w l z ≠ 0) :
    wsq w z ≠ 0 := by
  refine ne_of_gt (lt_of_lt_of_le (show 0 < ‖w.w l z‖ ^ 2 by positivity) ?_)
  exact Finset.single_le_sum (f := fun l => ‖w.w l z‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ l)

section Fam

variable {ι : Type} [Fintype ι] {k : ι → ℝ} {A : ι → Pos (n + 2) → E3}
  {lam : ι → Pos (n + 2) → ℝ} {w : ZState r n} {s : ℝ}

/-- The change of the kernels is integrable against each component. -/
theorem int_Fc_wl (g : Good volume A lam (wsq w) s) (hs : 0 < s) {τ : E3}
    (hτ : τ ∈ Metric.ball (0 : E3) s) (l : Lab r n) :
    Integrable fun z => Fc k A lam z τ * ‖w.w l z‖ ^ 2 := by
  have hm : Measurable fun z => Fc k A lam z τ := by
    unfold Fc
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul (Measurable.sub ?_ ?_) _
    · exact measurable_cou.comp ((g.A_meas i).add ((g.lam_meas i).smul_const τ))
    · exact measurable_cou.comp (g.A_meas i)
  refine int_wl_of (g := fun z => s * Gc k A lam s z) hm.aestronglyMeasurable ?_
    (fun z h0 => ?_) l
  · simp only [mul_assoc]
    exact (g.int_G k).const_mul s
  have h1 := Fc_lip (k := k) hs (g.small z h0) hτ (Metric.mem_ball_self hs)
  rw [Fc_zero, sub_zero, sub_zero] at h1
  rw [mul_comm s]
  exact h1.trans (mul_le_mul_of_nonneg_left (le_of_lt (by simpa using hτ)) (Gc_nonneg hs))

/-- A shifted form is nonnegative. -/
theorem pos_of_shift (A' : PairSys ρ R C₁ K₀ ε u) (hK : 0 < K₀) {T T' : E3 → E3}
    (hT : Measurable T) (hT' : Measurable T') (g : Good volume A lam (wsq w) s) (hs : 0 < s)
    {τ : E3} (hτ : τ ∈ Metric.ball (0 : E3) s)
    (heq : ∀ z, wsq w z ≠ 0 → zpot A'.mol A'.E (T' (z 0)) (z 1) (spec z)
      = zpot A'.mol A'.E (T (z 0)) (z 1) (spec z) + Fc k A lam z τ)
    (hsupp : ∀ l z, w.w l z ≠ 0 → ‖T' (z 0)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ) :
    0 ≤ A'.q T w + ∫ z, Fc k A lam z τ * wsq w z := by
  rw [← q_shift A' hT w (fun z => Fc k A lam z τ) (fun l => int_Fc_wl g hs hτ l) heq]
  exact q_nonneg A' hK hT' w hsupp

end Fam

/-- Three good families whose derivatives add up to `f`. -/
theorem sum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r n : ℕ) (ι : Type) [Fintype ι] (k : ι → ℝ)
    (A : ι → Pos (n + 2) → E3) (lam : Fin 3 → ι → Pos (n + 2) → ℝ) (w : ZState r n) (s H : ℝ)
    (f : Pos (n + 2) → ℝ), 0 < s → Measurable f →
    (∀ c, Good volume A (lam c) (wsq w) s) →
    (∀ c, ∀ τ ∈ Metric.ball (0 : E3) s, 0 ≤ H + ∫ z, Fc k A (lam c) z τ * wsq w z) →
    (∀ z, wsq w z ≠ 0 → f z = ∑ c, Dc k A (lam c) (EuclideanSpace.single c 1) z) →
      |∑ l, ∫ z, f z * ‖w.w l z‖ ^ 2| ≤ 3 * (C / s * H) := by
  obtain ⟨C, hC, h⟩ := deriv_bound
  refine ⟨C, hC, fun r n ι _ k A lam w s H f hs hf g hpos hfe => ?_⟩
  set D : Fin 3 → Pos (n + 2) → ℝ := fun c z => Dc k A (lam c) (EuclideanSpace.single c 1) z
    with hD
  have he : ∀ c : Fin 3, ‖EuclideanSpace.single c (1 : ℝ)‖ = 1 := by simp
  have hi : ∀ c, Integrable fun z => D c z * wsq w z := fun c => ((g c).deriv k hs (he c)).1
  have hsum : Integrable fun z => (∑ c, D c z) * wsq w z := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun c _ => hi c
  have hfl : ∀ l, Integrable fun z => f z * ‖w.w l z‖ ^ 2 := by
    intro l
    refine int_wl_of (g := fun z => |∑ c, D c z|) hf.aestronglyMeasurable ?_
      (fun z h0 => by rw [hfe z h0]) l
    refine hsum.abs.congr (ae_of_all _ fun z => ?_)
    simp only [abs_mul, abs_of_nonneg (wsq_nonneg w z)]
  have h1 : ∑ l, ∫ z, f z * ‖w.w l z‖ ^ 2 = ∑ c, ∫ z, D c z * wsq w z := by
    rw [sum_int_wl w f hfl, ← integral_finsetSum _ fun c _ => hi c]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rcases eq_or_ne (wsq w z) 0 with h0 | h0
    · simp [h0]
    rw [hfe z h0, Finset.sum_mul]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ c ∈ (Finset.univ : Finset (Fin 3)), |∫ z, D c z * wsq w z| ≤ C / s * H :=
    fun c _ => h _ _ volume k A (lam c) (wsq w) s H hs (g c) (hpos c) _ (he c)
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Geometry of the arguments -/

/-- The sign has modulus one. -/
theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- The centre of one electron of the pair. -/
theorem norm_ctr (c x : E3) (b : Bool) : ‖c + (sg b / 2) • x‖ ≤ ‖c‖ + ‖x‖ / 2 := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_sg, abs_two]
  ring

/-- Distance from a pair electron to a spectator. -/
theorem dist_pair_spec {mol : Molecule} {z : Pos (n + 2)} (p : Fin n × Bool) {δ Y : ℝ}
    (hy : Y ≤ ‖spec z p.1‖) (h : ‖z 1‖ + ‖z 0‖ / 2 + δ ≤ Y) : δ ≤ ‖arg mol (.inl p) z‖ := by
  have e : arg mol (.inl p) z = (z 1 + (sg p.2 / 2) • z 0) - spec z p.1 := by
    simp [arg, lin, off, spec]
  have h1 := norm_ctr (z 1) (z 0) p.2
  have h2 := norm_sub_norm_le (spec z p.1) (z 1 + (sg p.2 / 2) • z 0)
  rw [norm_sub_rev] at h2
  rw [e]
  linarith

/-- Distance from a pair electron to a nucleus. -/
theorem dist_pair_nuc {mol : Molecule} {z : Pos (n + 2)} (p : Fin mol.M × Bool) {δ Y : ℝ}
    (hy : Y ≤ ‖mol.pos p.1‖) (h : ‖z 1‖ + ‖z 0‖ / 2 + δ ≤ Y) :
    δ ≤ ‖arg mol (n := n) (.inr (.inl p)) z‖ := by
  have e : arg mol (n := n) (.inr (.inl p)) z = (z 1 + (sg p.2 / 2) • z 0) - mol.pos p.1 := by
    simp [arg, lin, off, sub_eq_add_neg]
  have h1 := norm_ctr (z 1) (z 0) p.2
  have h2 := norm_sub_norm_le (mol.pos p.1) (z 1 + (sg p.2 / 2) • z 0)
  rw [norm_sub_rev] at h2
  rw [e]
  linarith

end Results.Wall.PD
