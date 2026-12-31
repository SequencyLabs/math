import Results.Wall.MakePair.Positive

/-! Package A39: the positivity (7.3) for a `ZState`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State L2Spin AntisymL2 coulomb energy)

noncomputable section

namespace Results.Wall.MakePairAux

variable {n r : ℕ}

/-- (7.3): the form of a `ZState` supported in `|T x| ≤ 2ρ`, `|c| ≤ 3ρ` bounds its norm. -/
theorem positivity (mol : Molecule) (E γ c C' ρ Rad K : ℝ) (hρ : 0 ≤ ρ) (_hc : 0 < c)
    (hK4 : 4 ≤ K) (hKc : 2 ≤ K * c)
    (B : Sec n →L[ℂ] Sec n) (𝔇 : ZL r n →L[ℂ] ZL r n)
    (hpp : ∀ x₁ x₂ : E3, ‖x₁‖ ≤ 4 * ρ → ‖x₂‖ ≤ 4 * ρ → ∀ Φ : H1State n,
      c * (kinOn (Metric.ball 0 Rad) Φ + avg (fun y => cnt (Metric.ball 0 Rad) y ^ 2) Φ.ψ
          + Φ.normSq)
        ≤ energy (1 / 2) 1 mol Φ + (inner ℂ Φ.toL2 (((γ : ℂ) • B) Φ.toL2) : ℂ).re
          + avg (fun y => ∑ i, (cou (x₁ - y i) + cou (x₂ - y i))) Φ.ψ
          - (npot cou mol x₁ + npot cou mol x₂) * Φ.normSq - E * Φ.normSq + C' * Φ.normSq)
    (hlift : ∀ a : ZL r n, TailAnti (fun l => (a l : Pos (n + 2) → ℂ)) →
      ∀ (i : Fin r) (σ₁ σ₂ : Fin 2), ∀ᵐ p : E3 × E3, ∃ b : Sec n,
        (∀ s, ∀ᵐ y, wf b s y
          = a (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y))) ∧
        ∀ s, ∀ᵐ y, 𝔇 a (i, Fin.cons σ₁ (Fin.cons σ₂ s)) (Fin.cons p.1 (Fin.cons p.2 y))
          = (γ : ℂ) * wf (B b) s y)
    (T : E3 → E3) (w : ZState r n)
    (hsupp : ∀ l z, w.w l z ≠ 0 → ‖T (z 0)‖ ≤ 2 * ρ ∧ ‖z 1‖ ≤ 3 * ρ)
    (hint : ∀ l, Integrable fun z => zpot mol E (T (z 0)) (z 1) (spec z) * ‖w.w l z‖ ^ 2) :
    w.nrm Rad ≤ K * w.q 𝔇 fun z => zpot mol E (T (z 0)) (z 1) (spec z) + C' := by
  set D : Set E3 := Metric.ball 0 Rad with hD
  have hDm : MeasurableSet D := measurableSet_ball
  set a : ZL r n := w.toZL with ha
  have hae : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] w.w l := fun l => (w.w_memLp l).coeFn_toLp
  -- the integrands
  have hspec : ∀ j : Fin n, Measurable fun z : Pos (n + 2) =>
      D.indicator (fun _ => (1 : ℝ)) (spec z j) := fun j =>
    (measurable_const.indicator hDm).comp (measurable_pi_apply j.succ.succ)
  have hind : ∀ y : E3, |D.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
    intro y
    by_cases h : y ∈ D <;> simp [h]
  have hcm : Measurable fun z : Pos (n + 2) => cnt D (spec z) ^ 2 := by
    refine ((measurable_cnt hDm).comp ?_).pow_const 2
    exact measurable_pi_iff.2 fun j : Fin n => measurable_pi_apply (j.succ.succ : Fin (n + 2))
  have hcb : ∀ z : Pos (n + 2), |cnt D (spec z) ^ 2| ≤ (n : ℝ) ^ 2 := by
    intro z
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (cnt_nonneg _ _) (cnt_le _ _) 2
  have iT : ∀ (j : Fin n) (b : Fin 3) (l : Lab r n), Integrable fun z =>
      D.indicator (fun _ => (1 : ℝ)) (spec z j) * ‖w.g j.succ b l z‖ ^ 2 := fun j b l =>
    integrable_bdd_sq (hspec j) (fun z => hind _) (w.g_memLp _ _ _)
  have iC : ∀ l, Integrable fun z => cnt D (spec z) ^ 2 * ‖w.w l z‖ ^ 2 := fun l =>
    integrable_bdd_sq hcm hcb (w.w_memLp l)
  have iN : ∀ l, Integrable fun z => ‖w.w l z‖ ^ 2 := fun l => integrable_sq (w.w_memLp l)
  have iG : ∀ j b l, Integrable fun z => ‖w.g j b l z‖ ^ 2 := fun j b l =>
    integrable_sq (w.g_memLp j b l)
  have iV : ∀ l, Integrable fun z =>
      (zpot mol E (T (z 0)) (z 1) (spec z) + C') * ‖w.w l z‖ ^ 2 := by
    intro l
    simp only [add_mul]
    exact (hint l).add ((iN l).const_mul _)
  have iOc : ∀ l, Integrable fun z => conj (w.w l z) * (𝔇 a l : Pos (n + 2) → ℂ) z := fun l =>
    integrable_conj_mul (w.w_memLp l) (Lp.memLp _)
  have iO : ∀ l, Integrable fun z => (conj (w.w l z) * (𝔇 a l : Pos (n + 2) → ℂ) z).re :=
    fun l => (iOc l).re
  set Lft : Lab r n → Pos (n + 2) → ℝ := fun l z =>
    c * ((∑ j : Fin n, ∑ b, D.indicator (fun _ => (1 : ℝ)) (spec z j) * ‖w.g j.succ b l z‖ ^ 2)
      + cnt D (spec z) ^ 2 * ‖w.w l z‖ ^ 2 + ‖w.w l z‖ ^ 2) with hLft
  set Rgt : Lab r n → Pos (n + 2) → ℝ := fun l z =>
    1 / 2 * (∑ j : Fin n, ∑ b, ‖w.g j.succ b l z‖ ^ 2)
      + (zpot mol E (T (z 0)) (z 1) (spec z) + C') * ‖w.w l z‖ ^ 2
      + (conj (w.w l z) * (𝔇 a l : Pos (n + 2) → ℂ) z).re with hRgt
  have iTs : ∀ l, Integrable fun z => ∑ j : Fin n, ∑ b,
      D.indicator (fun _ => (1 : ℝ)) (spec z j) * ‖w.g j.succ b l z‖ ^ 2 := fun l =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => iT j b l
  have iYs : ∀ l, Integrable fun z => ∑ j : Fin n, ∑ b, ‖w.g j.succ b l z‖ ^ 2 := fun l =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => iG _ b l
  have iL : ∀ l, Integrable (Lft l) := fun l => (((iTs l).add (iC l)).add (iN l)).const_mul c
  have iR : ∀ l, Integrable (Rgt l) := fun l =>
    (((iYs l).const_mul _).add (iV l)).add (iO l)
  -- the slice inequality, integrated
  have main : ∑ l, ∫ z, Lft l z ≤ ∑ l, ∫ z, Rgt l z := by
    rw [sum_lab fun l => ∫ z, Lft l z, sum_lab fun l => ∫ z, Rgt l z]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ₁ _ =>
      Finset.sum_le_sum fun σ₂ _ => ?_
    refine integrate_le _ _ (fun s => iL _) (fun s => iR _) ?_
    set lab : Spin n → Lab r n := fun s => (i, Fin.cons σ₁ (Fin.cons σ₂ s)) with hlab
    have F1 : ∀ᵐ p : E3 × E3, ∀ s, ∀ᵐ y : Pos n,
        (a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y))
          = w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)) :=
      ae_all_iff.2 fun s => ae_cons2 (n := n)
        (Q := fun z => (a (lab s) : Pos (n + 2) → ℂ) z = w.w (lab s) z) (hae (lab s))
    have F3 : ∀ᵐ p : E3 × E3, ∀ s,
        (∀ (j : Fin n) (b : Fin 3), Integrable fun y : Pos n => D.indicator (fun _ => (1 : ℝ)) (y j)
          * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2) ∧
        (∀ (j : Fin n) (b : Fin 3), Integrable fun y : Pos n =>
          ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2) ∧
        (Integrable fun y : Pos n =>
          cnt D y ^ 2 * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2) ∧
        (Integrable fun y : Pos n => ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2) ∧
        (Integrable fun y : Pos n => (zpot mol E (T p.1) p.2 y + C')
          * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2) ∧
        (Integrable fun y : Pos n => conj (w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)))
          * (𝔇 a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y))) := by
      refine ae_all_iff.2 fun s => ?_
      have g1 : ∀ᵐ p : E3 × E3, ∀ (j : Fin n) (b : Fin 3), Integrable fun y : Pos n =>
          D.indicator (fun _ => (1 : ℝ)) (y j)
            * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 :=
        ae_all_iff.2 fun j => ae_all_iff.2 fun b => (fubini2 (iT j b (lab s))).1
      have g2 : ∀ᵐ p : E3 × E3, ∀ (j : Fin n) (b : Fin 3), Integrable fun y : Pos n =>
          ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 :=
        ae_all_iff.2 fun j => ae_all_iff.2 fun b => (fubini2 (iG j.succ b (lab s))).1
      have g6 : ∀ᵐ p : E3 × E3, Integrable fun y : Pos n =>
          conj (w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)))
            * (𝔇 a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y)) := by
        have h : Integrable (fun q => (fun z => conj (w.w (lab s) z)
            * (𝔇 a (lab s) : Pos (n + 2) → ℂ) z) (e2 n q)) (volume.prod volume) :=
          (mp_e2 n).integrable_comp_of_integrable (iOc (lab s))
        exact h.prod_right_ae
      filter_upwards [g1, g2, (fubini2 (iC (lab s))).1, (fubini2 (iN (lab s))).1,
        (fubini2 (iV (lab s))).1, g6] with p h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    filter_upwards [ae_zslice w, hlift a (tailAnti_toZL w) i σ₁ σ₂, F1, F3] with
      p hΞ hb hF1 hF3
    obtain ⟨Ξ, hψ, hg⟩ := hΞ i σ₁ σ₂
    obtain ⟨b, hb1, hb2⟩ := hb
    have eb : b = Ξ.toL2 := by
      refine sec_ext_wf fun s => ?_
      filter_upwards [hb1 s, hψ s, hF1 s, Ξ.coeFn_toL2 s] with y h1 h2 h3 h4
      rw [h1, h3, ← h2]
      exact h4.symm
    have hz : ¬ (‖T p.1‖ ≤ 2 * ρ ∧ ‖p.2‖ ≤ 3 * ρ) → ∀ s, ∀ᵐ y, Ξ.ψ s y = 0 := by
      intro hn s
      filter_upwards [hψ s] with y hy
      rw [hy]
      by_contra h0
      exact hn (hsupp (lab s) (Fin.cons p.1 (Fin.cons p.2 y)) h0)
    have sl := slice_ineq mol E γ c C' ρ Rad hρ B hpp (T p.1) p.2 Ξ hz
    -- the slice as integrals of `w`
    have e1 : kinOn D Ξ = ∑ s, ∑ j : Fin n, ∑ b, ∫ y, D.indicator (fun _ => (1 : ℝ)) (y j)
        * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
      filter_upwards [hg j b s] with y hy
      rw [hy]
    have e2' : avg (fun y => cnt D y ^ 2) Ξ.ψ = ∑ s, ∫ y, cnt D y ^ 2
        * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
      filter_upwards [hψ s] with y hy
      rw [hy]
    have e3 : Ξ.normSq = ∑ s, ∫ y, ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
      filter_upwards [hψ s] with y hy
      rw [hy]
    have e4 : Ξ.kinetic = ∑ s, ∑ j : Fin n, ∑ b, ∫ y,
        ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
      filter_upwards [hg j b s] with y hy
      rw [hy]
    have e5 : ∑ s, ∫ y, (zpot mol E (T p.1) p.2 y + C') * ‖Ξ.ψ s y‖ ^ 2
        = ∑ s, ∫ y, (zpot mol E (T p.1) p.2 y + C')
          * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
      filter_upwards [hψ s] with y hy
      rw [hy]
    have e6 : (inner ℂ Ξ.toL2 (((γ : ℂ) • B) Ξ.toL2) : ℂ).re
        = ∑ s, ∫ y, (conj (w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)))
          * (𝔇 a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y))).re := by
      have h : (inner ℂ Ξ.toL2 (((γ : ℂ) • B) Ξ.toL2) : ℂ)
          = ∑ s, ∫ y, conj (w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)))
            * (𝔇 a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y)) := by
        rw [smul_apply, inner_smul_right, inner_wf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hb1 s, hb2 s, hF1 s] with y h1 h2 h3
        rw [← eb, h1, h3, h2]
        ring
      rw [h, Complex.re_sum]
      exact Finset.sum_congr rfl fun s _ => (integral_re (hF3 s).2.2.2.2.2).symm
    have eL : ∀ s, ∫ y, Lft (lab s) (Fin.cons p.1 (Fin.cons p.2 y))
        = c * ((∑ j : Fin n, ∑ b, ∫ y, D.indicator (fun _ => (1 : ℝ)) (y j)
            * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + (∫ y, cnt D y ^ 2 * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + ∫ y, ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2) := by
      intro s
      obtain ⟨h1, -, h3, h4, -, -⟩ := hF3 s
      have j1 : ∀ j, Integrable fun y : Pos n => ∑ b, D.indicator (fun _ => (1 : ℝ)) (y j)
          * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := fun j =>
        integrable_finsetSum _ fun b _ => h1 j b
      have j2 : Integrable fun y : Pos n => ∑ j : Fin n, ∑ b,
          D.indicator (fun _ => (1 : ℝ)) (y j)
            * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 :=
        integrable_finsetSum _ fun j _ => j1 j
      have j3 : Integrable fun y : Pos n => (∑ j : Fin n, ∑ b,
          D.indicator (fun _ => (1 : ℝ)) (y j)
            * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + cnt D y ^ 2 * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := j2.add h3
      change ∫ y : Pos n, c * ((∑ j : Fin n, ∑ b, D.indicator (fun _ => (1 : ℝ)) (y j)
            * ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + cnt D y ^ 2 * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2
          + ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2) = _
      rw [integral_const_mul, integral_add j3 h4, integral_add j2 h3,
        integral_finsetSum _ fun j _ => j1 j]
      refine congrArg (fun t => c * (t + _ + _)) ?_
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun b _ => h1 j b
    have eR : ∀ s, ∫ y, Rgt (lab s) (Fin.cons p.1 (Fin.cons p.2 y))
        = 1 / 2 * (∑ j : Fin n, ∑ b, ∫ y,
            ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + (∫ y, (zpot mol E (T p.1) p.2 y + C')
              * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + ∫ y, (conj (w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)))
              * (𝔇 a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y))).re := by
      intro s
      obtain ⟨-, h2, -, -, h5, h6⟩ := hF3 s
      have j1 : ∀ j : Fin n, Integrable fun y : Pos n => ∑ b,
          ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := fun j =>
        integrable_finsetSum _ fun b _ => h2 j b
      have j2 : Integrable fun y : Pos n => 1 / 2 * ∑ j : Fin n, ∑ b,
          ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 :=
        (integrable_finsetSum _ fun j _ => j1 j).const_mul _
      have j3 : Integrable fun y : Pos n => 1 / 2 * (∑ j : Fin n, ∑ b,
            ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + (zpot mol E (T p.1) p.2 y + C')
            * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2 := j2.add h5
      have j4 : Integrable fun y : Pos n =>
          (conj (w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)))
            * (𝔇 a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y))).re := h6.re
      change ∫ y : Pos n, (1 / 2 * (∑ j : Fin n, ∑ b,
            ‖w.g j.succ b (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2)
          + (zpot mol E (T p.1) p.2 y + C')
            * ‖w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y))‖ ^ 2
          + (conj (w.w (lab s) (Fin.cons p.1 (Fin.cons p.2 y)))
              * (𝔇 a (lab s) : Pos (n + 2) → ℂ) (Fin.cons p.1 (Fin.cons p.2 y))).re) = _
      rw [integral_add j3 j4, integral_add j2 h5, integral_const_mul,
        integral_finsetSum _ fun j _ => j1 j]
      refine congrArg (fun t => 1 / 2 * t + _ + _) ?_
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun b _ => h2 j b
    change ∑ s, ∫ y, Lft (lab s) (Fin.cons p.1 (Fin.cons p.2 y))
      ≤ ∑ s, ∫ y, Rgt (lab s) (Fin.cons p.1 (Fin.cons p.2 y))
    rw [e1, e2', e3, e4, e5, e6] at sl
    simp only [eL, eR, ← Finset.mul_sum, Finset.sum_add_distrib]
    exact sl
  -- the three expressions
  set G0 : Lab r n → ℝ := fun l => ∑ b, ∫ z, ‖w.g 0 b l z‖ ^ 2 with hG0
  set Tk : Lab r n → ℝ := fun l => ∑ j : Fin n, ∑ b, ∫ z,
    D.indicator (fun _ => (1 : ℝ)) (spec z j) * ‖w.g j.succ b l z‖ ^ 2 with hTk
  set Y : Lab r n → ℝ := fun l => ∑ j : Fin n, ∑ b, ∫ z, ‖w.g j.succ b l z‖ ^ 2 with hY
  set C2 : Lab r n → ℝ := fun l => ∫ z, cnt D (spec z) ^ 2 * ‖w.w l z‖ ^ 2 with hC2
  set N : Lab r n → ℝ := fun l => ∫ z, ‖w.w l z‖ ^ 2 with hN
  set V : Lab r n → ℝ := fun l => ∫ z,
    (zpot mol E (T (z 0)) (z 1) (spec z) + C') * ‖w.w l z‖ ^ 2 with hV
  set O : Lab r n → ℝ := fun l => ∫ z, (conj (w.w l z) * (𝔇 a l : Pos (n + 2) → ℂ) z).re with hO
  have eL : ∀ l, ∫ z, Lft l z = c * (Tk l + C2 l + N l) := by
    intro l
    have j3 : Integrable fun z => (∑ j : Fin n, ∑ b,
        D.indicator (fun _ => (1 : ℝ)) (spec z j) * ‖w.g j.succ b l z‖ ^ 2)
        + cnt D (spec z) ^ 2 * ‖w.w l z‖ ^ 2 := (iTs l).add (iC l)
    simp only [hLft]
    rw [integral_const_mul, integral_add j3 (iN l), integral_add (iTs l) (iC l),
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => iT j b l]
    refine congrArg (fun t => c * (t + _ + _)) ?_
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun b _ => iT j b l
  have eR : ∀ l, ∫ z, Rgt l z = 1 / 2 * Y l + V l + O l := by
    intro l
    have j2 : Integrable fun z => 1 / 2 * ∑ j : Fin n, ∑ b, ‖w.g j.succ b l z‖ ^ 2 :=
      (iYs l).const_mul _
    have j3 : Integrable fun z => 1 / 2 * (∑ j : Fin n, ∑ b, ‖w.g j.succ b l z‖ ^ 2)
        + (zpot mol E (T (z 0)) (z 1) (spec z) + C') * ‖w.w l z‖ ^ 2 := j2.add (iV l)
    simp only [hRgt]
    rw [integral_add j3 (iO l), integral_add j2 (iV l), integral_const_mul,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => iG _ b l]
    refine congrArg (fun t => 1 / 2 * t + _ + _) ?_
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun b _ => iG _ b l
  have ekin : w.kin = ∑ l, (1 / 4 * G0 l + 1 / 2 * Y l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hG0, hY, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    exact Finset.sum_comm
  have eop : (inner ℂ a (𝔇 a) : ℂ).re = ∑ l, O l := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h : (inner ℂ (a l) (𝔇 a l) : ℂ)
        = ∫ z, conj (w.w l z) * (𝔇 a l : Pos (n + 2) → ℂ) z := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae l] with z hz
      rw [RCLike.inner_apply, hz]
      exact mul_comm _ _
    rw [h]
    exact (integral_re (iOc l)).symm
  have eq : w.q 𝔇 (fun z => zpot mol E (T (z 0)) (z 1) (spec z) + C')
      = (∑ l, 1 / 4 * G0 l) + ∑ l, (1 / 2 * Y l + V l + O l) := by
    unfold ZState.q
    rw [ekin, ← ha, eop]
    change (∑ l, (1 / 4 * G0 l + 1 / 2 * Y l)) + (∑ l, V l) + ∑ l, O l = _
    simp only [Finset.sum_add_distrib]
    ring
  have enrm : w.nrm Rad ≤ ∑ l, (G0 l + Tk l + 2 * C2 l + 2 * N l) := by
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : (∑ b, ((∫ z, ‖w.g 0 b l z‖ ^ 2) + ∑ j : Fin n,
        ∫ z, D.indicator (fun _ => (1 : ℝ)) (spec z j) * ‖w.g j.succ b l z‖ ^ 2))
        = G0 l + Tk l := by
      rw [Finset.sum_add_distrib]
      exact congrArg _ Finset.sum_comm
    have h2 : ∫ z, nn Rad z ^ 2 * ‖w.w l z‖ ^ 2 ≤ 2 * C2 l + 2 * N l := by
      have j1 : Integrable fun z => 2 * (cnt D (spec z) ^ 2 * ‖w.w l z‖ ^ 2) := (iC l).const_mul 2
      have j2 : Integrable fun z => 2 * ‖w.w l z‖ ^ 2 := (iN l).const_mul 2
      have j3 : Integrable fun z => 2 * (cnt D (spec z) ^ 2 * ‖w.w l z‖ ^ 2)
          + 2 * ‖w.w l z‖ ^ 2 := j1.add j2
      have e : 2 * C2 l + 2 * N l
          = ∫ z, (2 * (cnt D (spec z) ^ 2 * ‖w.w l z‖ ^ 2) + 2 * ‖w.w l z‖ ^ 2) := by
        rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
      rw [e]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) j3
        (Eventually.of_forall fun z => ?_)
      have h : nn Rad z = 1 + cnt D (spec z) := rfl
      simp only [h]
      nlinarith [mul_nonneg (sq_nonneg (cnt D (spec z) - 1)) (sq_nonneg ‖w.w l z‖)]
    change (∑ b, ((∫ z, ‖w.g 0 b l z‖ ^ 2) + ∑ j : Fin n,
        ∫ z, D.indicator (fun _ => (1 : ℝ)) (spec z j) * ‖w.g j.succ b l z‖ ^ 2))
        + (∫ z, nn Rad z ^ 2 * ‖w.w l z‖ ^ 2) ≤ _
    rw [h1]
    linarith
  have nG : ∀ l, 0 ≤ G0 l := fun l =>
    Finset.sum_nonneg fun b _ => integral_nonneg fun z => sq_nonneg _
  have nS : ∀ l, 0 ≤ Tk l + C2 l + N l := by
    intro l
    have h1 : 0 ≤ Tk l := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
      integral_nonneg fun z => mul_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    have h2 : 0 ≤ C2 l := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h3 : 0 ≤ N l := integral_nonneg fun z => sq_nonneg _
    positivity
  simp only [eL, eR] at main
  refine enrm.trans ?_
  rw [eq]
  have step : ∑ l, (G0 l + Tk l + 2 * C2 l + 2 * N l)
      ≤ K * ((∑ l, 1 / 4 * G0 l) + ∑ l, c * (Tk l + C2 l + N l)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : G0 l ≤ K * (1 / 4 * G0 l) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hK4) (nG l)]
    have h2 : 2 * (Tk l + C2 l + N l) ≤ K * (c * (Tk l + C2 l + N l)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hKc) (nS l)]
    have h3 : 0 ≤ Tk l := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
      integral_nonneg fun z => mul_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    linarith
  refine step.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  linarith

end Results.Wall.MakePairAux
