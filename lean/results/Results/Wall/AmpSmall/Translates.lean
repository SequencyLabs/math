import Results.Wall.AmpSmall.Basic
import Results.Wall.AmpSmall.Vector

/-! The eight translates of a pair of orbitals. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.AmpSmallAux

/-- Lemma 12.1 for unit orthogonal orbitals, given slow variation and small cross terms. -/
lemma core_bound {ρ C r₂ c₃ : ℝ} {𝒦 : Type} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (L : LimAmp ρ C r₂ c₃ 𝒦) (hr : 0 < r₂) (hr1 : r₂ ≤ ρ / 8) {m : ℕ}
    (z : E3) (hzn : ‖z‖ < 27 / 10 * ρ) (h : ℝ) (h0 : 0 < h) (sρ : h ≤ ρ / 4) (σ : ℝ)
    (hσ32 : h ≤ σ / 32)
    (hslow : ∀ Φ : ℂ → 𝒦, DifferentiableOn ℂ Φ (Metric.ball 0 r₂) →
      (∀ t ∈ Metric.ball (0 : ℂ) r₂, ‖Φ t‖ ≤ C) → h ^ (m - 1) ≤ ‖Φ 0‖ →
        ∃ t : Fin 8 → ℝ, (∀ i, |t i| ≤ r₂ / 4) ∧ (∀ i j, i ≠ j → 2 * σ ≤ |t i - t j|) ∧
          ‖Φ 0‖ ≤ ‖Φ (t 0)‖ ∧ ∀ i, ‖Φ (t i) - Φ (t 0)‖ ≤ ‖Φ (t 0)‖ / 100)
    (hcross : ∀ (c : E3) (f g : Orbital), ‖c‖ ≤ 3 * ρ → SuppIn (Metric.ball c h) f →
      SuppIn (win ρ 0 \ Metric.ball c σ) g → PolyOrth m f → ‖f‖ = 1 → ‖g‖ = 1 →
        ‖L.U f g‖ ≤ h ^ (m - 1) / 100)
    (f g : Orbital) (nf : ‖f‖ = 1) (ng : ‖g‖ = 1) (fg : (inner ℂ f g : ℂ) = 0)
    (bf : SuppIn (Metric.ball z h) f) (bg : SuppIn (Metric.ball z h) g)
    (horth : PolyOrth m f) : ‖L.U f g‖ ≤ h ^ (m - 1) := by
  by_contra hbig
  rw [not_le] at hbig
  set e : E3 := EuclideanSpace.single 0 1 with he
  have ne : ‖e‖ = 1 := by simp [he]
  have hball : Metric.ball z h ⊆ Metric.ball z (ρ / 4) := Metric.ball_subset_ball sρ
  obtain ⟨Φ, hΦd, hΦb, hΦ⟩ := L.both z e f g (by linarith) ne (suppIn_mono hball bf)
    (suppIn_mono hball bg)
  have Φ0 : Φ 0 = L.U f g := by
    have := hΦ 0 (by simpa using hr)
    rwa [Complex.ofReal_zero, zero_smul, shift_zero, shift_zero] at this
  obtain ⟨t, ht, hsep, hmax, hnear⟩ := hslow Φ hΦd
    (fun s hs => by simpa [nf, ng] using hΦb s hs) (by rw [Φ0]; exact hbig.le)
  obtain ⟨v, hv⟩ : ∃ v : 𝒦, v = Φ (t 0) := ⟨_, rfl⟩
  rw [← hv] at hmax
  have hnear' : ∀ i, ‖Φ (t i) - v‖ ≤ ‖v‖ / 100 := fun i => hv ▸ hnear i
  have hbv : h ^ (m - 1) ≤ ‖v‖ := by
    rw [← Φ0] at hbig
    exact hbig.le.trans hmax
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (pow_pos h0 _) hbv
  set c : Fin 8 → E3 := fun i => z + t i • e with hc'
  set F : Fin 8 → Orbital := fun i => shiftOrb (t i • e) f with hF
  set G : Fin 8 → Orbital := fun i => shiftOrb (t i • e) g with hG
  have htρ : ∀ i, |t i| ≤ ρ / 32 := fun i => (ht i).trans (by linarith)
  have hc3 : ∀ i, ‖c i‖ ≤ 3 * ρ := fun i => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ne, mul_one, Real.norm_eq_abs]
    have := htρ i
    linarith
  have hcd : ∀ i l, i ≠ l → 2 * σ ≤ dist (c i) (c l) := fun i l hil => by
    have h1 : dist (c i) (c l) = |t i - t l| := by
      rw [dist_eq_norm, hc']
      simp only [add_sub_add_left_eq_sub]
      rw [← sub_smul, norm_smul, ne, mul_one, Real.norm_eq_abs]
    rw [h1]
    exact hsep i l hil
  have sF : ∀ i, SuppIn (Metric.ball (c i) h) (F i) := fun i => suppIn_shift bf _
  have sG : ∀ i, SuppIn (Metric.ball (c i) h) (G i) := fun i => suppIn_shift bg _
  have hwin : ∀ i, Metric.ball (c i) h ⊆ win ρ 0 := fun i => by
    refine Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    have := hc3 i
    linarith
  have hdis : ∀ i l, i ≠ l → Disjoint (Metric.ball (c i) h) (Metric.ball (c l) h) :=
    fun i l hil => Metric.ball_disjoint_ball (by have := hcd i l hil; linarith)
  have hon : Orthonormal ℂ (Sum.elim F G) := by
    refine ⟨?_, ?_⟩
    · rintro (i | i)
      · exact (norm_shift _ _).trans nf
      · exact (norm_shift _ _).trans ng
    · rintro (i | i) (l | l) hil
      · have h' : i ≠ l := fun h => hil (by rw [h])
        exact inner_disjoint (hdis i l h') (sF i) (sF l)
      · by_cases h' : i = l
        · subst h'
          exact (inner_shift _ _ _).trans fg
        · exact inner_disjoint (hdis i l h') (sF i) (sG l)
      · by_cases h' : i = l
        · subst h'
          exact (inner_shift _ _ _).trans (inner_eq_zero_symm.1 fg)
        · exact inner_disjoint (hdis i l h') (sG i) (sF l)
      · have h' : i ≠ l := fun h => hil (by rw [h])
        exact inner_disjoint (hdis i l h') (sG i) (sG l)
  have hUt : ∀ i, Φ (t i) = L.U (F i) (G i) := fun i =>
    hΦ (t i) (lt_of_le_of_lt (ht i) (by linarith))
  have hcross : ∀ i l, i ≠ l → ‖L.U (F i) (G l)‖ ≤ ‖v‖ / 100 := fun i l hil => by
    have sGl : SuppIn (win ρ 0 \ Metric.ball (c i) σ) (G l) := by
      refine suppIn_mono (Set.subset_sdiff.2 ⟨hwin l, ?_⟩) (sG l)
      refine Metric.ball_disjoint_ball ?_
      have := hcd l i (Ne.symm hil)
      linarith
    exact hcross (c i) (F i) (G l) (hc3 i) (sF i) sGl (polyOrth_shift horth _)
      ((norm_shift _ _).trans nf) ((norm_shift _ _).trans ng) |>.trans (by gcongr)
  refine no_vector (fun i l => L.U (F i) (G l)) v hv0 (fun i => ?_) (fun i => ?_) hcross
    (L.nofilter F G hon (fun i => suppIn_mono (hwin i) (sF i))
      (fun i => suppIn_mono (hwin i) (sG i)))
  · rw [← hUt]
    exact hnear' i
  · rw [← hUt]
    have h1 := norm_le_norm_add_norm_sub' (Φ (t i)) v
    have h2 := hnear' i
    linarith

end Results.Wall.AmpSmallAux
