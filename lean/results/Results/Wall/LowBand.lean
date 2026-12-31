import Results.Wall.Defs
import Results.Wall.TwoSided
import Results.Wall.Filters
import Results.Wall.LowBand.Abstract

/-! Package A18: the low band has large `M` (PROOF-2, Lemma 14.1, without spectral projections
of `M`). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

/-- The inequality (4.4) for given windows and weights. -/
def PairBound {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3) (w : Fin m → Fin k → ℝ)
    (γ a : ℝ) (N : ℕ) (mol : Molecule) : Prop :=
  ∀ Φ : H1State N, γ * a * N * Φ.normSq
    ≤ energy (1 / 2) 1 mol Φ - E_hartree N mol * Φ.normSq
      + γ * (inner ℂ Φ.toL2 (siteOp T p w N Φ.toL2) : ℂ).re

namespace LowBandAux

/-- The energy form, with first argument in the domain of `H`, is the inner product with `H f`. -/
theorem energyForm_dom {N : ℕ} {mol : Molecule} {f : AntisymL2 N}
    (hf : f ∈ (hamiltonian N mol).domain) {Φ : H1State N} (hΦ : Φ.toL2 = f) (Ψ : H1State N) :
    energyForm (1 / 2) 1 N mol Φ.toForm Ψ.toForm
      = inner ℂ (hamiltonian N mol ⟨f, hf⟩) Ψ.toL2 := by
  have hT := (hamiltonian_spec N mol).isFormOperator one_half_pos zero_le_one
  obtain ⟨u, hu, hu'⟩ := hT.exists_rep ⟨f, hf⟩
  have e : u = Φ.toForm := D69N.formIncl_injective N (by rw [hu, Φ.formIncl_toForm, hΦ])
  rw [← e, hu' Ψ.toForm, Ψ.formIncl_toForm]

end LowBandAux

open LowBandAux in
/-- The low band has large `M`: `e^{-tM}` is exponentially small on the low-energy space. -/
theorem low_band (c : Cls) {ρ : ℝ} {k : ℕ} (T : Fin k → Test ρ) {C₀ γ a : ℝ} (hC : 0 < C₀)
    (hγ : 0 < γ) (ha : 0 < a) : ∃ t₀ > 0, ∃ b > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ (N : ℕ) (mol : Molecule), 1 ≤ N → c.Mem N mol → ∀ (m : ℕ) (p : Fin m → E3),
        (m : ℝ) ≤ C₀ * N → (∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖) →
        (∀ j l, 10 * ρ ≤ ‖mol.pos l - p j‖) → ∀ w : Fin m → Fin k → ℝ, IsWeight w →
          PairBound T p w γ a N mol →
            ∀ f ∈ lowEnergySpace (hamiltonian N mol) (E_hartree N mol) (b * N),
              ‖expOp (-t) (siteOp T p w) N f‖ ^ 2
                ≤ 4 * C₀ / a * Real.exp (-(t * a * N)) * ‖f‖ ^ 2 := by
  obtain ⟨C, hC0, h2⟩ := two_sided c T
  have hga : 0 < γ * a := mul_pos hγ ha
  set t₀ : ℝ := min 1 (min (Real.sqrt (γ * a / (16 * C + 16))) (Real.sqrt (1 / (2 * C + 2))))
    with ht₀
  have ht₀pos : 0 < t₀ :=
    lt_min one_pos (lt_min (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)))
  refine ⟨t₀, ht₀pos, γ * a / 16, by positivity, ?_⟩
  intro t ht htt N mol hN hmol m p hm hp hpm w hw hpair
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht]
    exact htt.trans (min_le_left _ _)
  have hsq : ∀ x : ℝ, 0 ≤ x → t ≤ Real.sqrt x → t ^ 2 ≤ x := fun x hx h => by
    have := pow_le_pow_left₀ ht.le h 2
    rwa [Real.sq_sqrt hx] at this
  have hta : t ^ 2 ≤ γ * a / (16 * C + 16) :=
    hsq _ (by positivity) (htt.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htb : t ^ 2 ≤ 1 / (2 * C + 2) :=
    hsq _ (by positivity) (htt.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCa : C * t ^ 2 ≤ γ * a / 16 := by
    rw [le_div_iff₀ (by positivity)] at hta
    nlinarith [sq_nonneg t]
  have hCb : C * t ^ 2 ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at htb
    nlinarith [sq_nonneg t]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hMsa : IsSelfAdjoint (siteOp T p w N) := siteOp_sa T p w N
  have hMn : ‖siteOp T p w N‖ ≤ C₀ * N := (norm_siteOp_le T p hw N).trans hm
  have hΛ : 0 ≤ γ * a / 16 * N := by positivity
  set q : ℝ := 2 * C₀ * Real.exp (-(t * a * N)) / a with hq
  have hq0 : 0 ≤ q := by positivity
  have e2q : 4 * C₀ / a * Real.exp (-(t * a * N)) = 2 * q := by
    rw [hq]
    ring
  rw [e2q]
  refine sq_le_of_self_improve (ex (siteOp T p w N) (-t)) _ hq0 ?_
  intro Z hZ0 hZ f hf
  obtain ⟨hdom, hX⟩ := norm_hamiltonian_sub_le hΛ hf
  have hXmem := sub_mem_lowEnergySpace hf hdom
  obtain ⟨Φ, hΦ⟩ := (hamiltonian_spec N mol).domain_le f hdom
  -- `v = e^{-tM} f` is an `H¹` state
  obtain ⟨-, Ψ, -, hΨ, -⟩ := h2 N mol hmol m p hp hpm w hw Φ t ht1
  have hΨ' : Ψ.toL2 = ex (siteOp T p w N) (-t) f := by
    rw [hΨ, hΦ]
    rfl
  obtain ⟨Φp, Φm, hΦp, hΦm, hb⟩ := h2 N mol hmol m p hp hpm w hw Ψ t ht1
  have hΦp' : Φp.toL2 = f := by
    have e : Φp.toL2 = ex (siteOp T p w N) t (ex (siteOp T p w N) (-t) f) := by
      rw [hΦp, hΨ']
      rfl
    rw [e, ex_apply_ex hMsa, add_neg_cancel, ex_zero_apply]
  have hΦm' : Φm.toL2
      = ex (siteOp T p w N) (-t) (ex (siteOp T p w N) (-t) f) := by
    rw [hΦm, hΨ']
    rfl
  rw [energyForm_dom hdom hΦp', hΦm'] at hb
  have hpairΨ := hpair Ψ
  rw [hΨ'] at hpairΨ
  have hscal := re_inner_le hMsa (t := t) (A := a * N / 2) (B := C₀ * N) ht.le
    (by positivity) (by positivity) hMn f
  have eexp : -(2 * t * (a * N / 2)) = -(t * a * N) := by ring
  rw [eexp] at hscal
  have hnv : ‖ex (siteOp T p w N) (-t) f‖ ^ 2 = Ψ.normSq := by
    rw [← hΨ', Ψ.norm_toL2_sq]
  have hEsa := ex_sa hMsa (-t)
  have hZf := hZ f hf
  have hZX := hZ _ hXmem
  set E := ex (siteOp T p w N) (-t) with hE
  set v := E f with hv
  set e₀ := E_hartree N mol with he₀
  set Hf := hamiltonian N mol ⟨f, hdom⟩ with hHf
  -- the form at `(f, e^{-2tM} f)` minus `e₀ ‖v‖²` is `⟨e^{-tM} X f, v⟩`
  have hform : (inner ℂ Hf (E v) : ℂ).re - e₀ * Ψ.normSq
      ≤ γ * a / 16 * N * Z ^ 2 * ‖f‖ ^ 2 := by
    have h1 : (inner ℂ (E (Hf - (e₀ : ℂ) • f)) v : ℂ)
        = inner ℂ Hf (E v) - (e₀ : ℂ) * inner ℂ v v := by
      rw [map_sub, map_smul, inner_sub_left, inner_smul_left, Complex.conj_ofReal, ← hv,
        inner_sa hEsa]
    have h3 : (inner ℂ v v : ℂ).re = Ψ.normSq := by
      rw [← hnv]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) v
    have h4 : (inner ℂ (E (Hf - (e₀ : ℂ) • f)) v : ℂ).re
        ≤ γ * a / 16 * N * Z ^ 2 * ‖f‖ ^ 2 := by
      have h5 : ‖E (Hf - (e₀ : ℂ) • f)‖ ≤ Z * (γ * a / 16 * N * ‖f‖) :=
        hZX.trans (mul_le_mul_of_nonneg_left hX hZ0)
      calc (inner ℂ (E (Hf - (e₀ : ℂ) • f)) v : ℂ).re
          ≤ ‖E (Hf - (e₀ : ℂ) • f)‖ * ‖v‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (Z * (γ * a / 16 * N * ‖f‖)) * (Z * ‖f‖) :=
            mul_le_mul h5 hZf (norm_nonneg _)
              (mul_nonneg hZ0 (mul_nonneg hΛ (norm_nonneg _)))
        _ = γ * a / 16 * N * Z ^ 2 * ‖f‖ ^ 2 := by ring
    rwa [h1, Complex.sub_re, Complex.re_ofReal_mul, h3] at h4
  have hV : Ψ.normSq ≤ Z ^ 2 * ‖f‖ ^ 2 := by
    rw [← hnv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hZf 2
  have hV0 : 0 ≤ Ψ.normSq := by
    rw [← hnv]
    positivity
  rw [hnv] at hscal ⊢
  set V := Ψ.normSq with hVdef
  set F := ‖f‖ ^ 2 with hF
  have hF0 : 0 ≤ F := by positivity
  set X := energy (1 / 2) 1 mol Ψ - e₀ * V with hXdef
  have hXle : X ≤ 2 * (γ * a / 16 + C * t ^ 2) * N * Z ^ 2 * F := by
    have h1 := (abs_le.1 hb).1
    have h2' : C * t ^ 2 * (N * V) ≤ C * t ^ 2 * (N * (Z ^ 2 * F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hN0.le)
        (mul_nonneg hC0 (sq_nonneg _))
    have h3 : X * (1 - C * t ^ 2) ≤ (γ * a / 16 + C * t ^ 2) * N * Z ^ 2 * F := by
      nlinarith
    have h4 : 0 ≤ (γ * a / 16 + C * t ^ 2) * N * Z ^ 2 * F := by
      have : 0 ≤ γ * a / 16 + C * t ^ 2 :=
        add_nonneg (by positivity) (mul_nonneg hC0 (sq_nonneg _))
      positivity
    rcases le_or_gt X 0 with hX0 | hX0
    · linarith
    · have h5 : X * (1 / 2) ≤ X * (1 - C * t ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hX0.le
      linarith
  have hXle' : X ≤ γ * a / 4 * N * Z ^ 2 * F := by
    refine hXle.trans ?_
    have h1 : 2 * (γ * a / 16 + C * t ^ 2) ≤ γ * a / 4 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hN0.le) (sq_nonneg _)) hF0
  have h6 := mul_le_mul_of_nonneg_left hscal hγ.le
  have h7 : (γ * N) * (a / 2 * V) ≤ (γ * N) * (a / 4 * Z ^ 2 * F
      + C₀ * Real.exp (-(t * a * N)) * F) := by
    linear_combination hpairΨ + h6 + hXle'
  have h8 := le_of_mul_le_mul_left h7 (mul_pos hγ hN0)
  have e : (Z ^ 2 / 2 + q) * F
      = 2 / a * (a / 4 * Z ^ 2 * F + C₀ * Real.exp (-(t * a * N)) * F) := by
    rw [hq]
    field_simp
    ring
  have e' : V = 2 / a * (a / 2 * V) := by
    field_simp
  rw [e, e']
  exact mul_le_mul_of_nonneg_left h8 (by positivity)

end Results.Wall
