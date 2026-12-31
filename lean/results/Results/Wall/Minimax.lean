import Results.Wall.Minimax.Convex
import Results.Wall.Forms
import Results.Wall.Filters

/-! Package A23: the minimax theorem for weights and states. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall

namespace Minimax

/-- The class of `c Φ`. -/
theorem toL2_smul {n : ℕ} (c : ℂ) (Φ : H1State n) : (Φ.smul c).toL2 = c • Φ.toL2 := by
  refine Subtype.ext (PiLp.ext fun s => Lp.ext ?_)
  have h1 := (Φ.smul c).coeFn_toL2 s
  have h2 := Φ.coeFn_toL2 s
  have h3 := Lp.coeFn_smul c ((Φ.toL2 : L2Spin n) s)
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [Pi.smul_apply, h2, smul_eq_mul, D69N.H1State.smul_ψ]

/-- The energy of `H + B` is quadratic in the state. -/
theorem en_smul {n : ℕ} (mol : Molecule) (B : Sec n →L[ℂ] Sec n) (c : ℂ) (Φ : H1State n) :
    (molHam mol n B).en (Φ.smul c) = ‖c‖ ^ 2 * (molHam mol n B).en Φ := by
  rw [molHam_en, molHam_en, D69N.energy_smul, toL2_smul, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, mul_add]

variable {ρ : ℝ} {k m : ℕ}

/-- The point `(⟨Φ, H Φ⟩, ⟨Φ, 𝖬_{jα} Φ⟩)` of a state. -/
def point (T : Fin k → Test ρ) (p : Fin m → E3) {N : ℕ} (mol : Molecule) (Φ : H1State N) :
    ℝ × (Fin m → Fin k → ℝ) :=
  (energy (1 / 2) 1 mol Φ,
    fun j α => (inner ℂ Φ.toL2 ((T α).op (p j) N Φ.toL2) : ℂ).re)

/-- The energy with a weight is the pairing with the point of the state. -/
theorem en_eq_pay (T : Fin k → Test ρ) (p : Fin m → E3) (N : ℕ) (mol : Molecule) (γ : ℝ)
    (v : Fin m → Fin k → ℝ) (Φ : H1State N) :
    (molHam mol N ((γ : ℂ) • siteOp T p v N)).en Φ = pay γ v (point T p mol Φ) := by
  have h : (inner ℂ Φ.toL2 (siteOp T p v N Φ.toL2) : ℂ)
      = ∑ j, ∑ α, (v j α : ℂ) * inner ℂ Φ.toL2 ((T α).op (p j) N Φ.toL2) := by
    unfold siteOp
    rw [sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_apply, inner_smul_right]
  rw [molHam_en, smul_apply, inner_smul_right, Complex.re_ofReal_mul, h, Complex.re_sum]
  unfold pay point
  simp only [Complex.re_sum, Complex.re_ofReal_mul]

/-- The operator `H + γ M_v` satisfies the hypotheses of the form theory. -/
theorem nice (T : Fin k → Test ρ) (p : Fin m → E3) (N : ℕ) (mol : Molecule) (γ : ℝ)
    (v : Fin m → Fin k → ℝ) : (molHam mol N ((γ : ℂ) • siteOp T p v N)).Nice :=
  molHam_nice mol (IsSelfAdjoint.smul (Complex.conj_ofReal γ) (siteOp_sa T p v N))

end Minimax

open Minimax

/-- One weight `w` whose infimum is almost attained by a mixture that works for all weights. -/
theorem minimax {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3) (N : ℕ) (mol : Molecule)
    (γ : ℝ) : ∃ w : Fin m → Fin k → ℝ, IsWeight w ∧ ∀ ε > 0, ∃ (r : ℕ) (ψ : Fin r → H1State N),
      ∑ a, (ψ a).normSq = 1 ∧ ∀ v : Fin m → Fin k → ℝ, IsWeight v →
        ∑ a, (molHam mol N ((γ : ℂ) • siteOp T p v N)).en (ψ a)
          ≤ (molHam mol N ((γ : ℂ) • siteOp T p w N)).inf + ε := by
  set I := {Φ : H1State N // Φ.normSq = 1} with hI
  have : Nonempty I := by
    obtain ⟨Φ, hΦ, -⟩ := (nice T p N mol γ 0).exists_near one_pos
    exact ⟨⟨Φ, hΦ⟩⟩
  set P : I → ℝ × (Fin m → Fin k → ℝ) := fun i => point T p mol i.1 with hP
  have hbdd : ∀ v, BddBelow (Set.range fun i => pay γ v (P i)) := by
    intro v
    refine ⟨(molHam mol N ((γ : ℂ) • siteOp T p v N)).inf, ?_⟩
    rintro _ ⟨i, rfl⟩
    have h := (nice T p N mol γ v).inf_le i.1
    rwa [i.2, mul_one, en_eq_pay] at h
  have hinf : ∀ v, (⨅ i, pay γ v (P i)) = (molHam mol N ((γ : ℂ) • siteOp T p v N)).inf := by
    intro v
    refine congrArg sInf (Set.ext fun e => ?_)
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, en_eq_pay _ _ _ _ _ _ _⟩
    · rintro ⟨Φ, hΦ, rfl⟩
      exact ⟨⟨Φ, hΦ⟩, (en_eq_pay _ _ _ _ _ _ _).symm⟩
  obtain ⟨w, hw, h⟩ := minimax_points γ P hbdd
  refine ⟨w, hw, fun ε hε => ?_⟩
  obtain ⟨c, hc, hle⟩ := h ε hε
  obtain ⟨ι, _, θ, z, hθ0, hθ1, hz, hzc⟩ := mem_convexHull_iff_exists_fintype.1 hc
  choose Φ hΦ using hz
  set e := (Fintype.equivFin ι).symm with he
  set χ : ι → H1State N := fun i => (Φ i).1.smul (Real.sqrt (θ i) : ℂ) with hχ
  have hsq : ∀ i, ‖(Real.sqrt (θ i) : ℂ)‖ ^ 2 = θ i := by
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hθ0 i)]
  refine ⟨Fintype.card ι, fun a => χ (e a), ?_, fun v hv => ?_⟩
  · rw [Equiv.sum_comp e fun i => (χ i).normSq, ← hθ1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hχ, D69N.H1State.normSq_smul, hsq, (Φ i).2, mul_one]
  · rw [Equiv.sum_comp e fun i => (molHam mol N ((γ : ℂ) • siteOp T p v N)).en (χ i), ← hinf]
    refine le_of_eq_of_le ?_ (hle v hv)
    change _ = payL γ v c
    rw [← hzc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hχ, en_smul, hsq, map_smul, smul_eq_mul, en_eq_pay, ← hΦ i]
    rfl

end Results.Wall
