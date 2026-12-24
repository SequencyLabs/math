module

public import NextOrder.Det.Harriman
public import NextOrder.Locality.WholeFromPeriodic

/-!
# The kinetic energy of Harriman's orbitals

`harrimanEnergy : HarrimanEnergy`: every `ρ ≥ 0` on `ℝ^d`, `d ≥ 1`, with `∫ ρ = n` is the density of
a determinant with energy at most `(1 + 4πn)² ∫ |∇√ρ|²`.  So `T_S(ρ) < ∞` if `√ρ ∈ H¹` and `∫ ρ` is
an integer (`kineticDetE_ne_top_iff`).

Proof.  Let `r = √(ρ/n)` and `F(t) = ∫_{x_1 ≤ t} r²`.  The orbitals are `u_k = r e^{2πi k F(x_1)}`.
No derivative of `F` is needed.  For `z ∈ ℝ^d` let `D = ‖r(· + z) - r‖`, the norm of `L²`.  Then

`F(t + z_1) - F(t) = ∫_{x_1 ≤ t} (r(x + z)² - r(x)²) dx`,

so `|F(t + z_1) - F(t)| ≤ D ‖r(· + z) + r‖ ≤ 2D` by the Cauchy-Schwarz inequality.  Hence
`|u_k(x + z) - u_k(x)| ≤ |r(x + z) - r(x)| + 4πk D r(x)`, and `‖u_k(· + z) - u_k‖ ≤ (1 + 4πk) D`.
Difference quotients determine the energy, so `∫ |∇u_k|² ≤ (1 + 4πk)² ∫ |∇r|²`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos OneBody dirichlet diffSq gradCost IsH1Density)
open scoped ENNReal

namespace NextOrder

variable {d : ℕ}

namespace HarrimanProof

section Wave

variable {r : Pos d → ℝ}

/-- `|F(t + z_j) - F(t)| ≤ 2 ‖r(· + z) - r‖` for `F(t) = ∫_{x_j ≤ t} r²`, if `∫ r² = 1`. -/
theorem massBelow_add_sub (hr : MemLp r 2 volume) (h1 : eLpNorm r 2 volume = 1) (j : Fin d)
    (z : Pos d) (t : ℝ) :
    |massBelow j (fun x => r x ^ 2) (t + z j) - massBelow j (fun x => r x ^ 2) t| ≤
      2 * (eLpNorm (fun x => r (x + z) - r x) 2 volume).toReal := by
  have mp := measurePreserving_add_right (volume : Measure (Pos d)) z
  have hz : MemLp (fun x => r (x + z)) 2 volume := hr.comp_measurePreserving mp
  have i1 : Integrable fun x => r x ^ 2 := hr.integrable_sq
  have i2 : Integrable fun x => r (x + z) ^ 2 := hz.integrable_sq
  have hS (s : ℝ) : MeasurableSet {x : Pos d | x j ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  have e1 : massBelow j (fun x => r x ^ 2) (t + z j) =
      ∫ x in {x : Pos d | x j ≤ t}, r (x + z) ^ 2 := by
    rw [massBelow, ← integral_indicator (hS _), ← integral_indicator (hS _),
      ← integral_add_right_eq_self _ z]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [indicator, mem_ofPred_eq, PiLp.add_apply, add_le_add_iff_right]
  have hD := (hz.sub hr)
  have e2 : eLpNorm (fun x => r (x + z) + r x) 2 volume ≤ 2 := by
    refine (eLpNorm_add_le one_le_two).trans ?_
    have : eLpNorm (fun x => r (x + z)) 2 volume = eLpNorm r 2 volume :=
      eLpNorm_comp_measurePreserving hr.aestronglyMeasurable mp
    rw [this, h1, one_add_one_eq_two]
  have e3 : ∫⁻ x, ‖r (x + z) ^ 2 - r x ^ 2‖ₑ ≤
      2 * eLpNorm (fun x => r (x + z) - r x) 2 volume := by
    have h3 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume)
      hD.aestronglyMeasurable (hz.add hr).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm (hD.aestronglyMeasurable.smul
      (hz.add hr).aestronglyMeasurable)] at h3
    refine le_trans (le_of_eq ?_) (h3.trans ((mul_comm _ _).trans_le (mul_le_mul_left e2 _)))
    refine lintegral_congr fun x => ?_
    simp only [Pi.smul_apply', Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    congr 1; ring
  rw [e1, massBelow, ← integral_sub i2.integrableOn i1.integrableOn, ← Real.norm_eq_abs,
    ← toReal_eNorm]
  have e4 := (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict {x : Pos d | x j ≤ t})
    fun x => r (x + z) ^ 2 - r x ^ 2).trans ((setLIntegral_le_lintegral _ _).trans e3)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hD.eLpNorm_ne_top) e4).trans_eq ?_
  rw [ENNReal.toReal_mul]; rfl

/-- **Difference quotients of the orbitals**: `‖u_k(· + z) - u_k‖ ≤ (1 + 4πk) ‖r(· + z) - r‖`. -/
theorem diffSq_wave_le {q : ℕ} (hr : MemLp r 2 volume) (h1 : eLpNorm r 2 volume = 1)
    (σ : Fin q) (j : Fin d) (k : ℕ) (z : Pos d)
    (hw : AEStronglyMeasurable (wave σ j (massBelow j fun x => r x ^ 2) r k)) :
    diffSq (wave σ j (massBelow j fun x => r x ^ 2) r k) z ≤
      ENNReal.ofReal ((1 + 4 * Real.pi * k) ^ 2) * diffSq r z := by
  set F := massBelow j fun x => r x ^ 2 with hF
  set D := eLpNorm (fun x => r (x + z) - r x) 2 volume with hD
  have hz : MemLp (fun x => r (x + z)) 2 volume :=
    hr.comp_measurePreserving (measurePreserving_add_right (volume : Measure (Pos d)) z)
  have hDt : D ≠ ⊤ := (hz.sub hr).eLpNorm_ne_top
  set c : ℝ := 4 * Real.pi * k * D.toReal with hc
  have hc0 : 0 ≤ c := by positivity
  -- the difference at one point
  have key (x : Pos d) : ‖wave σ j F r k (x + z) - wave σ j F r k x‖ ≤
      ‖|r (x + z) - r x| + c * |r x|‖ := by
    set a : ℝ := 2 * Real.pi * k * F ((x + z) j)
    set b : ℝ := 2 * Real.pi * k * F (x j)
    have e1 : wave σ j F r k (x + z) - wave σ j F r k x = EuclideanSpace.single σ
        (((r (x + z) - r x : ℝ) : ℂ) * cexp (I * a) +
          (r x : ℂ) * (cexp (I * b) * (cexp (I * (a - b : ℝ)) - 1))) := by
      rw [mul_sub (cexp (I * b)), ← Complex.exp_add]
      have h2 : I * b + I * ((a - b : ℝ) : ℂ) = I * a := by push_cast; ring
      have h3 : (2 * Real.pi * I * k * F ((x + z) j) : ℂ) = I * a := by
        simp only [a]; push_cast; ring
      have h4 : (2 * Real.pi * I * k * F (x j) : ℂ) = I * b := by
        simp only [b]; push_cast; ring
      rw [h2, wave, wave, h3, h4, ← PiLp.single_sub]
      congr 1
      push_cast; ring
    have h5 : |a - b| ≤ c := by
      have := massBelow_add_sub hr h1 j z (x j)
      have e : a - b = 2 * Real.pi * k * (F (x j + z j) - F (x j)) := by
        simp only [a, b, PiLp.add_apply]; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * k), hc]
      calc _ ≤ 2 * Real.pi * k * (2 * D.toReal) := by gcongr
        _ = _ := by ring
    have h6 (t : ℝ) : ‖cexp (I * t)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I t
    rw [e1, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, h6, h6, mul_one, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm c]
    gcongr
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans h5
  -- the norms
  have h2 : eLpNorm (fun x => wave σ j F r k (x + z) - wave σ j F r k x) 2 volume ≤
      ENNReal.ofReal (1 + 4 * Real.pi * k) * D := by
    refine (eLpNorm_mono_ae ((hw.comp_measurePreserving
      (measurePreserving_add_right volume z)).sub hw) (.of_forall key)).trans ?_
    refine (eLpNorm_add_le (f := fun x => |r (x + z) - r x|) (g := fun x => c * |r x|)
      one_le_two).trans ?_
    have e1 : eLpNorm (fun x => |r (x + z) - r x|) 2 volume = D :=
      eLpNorm_norm _ (hz.sub hr).aestronglyMeasurable
    have e2 : eLpNorm (fun x => c * |r x|) 2 volume = ENNReal.ofReal c := by
      have h3 : eLpNorm (fun x => |r x|) 2 volume = 1 :=
        (eLpNorm_norm r hr.aestronglyMeasurable).trans h1
      have h4 := eLpNorm_const_smul c (fun x => |r x|) 2 (volume : Measure (Pos d))
      rw [h3, mul_one, Real.eNorm_of_nonneg hc0] at h4
      exact h4
    rw [e1, e2, hc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hDt,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  rw [Kinetic.diffSq_eq_eLpNorm_sq hw, Kinetic.diffSq_eq_eLpNorm_sq hr.aestronglyMeasurable,
    ENNReal.ofReal_pow (by positivity), ← mul_pow]
  gcongr

/-- **The energy of the orbitals**: `∫ |∇u_k|² ≤ (1 + 4πk)² ∫ |∇r|²`. -/
theorem dirichlet_wave_le {q : ℕ} (hr : MemLp r 2 volume) (h1 : eLpNorm r 2 volume = 1)
    (σ : Fin q) (j : Fin d) (k : ℕ)
    (hw : MemLp (wave σ j (massBelow j fun x => r x ^ 2) r k) 2 volume) :
    dirichlet (wave σ j (massBelow j fun x => r x ^ 2) r k) ≤
      ENNReal.ofReal ((1 + 4 * Real.pi * k) ^ 2) * dirichlet r := by
  refine (Kinetic.dirichlet_le_iff hw).2 fun t => ?_
  calc _ ≤ ∑ i, ENNReal.ofReal ((1 + 4 * Real.pi * k) ^ 2) *
        diffSq r (t • EuclideanSpace.single i (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ => diffSq_wave_le hr h1 σ j k _ hw.aestronglyMeasurable
    _ ≤ ENNReal.ofReal ((1 + 4 * Real.pi * k) ^ 2) * (‖t‖ₑ ^ 2 * dirichlet r) := by
        rw [← Finset.mul_sum]
        gcongr
        exact Kinetic.sum_diffSq_le_dirichlet_real r t
    _ = _ := by ring

end Wave

end HarrimanProof

/-- **Orbitals of finite energy**, for any number `q ≥ 1` of spin states (they are all in the state
`σ`).  The right side may be infinite. -/
theorem exists_orbitals_energy (hd : 1 ≤ d) {q : ℕ} (σ : Fin q) {ρ : Pos d → ℝ} {n : ℕ}
    (hm : AEMeasurable ρ) (h0 : ∀ᵐ x, 0 ≤ ρ x) (hρ : ∫⁻ x, ENNReal.ofReal (ρ x) = n) :
    ∃ u : Fin n → OneBody d q, Orthonormal ℂ u ∧ (∀ᵐ x, ∑ i, ‖u i x‖ ^ 2 = ρ x) ∧
      ∑ i, dirichlet (u i) ≤ ENNReal.ofReal ((1 + 4 * Real.pi * n) ^ 2) * gradCost ρ := by
  -- a measurable, nonnegative representative
  set g : Pos d → ℝ := fun x => max (hm.mk ρ x) 0
  have mg : Measurable g := hm.measurable_mk.max measurable_const
  have g0 : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
  have eg : g =ᵐ[volume] ρ := by
    filter_upwards [hm.ae_eq_mk, h0] with x h1 h2
    simp only [g]
    rw [← h1, max_eq_left h2]
  have hg : ∫⁻ x, ENNReal.ofReal (g x) = n := by
    rw [← hρ]
    exact lintegral_congr_ae (eg.mono fun x hx => congrArg ENNReal.ofReal hx)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ∀ᵐ x, ENNReal.ofReal (g x) = 0 :=
      (lintegral_eq_zero_iff mg.ennreal_ofReal).1 (by rw [hg, Nat.cast_zero])
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_, by simp⟩
    filter_upwards [h1, eg] with x h2 h3
    rw [Finset.univ_eq_empty, Finset.sum_empty, ← h3]
    exact le_antisymm (g0 x) (ENNReal.ofReal_eq_zero.1 h2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, u1, u2, u3⟩ := HarrimanProof.exists_orbitals_form hd σ g0 mg hn hg
  refine ⟨u, u1, ?_, ?_⟩
  · filter_upwards [u2, eg] with x h1 h2; rw [h1, h2]
  set r : Pos d → ℝ := fun x => √(g x / n) with hr
  have r2 : (fun x => r x ^ 2) = fun x => g x / n :=
    funext fun x => Real.sq_sqrt (div_nonneg (g0 x) hn0.le)
  have mr : Measurable r := (mg.div_const _).sqrt
  have r1 : eLpNorm r 2 volume = 1 := by
    have h2 : ∀ x, ‖r x‖ₑ ^ 2 = ENNReal.ofReal (g x) * (n : ℝ≥0∞)⁻¹ := fun x => by
      rw [← Kinetic.ofReal_norm_sq, Real.norm_eq_abs, sq_abs, congrFun r2 x,
        ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_natCast]
      rfl
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) mr.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, h2]
    rw [lintegral_mul_const _ mg.ennreal_ofReal, hg,
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (by finiteness), ENNReal.one_rpow]
  have hrL : MemLp r 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (r1.trans_lt ENNReal.one_lt_top)
  rw [← r2] at u3
  -- the energy of `r`
  have e1 : dirichlet r = (n : ℝ≥0∞)⁻¹ * gradCost ρ := by
    have h1 := Kinetic.gradCost_const_mul (d := d) (inv_nonneg.2 hn0.le) g
    rw [Kinetic.gradCost_congr eg, ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast] at h1
    rw [← h1, gradCost]
    congr 1
    funext x
    simp only [hr, div_eq_inv_mul]
  calc ∑ k, dirichlet (u k) ≤ ∑ _k : Fin n,
        ENNReal.ofReal ((1 + 4 * Real.pi * n) ^ 2) * ((n : ℝ≥0∞)⁻¹ * gradCost ρ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Kinetic.dirichlet_congr (u3 k), ← e1]
        refine (HarrimanProof.dirichlet_wave_le hrL r1 σ _ k
          ((memLp_congr_ae (u3 k)).1 (Lp.memLp (u k)))).trans ?_
        gcongr
        exact k.2.le
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
          ← mul_assoc (n : ℝ≥0∞), ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne')
            (by finiteness), one_mul]

/-- **`T_S(ρ) ≤ (1 + 4πn)² ∫ |∇√ρ|²`** for `∫ ρ = n`. -/
theorem harrimanEnergy : HarrimanEnergy := fun d hd ρ n hm h0 hρ => by
  obtain ⟨u, u1, u2, u3⟩ := exists_orbitals_energy hd (0 : Fin 1) hm h0 hρ
  exact (iInf_le_of_le n (iInf₂_le u ⟨u1, u2⟩)).trans u3

/-- **`T_S(ρ)` is finite** if and only if `ρ ≥ 0`, `√ρ ∈ H¹`, and `∫ ρ` is an integer. -/
theorem kineticDetE_ne_top_iff (hd : 1 ≤ d) {ρ : Pos d → ℝ} :
    kineticDetE .whole ρ ≠ ⊤ ↔ IsH1Density ρ ∧ Geom.whole.IntegerMass ρ := by
  constructor
  · intro h
    obtain ⟨n, u, hu, h1⟩ : ∃ (n : ℕ) (u : Fin n → OneBody d 1), IsDeterminant u ρ ∧
        ∑ i, dirichlet (u i) ≠ ⊤ := by
      by_contra hc
      push Not at hc
      exact h (iInf_eq_top.2 fun n => iInf₂_eq_top.2 fun u hu => hc n u hu)
    obtain ⟨m1, m2, m3⟩ := hu.mass
    obtain ⟨h2, h3⟩ := Kinetic.orthonormal_family hu.1
    refine ⟨((h2.congr hu.2).isH1Density m1 m2 (by rwa [h3])).1, n, m3⟩
  · rintro ⟨h1, n, hn⟩
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.gradCost_lt_top.ne)
      (harrimanEnergy d hd ρ n h1.aemeasurable h1.nonneg hn)

end NextOrder
