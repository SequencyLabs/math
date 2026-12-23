module

public import NextOrder.Assembly.OneOrbital
public import NextOrder.Dynamics.Nodes
public import NextOrder.Locality.Nodes

/-!
# The lower bound at fixed `V`, `η`, `h` (node A12)

Let `ρ` be a density of the periodic class, `W = potential ρ ≤ B`, `C : Cut d B` a pair of cut-offs
in momentum, `V` smooth and periodic, `U = W + hV`, `Q` the cell, and `F_η` the function `max(-ε,0)`
smoothed with the kernel `κ^η`.  Then for small `h`

`∫_Q U ρ ≤ h^{d+2} T_per(h^{-d}ρ) + (1+h³) h^{d+1} ∫_Q dens F_η`,

where `T_per(h^{-d}ρ)` is the infimum `latInf` over the periodic families of orbitals.

* `Asm.integrableOn_periodicCell_of_continuous`: continuous functions are integrable on the cell;
* `Asm.lower_fixed_of_pots`: the bound for every kernel, for potentials with the bounds `Pots`;
* `Asm.lower_fixed`: the bound in the form in which it is used later.

**Proof.**  For every admissible family `g_n` the bound for one orbital (`Asm.exists_one_orbital`)
is summed over `n`.  The potential term gives `∫_Q U h^{-d}ρ`, and Bessel's inequality for the trace
per cell bounds the last term by `(1+h³) ∫_Q ⟨e_x, h F_η(H/h) e_x⟩ dx` (`Asm.lower_cell`).  Take the
infimum over the families and multiply by `h^d`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos IsBessel dirichlet form_nonneg)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ}

namespace Asm

/-! ## Integrals over the cell -/

/-- Continuous functions are integrable on the cell `[0,Λ)^d`. -/
theorem integrableOn_periodicCell_of_continuous {f : Pos d → ℝ} (hf : Continuous f) (Λ : ℝ) :
    IntegrableOn f (Geom.cell d (.periodic Λ)) := by
  have h1 : IsCompact ((WithLp.toLp 2 : (Fin d → ℝ) → Pos d) '' Set.pi univ fun _ => Icc 0 Λ) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  exact (hf.continuousOn.integrableOn_compact h1).mono_set fun x hx =>
    ⟨WithLp.ofLp x, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩

/-- `∫⁻_Q f = ∫_Q f` for continuous `f ≥ 0`. -/
theorem lintegral_cell_ofReal {f : Pos d → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (Λ : ℝ) :
    ∫⁻ x in Geom.cell d (.periodic Λ), ENNReal.ofReal (f x) =
      ENNReal.ofReal (∫ x in Geom.cell d (.periodic Λ), f x) :=
  (ofReal_integral_eq_lintegral_ofReal (integrableOn_periodicCell_of_continuous hf Λ)
    (.of_forall h0)).symm

/-- From an upper bound that is linear in the energy of every family to the infimum. -/
theorem le_mul_latInf_add {A : Type} [AddCommGroup A] {v : A →+ Pos d} {r : Pos d → ℝ}
    {X Y a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (h : ∀ g : ℕ → L2 d, IsBessel (orbit v g) →
      (∀ᵐ x, ∑' p, ‖orbit v g p x‖ₑ ^ 2 = ENNReal.ofReal (r x)) →
        X ≤ a * ∑' n, dirichlet (g n : Pos d → ℂ) + Y) : X ≤ a * latInf v r + Y := by
  rw [← tsub_le_iff_right, mul_comm, ← ENNReal.div_le_iff ha ha']
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hr => ?_
  rw [ENNReal.div_le_iff ha ha', mul_comm, tsub_le_iff_right]
  exact h g hg hr

/-! ## The lower bound -/

/-- **A12**, for every kernel `κ`.  `∫_Q U ρ ≤ h^{d+2} T_per(h^{-d}ρ) + (1+h³) h^{d+1} ∫_Q dens F`,
`U = W + hV`, `F = fOf κ`.  Here `ρ ≥ 0` is any continuous function; no relation between `ρ` and `W`
is used. -/
theorem lower_fixed_of_pots {Λ B v₀ : ℝ} (hΛ : 0 < Λ) {W V ρ : Pos d → ℝ} (hP : Pots W V v₀ B)
    (hW : ∀ a x, W (x + latt Λ a) = W x) (hV : ∀ a x, V (x + latt Λ a) = V x)
    (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (C : Cut d B) {κ : ℝ → ℝ} {T : ℝ}
    (hκ : IsKernel κ T) :
    ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → latInf (latt Λ) (mult (h ^ d)⁻¹ ρ) ≠ ⊤ →
      ∫ x in Geom.cell d (.periodic Λ), (W x + h * V x) * ρ x ≤
        h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal +
        (1 + h ^ 3) * (h ^ (d + 1) * ∫ x in Geom.cell d (.periodic Λ),
          dens h C.m (fun x => W x + h * V x) C.χS (fOf κ) x) := by
  obtain ⟨h₁, hh₁, -, hU⟩ := exists_potential_bounds hP
  obtain ⟨h₂, hh₂, horb⟩ := exists_one_orbital hP C hκ
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun h hh hle hfin => ?_⟩
  have hle1 := hle.trans (min_le_left _ _)
  set U : Pos d → ℝ := fun x => W x + h * V x with hUdef
  set Q := Geom.cell d (.periodic Λ) with hQdef
  have hUc : Continuous U :=
    hP.W_smooth.continuous.add (continuous_const.mul hP.V_smooth.continuous)
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hU h hh hle1 x).1
  have hu : ∀ x, U x ≤ B + 1 / 2 := fun x => (hU h hh hle1 x).2
  have hUp : ∀ a x, U (x + latt Λ a) = U x := fun a x => by simp only [hUdef, hW, hV]
  have hA := Op.isSelfAdjoint_hamh h C.m U
  set N := fcal (fun ε => h * fOf κ ε) (hamh h C.m U) with hNdef
  have hN : 0 ≤ N := fcal_nonneg (fun ε => mul_nonneg hh.le (fOf_nonneg hκ ε)) _
  have hNc : LatComm (latt Λ) N := (latComm_hamh (memLp_potential hUc hU0 hu) hUp h C.m).fcal _
  -- the density
  set D := dens h C.m U C.χS (fOf κ) with hD
  have hDc : Continuous D := continuous_dens C hh _
  have hD0 : ∀ x, 0 ≤ D x := dens_nonneg C hU0 hu hh fun ε _ => fOf_nonneg hκ ε
  have hDe : ∀ x, (⟪pt h x C.χS, N (pt h x C.χS)⟫_ℂ).re = h * D x := fun x => by
    rw [hNdef, fcal_const_mul_apply hκ.continuous_fOf h hA, inner_smul_right, re_ofReal_mul]
    rfl
  have hhd : 0 < h ^ d := pow_pos hh d
  -- one cell
  have key : ∫⁻ x in Q, ENNReal.ofReal (U x) * ENNReal.ofReal (mult (h ^ d)⁻¹ ρ x) ≤
      ENNReal.ofReal (h ^ 2) * latInf (latt Λ) (mult (h ^ d)⁻¹ ρ) +
        ENNReal.ofReal (1 + h ^ 3) * ENNReal.ofReal (∫ x in Q, h * D x) := by
    refine le_mul_latInf_add (by simpa using hh.ne') ENNReal.ofReal_ne_top fun g hg hr => ?_
    refine (lower_cell C (isTiling_cell hΛ) hg hr hh hN hNc hUc.measurable hUp
      (horb h hh (hle.trans (min_le_right _ _)))).trans_eq ?_
    congr 2
    simp_rw [hDe]
    exact lintegral_cell_ofReal (continuous_const.mul hDc) (fun x => mul_nonneg hh.le (hD0 x)) Λ
  -- real numbers
  have hr0 : ∀ x, 0 ≤ mult (h ^ d)⁻¹ ρ x := fun x => mul_nonneg (by positivity) (hρ0 x)
  have hrc : Continuous (mult (h ^ d)⁻¹ ρ) := continuous_const.mul hρ
  have h1 : ∫⁻ x in Q, ENNReal.ofReal (U x) * ENNReal.ofReal (mult (h ^ d)⁻¹ ρ x) =
      ENNReal.ofReal (∫ x in Q, U x * mult (h ^ d)⁻¹ ρ x) := by
    rw [← lintegral_cell_ofReal (f := fun x => U x * mult (h ^ d)⁻¹ ρ x) (hUc.mul hrc)
      (fun x => mul_nonneg (hU0 x) (hr0 x)) Λ]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (hU0 x)).symm
  have hI0 : 0 ≤ ∫ x in Q, h * D x := integral_nonneg fun x => mul_nonneg hh.le (hD0 x)
  set t := (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rw [h1, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), integral_const_mul] at key
  have h2 : ∫ x in Q, U x * mult (h ^ d)⁻¹ ρ x = (h ^ d)⁻¹ * ∫ x in Q, U x * ρ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp only [mult]; ring)
  rw [h2] at key
  have h3 := mul_le_mul_of_nonneg_left key hhd.le
  rw [mul_inv_cancel_left₀ hhd.ne'] at h3
  refine h3.trans_eq ?_
  ring

/-- A01–A03, A05, A06, A08–A12.  The lower bound at fixed `V`, `η`, `h`. -/
theorem lower_fixed {V ρ : Pos d → ℝ} {Λ B : ℝ} {κ : ℝ → ℝ} (hd : 2 ≤ d)
    (hρ : InClass (.periodic Λ) ρ) (hκ : IsKernel κ 1) {η : ℝ}
    (hη : 0 < η) (hV : SmoothPer (latt Λ) V) (hB : ∀ x, potential ρ x ≤ B) (C : Cut d B) :
    ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → latInf (latt Λ) (mult (h ^ d)⁻¹ ρ) ≠ ⊤ →
      ∫ x in Geom.cell d (.periodic Λ), (potential ρ x + h * V x) * ρ x ≤
        h ^ (d + 2) * (latInf (latt Λ) (mult (h ^ d)⁻¹ ρ)).toReal +
        (1 + h ^ 3) * (h ^ (d + 1) * ∫ x in Geom.cell d (.periodic Λ),
          dens h C.m (fun x => potential ρ x + h * V x) C.χS (fOf (kscale κ η)) x) := by
  have hW : Adm (.periodic Λ) (potential ρ) := hρ.adm hd
  obtain ⟨v₀, hP⟩ := exists_pots hW hB hV
  exact lower_fixed_of_pots hW.proper hP (fun a x => hW.invariant a x) hV.per
    hρ.smooth.continuous (fun x => (hρ.pos x).le) C (hκ.scale hη)

end Asm

end NextOrder
