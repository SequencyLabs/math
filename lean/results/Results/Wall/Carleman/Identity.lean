import Results.Wall.Carleman.Functions
import Results.Wall.Carleman.Pointwise
import Results.Wall.Virial

/-! The pointwise identity `e^{τφ}|x| P W = 𝔖w + 𝔄w` (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ}

/-! ### The coefficients of `𝔖` -/

/-- The smooth part `-2 + r + κ₀ r² - τ² 𝖾` of the potential in `𝔖`. -/
def bsm (r₀ δ τ κ0 : ℝ) (p : (E3 × ℝ) × ℝ) : ℝ :=
  -2 + rr r₀ p.1 + κ0 * rr r₀ p.1 ^ 2
    - τ ^ 2 * ((1 - qf r₀ δ p.1) ^ 2 * (1 + qf r₀ δ p.1 ^ 2 * p.2))

/-- `bsm`, cut off in `x`. -/
def Bs (ρ r₀ δ τ κ0 : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ :=
  bump (z 0) * bsm r₀ δ τ κ0 ((sx (z 0), ell ρ z), lsq ρ z)

/-- `|x|²`, smooth and cut off. -/
def B2 (ρ r₀ : ℝ) {n : ℕ} : Pos (n + 2) → ℝ := cutF ρ fun p => rr r₀ p ^ 2

/-- The scalar potential `Bs` is smooth and bounded. -/
theorem Bs_sb (G : Good ρ r₀ δ) (τ κ0 : ℝ) :
    SmoothBdd (Bs ρ r₀ δ τ κ0 : Pos (n + 2) → ℝ) := by
  have h1 : ContDiff ℝ ∞ fun p : (E3 × ℝ) × ℝ => rr r₀ p.1 := (rr_smooth G).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (E3 × ℝ) × ℝ => qf r₀ δ p.1 := (qf_smooth G).comp contDiff_fst
  have h : ContDiff ℝ ∞ (bsm r₀ δ τ κ0) := by
    unfold bsm
    exact ((contDiff_const.add h1).add (contDiff_const.mul (h1.pow 2))).sub
      (contDiff_const.mul (((contDiff_const.sub h2).pow 2).mul
        (contDiff_const.add ((h2.pow 2).mul contDiff_snd))))
  exact sb_mul sb_kx (sb_comp h (sb_pair (sb_pair sb_sx (sb_ell G.ρ0)) (sb_lsq G.ρ0)))

/-- The factor `B2` is smooth and bounded. -/
theorem B2_sb (G : Good ρ r₀ δ) : SmoothBdd (B2 ρ r₀ : Pos (n + 2) → ℝ) :=
  sb_cutF G.ρ0 ((rr_smooth G).pow 2)

/-- `Bs` on the support. -/
theorem Bs_eq (G : Good ρ r₀ δ) (τ κ0 : ℝ) {z : Pos (n + 2)} (h : InU ρ r₀ δ z) :
    Bs ρ r₀ δ τ κ0 z = -2 + ‖z 0‖ + κ0 * ‖z 0‖ ^ 2 - τ ^ 2 * carE ρ z := by
  rw [Bs, kx_eq (h.le1 G), one_mul, bsm]
  simp only [sx_eq (h.le1 G), rr_eq G h, qf_eq G h, carE_eq G h]

/-- `B2` on the support. -/
theorem B2_eq (G : Good ρ r₀ δ) {z : Pos (n + 2)} (h : InU ρ r₀ δ z) :
    B2 ρ r₀ z = ‖z 0‖ ^ 2 := by
  rw [B2, cutF_eq (h.le1 G), rr_eq G h]

/-! ### The functions -/

variable (G : Good ρ r₀ δ) (τ : ℝ)

/-- `-div(G∇w)`. -/
def Kf (W : Lab r n → H2Fun (n + 2)) (l : Lab r n) (z : Pos (n + 2)) : ℂ :=
  -(∑ j, ∑ a, ((pd (Gg j) j a z : ℂ) * (wE G τ W l).d j a z
    + (Gg j z : ℂ) * (wE G τ W l).dd j a j a z))

/-- `(2𝖷·∇ + div 𝖷) w`. -/
def Af (W : Lab r n → H2Fun (n + 2)) (l : Lab r n) (z : Pos (n + 2)) : ℂ :=
  2 * drift (Xg ρ r₀ δ) (wE G τ W l).toH1Fun z + (dvg (Xg ρ r₀ δ) z : ℂ) * (wE G τ W l).u z

/-- The smooth potential times `w`. -/
def Sf (κ0 : ℝ) (W : Lab r n → H2Fun (n + 2)) (l : Lab r n) (z : Pos (n + 2)) : ℂ :=
  (Bs ρ r₀ δ τ κ0 z : ℂ) * (wE G τ W l).u z

/-- One Coulomb term of `|x|² V w`. -/
def Pf (mol : Molecule) (i : Idx n mol.M) (W : Lab r n → H2Fun (n + 2)) (l : Lab r n)
    (z : Pos (n + 2)) : ℂ :=
  ((kap mol i * B2 ρ r₀ z * cou ((pole mol i).L z + (pole mol i).b) : ℝ) : ℂ)
    * (wE G τ W l).u z

/-! ### The identity -/

/-- The conjugated operator written as symmetric and antisymmetric parts. -/
theorem main_id (mol : Molecule) (E : ℝ) (W : Lab r n → H2Fun (n + 2)) (l : Lab r n)
    {z : Pos (n + 2)} (hS : z ∈ Sset ρ r₀ δ n) :
    Kf G τ W l z + Sf G τ (nuclearRepulsion mol - E) W l z
      + (∑ i, Pf G τ mol i W l z) + τ * Af G τ W l z
      = (Real.exp (τ * phi ρ z) * ‖z 0‖ : ℝ)
        * (-(∑ j, ∑ a, (wt j : ℂ) * (W l).dd j a j a z)
          + ((cou (z 0) + Zf mol E z : ℝ) : ℂ) * (W l).u z) := by
  have hU := InU.of_mem (S_sub_U G hS)
  have hr := hU.r G
  have hr2 : ‖z 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  set F : ℝ := F0 ρ r₀ δ τ z with hF
  have hFv : F = Real.exp (τ * phi ρ z) / ‖z 0‖ := F0_eq G hU
  have hE : ∑ j : Fin (n + 2), wt j * ‖z 0‖ ^ 2 * ∑ a, pd (Phi ρ r₀ δ) j a z ^ 2
      = carE ρ z := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [carG, mul_comm (‖z 0‖ ^ 2)]
    simp only [pd_phi G hU]
  have hu : (wE G τ W l).u z = (F : ℂ) * (W l).u z := wE_u G τ l z
  have hwd : ∀ j a, (wE G τ W l).d j a z
      = F * (W l).d j a z + ((F * gg ρ r₀ δ τ j a z : ℝ) : ℂ) * (W l).u z := by
    intro j a
    rw [wE, famMul, prodH_d, pd_F0 G hU]
  have hwdd : ∀ j a, (wE G τ W l).dd j a j a z
      = F * (W l).dd j a j a z + ((F * gg ρ r₀ δ τ j a z : ℝ) : ℂ) * (W l).d j a z
        + ((F * gg ρ r₀ δ τ j a z : ℝ) : ℂ) * (W l).d j a z
        + ((F * (gg ρ r₀ δ τ j a z ^ 2 + (τ * pd (pd (Phi ρ r₀ δ) j a) j a z
            - d0 j * ((‖z 0‖ ^ 2)⁻¹ - 2 * z 0 a ^ 2 / (‖z 0‖ ^ 2) ^ 2))) : ℝ) : ℂ)
          * (W l).u z := by
    intro j a
    rw [wE, famMul, prodH_dd, pd_F0 G hU, pd2_F0 G hU]
  have key := conj_id F (‖z 0‖ ^ 2) τ (fun a => z 0 a) hr2 (sum_sq_x (z 0))
    (fun j a => pd (Phi ρ r₀ δ) j a z) (fun j a => pd (pd (Phi ρ r₀ δ) j a) j a z)
    ((W l).u z) (fun j a => (W l).d j a z) (fun j a => (W l).dd j a j a z)
    (fun j a => gg ρ r₀ δ τ j a z) (fun j a => rfl) (fun j a => (wE G τ W l).d j a z)
    (fun j a => (wE G τ W l).dd j a j a z) hwd hwdd
  rw [hE] at key
  have hK : Kf G τ W l z = -(∑ j, ∑ a, (((d0 j * (2 * z 0 a) : ℝ) : ℂ) * (wE G τ W l).d j a z
      + ((wt j * ‖z 0‖ ^ 2 : ℝ) : ℂ) * (wE G τ W l).dd j a j a z)) := by
    unfold Kf
    have : ∀ j : Fin (n + 2), Gg j z = wt j * ‖z 0‖ ^ 2 := fun j => by
      rw [Gg, sx_eq (hU.le1 G)]
    simp only [pd_Gg G hU, this]
  have hA : Af G τ W l z = 2 * (∑ j, ∑ a,
        ((wt j * ‖z 0‖ ^ 2 * pd (Phi ρ r₀ δ) j a z : ℝ) : ℂ) * (wE G τ W l).d j a z)
      + ((2 * (∑ a, z 0 a * pd (Phi ρ r₀ δ) 0 a z) + ∑ j : Fin (n + 2),
          wt j * ‖z 0‖ ^ 2 * ∑ a, pd (pd (Phi ρ r₀ δ) j a) j a z : ℝ) : ℂ)
        * ((F : ℂ) * (W l).u z) := by
    unfold Af drift
    rw [dvg_Xg G hU, hu]
    simp only [Xg_phi G hU]
  have hP : ∑ i, Pf G τ mol i W l z
      = ((‖z 0‖ ^ 2 * (Zf mol E z - (nuclearRepulsion mol - E)) : ℝ) : ℂ)
        * ((F : ℂ) * (W l).u z) := by
    have e : Zf mol E z - (nuclearRepulsion mol - E)
        = ∑ i : Idx n mol.M, kap mol i * (pole mol i).v z := by rw [Zf_eq]; ring
    rw [e, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Pf
    rw [hu, B2_eq G hU]
    congr 2
    unfold Pole.v Pole.y
    ring
  have hSv : Sf G τ (nuclearRepulsion mol - E) W l z
      = ((-2 + ‖z 0‖ + (nuclearRepulsion mol - E) * ‖z 0‖ ^ 2 - τ ^ 2 * carE ρ z : ℝ) : ℂ)
        * ((F : ℂ) * (W l).u z) := by
    unfold Sf
    rw [hu, Bs_eq G _ _ hU]
  have hFr : Real.exp (τ * phi ρ z) * ‖z 0‖ = F * ‖z 0‖ ^ 2 := by
    rw [hFv]; field_simp
  have hF1 : F * ‖z 0‖ ^ 2 * cou (z 0) = F * ‖z 0‖ := by
    unfold cou; field_simp
  have hF1' : (F : ℂ) * ((‖z 0‖ : ℝ) : ℂ) ^ 2 * ((cou (z 0) : ℝ) : ℂ)
      = (F : ℂ) * ((‖z 0‖ : ℝ) : ℂ) := by exact_mod_cast hF1
  rw [hK, hA, hP, hSv, hFr]
  have key' := key
  push_cast at key' ⊢
  linear_combination key' - ((W l).u z) * hF1'

/-- Off the support everything vanishes. -/
theorem main_zero (mol : Molecule) (κ0 : ℝ) (W : Lab r n → H2Fun (n + 2)) (l : Lab r n)
    (z : Pos (n + 2)) (hu : (W l).u z = 0) (hd : ∀ j a, (W l).d j a z = 0)
    (hdd : ∀ j a, (W l).dd j a j a z = 0) :
    Kf G τ W l z = 0 ∧ Sf G τ κ0 W l z = 0 ∧ (∀ i, Pf G τ mol i W l z = 0)
      ∧ Af G τ W l z = 0 := by
  have h0 : (wE G τ W l).u z = 0 := by rw [wE_u, hu, mul_zero]
  have h1 : ∀ j a, (wE G τ W l).d j a z = 0 := fun j a => by
    rw [wE, famMul, prodH_d, hd, hu, mul_zero, mul_zero, add_zero]
  have h2 : ∀ j a, (wE G τ W l).dd j a j a z = 0 := fun j a => by
    rw [wE, famMul, prodH_dd, hdd, hd, hu]
    simp
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · simp [Kf, h1, h2]
  · simp [Sf, h0]
  · simp [Pf, h0]
  · simp [Af, drift, h0, h1]

end Results.Wall.Carl
