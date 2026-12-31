import Results.Wall.Carleman.States
import Results.Wall.Carleman.Weight

/-! The functions `w = e^{τφ}W/|x|`, `v = h|x|w` and their relatives (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ}

/-- The product of a family with a smooth bounded function. -/
def famMul (F : Pos (n + 2) → ℝ) (hF : SmoothBdd F) (h : Lab r n → H2Fun (n + 2)) :
    Lab r n → H2Fun (n + 2) := fun l => prodH F hF (h l)

/-- Values of the product family. -/
theorem famMul_u {F : Pos (n + 2) → ℝ} (hF : SmoothBdd F) (h : Lab r n → H2Fun (n + 2))
    (l : Lab r n) (z : Pos (n + 2)) : (famMul F hF h l).u z = (F z : ℂ) * (h l).u z :=
  prodH_u hF (h l) z

/-- Multiplication keeps the support condition. -/
theorem famMul_supp {S : Set (Pos (n + 2))} {F : Pos (n + 2) → ℝ} (hF : SmoothBdd F)
    {h : Lab r n → H2Fun (n + 2)} (hs : Supp S fun l => (h l).toH1Fun) :
    Supp S fun l => (famMul F hF h l).toH1Fun := by
  intro l z hz
  change (famMul F hF h l).u z = 0
  have : (h l).u z = 0 := hs l z hz
  rw [famMul_u, this, mul_zero]

/-- Multiplication by a blind function keeps antisymmetry. -/
theorem famMul_anti {F : Pos (n + 2) → ℝ} (hF : SmoothBdd F) (hb : Blind ρ F)
    {h : Lab r n → H2Fun (n + 2)} (ha : TailAnti fun l => (h l).u) :
    TailAnti fun l => (famMul F hF h l).u :=
  anti_mul ha hb.1 fun l z => famMul_u hF h l z

/-- `w = F₀ W`. -/
def wE (G : Good ρ r₀ δ) (τ : ℝ) (W : Lab r n → H2Fun (n + 2)) : Lab r n → H2Fun (n + 2) :=
  famMul (F0 ρ r₀ δ τ) (F0_sb G) W

/-- `v = h |x| w`, as the product with `h |x|`. -/
def vE (G : Good ρ r₀ δ) (τ : ℝ) (W : Lab r n → H2Fun (n + 2)) : Lab r n → H2Fun (n + 2) :=
  famMul (Fh ρ r₀ δ) (Fh_sb G) (famMul (Fr ρ r₀) (Fr_sb G) (wE G τ W))

/-- The weight `F0` is blind. -/
theorem blind_F0 (hρ : 0 < ρ) (τ : ℝ) : Blind ρ (F0 ρ r₀ δ τ : Pos (n + 2) → ℝ) :=
  blind_cutF hρ _
/-- The factor `Fr` is blind. -/
theorem blind_Fr (hρ : 0 < ρ) : Blind ρ (Fr ρ r₀ : Pos (n + 2) → ℝ) := blind_cutF hρ _
/-- The factor `Fh` is blind. -/
theorem blind_Fh (hρ : 0 < ρ) : Blind ρ (Fh ρ r₀ δ : Pos (n + 2) → ℝ) := blind_cutF hρ _
/-- The factor `Fs` is blind. -/
theorem blind_Fs (hρ : 0 < ρ) : Blind ρ (Fs ρ r₀ : Pos (n + 2) → ℝ) := blind_cutF hρ _
/-- The factor `Fs'` is blind. -/
theorem blind_Fs' (hρ : 0 < ρ) : Blind ρ (Fs' ρ r₀ δ : Pos (n + 2) → ℝ) := blind_cutF hρ _
/-- The factor `Fq` is blind. -/
theorem blind_Fq (hρ : 0 < ρ) : Blind ρ (Fq ρ r₀ δ : Pos (n + 2) → ℝ) := blind_cutF hρ _
/-- The factor `Fq'` is blind. -/
theorem blind_Fq' (hρ : 0 < ρ) : Blind ρ (Fq' ρ r₀ δ : Pos (n + 2) → ℝ) := blind_cutF hρ _

variable (G : Good ρ r₀ δ) (τ : ℝ) {W : Lab r n → H2Fun (n + 2)}

/-- Values of `w`. -/
theorem wE_u (l : Lab r n) (z : Pos (n + 2)) :
    (wE G τ W l).u z = (F0 ρ r₀ δ τ z : ℂ) * (W l).u z := famMul_u _ _ _ _

/-- Values of `v`. -/
theorem vE_u (l : Lab r n) (z : Pos (n + 2)) :
    (vE G τ W l).u z = (Fh ρ r₀ δ z : ℂ) * ((Fr ρ r₀ z : ℂ) * (wE G τ W l).u z) := by
  rw [vE, famMul_u, famMul_u]

/-- `w` is supported in the support of `W`. -/
theorem wE_supp (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun) :
    Supp (Sset ρ r₀ δ n) fun l => (wE G τ W l).toH1Fun := famMul_supp _ hs

/-- `v` is supported in the support of `W`. -/
theorem vE_supp (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun) :
    Supp (Sset ρ r₀ δ n) fun l => (vE G τ W l).toH1Fun :=
  famMul_supp _ (famMul_supp _ (wE_supp G τ hs))

/-- `w` is antisymmetric. -/
theorem wE_anti (ha : TailAnti fun l => (W l).u) : TailAnti fun l => (wE G τ W l).u :=
  famMul_anti _ (blind_F0 G.ρ0 τ) ha

/-- `Fr w` is antisymmetric. -/
theorem rwE_anti (ha : TailAnti fun l => (W l).u) :
    TailAnti fun l => (famMul (Fr ρ r₀) (Fr_sb G) (wE G τ W) l).u :=
  famMul_anti _ (blind_Fr G.ρ0) (wE_anti G τ ha)

/-- `v` is antisymmetric. -/
theorem vE_anti (ha : TailAnti fun l => (W l).u) : TailAnti fun l => (vE G τ W l).u :=
  famMul_anti _ (blind_Fh G.ρ0) (rwE_anti G τ ha)

/-! ### Values on the support -/

/-- `|v|² = (1 - q)|x|²|w|²` on the support. -/
theorem v_norm (G : Good ρ r₀ δ) {z : Pos (n + 2)} (h : z ∈ Sset ρ r₀ δ n) (l : Lab r n) :
    ‖(vE G τ W l).u z‖ ^ 2 = (1 - qq ρ z) * ‖z 0‖ ^ 2 * ‖(wE G τ W l).u z‖ ^ 2 := by
  have hU := InU.of_mem (S_sub_U G h)
  have hq : 0 ≤ 1 - qq ρ z := by
    have := hU.qlt G
    have := G.δ1
    linarith
  rw [vE_u, Fh_eq G hU, Fr_eq G hU, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    mul_pow, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq,
    norm_norm]
  ring

end Results.Wall.Carl
