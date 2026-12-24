module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Results.Projection
public import NextOrder.OneTheorem.Saddle.DualFunction
public import NextOrder.OneTheorem.Stub.A2
public import NextOrder.OneTheorem.Stub.D1
public import NextOrder.Dynamics.Functional
public import NextOrder.Locality.Periodize

/-!
# Solutions of (8.3): Lemma 10

The ground states of `-h²Δ - W - hV_c`, `V_c = ∑ c_i ψ_i`, have the properties `DualData` of
`DualFunction.lean`.  The point of a ground state `γ` for `c` is

`(h^d Tr H_c γ + h ∫ V_c f, (∫ ψ_i r_γ/h)_i, Tr γ)`

(the constant `∫ W f` of the dual function is left out).  The one-sided comparison and the case of
equality are `states_min`, convexity is `states_convex`, compactness is `states_compact`, and the
sign on the sphere `|c| = A₁` is the a priori bound: `∫ V_c (r_γ/h - μχ₀) > 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper.D2

variable {d m : ℕ}

/-! ## 1. Periodic extension -/

/-- The ball `B_R` lies in the centred cell, so `2R ≤ ℓ`. -/
theorem two_mul_le (hd : 1 ≤ d) {ℓ R : ℝ} (hR : 0 < R) (hB : BR d R ⊆ centredCell d ℓ) :
    2 * R ≤ ℓ := by
  by_contra h
  push Not at h
  have h1 : (0 : ℝ) ≤ max (ℓ / 2) 0 := le_max_right _ _
  have h2 : max (ℓ / 2) 0 < R := max_lt (by linarith) hR
  have h3 := hB (show EuclideanSpace.single (⟨0, hd⟩ : Fin d) (max (ℓ / 2) 0) ∈ BR d R by
    rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2) ⟨0, hd⟩
  have h4 := h3.2
  simp only [PiLp.single_apply, ite_true] at h4
  exact absurd h4 (not_lt.2 (le_max_left _ _))

/-- Two periodic functions that agree on the centred cell are equal. -/
theorem eq_of_cell {ℓ : ℝ} (hℓ : 0 < ℓ) {F G : Pos d → ℝ} (hF : Geom.Invariant F (.periodic ℓ))
    (hG : Geom.Invariant G (.periodic ℓ)) (h : ∀ x ∈ centredCell d ℓ, F x = G x) : F = G := by
  funext x
  obtain ⟨a, ha, -⟩ := (isTiling_centredCell (d := d) hℓ).existsUnique x
  rw [← hF a x, ← hG a x]
  exact h _ ha

/-- **The periodic extension** of a function in `C_c^∞(B_R)`. -/
theorem exists_extension (hd : 1 ≤ d) {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R)
    (hB : BR d R ⊆ centredCell d ℓ) {g : Pos d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Metric.ball 0 R) : ∃ G : Pos d → ℝ, ContDiff ℝ ∞ G ∧
      Geom.Invariant G (.periodic ℓ) ∧ ∀ x ∈ centredCell d ℓ, G x = g x := by
  obtain ⟨r, hr, hsr⟩ := _root_.exists_pos_lt_subset_ball hR (isClosed_tsupport g) hs
  let χ : ContDiffBump (0 : Pos d) := ⟨r, R, hr.1, hr.2⟩
  have hχ1 : ∀ x, g x ≠ 0 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hsr (subset_tsupport _ hx)))
  have hχ0 : ∀ x, R ≤ ‖x‖ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have hg0 : ∀ x, R ≤ ‖x‖ → g x = 0 := fun x hx => by
    by_contra h
    exact absurd (mem_ball_zero_iff.1 (hs (subset_tsupport _ h))) (not_lt.2 hx)
  have hsep : ∀ a : Fin d → ℤ, a ≠ 0 → 2 * R ≤ ‖Loc.latt (d := d) ℓ a‖ := fun a ha =>
    (two_mul_le hd hR hB).trans (Loc.le_norm_latt hℓ ha)
  have hQ := Loc.isTiling_latt (d := d) hℓ
  -- the two squares are nonnegative, and their difference is `χ g = g`
  let φ : ℝ → Pos d → ℝ := fun s x => (χ x + s * g x) ^ 2 / 4
  have hole : ∀ s, Loc.IsHole (Loc.latt ℓ) (φ s) R := fun s =>
    ⟨((χ.contDiff.add (contDiff_const.mul hg)).pow 2).div_const _, fun x => by positivity,
      fun x hx => by simp [φ, hχ0 x hx, hg0 x hx], hsep⟩
  have key : ∀ s, ∀ x ∈ centredCell d ℓ, Loc.periodize (Loc.latt ℓ) (φ s) x = φ s x := by
    intro s x hx
    by_cases h : ∃ a, ‖x + Loc.latt ℓ a‖ < R
    · obtain ⟨a, ha⟩ := h
      have h1 : x + Loc.latt ℓ a ∈ centredCell d ℓ := hB (mem_ball_zero_iff.2 ha)
      have h2 : x + Loc.latt ℓ 0 ∈ centredCell d ℓ := by rwa [map_zero, add_zero]
      have h3 : a = 0 := (hQ.existsUnique x).unique h1 h2
      rw [(hole s).periodize_eq ha, h3, map_zero, add_zero]
    · push Not at h
      have h1 := h 0
      rw [map_zero, add_zero] at h1
      rw [Loc.periodize_eq_zero fun a => (hole s).zero _ (h a), (hole s).zero _ h1]
  refine ⟨fun x => Loc.periodize (Loc.latt ℓ) (φ 1) x - Loc.periodize (Loc.latt ℓ) (φ (-1)) x,
    ((hole 1).contDiff_periodize hQ).sub ((hole (-1)).contDiff_periodize hQ), fun k x => ?_,
    fun x hx => ?_⟩
  · change Loc.periodize _ _ (x + Loc.latt ℓ k) - Loc.periodize _ _ (x + Loc.latt ℓ k) = _
    rw [Loc.periodize_add, Loc.periodize_add]
  · simp only [key _ x hx, φ]
    by_cases h : g x = 0
    · rw [h]; ring
    · rw [hχ1 x h]; ring

/-! ## 2. The setting -/

/-- `V_c = ∑ c_i Ψ_i`, with the periodic extensions `Ψ_i` of the `ψ_i`. -/
def pV (Ψ : Fin m → Pos d → ℝ) (c : Fin m → ℝ) (x : Pos d) : ℝ := ∑ i, c i * Ψ i x

/-- `∫_{B_R} ψ_i ρ`. -/
def tst (R : ℝ) (ψ : Fin m → Pos d → ℝ) (ρ : Pos d → ℝ) (i : Fin m) : ℝ :=
  ∫ x in BR d R, ψ i x * ρ x

/-- The hypotheses of Lemma 10 without the a priori bound, and the periodic extensions. -/
structure Ctx (h ℓ R : ℝ) (f : Pos d → ℝ) (ψ Ψ : Fin m → Pos d → ℝ) : Prop where
  hd : 1 ≤ d
  hh : 0 < h
  hℓ : 0 < ℓ
  hB : BR d R ⊆ centredCell d ℓ
  f_smooth : ContDiff ℝ ∞ f
  f_pos : ∀ x, 0 < f x
  f_per : Geom.Invariant f (.periodic ℓ)
  test : Test R ψ
  smooth : ∀ i, ContDiff ℝ ∞ (Ψ i)
  per : ∀ i, Geom.Invariant (Ψ i) (.periodic ℓ)
  ext : ∀ i, ∀ x ∈ centredCell d ℓ, Ψ i x = ψ i x

namespace Ctx

variable {h ℓ R : ℝ} {f : Pos d → ℝ} {ψ Ψ : Fin m → Pos d → ℝ}

theorem pV_smooth (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) : ContDiff ℝ ∞ (pV Ψ c) :=
  ContDiff.sum fun i _ => contDiff_const.mul (C.smooth i)

theorem pV_per (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) :
    Geom.Invariant (pV Ψ c) (.periodic ℓ) := fun k x => by
  unfold pV
  exact Finset.sum_congr rfl fun i _ => by rw [C.per i k x]

theorem pV_eq (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) :
    ∀ x ∈ centredCell d ℓ, pV Ψ c x = ∑ i, c i * ψ i x := fun x hx =>
  Finset.sum_congr rfl fun i _ => by rw [C.ext i x hx]

/-- The periodic extension of `∑ c_i ψ_i` is unique. -/
theorem V_eq (C : Ctx h ℓ R f ψ Ψ) {c : Fin m → ℝ} {V' : Pos d → ℝ} {e : ℕ → ℝ}
    {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ} (g : Gd h ℓ f ψ c V' e φ θ) : V' = pV Ψ c :=
  eq_of_cell C.hℓ g.per (C.pV_per c) fun x hx => by rw [g.eq x hx, C.pV_eq c x hx]

theorem pot_smooth (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) :
    ContDiff ℝ ∞ (pot d f h (pV Ψ c)) := by
  have h1 : 0 < L0 d := Sphere.L0_pos d
  refine ContDiff.add ?_ (contDiff_const.mul (C.pV_smooth c))
  exact (C.f_smooth.div_const _).rpow_const_of_ne fun x => (div_pos (C.f_pos x) h1).ne'

theorem pot_per (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) :
    Geom.Invariant (pot d f h (pV Ψ c)) (.periodic ℓ) := fun k x => by
  unfold pot
  rw [C.f_per k x, C.pV_per c k x]

/-- A ground state for the potential `V_c`. -/
theorem gd (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (hE : Eig ℓ h (pot d f h (pV Ψ c)) e φ) (hO : Occ e θ) :
    Gd h ℓ f ψ c (pV Ψ c) e φ θ :=
  ⟨C.pV_smooth c, C.pV_per c, C.pV_eq c, hE, hO⟩

/-- There is a ground state for every potential (N3). -/
theorem exists_gd (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) :
    ∃ e φ θ, Gd h ℓ f ψ c (pV Ψ c) e φ θ := by
  obtain ⟨e, φ, hE⟩ := n3 d C.hd ℓ h C.hℓ C.hh _ (C.pot_smooth c) (C.pot_per c)
  refine ⟨e, φ, fun i => if e i < 0 then 1 else 0, C.gd c hE ⟨fun i => ?_, fun i hi => ?_,
    fun i hi => ?_⟩⟩
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; rw [ite_eq_left hi]
  · dsimp only; rw [ite_eq_right (not_lt.2 hi.le)]

/-- The integral of `V_c ρ` over the torus. -/
theorem integral_pV (C : Ctx h ℓ R f ψ Ψ) (c : Fin m → ℝ) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρp : Geom.Invariant ρ (.periodic ℓ)) :
    ∫ x in tcell d ℓ, pV Ψ c x * ρ x = ∑ i, c i * tst R ψ ρ i := by
  have hψ : ∀ i, Continuous (ψ i) := fun i => (C.test.1 i).continuous
  have hV := (C.pV_smooth c).continuous
  have hc : MeasurableSet (centredCell d ℓ) := (isTiling_centredCell (d := d) C.hℓ).measurableSet
  rw [integral_two_cells (F := fun x => pV Ψ c x * ρ x) C.hℓ (hV.mul hρ) fun k x => by
    simp only [C.pV_per c k x, hρp k x]]
  have h1 : ∫ x in centredCell d ℓ, pV Ψ c x * ρ x =
      ∫ x in centredCell d ℓ, ∑ i, c i * (ψ i x * ρ x) :=
    setIntegral_congr_fun hc fun x hx => by
      simp only [C.pV_eq c x hx, Finset.sum_mul, mul_assoc]
  have h2 : ∫ x in centredCell d ℓ, ∑ i, c i * (ψ i x * ρ x) =
      ∫ x in BR d R, ∑ i, c i * (ψ i x * ρ x) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hc C.hB fun x hx => ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ψ i x = 0 := by
      by_contra h
      exact hx.2 (C.test.2 i (subset_tsupport _ h))
    rw [this, zero_mul, mul_zero]
  have hi : ∀ i, Integrable (fun x => c i * (ψ i x * ρ x)) (volume.restrict (BR d R)) :=
    fun i => intB (((hψ i).mul hρ).const_mul _)
  rw [h1, h2, integral_finsetSum _ fun i _ => hi i]
  simp_rw [integral_const_mul]
  rfl

/-- The tested density error in terms of the tested density. -/
theorem tst_rT (C : Ctx h ℓ R f ψ Ψ) {c : Fin m → ℝ} {V' : Pos d → ℝ} {e : ℕ → ℝ}
    {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ} (g : Gd h ℓ f ψ c V' e φ θ) (i : Fin m) :
    tst R ψ (fun x => rT h f φ θ x / h) i =
      (h ^ d * tst R ψ (rhoT φ θ) i - tst R ψ f i) / h := by
  have hψ : Continuous (ψ i) := (C.test.1 i).continuous
  have hρ : Continuous (rhoT φ θ) := (g.eig.state_facts g.occ).2.1
  have hf := C.f_smooth.continuous
  have h1 : ∀ x, ψ i x * (rT h f φ θ x / h) =
      h⁻¹ * (h ^ d * (ψ i x * rhoT φ θ x) - ψ i x * f x) := fun x => by
    change ψ i x * ((h ^ d * rhoT φ θ x - f x) / h) = _
    ring
  unfold tst
  simp_rw [h1]
  have i1 : IntegrableOn (fun x => h ^ d * (ψ i x * rhoT φ θ x)) (BR d R) := intB (by fun_prop)
  have i2 : IntegrableOn (fun x => ψ i x * f x) (BR d R) := intB (hψ.mul hf)
  rw [integral_const_mul, integral_sub i1 i2, integral_const_mul]
  ring

end Ctx

/-! ## 3. The points of the ground states -/

/-- The point `(T, s, N)` of a ground state. -/
def pt (h R : ℝ) (f : Pos d → ℝ) (ψ : Fin m → Pos d → ℝ) (c : EuclideanSpace ℝ (Fin m))
    (e : ℕ → ℝ) (φ : ℕ → Pos d → ℂ) (θ : ℕ → ℝ) : ℝ × EuclideanSpace ℝ (Fin m) × ℝ :=
  (h ^ d * ∑' i, θ i * e i + h * ∑ i, c i * tst R ψ f i,
    WithLp.toLp 2 (tst R ψ fun x => rT h f φ θ x / h), ∑' i, θ i)

/-- The points of all ground states for `V_c`. -/
def GS (h ℓ R : ℝ) (f : Pos d → ℝ) (ψ Ψ : Fin m → Pos d → ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    Set (ℝ × EuclideanSpace ℝ (Fin m) × ℝ) :=
  {p | ∃ e φ θ, Gd h ℓ f ψ (fun i => c i) (pV Ψ fun i => c i) e φ θ ∧ p = pt h R f ψ c e φ θ}

namespace Ctx

variable {h ℓ R : ℝ} {f : Pos d → ℝ} {ψ Ψ : Fin m → Pos d → ℝ}

/-- The comparison of two ground states, `h^d` times the inequality of `states_min`, in terms of the
points. -/
theorem slope (C : Ctx h ℓ R f ψ Ψ) (c c' : EuclideanSpace ℝ (Fin m)) {e : ℕ → ℝ}
    {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (g : Gd h ℓ f ψ (fun i => c' i) (pV Ψ fun i => c' i) e φ θ) :
    (pt h R f ψ c' e φ θ).1 - h ^ 2 * ⟪c - c', (pt h R f ψ c' e φ θ).2.1⟫_ℝ =
      h ^ d * (∑' i, θ i * e i + ∫ x in tcell d ℓ, (pot d f h (pV Ψ fun i => c' i) x -
        pot d f h (pV Ψ fun i => c i) x) * rhoT φ θ x) + h * ∑ i, c i * tst R ψ f i := by
  obtain ⟨-, hρ, hρp, -⟩ := g.eig.state_facts g.occ
  have h1 : ∫ x in tcell d ℓ, (pot d f h (pV Ψ fun i => c' i) x -
      pot d f h (pV Ψ fun i => c i) x) * rhoT φ θ x =
      h * ∑ i, (c' i - c i) * tst R ψ (rhoT φ θ) i := by
    rw [← C.integral_pV (fun i => c' i - c i) hρ hρp, ← integral_const_mul]
    congr 1
    funext x
    have : pV Ψ (fun i => c' i - c i) x = pV Ψ (fun i => c' i) x - pV Ψ (fun i => c i) x := by
      simp only [pV, sub_mul, Finset.sum_sub_distrib]
    rw [this]; unfold pot; ring
  have h2 : ⟪c - c', (pt h R f ψ c' e φ θ).2.1⟫_ℝ =
      ∑ i, (c i - c' i) * ((h ^ d * tst R ψ (rhoT φ θ) i - tst R ψ f i) / h) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (pt h R f ψ c' e φ θ).2.1 i = tst R ψ (fun x => rT h f φ θ x / h) i := rfl
    rw [this, C.tst_rT g i]
    simp [mul_comm]
  have hh := C.hh.ne'
  rw [h1, h2]
  simp only [pt, Finset.mul_sum, mul_add]
  rw [add_sub_assoc, add_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- `|c|² = ∫ V_c²`. -/
theorem norm_sq (hψ : Test R ψ)
    (hon : ∀ i j, ∫ x in BR d R, ψ i x * ψ j x = if i = j then 1 else 0)
    (c : EuclideanSpace ℝ (Fin m)) {V' : Pos d → ℝ}
    (hV : ∀ x ∈ BR d R, V' x = ∑ i, c i * ψ i x) : ∫ x in BR d R, V' x ^ 2 = ‖c‖ ^ 2 := by
  have hc : ∀ i, Continuous (ψ i) := fun i => (hψ.1 i).continuous
  have h1 : ∫ x in BR d R, V' x ^ 2 =
      ∫ x in BR d R, ∑ i, ∑ j, c i * c j * (ψ i x * ψ j x) :=
    setIntegral_congr_fun measurableSet_ball fun x hx => by
      simp only [hV x hx, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i j, Integrable (fun x => c i * c j * (ψ i x * ψ j x))
      (volume.restrict (BR d R)) := fun i j => intB (((hc i).mul (hc j)).const_mul _)
  rw [h1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul, hon]
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

/-! ## 4. The properties of the ground states -/

section Dual

variable {A₁ A₂ : ℝ} {χ₀ : Pos d → ℝ}

theorem dual_min (C : Ctx h ℓ R f ψ Ψ) (c c' : EuclideanSpace ℝ (Fin m))
    (p p' : ℝ × EuclideanSpace ℝ (Fin m) × ℝ) (hp : p ∈ GS h ℓ R f ψ Ψ c)
    (hp' : p' ∈ GS h ℓ R f ψ Ψ c') : p.1 ≤ p'.1 - h ^ 2 * ⟪c - c', p'.2.1⟫_ℝ := by
  obtain ⟨e₁, φ₁, θ₁, g₁, rfl⟩ := hp
  obtain ⟨e₂, φ₂, θ₂, g₂, rfl⟩ := hp'
  rw [C.slope c c' g₂]
  have h1 := (states_min C.hd C.hℓ C.hh (C.pot_smooth _) (C.pot_per _) (C.pot_smooth _)
    (C.pot_per _) g₁.eig g₁.occ g₂.eig g₂.occ).1
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg C.hh.le d)
  change _ + _ ≤ _
  linarith

theorem dual_eq (C : Ctx h ℓ R f ψ Ψ) (c c' : EuclideanSpace ℝ (Fin m))
    (p p' : ℝ × EuclideanSpace ℝ (Fin m) × ℝ) (hp : p ∈ GS h ℓ R f ψ Ψ c)
    (hp' : p' ∈ GS h ℓ R f ψ Ψ c') (h1 : p'.1 - h ^ 2 * ⟪c - c', p'.2.1⟫_ℝ ≤ p.1) :
    ∃ q ∈ GS h ℓ R f ψ Ψ c, q.2 = p'.2 := by
  obtain ⟨e₁, φ₁, θ₁, g₁, rfl⟩ := hp
  obtain ⟨e₂, φ₂, θ₂, g₂, rfl⟩ := hp'
  rw [C.slope c c' g₂] at h1
  change _ + _ ≤ h ^ d * _ + _ at h1
  have h2 := le_of_mul_le_mul_left (le_of_add_le_add_right h1) (pow_pos C.hh d)
  obtain ⟨e, φ, θ, hE, hO, h3, h4⟩ := (states_min C.hd C.hℓ C.hh (C.pot_smooth _) (C.pot_per _)
    (C.pot_smooth _) (C.pot_per _) g₁.eig g₁.occ g₂.eig g₂.occ).2 h2
  refine ⟨_, ⟨e, φ, θ, C.gd _ hE hO, rfl⟩, ?_⟩
  have h5 : rT h f φ θ = rT h f φ₂ θ₂ := by
    funext x
    change h ^ d * rhoT φ θ x - f x = h ^ d * rhoT φ₂ θ₂ x - f x
    rw [h3]
  simp only [pt, h4, h5]

theorem dual_convex (C : Ctx h ℓ R f ψ Ψ) (c : EuclideanSpace ℝ (Fin m))
    (p p' : ℝ × EuclideanSpace ℝ (Fin m) × ℝ) (hp : p ∈ GS h ℓ R f ψ Ψ c)
    (hp' : p' ∈ GS h ℓ R f ψ Ψ c) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ GS h ℓ R f ψ Ψ c, q.2 = t • p.2 + (1 - t) • p'.2 := by
  obtain ⟨e₁, φ₁, θ₁, g₁, rfl⟩ := hp
  obtain ⟨e₂, φ₂, θ₂, g₂, rfl⟩ := hp'
  obtain ⟨e, φ, θ, hE, hO, h3, h4⟩ := states_convex C.hd C.hℓ C.hh (C.pot_smooth _)
    (C.pot_per _) g₁.eig g₁.occ g₂.eig g₂.occ ht
  have g := C.gd _ hE hO
  refine ⟨_, ⟨e, φ, θ, g, rfl⟩, Prod.ext ?_ h4⟩
  ext i
  change tst R ψ (fun x => rT h f φ θ x / h) i = t * tst R ψ (fun x => rT h f φ₁ θ₁ x / h) i +
    (1 - t) * tst R ψ (fun x => rT h f φ₂ θ₂ x / h) i
  rw [C.tst_rT g, C.tst_rT g₁, C.tst_rT g₂]
  have hψ : Continuous (ψ i) := (C.test.1 i).continuous
  have c1 : Continuous (rhoT φ₁ θ₁) := (g₁.eig.state_facts g₁.occ).2.1
  have c2 : Continuous (rhoT φ₂ θ₂) := (g₂.eig.state_facts g₂.occ).2.1
  have h5 : tst R ψ (rhoT φ θ) i =
      t * tst R ψ (rhoT φ₁ θ₁) i + (1 - t) * tst R ψ (rhoT φ₂ θ₂) i := by
    unfold tst
    have i1 : IntegrableOn (fun x => t * (ψ i x * rhoT φ₁ θ₁ x)) (BR d R) := intB (by fun_prop)
    have i2 : IntegrableOn (fun x => (1 - t) * (ψ i x * rhoT φ₂ θ₂ x)) (BR d R) :=
      intB (by fun_prop)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    congr 1
    funext x
    rw [h3]; ring
  rw [h5]; ring

/-- The potentials converge uniformly if the coefficients converge. -/
theorem pot_tendsto (C : Ctx h ℓ R f ψ Ψ) {c : ℕ → EuclideanSpace ℝ (Fin m)}
    {c₀ : EuclideanSpace ℝ (Fin m)} (hc : Tendsto c atTop (𝓝 c₀)) :
    TendstoUniformly (fun n => pot d f h (pV Ψ fun i => c n i)) (pot d f h (pV Ψ fun i => c₀ i))
      atTop := by
  -- a bound of the `Ψ_i`
  have hB : ∀ i, ∃ M, ∀ x, |Ψ i x| ≤ M := fun i => by
    have h1 := NextOrder.Fourth.Rods.R10.isBounded_centredCell d ℓ
    obtain ⟨M, hM⟩ := h1.isCompact_closure.exists_bound_of_continuousOn
      (C.smooth i).continuous.continuousOn
    refine ⟨M, fun x => ?_⟩
    obtain ⟨a, ha, -⟩ := (isTiling_centredCell (d := d) C.hℓ).existsUnique x
    rw [← C.per i a x]
    exact hM _ (subset_closure ha)
  choose M hM using hB
  have hci : ∀ i, Tendsto (fun n => c n i) atTop (𝓝 (c₀ i)) := fun i =>
    ((PiLp.continuous_apply 2 _ i).tendsto c₀).comp hc
  have h2 : Tendsto (fun n => h * ∑ i, |c₀ i - c n i| * M i) atTop (𝓝 0) := by
    have : Tendsto (fun n => h * ∑ i, |c₀ i - c n i| * M i) atTop
        (𝓝 (h * ∑ i, |c₀ i - c₀ i| * M i)) :=
      (tendsto_finsetSum _ fun i _ =>
        ((tendsto_const_nhds.sub (hci i)).abs.mul_const _)).const_mul _
    simpa using this
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h2.eventually (gt_mem_nhds hε)] with n hn x
  refine lt_of_le_of_lt ?_ hn
  have h3 : pot d f h (pV Ψ fun i => c₀ i) x - pot d f h (pV Ψ fun i => c n i) x =
      h * ∑ i, (c₀ i - c n i) * Ψ i x := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    unfold pot pV; ring
  rw [Real.dist_eq, h3, abs_mul, abs_of_pos C.hh]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) C.hh.le
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM i x) (abs_nonneg _)

theorem dual_compact (C : Ctx h ℓ R f ψ Ψ) (c : ℕ → EuclideanSpace ℝ (Fin m))
    (c₀ : EuclideanSpace ℝ (Fin m)) (p : ℕ → ℝ × EuclideanSpace ℝ (Fin m) × ℝ)
    (hc : Tendsto c atTop (𝓝 c₀)) (hp : ∀ n, p n ∈ GS h ℓ R f ψ Ψ (c n)) :
    ∃ q ∈ GS h ℓ R f ψ Ψ c₀, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun j => p (ns j)) atTop (𝓝 q) := by
  choose e φ θ g hpt using hp
  obtain ⟨ns, e', θ', φ', hns, hE, hO, h1, h2, h3⟩ := states_compact C.hd C.hℓ C.hh
    (fun n => C.pot_smooth _) (fun n => C.pot_per _) (C.pot_smooth _) (C.pot_per _)
    (C.pot_tendsto hc) (fun n => (g n).eig) fun n => (g n).occ
  have g' := C.gd _ hE hO
  refine ⟨_, ⟨e', φ', θ', g', rfl⟩, ns, hns, ?_⟩
  simp_rw [hpt]
  have hci : ∀ i, Tendsto (fun j => c (ns j) i) atTop (𝓝 (c₀ i)) := fun i =>
    ((PiLp.continuous_apply 2 _ i).tendsto c₀).comp (hc.comp hns.tendsto_atTop)
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ h1)
  · exact (h2.const_mul _).add
      ((tendsto_finsetSum _ fun i _ => (hci i).mul_const _).const_mul _)
  · refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    -- `∫_{B_R} ψ_i ρ` is an integral over the torus against `Ψ_i`
    have h4 : ∀ {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ} {V : Pos d → ℝ} {c : Fin m → ℝ},
        Gd h ℓ f ψ c V e φ θ →
          ∫ x in tcell d ℓ, Ψ i x * rhoT φ θ x = tst R ψ (rhoT φ θ) i := by
      intro e φ θ V c g
      obtain ⟨-, hρ, hρp, -⟩ := g.eig.state_facts g.occ
      have h5 := C.integral_pV (Pi.single i 1) hρ hρp
      have h6 : pV Ψ (Pi.single i 1) = Ψ i := by
        funext x; simp [pV, Pi.single_apply]
      rw [h6] at h5
      rw [h5]; simp [Pi.single_apply]
    have h7 := h3 (Ψ i) (C.smooth i).continuous
    rw [h4 g'] at h7
    have h8 := h7.congr fun j => h4 (g (ns j))
    have h9 := ((h8.const_mul (h ^ d)).sub_const (tst R ψ f i)).div_const h
    rw [← C.tst_rT g'] at h9
    exact h9.congr fun j => (C.tst_rT (g (ns j)) i).symm

/-- The inner product `⟨c, s - μb⟩` is `∫ V_c (r_γ/h - μχ₀)`. -/
theorem inner_eq (C : Ctx h ℓ R f ψ Ψ) (hχ : Continuous χ₀) (c : EuclideanSpace ℝ (Fin m))
    {V' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (g : Gd h ℓ f ψ (fun i => c i) V' e φ θ) (μ : ℝ) :
    ⟪c, (pt h R f ψ c e φ θ).2.1 - μ • WithLp.toLp 2 (tst R ψ χ₀)⟫_ℝ =
      ∫ x in BR d R, V' x * (rT h f φ θ x / h - μ * χ₀ x) := by
  have hψ : ∀ i, Continuous (ψ i) := fun i => (C.test.1 i).continuous
  have hr : Continuous (rT h f φ θ) := cont_rT g.eig g.occ C.f_smooth.continuous
  have h1 : ∫ x in BR d R, V' x * (rT h f φ θ x / h - μ * χ₀ x) =
      ∫ x in BR d R, ∑ i, c i * (ψ i x * (rT h f φ θ x / h - μ * χ₀ x)) :=
    setIntegral_congr_fun measurableSet_ball fun x hx => by
      simp only [g.eq x (C.hB hx), Finset.sum_mul, mul_assoc]
  rw [h1, integral_finsetSum _ fun i _ => intB (by have := hψ i; fun_prop), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hψ i
  have i1 : IntegrableOn (fun x => ψ i x * (rT h f φ θ x / h)) (BR d R) := intB (by fun_prop)
  have i2 : IntegrableOn (fun x => μ * (ψ i x * χ₀ x)) (BR d R) := intB (by fun_prop)
  have h2 : ∀ x, ψ i x * (rT h f φ θ x / h - μ * χ₀ x) =
      ψ i x * (rT h f φ θ x / h) - μ * (ψ i x * χ₀ x) := fun x => by ring
  rw [integral_const_mul]
  simp_rw [h2]
  rw [integral_sub i1 i2, integral_const_mul]
  change (tst R ψ (fun x => rT h f φ θ x / h) i - μ * tst R ψ χ₀ i) * c i = _
  rw [mul_comm]
  rfl

/-- **The a priori bound on the sphere** `|c| = A₁`: `∫ V_c (r_γ/h - μχ₀) > 0`.  Indeed `r_γ/h` is
`n₀V_c` up to `A₂`, and `A₁n₀ > A₂|B_R|^{1/2} + ‖χ₀‖`. -/
theorem sphere_pos (C : Ctx h ℓ R f ψ Ψ) (hχ : Continuous χ₀) (hA1 : 0 < A₁) (hA2 : 0 ≤ A₂)
    {V' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ} {c : Fin m → ℝ}
    (g : Gd h ℓ f ψ c V' e φ θ) (hV : ∫ x in BR d R, V' x ^ 2 = A₁ ^ 2)
    (hap : ∀ x ∈ BR d R, |rT h f φ θ x / h - nz d f x * V' x| ≤ A₂)
    (hA : ∀ x ∈ BR d R, A₂ * √(volume.real (BR d R)) + √(∫ x in BR d R, χ₀ x ^ 2) <
      A₁ * nz d f x) {μ : ℝ} (hμ : |μ| ≤ 1) :
    0 < ∫ x in BR d R, V' x * (rT h f φ θ x / h - μ * χ₀ x) := by
  have hr : Continuous (rT h f φ θ) := cont_rT g.eig g.occ C.f_smooth.continuous
  have hVc : Continuous V' := g.smooth.continuous
  have hn : Continuous (nz d f) := nz_cont C.f_pos C.f_smooth.continuous
  set K := A₂ * √(volume.real (BR d R)) + √(∫ x in BR d R, χ₀ x ^ 2) with hK
  -- `A₁ ∫ n₀V² > K ∫ V²`
  have h1 : 0 < ∫ x in BR d R, (A₁ * nz d f x - K) * V' x ^ 2 := by
    have h0 : 0 ≤ᵐ[volume.restrict (BR d R)] fun x => (A₁ * nz d f x - K) * V' x ^ 2 :=
      (ae_restrict_iff' measurableSet_ball).2 <| .of_forall fun x hx =>
        mul_nonneg (by linarith [hA x hx]) (sq_nonneg _)
    refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h2 => ?_
    have h3 := (integral_eq_zero_iff_of_nonneg_ae h0 (intB (by fun_prop))).1 h2.symm
    have h4 : ∫ x in BR d R, V' x ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h3, ae_restrict_mem measurableSet_ball] with x h5 hx
      have h6 : A₁ * nz d f x - K ≠ 0 := by linarith [hA x hx]
      exact (mul_eq_zero.1 h5).resolve_left h6
    rw [hV] at h4
    exact absurd h4 (by positivity)
  have i1 : IntegrableOn (fun x => nz d f x * V' x ^ 2) (BR d R) := intB (by fun_prop)
  have i2 : IntegrableOn (fun x => V' x ^ 2) (BR d R) := intB (by fun_prop)
  have h2 : ∫ x in BR d R, (A₁ * nz d f x - K) * V' x ^ 2 =
      A₁ * (∫ x in BR d R, nz d f x * V' x ^ 2) - K * A₁ ^ 2 := by
    rw [← hV, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    congr 1; funext x; ring
  have h3 : K * A₁ < ∫ x in BR d R, nz d f x * V' x ^ 2 := by
    rw [h2] at h1
    have : A₁ * (K * A₁) < A₁ * ∫ x in BR d R, nz d f x * V' x ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_left this hA1.le
  -- the two error terms
  have h4 : ∫ x in BR d R, |V' x| ≤ √(volume.real (BR d R)) * A₁ :=
    (le_abs_self _).trans (abs_integral_le hVc.abs hA1.le (by simp only [sq_abs]; exact hV.le))
  have h5 : |∫ x in BR d R, V' x * χ₀ x| ≤ A₁ * √(∫ x in BR d R, χ₀ x ^ 2) := by
    have := Dyn.abs_integral_mul_le (memB (R := R) hVc) (memB (R := R) hχ)
    rwa [hV, Real.sqrt_sq hA1.le] at this
  have i3 : IntegrableOn (fun x => A₂ * |V' x|) (BR d R) := intB (by fun_prop)
  have i4 : IntegrableOn (fun x => μ * (V' x * χ₀ x)) (BR d R) := intB (by fun_prop)
  have h6 : ∫ x in BR d R, (nz d f x * V' x ^ 2 - A₂ * |V' x| - μ * (V' x * χ₀ x)) ≤
      ∫ x in BR d R, V' x * (rT h f φ θ x / h - μ * χ₀ x) := by
    refine setIntegral_mono_on ((i1.sub i3).sub i4) (intB (by fun_prop)) measurableSet_ball
      fun x hx => ?_
    have h7 : |V' x * (rT h f φ θ x / h - nz d f x * V' x)| ≤ A₂ * |V' x| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hap x hx) (abs_nonneg _)
    linarith [neg_le_of_abs_le h7]
  have i5 : IntegrableOn (fun x => nz d f x * V' x ^ 2 - A₂ * |V' x|) (BR d R) := i1.sub i3
  rw [integral_sub i5 i4, integral_sub i1 i3, integral_const_mul, integral_const_mul] at h6
  have h7 : μ * ∫ x in BR d R, V' x * χ₀ x ≤ A₁ * √(∫ x in BR d R, χ₀ x ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (∫ x in BR d R, V' x * χ₀ x), abs_nonneg μ]
  have h8 := mul_le_mul_of_nonneg_left h4 hA2
  have h9 : K * A₁ = A₂ * (√(volume.real (BR d R)) * A₁) + A₁ * √(∫ x in BR d R, χ₀ x ^ 2) := by
    rw [hK]; ring
  linarith

/-- The condition `stat` of (8.3) says that `s = μb`. -/
theorem stat_iff (C : Ctx h ℓ R f ψ Ψ) (hχ : Continuous χ₀) (c : EuclideanSpace ℝ (Fin m))
    {V' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (g : Gd h ℓ f ψ (fun i => c i) V' e φ θ) (μ : ℝ) :
    (∀ i, ∫ x in BR d R, ψ i x * (rT h f φ θ x / h - μ * χ₀ x) = 0) ↔
      (pt h R f ψ c e φ θ).2.1 = μ • WithLp.toLp 2 (tst R ψ χ₀) := by
  have hr : Continuous (rT h f φ θ) := cont_rT g.eig g.occ C.f_smooth.continuous
  have h1 : ∀ i, ∫ x in BR d R, ψ i x * (rT h f φ θ x / h - μ * χ₀ x) =
      tst R ψ (fun x => rT h f φ θ x / h) i - μ * tst R ψ χ₀ i := fun i => by
    have := (C.test.1 i).continuous
    have i1 : IntegrableOn (fun x => ψ i x * (rT h f φ θ x / h)) (BR d R) := intB (by fun_prop)
    have i2 : IntegrableOn (fun x => μ * (ψ i x * χ₀ x)) (BR d R) := intB (by fun_prop)
    have h2 : ∀ x, ψ i x * (rT h f φ θ x / h - μ * χ₀ x) =
        ψ i x * (rT h f φ θ x / h) - μ * (ψ i x * χ₀ x) := fun x => by ring
    simp_rw [h2]
    rw [integral_sub i1 i2, integral_const_mul]
    rfl
  simp_rw [h1, sub_eq_zero]
  exact ⟨fun h => by ext i; exact h i, fun h i => congrArg (fun s => s i) h⟩

/-- From a point of `GS` to a solution of (8.3). -/
theorem sol_of (C : Ctx h ℓ R f ψ Ψ) (hχ : Continuous χ₀)
    (hon : ∀ i j, ∫ x in BR d R, ψ i x * ψ j x = if i = j then 1 else 0) {μ : ℝ}
    {c : EuclideanSpace ℝ (Fin m)} (hc : ‖c‖ < A₁) {p : ℝ × EuclideanSpace ℝ (Fin m) × ℝ}
    (hp : p ∈ GS h ℓ R f ψ Ψ c) (hs : p.2.1 = μ • WithLp.toLp 2 (tst R ψ χ₀)) :
    ∃ c V' e φ θ, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ ∧ ∑' i, θ i = p.2.2 := by
  obtain ⟨e, φ, θ, g, rfl⟩ := hp
  refine ⟨_, _, e, φ, θ, ⟨g, ?_, (C.stat_iff hχ c g μ).2 hs⟩, rfl⟩
  rw [norm_sq C.test hon c fun x hx => g.eq x (C.hB hx)]
  exact pow_lt_pow_left₀ hc (norm_nonneg _) two_ne_zero

/-- From a solution of (8.3) to a point of `GS`. -/
theorem of_sol (C : Ctx h ℓ R f ψ Ψ) (hχ : Continuous χ₀) (hA1 : 0 < A₁)
    (hon : ∀ i j, ∫ x in BR d R, ψ i x * ψ j x = if i = j then 1 else 0) {μ : ℝ}
    {c : Fin m → ℝ} {V' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (S : Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ) :
    ∃ c : EuclideanSpace ℝ (Fin m), ‖c‖ < A₁ ∧ ∃ p ∈ GS h ℓ R f ψ Ψ c,
      p.2.1 = μ • WithLp.toLp 2 (tst R ψ χ₀) ∧ p.2.2 = ∑' i, θ i := by
  have g : Gd h ℓ f ψ (fun i => WithLp.toLp 2 c i) V' e φ θ := S.toGd
  have h1 := C.V_eq g
  refine ⟨WithLp.toLp 2 c, ?_, _, ⟨e, φ, θ, h1 ▸ g, rfl⟩, (C.stat_iff hχ _ g μ).1 S.stat, rfl⟩
  have h2 := S.norm
  rw [norm_sq C.test hon (WithLp.toLp 2 c) fun x hx => g.eq x (C.hB hx)] at h2
  exact lt_of_pow_lt_pow_left₀ 2 hA1.le h2

end Dual

end Ctx

end NextOrder.OneTheorem.Upper.D2

namespace NextOrder.OneTheorem.Upper

open D2

/-- **N14 (Lemma 10).**  Existence of solutions of (8.3) for `|μ| ≤ 1`; all particle numbers between
those of two solutions for the same `μ`; the sets of the `μ` with a solution of at least, or of at
most, `t` particles are closed. -/
theorem n14 : N14 := by
  intro d hd2 h ℓ R A₁ A₂ f χ₀ m ψ hh hℓ hR hB hf hfp hfper hT hon hχ _ hap hA
  have hd : 1 ≤ d := by omega
  choose Ψ h1 h2 h3 using fun i => exists_extension hd hℓ hR hB (hT.1 i) (hT.2 i)
  have C : Ctx h ℓ R f ψ Ψ := ⟨hd, hh, hℓ, hB, hf, hfp, hfper, hT, h1, h2, h3⟩
  have hχc := hχ.continuous
  have h0 : (0 : Pos d) ∈ BR d R := Metric.mem_ball_self hR
  -- `A₂ ≥ 0`, from the ground state for `c = 0`; so `A₁ > 0`
  have hA2 : 0 ≤ A₂ := by
    obtain ⟨e, φ, θ, g⟩ := C.exists_gd 0
    refine (abs_nonneg _).trans (hap _ _ e φ θ g ?_ 0 h0)
    have : ∀ x, pV Ψ 0 x = 0 := fun x => by simp [pV]
    simp only [this]
    simpa using sq_nonneg A₁
  have hA1 : 0 < A₁ := by
    have h4 := hA 0 h0
    have h5 := nz_pos hd hfp (0 : Pos d)
    have h6 : 0 < A₁ * nz d f 0 := lt_of_le_of_lt (by positivity) h4
    exact pos_of_mul_pos_left h6 h5.le
  have D : DualData (h ^ 2) A₁ (WithLp.toLp 2 (tst R ψ χ₀)) (GS h ℓ R f ψ Ψ) := by
    refine ⟨by positivity, hA1, fun c => ?_, C.dual_min, C.dual_eq, C.dual_convex,
      C.dual_compact, fun c p μ hc hp hμ => ?_⟩
    · obtain ⟨e, φ, θ, g⟩ := C.exists_gd fun i => c i
      exact ⟨_, e, φ, θ, g, rfl⟩
    · obtain ⟨e, φ, θ, g, rfl⟩ := hp
      have h4 := Ctx.norm_sq hT hon c fun x hx => g.eq x (hB hx)
      rw [hc] at h4
      rw [C.inner_eq hχc c g μ]
      exact C.sphere_pos hχc hA1 hA2 g h4 (hap _ _ e φ θ g h4.le) hA hμ
  refine ⟨fun μ hμ => ?_, ?_, ?_⟩
  · obtain ⟨c, hc, p, hp, hs⟩ := D.exists_sol hμ
    obtain ⟨c, V', e, φ, θ, S, -⟩ := C.sol_of hχc hon hc hp hs
    exact ⟨c, V', e, φ, θ, S⟩
  · intro μ _ c V' e φ θ c₂ V₂ e₂ φ₂ θ₂ S₁ S₂ t ht
    obtain ⟨c₁, hc₁, p₁, hp₁, hs₁, hN₁⟩ := C.of_sol hχc hA1 hon S₁
    obtain ⟨c₂, -, p₂, hp₂, hs₂, hN₂⟩ := C.of_sol hχc hA1 hon S₂
    rw [← hN₁, ← hN₂] at ht
    obtain ⟨p, hp, hs, hN⟩ := D.between hp₁ hp₂ hs₁ hs₂ ht
    obtain ⟨c, V', e, φ, θ, S, hS⟩ := C.sol_of hχc hon hc₁ hp hs
    exact ⟨c, V', e, φ, θ, S, hS.trans hN⟩
  · have key : ∀ I : Set ℝ, IsClosed I → IsClosed {μ : ℝ | |μ| ≤ 1 ∧
        ∃ c V' e φ θ, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ ∧ ∑' i, θ i ∈ I} := fun I hI => by
      convert D.closed hI using 1
      ext μ
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨c, V', e, φ, θ, S, hN⟩
        obtain ⟨c, hc, p, hp, hs, hp2⟩ := C.of_sol hχc hA1 hon S
        exact ⟨c, hc, p, hp, hs, hp2 ▸ hN⟩
      · rintro ⟨c, hc, p, hp, hs, hN⟩
        obtain ⟨c, V', e, φ, θ, S, hS⟩ := C.sol_of hχc hon hc hp hs
        exact ⟨c, V', e, φ, θ, S, hS ▸ hN⟩
    exact fun t => ⟨key (Ici t) isClosed_Ici, key (Iic t) isClosed_Iic⟩

end NextOrder.OneTheorem.Upper
