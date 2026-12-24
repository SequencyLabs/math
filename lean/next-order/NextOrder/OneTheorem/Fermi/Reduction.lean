module

public import NextOrder.OneTheorem.Fermi.KernelCell
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.OneTheorem.Stub.B3
public import NextOrder.OneTheorem.Stub.B4

/-!
# Lemma 7: the reduction to a kernel

`n11 : N11`.  Let `Q_h = Q(H_V/h)`, `Y = Q_h² Y₀ Q_h²`, `D = B_{R+1/2} + ℓℤ^d`.  With the cut-off
`1_D`

    Tr gY = Tr (Y₀ Q_h² 1_D)(Q_h g Q_h) + Tr ((1 - 1_D) Q_h g)(1_{B_R} Y₀ Q_h³) .

The first term is estimated by the product of the Hilbert-Schmidt norms of `1_D Q_h²` and
`Q_h g Q_h`, the second one by the kernel of `Q_h` at a distance.  One cut-off is enough (the text
of `notes/onetheorem/PROOF.md` uses two).  The setting (comparison potential, frame) is
`C7.exists_setting`; the windows on `B_{R+1}` are `C7.window_ball`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.Upper

namespace C7

variable {d : ℕ}

/-- The hypotheses of `fixed_local`: `W` is a comparison potential for `ρ` on `B_{R+3}`. -/
structure Setting (ρ : Pos d → ℝ) (R : ℝ) (W : Pos d → ℝ) (v₀ V₁ : ℝ) (B₁ B : ℕ → ℝ) (K : ℝ) :
    Prop where
  hv : 0 < v₀
  hW : CbB 1 B₁ W
  hW1 : ∀ x, 3 * v₀ ≤ W x ∧ W x ≤ V₁
  hW2 : ∀ x, ‖x‖ ≤ R + 3 → W x = potential ρ x
  hK : V₁ + 3 ≤ K ^ 2
  hB : ∀ n, B₁ n ≤ B n
  hB1 : B₁ 1 + 1 ≤ B 1

/-- The comparison potential and the frames for `ρ`, `R`. -/
theorem exists_setting (hd : 1 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (R : ℝ) :
    ∃ (W : Pos d → ℝ) (v₀ V₁ : ℝ) (B₁ B : ℕ → ℝ) (K : ℝ) (C₀ : Cut d V₁) (χ : 𝓢(Pos d, ℂ)),
      Setting ρ R W v₀ V₁ B₁ B K ∧ ∀ T : ℝ, 0 < T → ∃ (t₀ : ℝ) (κ : ℝ → ℝ), t₀ ≤ T ∧
        LFrame B K v₀ t₀ C₀.m χ κ := by
  obtain ⟨W, v₀, V₁, B₁, hv, hW, hW1, hW2⟩ := exists_extension hd hρ R
  have hV : 0 ≤ V₁ := by linarith [(hW1 0).1, (hW1 0).2]
  obtain ⟨C₀, K, χ, B₀, hK, -, hG, -, h⟩ := exists_lframe d V₁ (B₁ 1 + 1) hv hV
  have h1 : max (B₀ 1) (B₁ 1) = B₀ 1 := max_eq_left (by linarith)
  refine ⟨W, v₀, V₁, B₁, fun n => max (B₀ n) (B₁ n), K, C₀, χ,
    ⟨hv, hW, hW1, hW2, hK, fun n => le_max_right _ _, by rw [h1]; exact hG⟩, fun T hT => ?_⟩
  obtain ⟨t₀, κ, ht, hF⟩ := h T hT
  exact ⟨t₀, κ, ht, hF _ (fun n => le_max_left _ _) h1⟩

variable {ρ : Pos d → ℝ} {R : ℝ} {W : Pos d → ℝ} {v₀ V₁ : ℝ} {B₁ B : ℕ → ℝ} {K t₀ : ℝ}
  {m : Pos d → ℝ} {χ : 𝓢(Pos d, ℂ)} {κ : ℝ → ℝ}

theorem tsum_window_nonneg {lam : ℝ → ℝ} {a : ℤ → ℝ} (h : IsWindow lam a) : 0 ≤ ∑' n, a n :=
  tsum_nonneg fun n => (h.nonneg n).trans (h.le n n ⟨le_rfl, by linarith⟩)

/-- **Windows on `B_{R+1}`** (Lemma 5.4), with a constant that does not depend on the window. -/
theorem window_ball (hd : 2 ≤ d) (hρ : ClassD ρ) (hR : 0 < R) (S : Setting ρ R W v₀ V₁ B₁ B K)
    (hF : LFrame B K v₀ t₀ m χ κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ → ℝ) (a : ℤ → ℝ), IsWindow lam a →
    ∀ (ε r₀ δ : ℝ) (A : ℕ → ℝ) {n : ℕ} {ψ : Fin n → Pos d → ℝ}, Test R ψ → ∀ A₁ : ℝ,
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
      Mix h ℓ f ψ A₁ c V' e φ θ → ∀ x, ‖x‖ ≤ R + 1 →
        h ^ (d - 1) * ∑' i, lam (e i / h) * ‖φ i x‖ ^ 2 ≤ C * ∑' n, a n := by
  obtain ⟨C, hC, h⟩ := unit_window (by lia : 1 ≤ d) K v₀ t₀ m χ κ
  refine ⟨C, hC, fun lam a hw ε r₀ δ A n ψ hψ A₁ => ?_⟩
  obtain ⟨B', q, hB', hB1', hloc⟩ := fixed_local hd hρ hR S.hv S.hW S.hW1 S.hW2 S.hK S.hB S.hB1
    ε r₀ δ A hψ A₁
  obtain ⟨k₀, hk₀, h1⟩ := h B' (hF.mono hB' hB1') q lam a hw
  filter_upwards [hloc, self_mem_nhdsWithin, Ioo_mem_nhdsGT hk₀] with h h2 h3 h4 ℓ f j F T c V' e φ
    θ M x hx
  exact h1 ℓ h x _ _ e φ h3 h4.2.le (h2 ℓ f j F T c V' e φ θ M x hx) x (by simp)

/-- **The kernel of `Q(H_V/h)` at a distance** (Lemma 4.4), at the points of `B_{R+1}`. -/
theorem far_ball (hd : 2 ≤ d) (hρ : ClassD ρ) (hR : 0 < R) (S : Setting ρ R W v₀ V₁ B₁ B K)
    (hF : LFrame B K v₀ t₀ m χ κ) {Q : ℝ → ℝ} (hQ : Band Q) (hQR : Rapid Q)
    (hs : ∀ t, t₀ ≤ |t| → hatR Q t = 0) (ε r₀ δ : ℝ) (A : ℕ → ℝ) {n : ℕ} {ψ : Fin n → Pos d → ℝ}
    (hψ : Test R ψ) (A₁ : ℝ) (N : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
      Mix h ℓ f ψ A₁ c V' e φ θ → ∀ y, ‖y‖ ≤ R + 1 →
        ∫ x in tcell d ℓ ∩ {x | ∀ a : Fin d → ℤ, 1 / 16 ≤ ‖x - y - latticeVec ℓ a‖},
          ‖tker h e φ Q x y‖ ^ 2 ≤ D * h ^ N := by
  obtain ⟨B', q, hB', hB1', hloc⟩ := fixed_local hd hρ hR S.hv S.hW S.hW1 S.hW2 S.hK S.hB S.hB1
    ε r₀ δ A hψ A₁
  obtain ⟨D, hD, h1⟩ := ker_far (hF.mono hB' hB1') (by lia : 1 ≤ d) hQ hQR hs q N
  refine ⟨D, hD, ?_⟩
  filter_upwards [hloc, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with h h2 h3 h4 ℓ f j F T c V'
    e φ θ M y hy
  have h5 := h1 0 (by norm_num) ℓ h y _ _ e φ h3 h4.2.le (h2 ℓ f j F T c V' e φ θ M y hy) y
    (by simp)
  simpa only [zero_div, sub_zero] using h5

/-- Facts on the torus for small `h`. -/
theorem torus_facts (hd : 2 ≤ d) (hρ : ClassD ρ) (hR : 0 < R) (ε r₀ δ : ℝ) (A : ℕ → ℝ) {n : ℕ}
    {ψ : Fin n → Pos d → ℝ} (hψ : Test R ψ) (A₁ : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ,
      Mix h ℓ f ψ A₁ c V' e φ θ → 0 < h ∧ h ≤ 1 ∧ 4 * R + 4 ≤ ℓ ∧
        BR d (R + 1) ⊆ centredCell d ℓ ∧ ContDiff ℝ ∞ (pot d f h V') ∧
        Geom.Invariant (pot d f h V') (.periodic ℓ) := by
  obtain ⟨W, v₀, V₁, B₁, B, K, C₀, χ, S, -⟩ := exists_setting (by lia : 1 ≤ d) hρ R
  obtain ⟨B', q, hB', hB1', hloc⟩ := fixed_local hd hρ hR S.hv S.hW S.hW1 S.hW2 S.hK S.hB S.hB1
    ε r₀ δ A hψ A₁
  filter_upwards [hloc, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    ball_in_Omega (by lia : 1 ≤ d) hρ (R + 1)] with h h2 h3 h4 h5 ℓ f j F T c V' e φ θ M
  have h6 := h2 ℓ f j F T c V' e φ θ M 0 (by simp; linarith)
  refine ⟨h3, h4.2.le, ?_, ball_in_cell T h3 h5, h6.smooth, h6.per⟩
  let x₀ : Pos d := EuclideanSpace.single ⟨0, by lia⟩ (R + 1 / 2)
  have h7 : ‖x₀‖ = R + 1 / 2 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  have h8 := T.inside x₀ (by
    have := h5 x₀ (by rw [mem_ball_zero_iff, h7]; linarith)
    have h9 : 0 < M0 d h := Real.rpow_pos_of_pos h3 _
    linarith)
  linarith

end C7

open C7 in
/-- **N11 (Lemma 7)**: reduction to the kernel of `Q²(H_V/h)`. -/
theorem n11 : N11 := by
  intro d hd ρ hρ ε r₀ hε hr₀
  refine ⟨1, one_pos, fun δ hδ hδ1 A R hR => ?_⟩
  obtain ⟨W, v₀, V₁, B₁, B, K, C₀, χ, S, hT⟩ := exists_setting (by lia : 1 ≤ d) hρ R
  obtain ⟨t₀, κ, -, hF⟩ := hT 1 one_pos
  refine ⟨t₀, hF.frame.ht₀, fun Q hQ0 _ hQB hQR hQs => ?_⟩
  obtain ⟨C, hC, hw⟩ := window_ball hd hρ hR S hF
  obtain ⟨a₄, ha₄⟩ := (rapid_pow hQR 3).exists_window fun s => pow_nonneg (hQ0 s) 4
  obtain ⟨a₆, ha₆⟩ := (rapid_pow hQR 5).exists_window fun s => pow_nonneg (hQ0 s) 6
  set L := C * ∑' n, a₄ n with hL
  set G := C * ∑' n, a₆ n with hG
  have hL0 : 0 ≤ L := mul_nonneg hC (tsum_window_nonneg ha₄)
  have hG0 : 0 ≤ G := mul_nonneg hC (tsum_window_nonneg ha₆)
  refine ⟨2 * (volume.real (BR d (R + 1 / 2)) * L), by positivity, fun m ψ A₁ n hψ => ?_⟩
  obtain ⟨D, hD, hfar⟩ := far_ball hd hρ hR S hF hQB hQR hQs ε r₀ δ A hψ A₁ n
  refine ⟨2 * (G * D) * volume.real (BR d R), ?_⟩
  filter_upwards [hfar, hw _ _ ha₄ ε r₀ δ A hψ A₁, hw _ _ ha₆ ε r₀ δ A hψ A₁,
    torus_facts hd hρ hR ε r₀ δ A hψ A₁] with h h1 h2 h3 h4 ℓ f j F T c V' e φ θ M y hy g
  obtain ⟨hh, hh1, hℓ, hcell, hu, hup⟩ := h4 ℓ f j F T c V' e φ θ M
  have h1 := h1 ℓ f j F T c V' e φ θ M
  have h2 := h2 ℓ f j F T c V' e φ θ M
  have h3 := h3 ℓ f j F T c V' e φ θ M
  have hη : 0 < h ^ (d - 1) := pow_pos hh _
  have hη1 : h ^ (d - 1) ≤ 1 := pow_le_one₀ hh.le hh1
  have key := reduction_eig (by lia : 1 ≤ d) M.eig (by linarith) hh hu hup hQ0 hQR (R := R)
    ((Metric.ball_subset_ball (by linarith)).trans hcell) hy (L := L / h ^ (d - 1))
    (G := G / h ^ (d - 1)) (E := D * h ^ n) (by positivity) (by positivity) (by positivity)
    (fun x hx => ?_) (fun x hx => ?_) (fun y hy => h1 y ?_) g
  · set X := ∫ x in BR d R, g x * ∑' i, y i * ‖φ i x‖ ^ 2 with hX
    set H := ∫ x in BR d R, ∫ y in BR d R, g x * g y * ‖tker h e φ (fun s => Q s ^ 2) x y‖ ^ 2
      with hH
    have e1 : ∫ x in BR d R, g x * (h ^ (d - 1) * ∑' i, y i * ‖φ i x‖ ^ 2) = h ^ (d - 1) * X := by
      rw [hX, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
    have e2 : ∫ x in BR d R, ∫ y in BR d R, g x * g y *
        (h ^ (d - 1) * ‖tker h e φ (fun s => Q s ^ 2) x y‖ ^ 2) = h ^ (d - 1) * H := by
      rw [hH, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by dsimp only; ring)
    rw [e1, e2, mul_pow]
    refine (mul_le_mul_of_nonneg_left key (sq_nonneg _)).trans ?_
    have e3 : (h ^ (d - 1)) ^ 2 * (2 * (volume.real (BR d (R + 1 / 2)) * (L / h ^ (d - 1))) * H +
        2 * (G / h ^ (d - 1) * (D * h ^ n)) * (volume.real (BR d R) * ‖g‖ ^ 2)) =
        2 * (volume.real (BR d (R + 1 / 2)) * L) * (h ^ (d - 1) * H) +
          h ^ (d - 1) * (2 * (G * D) * volume.real (BR d R) * h ^ n * ‖g‖ ^ 2) := by
      field_simp
    rw [e3]
    refine add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hη1)
  · rw [le_div_iff₀' hη]
    exact h2 x (by have := mem_ball_zero_iff.1 hx; linarith)
  · rw [le_div_iff₀' hη]
    exact h3 x (by have := mem_ball_zero_iff.1 hx; linarith)
  · have := mem_ball_zero_iff.1 hy; linarith

end NextOrder.OneTheorem.Upper
