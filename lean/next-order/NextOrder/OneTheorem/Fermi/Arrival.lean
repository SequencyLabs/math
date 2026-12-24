module

public import NextOrder.OneTheorem.DefsOrbit
public import NextOrder.OneTheorem.Fermi.ArrivalPhase
public import NextOrder.Returns.SumReturns
public import NextOrder.Dynamics.Nodes

/-!
# One packet that arrives at the point `x` (package C2, node N12)

`arrival`: let the orbit of `z = (y,ξ₀)` on the energy shell be at `x` at the time `τ` and at no
other time of `[-b,b]`, and let `w(t) = 0` for `|t| ≥ b`.  Then the contribution `Fk` of the packet
with the momentum `ξ₀ + √h η` is asymptotic to `w(-τ) G(η) e^{i(δ_τ/h + ∫V)}`, `δ_τ = ∫_0^τ 2W(q)`,
with (`arrG`)

`G(η) = conj(f₁(p)) f₂(ξ₀) ∫ e^{-it² p·∇W(x)} G_{τ,η}(-2tp) dt`,  `(x,p) = Φ^τ z`.

This is `Ret.pointwise` for one arrival instead of all returns: `Ret.tendsto_sum_returns` with one
term, the bound `Ret.return_bound`, and `C2.arrival_limit` for the limit at the arrival.
The case `|τ| ≥ b` is included: then `w(-τ) = 0`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder.OneTheorem.C2

variable {d : ℕ} {W V : Pos d → ℝ}

/-- The amplitude of the packet that starts at `z` with the profile `g_η` and passes the position of
`Φ^τ z` at the time `τ`; `r` is the root of `det(A+iB)` along the orbit. -/
noncomputable def arrG (f₁ f₂ : 𝓢(Pos d, ℂ)) (W : Pos d → ℝ) (r : ℝ → ℂ) (z : Phase d) (τ : ℝ)
    (η : Pos d) : ℂ :=
  conj (f₁ (flow W τ z).2) * f₂ z.2 * amp (flow W τ z).2 (gradient W (flow W τ z).1)
    (gau (r τ) (cornerP (linFlow W τ z)) (cornerR (linFlow W τ z)) η)

/-- The packet with the momentum `ξ₀ + √h η` is the packet at `(y,ξ₀)` with the profile `g_η`. -/
theorem pkf_shift {h : ℝ} (hh : 0 < h) (z : Phase d) (f : 𝓢(Pos d, ℂ)) (η : Pos d) :
    pkf h (z.1, z.2 + √h • η) f (gau0 0) = pkf h z f (gau0 η) := by
  have h1 := Ret.pk_shift hh z.1 z.2 η 1
  rw [mul_one, one_smul] at h1
  rw [pkf, pkf, h1]

/-- One arrival, for the packets with the profiles `g_η`. -/
theorem arrival_aux {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (f₁ f₂ : 𝓢(Pos d, ℂ))
    {w : ℝ → ℂ} (hw : Continuous w) {M : ℝ} (hM : ∀ t, M ≤ |t| → w t = 0) {z : Phase d}
    (hz : z ∈ shell W) {r : ℝ → ℂ} (hr : IsRootAlong (fun t => linFlow W t z) r) {τ : ℝ}
    (hall : ∀ s, |s| ≤ M → (flow W s z).1 = (flow W τ z).1 → s = τ) (η : Pos d) :
    Tendsto (fun h : ℝ => ((h ^ (-(1 / 2 : ℝ) + d / 4) : ℝ) : ℂ) *
        (∫ s : ℝ, w s * ⟪pt h (flow W τ z).1 f₁, Ug h C.m (fun x => W x + h * V x) s
          (pkf h z f₂ (gau0 η))⟫_ℂ) -
      cexp (I * ((orbInt W (fun x => 2 * W x) z τ / h : ℝ) : ℂ)) *
        (w (-τ) * cexp (I * (orbInt W V z τ : ℂ)) * arrG f₁ f₂ W r z τ η)) (𝓝[>] 0) (𝓝 0) := by
  have hP := hW.isPotential
  have hflow := Dyn.continuous_flow_left hP z
  obtain ⟨c, τ₀, hc, hτ, hspeed⟩ := Ret.speed C hW
  obtain ⟨A, hA, hb⟩ := Ret.return_bound C hW f₁ f₂ hz η M
  obtain ⟨F, hF0, hF⟩ : ∃ F : ℝ, 0 ≤ F ∧ ∀ s, ‖w s‖ ≤ F := by
    have hcs : HasCompactSupport w :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
        fun s hs => by
          by_contra hcon
          exact hs (hM s (le_of_lt (not_le.1 fun hl => hcon (abs_le.1 hl))))
    obtain ⟨F, hF⟩ := hcs.exists_bound_of_continuous hw
    exact ⟨F, (norm_nonneg _).trans (hF 0), hF⟩
  -- the speed on the energy surface
  have hE : |C.m z.2 - W z.1| ≤ min (v₀ / 2) 1 := by
    have h1 : ‖z.2‖ ^ 2 = W z.1 := hz
    rw [C.m_eq _ (C.norm_lt hW.upper hz).le, h1, sub_self, abs_zero]
    exact le_min (half_pos hW.v₀_pos).le zero_le_one
  have hsp (s : ℝ) (hs : |s - τ| ≤ τ₀) :
      c * |s - τ| ≤ ‖(flow W τ z).1 - (flow W s z).1‖ := by
    have h1 := hspeed z hE s τ hs
    rwa [Dyn.flowM_eq_flow C hW hz, Dyn.flowM_eq_flow C hW hz, norm_sub_rev] at h1
  have hlim (u : ℝ) := arrival_limit C hW f₁ f₂ hz hr τ η u
  set z₁ : Phase d := flow W τ z with hz₁
  let β : ℝ → ℝ → ℂ := fun h s => w (-s) * (((h ^ (d / 4 : ℝ) : ℝ) : ℂ) *
    ⟪pt h z₁.1 f₁, Ug h C.m (fun x => W x + h * V x) (-s) (pkf h z f₂ (gau0 η))⟫_ℂ)
  have key := Ret.tendsto_sum_returns (β := β) (D := fun s => ‖z₁.1 - (flow W s z).1‖) (M := M)
    (S := {()}) (t := fun _ => τ) (θ := fun _ => orbInt W (fun x => 2 * W x) z τ) (C := F * A)
    (ℓ := fun _ u => w (-τ) * (conj (f₁ z₁.2) * f₂ z.2 * cexp (I * (orbInt W V z τ : ℂ)) *
        cexp (-(I * ((u ^ 2 * ⟪z₁.2, gradient W z₁.1⟫_ℝ : ℝ) : ℂ))) *
        gau (r τ) (cornerP (linFlow W τ z)) (cornerR (linFlow W τ z)) η (-(2 * u) • z₁.2)))
    hc hτ (by positivity) ?_ ?_ (by fun_prop) (fun s => norm_nonneg _) ?_ (fun _ _ => hsp) ?_
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij) ?_
  · refine key.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 < h := hh
    congr 1
    · rw [← integral_neg_eq_self (fun s : ℝ => w s * ⟪pt h z₁.1 f₁,
        Ug h C.m (fun x => W x + h * V x) s (pkf h z f₂ (gau0 η))⟫_ℂ)]
      simp only [β, mul_left_comm (w _)]
      rw [integral_const_mul, ← mul_assoc, ← ofReal_mul]
      congr 2
      rw [Real.rpow_add hh, Real.rpow_neg hh.le, Real.sqrt_eq_rpow]
    · rw [Finset.sum_singleton]
      congr 1
      rw [arrG, amp, ← hz₁, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      ring
  · -- continuity
    intro h hh hh1
    have h1 := Op.continuous_Ug_apply h C.m (fun x => W x + h * V x) (pkf h z f₂ (gau0 η))
    have h2 : Continuous fun s : ℝ => ⟪pt h z₁.1 f₁, Ug h C.m (fun x => W x + h * V x) (-s)
        (pkf h z f₂ (gau0 η))⟫_ℂ := continuous_const.inner (h1.comp continuous_neg)
    exact (hw.comp continuous_neg).mul (continuous_const.mul h2)
  · intro h s hs
    simp only [β]
    rw [hM _ (by rwa [abs_neg]), zero_mul]
  · -- the bound
    intro h hh hh1 s
    simp only [β]
    rcases le_or_gt M |s| with hs | hs
    · rw [hM _ (by rwa [abs_neg]), zero_mul, norm_zero]; positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc F]
      exact mul_le_mul (hF _) (hb h hh hh1 z₁.1 s hs.le) (by positivity) hF0
  · -- the only zero of the distance
    intro s hs h0
    exact ⟨(), Finset.mem_singleton_self _, hall s hs (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm⟩
  · -- the limit at the arrival
    intro _ _ u
    have h1 : Tendsto (fun h : ℝ => w (-(τ + √h * u))) (𝓝[>] 0) (𝓝 (w (-τ))) := by
      have : Continuous fun h : ℝ => w (-(τ + √h * u)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (h1.mul (hlim u)).congr fun h => ?_
    simp only [β]
    ring

end NextOrder.OneTheorem.C2

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-- **The limit of the contribution of one packet.** The function `G` depends on the orbit and on
`f₁, f₂`, and not on `w`, `V`, `b`; the phase is `∫ 2W + h∫V` along the orbit from `y` to `x`.  (`t
= -τ` is the time at which `e^{itH/h}` has moved the packet to `x`.) -/
theorem arrival {V₁ v₀ : ℝ} (C₀ : Cut d V₁) (f₁ f₂ : 𝓢(Pos d, ℂ)) {W : Pos d → ℝ}
    (hW : Pots W 0 v₀ V₁) {z : Phase d} (hz : z ∈ shell W) (τ : ℝ) :
    ∃ G : Pos d → ℂ, ∀ (b : ℝ) (w : ℝ → ℂ), 0 < b →
      (∀ s, |s| ≤ b → (flow W s z).1 = (flow W τ z).1 → s = τ) →
      ContDiff ℝ ∞ w → (∀ t, b ≤ |t| → w t = 0) → ∀ V, Pots W V v₀ V₁ → ∀ η : Pos d,
      Tendsto (fun h : ℝ =>
        Fk h C₀.m (fun x => W x + h * V x) f₁ f₂ w (flow W τ z).1 z.1 (z.2 + √h • η) -
          w (-τ) * G η * cexp (I * ((orbInt W (fun x => 2 * W x) z τ / h + orbInt W V z τ : ℝ) :
            ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hr := Dyn.isRootAlong_linFlow hW.isPotential z
  refine ⟨C2.arrG f₁ f₂ W (Dyn.pathRoot (Dyn.orbPath W z) (Dyn.orbVel W z) 0) z τ,
    fun b w _ hall hw hwb V hV η => ?_⟩
  refine (C2.arrival_aux C₀ hV f₁ f₂ hw.continuous hwb hz hr hall η).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Fk, C2.pkf_shift hh]
  congr 1
  rw [ofReal_add, mul_add, Complex.exp_add]
  ring

end NextOrder.OneTheorem.Upper
