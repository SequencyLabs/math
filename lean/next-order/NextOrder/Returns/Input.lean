module

public import NextOrder.Dynamics.Nodes
public import NextOrder.Stub.C1
public import NextOrder.Stub.D1
public import NextOrder.Stub.O1
public import NextOrder.Stub.O2
public import NextOrder.Stub.O3
public import NextOrder.Stub.O4
public import NextOrder.Stub.O5

/-!
# The inputs of the density theorem

From PACKETS, for packets of width `√h` and trajectories of `m(p) - W`: `Ret.packet_prop`
(propagation), `Ret.packet_mem`, `Ret.packet_mult`, `Ret.packet_eval`, `Ret.packet_sup`,
`Ret.packet_decay`.  From DYNAMICS: `Ret.dyn_input`.  Hand-over to ASSEMBLY: `orbSum_re`, the two
sums over the returns are equal, including signs, phases and the factors `2π`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos evol fourierMul mulFn checkLp toTest IsBessel dirichlet tfConst IsH1Density MemH1)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {g : Geom} {W V ρ : Pos d → ℝ}

/-- The flow `Ψ` of `m(p) - W` consists of trajectories in the sense of PACKETS. -/
theorem traj_flowM {Bn : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 Bn m) (hW : CbB 1 Bn W) (z : Phase d) :
    Traj m W (fun t => (flowM m W t z).1) (fun t => (flowM m W t z).2) := by
  have h := (Dyn.isGlobalFlow_flowM hm hW).hasDerivAt
  exact ⟨fun t => (h t z).fst, fun t => (h t z).snd⟩

/-- (P-prop): the propagation bound in the form of RETURNS, `T = 1`. -/
theorem Ret.packet_prop {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (M : ℝ) (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (z : Phase d) (s : ℝ), |s| ≤ M → ∀ (u : L2 d) (c : ℝ),
      0 ≤ c → (cen h z).InW k c u → (cen h (flowM C.m W s z)).InW k (A * c)
        (Ug h C.m (fun x => W x + h * V x) (-s) u) := by
  obtain ⟨Bn, h1, h2, h3⟩ := Ret.exists_bounds C hW
  obtain ⟨A, hA, key⟩ := Op.propagation (d := d) Bn k M
  refine ⟨A, hA, fun h hh hh1 z s hs u c hc hu => ?_⟩
  have h0 := (Dyn.isGlobalFlow_flowM h1 h2).zero z
  have h4 := key h 1 hh hh1 le_rfl C.m W V h1 h2 h3 _ _ (traj_flowM h1 h2 z) s (by simp [hs])
    c u hc
  simp only [h0, mul_one, div_one] at h4
  exact h4 hu

/-- (P-packet). -/
theorem Ret.packet_mem (k : ℕ) (β : ℕ → ℕ → ℝ) : ∃ A, 0 ≤ A ∧ ∀ v : 𝓢(Pos d, ℂ),
    (∀ i j x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j v x‖ ≤ β i j) → ∀ h, 0 < h → ∀ z : Phase d,
      (cen h z).InW k A (pk h z v) := by
  obtain ⟨A, hA, key⟩ := Op.InW_pkt (d := d) k β
  exact ⟨A, hA, fun v hv h hh z => key v hv _ (Real.sqrt_pos.2 hh) (Real.sqrt_pos.2 hh)⟩

/-- (P-mult). -/
theorem Ret.packet_mult (k : ℕ) (f : 𝓢(Pos d, ℂ)) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
    ∀ (z : Phase d) (c : ℝ) (u : L2 d), 0 ≤ c → (cen h z).InW k c u →
      (cen h z).InW k (A * c) (fourierMul (fun ζ => f ((2 * Real.pi * h) • ζ)) u) := by
  obtain ⟨A, hA, key⟩ := Op.InW_fourierMul (d := d) k f
  refine ⟨A, hA, fun h hh hh1 z c u hc hu => ?_⟩
  have := key (cen h z) (Real.sqrt_pos.2 hh) (Real.sqrt_pos.2 hh) (Real.sqrt_le_one.2 hh1) c u hc hu
  simpa only [cen, Real.mul_self_sqrt hh.le] using this

theorem rpow_sqrt {h : ℝ} (hh : 0 < h) (d : ℕ) :
    h ^ (d / 4 : ℝ) * √h ^ (-(d / 2 : ℝ)) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  ring_nf; exact Real.rpow_zero h

/-- (P-eval), with the factor `h^{d/4}` of RETURNS. -/
theorem Ret.packet_eval (n l : ℕ) (f : 𝓢(Pos d, ℂ)) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 →
    ∀ (z : Phase d) (x : Pos d) (u : L2 d) (c : ℝ), 0 ≤ c → (cen h z).InW (d + n + l) c u →
      h ^ (d / 4 : ℝ) * ‖⟪pt h x f, u⟫_ℂ‖ ≤
        A * c * ((1 + ‖x - z.1‖ / √h) ^ n)⁻¹ * ((1 + ‖z.2‖) ^ l)⁻¹ := by
  obtain ⟨A, hA, key⟩ := Op.inner_pt_decay f n l
  refine ⟨A, hA, fun h hh hh1 z x u c hc hu => ?_⟩
  have := key (cen h z) (Real.sqrt_pos.2 hh) (Real.sqrt_pos.2 hh) (Real.sqrt_le_one.2 hh1) x c u
    hc hu
  simp only [cen, Real.mul_self_sqrt hh.le] at this
  calc _ ≤ h ^ (d / 4 : ℝ) * (A * c * √h ^ (-(d / 2 : ℝ)) * ((1 + ‖x - z.1‖ / √h) ^ n)⁻¹ *
        ((1 + ‖z.2‖) ^ l)⁻¹) := by gcongr
    _ = (h ^ (d / 4 : ℝ) * √h ^ (-(d / 2 : ℝ))) * (A * c * ((1 + ‖x - z.1‖ / √h) ^ n)⁻¹ *
        ((1 + ‖z.2‖) ^ l)⁻¹) := by ring
    _ = _ := by rw [rpow_sqrt hh, one_mul]

/-- (P-sup): small in `L²` and bounded in the class implies small at a point. -/
theorem Ret.packet_sup : ∃ A, 0 ≤ A ∧ ∀ (f : 𝓢(Pos d, ℂ)) (F : ℝ), (∀ p, ‖f p‖ ≤ F) →
    ∀ h, 0 < h → ∀ (x : Pos d) (z : Phase d) (ψ : L2 d) (c R : ℝ), 1 ≤ R → 0 ≤ c →
      (cen h z).InW (d + 1) c ψ →
      h ^ (d / 4 : ℝ) * ‖⟪pt h x f, ψ⟫_ℂ‖ ≤ A * F * (R ^ (d / 2 : ℝ) * ‖ψ‖ + R⁻¹ * c) := by
  obtain ⟨A, hA, key⟩ := Op.inner_pt_interp (d := d)
  refine ⟨A, hA, fun f F hF h hh x z ψ c R hR hc hψ => ?_⟩
  have := key f F hF (cen h z) (Real.sqrt_pos.2 hh) (Real.sqrt_pos.2 hh) x c R ψ hc hR hψ
  simp only [cen, Real.mul_self_sqrt hh.le] at this
  calc _ ≤ h ^ (d / 4 : ℝ) * (A * F * √h ^ (-(d / 2 : ℝ)) *
        (R ^ (d / 2 : ℝ) * ‖ψ‖ + R⁻¹ * c)) := by gcongr
    _ = (h ^ (d / 4 : ℝ) * √h ^ (-(d / 2 : ℝ))) * (A * F *
        (R ^ (d / 2 : ℝ) * ‖ψ‖ + R⁻¹ * c)) := by ring
    _ = _ := by rw [rpow_sqrt hh, one_mul]

/-- (P-decay). -/
theorem Ret.packet_decay {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (n k : ℕ)
    (f₁ f₂ : 𝓢(Pos d, ℂ)) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (M : ℝ) (hM : ∀ t, M ≤ |t| → w t = 0) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (x : Pos d) (z : Phase d), h ^ (d / 4 : ℝ) *
      ‖∫ t : ℝ, w t * ⟪pt h x f₁, Ug h C.m (fun x => W x + h * V x) t (pkf h z f₂ (gau0 0))⟫_ℂ‖ ≤
        A * ((1 + |C.m z.2 - W z.1| / √h) ^ n)⁻¹ * ((1 + ‖z.2‖) ^ n)⁻¹ *
          ∫ s in Icc (-M) M, ((1 + ‖x - (flowM C.m W (-s) z).1‖ / √h) ^ k)⁻¹ := by
  obtain ⟨Bn, h1, h2, h3⟩ := Ret.exists_bounds C hW
  obtain ⟨A, hA, key⟩ := Op.packet_time_decay Bn f₁ f₂ (gau0 (d := d) 0) k n n M hw hM
  refine ⟨A, hA, fun h hh hh1 x z => ?_⟩
  have h0 := (Dyn.isGlobalFlow_flowM h1 h2).zero z
  have h4 := key C.m W V h1 h2 h3 _ _ (traj_flowM h1 h2 z) h hh hh1 x
  simp only [h0] at h4
  have h5 : h ^ (d / 4 : ℝ) * h ^ (-(d / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  rw [mul_right_comm A, mul_right_comm (A * _), mul_right_comm (A * _ * _)]
  linear_combination (A * ((1 + |C.m z.2 - W z.1| / √h) ^ n)⁻¹ * ((1 + ‖z.2‖) ^ n)⁻¹ *
    ∫ s in Icc (-M) M, ((1 + ‖x - (flowM C.m W (-s) z).1‖ / √h) ^ k)⁻¹) * h5

/-- (Y-loops) and (Y-good) for almost every point and direction. -/
theorem Ret.dyn_input (hd : 2 ≤ d) (hW : IsPotential W) :
    (∀ᵐ y ∂((volume : Measure (Pos d)).prod (sphMeas d)), ∀ t : ℝ,
      (flow W t (shellPoint W y)).1 = y.1 → flow W t (shellPoint W y) = shellPoint W y) ∧
    ∀ᵐ y ∂((volume : Measure (Pos d)).prod (sphMeas d)), shellPoint W y ∈ closedPts W →
      GoodReturn W (shellPoint W y) :=
  ⟨(Dyn.ae_liouvilleOn_iff hW.measurable hW.pos).1 (Dyn.loops hd hW),
    (Dyn.ae_liouvilleOn_iff hW.measurable hW.pos).1 (Dyn.goodReturn_ae hd hW)⟩

/-- The sums over the returns of RETURNS and of ASSEMBLY: signs, phases and factors `2π`
agree. -/
theorem orbSum_re (hW : IsPotential W) (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) {z : Phase d}
    (hz : z ∈ closedPts W) :
    (orbSum W V (hatR f) h z).re = (hatR f 0).re + ksum W f h V z := by
  have hτ := (Dyn.period_spec hW hz).1
  rw [orbSum, ite_eq_left hz, Complex.add_re, ksum]
  congr 3
  funext k
  split_ifs with hk
  · rfl
  rw [mul_assoc]
  congr 1
  have hμ : (-1 : ℂ) ^ (k * (signExp W z : ℤ)) =
      cexp ((k * (signExp W z : ℤ) : ℤ) * (Real.pi * I)) := by
    rw [Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [hμ, ← Complex.exp_add]
  congr 1
  have e : phase W h z - orbitMean W V z / frequency W z =
      -(action W z) / (2 * Real.pi * h) + (signExp W z : ℝ) / 2 -
        orbInt W V z (period W z) / (2 * Real.pi) := by
    rw [phase, orbitMean, frequency, orbInt]; field_simp
  rw [e]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp
  ring

end NextOrder
