import Results.Wall.Carleman.Fields
import Results.Wall.Carleman.Pd

/-! The region that contains the support, and the functions on it (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos)

noncomputable section

namespace Results.Wall.Carl

variable {n : ℕ} {ρ r₀ δ : ℝ}

/-- The parameters: `ρ`, the inner radius `r₀` and `δ`. -/
structure Good (ρ r₀ δ : ℝ) : Prop where
  ρ0 : 0 < ρ
  r0 : 0 < r₀
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 8

/-- The closed set that contains the support. -/
def Sset (ρ r₀ δ : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {z | r₀ ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ δ * ell ρ z}

/-- An open neighbourhood of it. -/
def Uset (ρ r₀ δ : ℝ) (n : ℕ) : Set (Pos (n + 2)) :=
  {z | r₀ / 2 < ‖z 0‖ ∧ r₀ / (2 * δ) < ell ρ z ∧ ‖z 0‖ < 3 * δ / 2 * ell ρ z
    ∧ ‖z 0‖ < 3 * δ / 2}

/-- `ℓ` is continuous. -/
theorem cont_ell (hρ : 0 < ρ) : Continuous (ell ρ : Pos (n + 2) → ℝ) :=
  (sb_ell hρ).1.continuous

/-- The support set is closed. -/
theorem isClosed_S (hρ : 0 < ρ) : IsClosed (Sset ρ r₀ δ n) :=
  (isClosed_le continuous_const (continuous_apply 0).norm).inter
    (isClosed_le (continuous_apply 0).norm (continuous_const.mul (cont_ell hρ)))

/-- The neighbourhood is open. -/
theorem isOpen_U (hρ : 0 < ρ) : IsOpen (Uset ρ r₀ δ n) := by
  have h1 : Continuous fun z : Pos (n + 2) => ‖z 0‖ := (continuous_apply 0).norm
  have h2 : Continuous fun z : Pos (n + 2) => 3 * δ / 2 * ell ρ z :=
    continuous_const.mul (cont_ell hρ)
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const (cont_ell hρ)).inter
    ((isOpen_lt h1 h2).inter (isOpen_lt h1 continuous_const)))

/-- `ℓ` is at most one. -/
theorem ell_le_one (hρ : 0 < ρ) {z : Pos (n + 2)} (h : 0 < ell ρ z) : ell ρ z ≤ 1 :=
  ((ell_smooth hρ n).2.2 z h).1

/-- What holds at a point of the neighbourhood. -/
structure InU (ρ r₀ δ : ℝ) {n : ℕ} (z : Pos (n + 2)) : Prop where
  r0 : r₀ / 2 < ‖z 0‖
  l0 : r₀ / (2 * δ) < ell ρ z
  q1 : ‖z 0‖ < 3 * δ / 2 * ell ρ z
  r1 : ‖z 0‖ < 3 * δ / 2

/-- The inequalities of a point of the neighbourhood. -/
theorem InU.of_mem {z : Pos (n + 2)} (h : z ∈ Uset ρ r₀ δ n) : InU ρ r₀ δ z :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The support set lies in the neighbourhood. -/
theorem S_sub_U (G : Good ρ r₀ δ) : Sset ρ r₀ δ n ⊆ Uset ρ r₀ δ n := by
  rintro z ⟨h1, h2⟩
  have hr := G.r0
  have hδ := G.δ0
  have hl : 0 < ell ρ z := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  have hl1 := ell_le_one G.ρ0 hl
  refine ⟨by linarith, ?_, by nlinarith, by nlinarith⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

variable {z : Pos (n + 2)}

/-- `|x|` is positive in the region. -/
theorem InU.r (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : 0 < ‖z 0‖ :=
  lt_trans (by have := G.r0; positivity) h.r0

/-- `ℓ` is positive in the region. -/
theorem InU.l (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : 0 < ell ρ z :=
  lt_trans (by have := G.r0; have := G.δ0; positivity) h.l0

/-- `|x|` is at most one in the region. -/
theorem InU.le1 (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : ‖z 0‖ ≤ 1 := by
  have := h.r1; have := G.δ1; linarith

/-- `q` is positive in the region. -/
theorem InU.q0 (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : 0 < qq ρ z :=
  div_pos (h.r G) (h.l G)

/-- `q` is small in the region. -/
theorem InU.qlt (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : qq ρ z < 3 * δ / 2 :=
  (div_lt_iff₀ (h.l G)).2 h.q1

/-- `x` is nonzero in the region. -/
theorem InU.ne (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : z 0 ≠ 0 :=
  norm_pos_iff.1 (h.r G)

/-! ### Smooth functions of `(x, ℓ)` -/

def rr (r₀ : ℝ) (p : E3 × ℝ) : ℝ := √(fl (r₀ ^ 2 / 4) (‖p.1‖ ^ 2))
def ll (r₀ δ : ℝ) (p : E3 × ℝ) : ℝ := fl (r₀ / (2 * δ)) p.2
def qf (r₀ δ : ℝ) (p : E3 × ℝ) : ℝ := rr r₀ p / ll r₀ δ p
def pf (r₀ δ : ℝ) (p : E3 × ℝ) : ℝ := -Real.log (qf r₀ δ p) + qf r₀ δ p

/-- The smooth `|x|` is positive. -/
theorem rr_pos (G : Good ρ r₀ δ) (p : E3 × ℝ) : 0 < rr r₀ p :=
  Real.sqrt_pos.2 (fl_pos (by have := G.r0; positivity) _)

/-- The smooth `ℓ` is positive. -/
theorem ll_pos (G : Good ρ r₀ δ) (p : E3 × ℝ) : 0 < ll r₀ δ p :=
  fl_pos (by have := G.r0; have := G.δ0; positivity) _

/-- The smooth `q` is positive. -/
theorem qf_pos (G : Good ρ r₀ δ) (p : E3 × ℝ) : 0 < qf r₀ δ p :=
  div_pos (rr_pos G p) (ll_pos G p)

/-- The smooth `|x|` is smooth. -/
theorem rr_smooth (G : Good ρ r₀ δ) : ContDiff ℝ ∞ (rr r₀) :=
  ((fl_contDiff _).comp (contDiff_fst.norm_sq ℝ)).sqrt fun _ =>
    (fl_pos (by have := G.r0; positivity) _).ne'

/-- The smooth `ℓ` is smooth. -/
theorem ll_smooth : ContDiff ℝ ∞ (ll r₀ δ) := (fl_contDiff _).comp contDiff_snd

/-- The smooth `q` is smooth. -/
theorem qf_smooth (G : Good ρ r₀ δ) : ContDiff ℝ ∞ (qf r₀ δ) :=
  (rr_smooth G).div ll_smooth fun p => (ll_pos G p).ne'

/-- The smooth `φ` is smooth. -/
theorem pf_smooth (G : Good ρ r₀ δ) : ContDiff ℝ ∞ (pf r₀ δ) :=
  ((qf_smooth G).log fun p => (qf_pos G p).ne').neg.add (qf_smooth G)

/-- The smooth `|x|` equals `|x|` in the region. -/
theorem rr_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (l : ℝ) : rr r₀ (z 0, l) = ‖z 0‖ := by
  have hr := G.r0
  have h0 := h.r0
  rw [rr, fl_eq (by positivity), Real.sqrt_sq (norm_nonneg _)]
  simp only
  nlinarith

/-- The smooth `ℓ` equals `ℓ` in the region. -/
theorem ll_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (x : E3) : ll r₀ δ (x, ell ρ z) = ell ρ z :=
  fl_eq (by have := G.r0; have := G.δ0; positivity) h.l0.le

/-- The smooth `q` equals `q` in the region. -/
theorem qf_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : qf r₀ δ (z 0, ell ρ z) = qq ρ z := by
  rw [qf, rr_eq G h, ll_eq G h, qq]

/-- The smooth `φ` equals `φ` in the region. -/
theorem pf_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : pf r₀ δ (z 0, ell ρ z) = phi ρ z := by
  rw [pf, qf_eq G h, phi]

/-! ### The global versions of the weight and of the field -/

/-- The smooth version of `φ`. -/
def Phi (ρ r₀ δ : ℝ) {n : ℕ} (z : Pos (n + 2)) : ℝ := pf r₀ δ (sx (z 0), ell ρ z)

/-- The global phase is smooth. -/
theorem Phi_smooth (G : Good ρ r₀ δ) : ContDiff ℝ ∞ (Phi ρ r₀ δ : Pos (n + 2) → ℝ) :=
  (pf_smooth G).comp ((sb_sx.1).prodMk (sb_ell G.ρ0).1)

/-- The global phase equals `φ` in the region. -/
theorem Phi_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Phi ρ r₀ δ z = phi ρ z := by
  rw [Phi, sx_eq (h.le1 G), pf_eq G h]

/-- The region is a neighbourhood of its points. -/
theorem U_nhds (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Uset ρ r₀ δ n ∈ 𝓝 z :=
  (isOpen_U G.ρ0).mem_nhds ⟨h.r0, h.l0, h.q1, h.r1⟩

/-- Partial derivatives of `φ`. -/
theorem pd_phi (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) (a : Fin 3) :
    pd (phi ρ) j a z = pd (Phi ρ r₀ δ) j a z := by
  refine pd_congr ?_
  filter_upwards [U_nhds G h] with y hy
  exact (Phi_eq G (InU.of_mem hy)).symm

/-- The smooth version of the field `𝖷`, cut off in `x`. -/
def Xg (ρ r₀ δ : ℝ) {n : ℕ} (z : Pos (n + 2)) : Pos (n + 2) :=
  Fin.cons (cutF ρ (fun p => -(1 - qf r₀ δ p)) z • sx (z 0)) fun j =>
    cutF ρ (fun p => ‖p.1‖ ^ 2 * (1 - qf r₀ δ p) / ll r₀ δ p) z • gl ρ j z

/-- The `x`-component of the cut field. -/
theorem Xg_zero (z : Pos (n + 2)) :
    Xg ρ r₀ δ z 0 = cutF ρ (fun p => -(1 - qf r₀ δ p)) z • sx (z 0) := rfl

/-- The other components of the cut field. -/
theorem Xg_succ (z : Pos (n + 2)) (j : Fin (n + 1)) :
    Xg ρ r₀ δ z j.succ
      = cutF ρ (fun p => ‖p.1‖ ^ 2 * (1 - qf r₀ δ p) / ll r₀ δ p) z • gl ρ j z := rfl

/-- The radial factor of the field is smooth. -/
theorem fX_smooth (G : Good ρ r₀ δ) :
    ContDiff ℝ ∞ fun p : E3 × ℝ => ‖p.1‖ ^ 2 * (1 - qf r₀ δ p) / ll r₀ δ p :=
  ((contDiff_fst.norm_sq ℝ).mul (contDiff_const.sub (qf_smooth G))).div ll_smooth
    fun p => (ll_pos G p).ne'

/-- The cut field is smooth and bounded. -/
theorem Xg_sb (G : Good ρ r₀ δ) : SmoothBdd (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2)) := by
  have h : ∀ i : Fin (n + 2), SmoothBdd fun z : Pos (n + 2) => Xg ρ r₀ δ z i := by
    refine Fin.cases ?_ fun j => ?_
    · exact sb_smul (sb_cutF G.ρ0 (f := fun p => -(1 - qf r₀ δ p))
        (contDiff_const.sub (qf_smooth G)).neg) sb_sx
    · exact sb_smul (sb_cutF G.ρ0 (fX_smooth G)) (sb_gl G.ρ0 j)
  exact sb_pi h

/-- The cut field is a near field. -/
theorem Xg_near (G : Good ρ r₀ δ) : NearField ρ (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2)) := by
  have hb := fun f => blind_cutF (n := n) G.ρ0 f
  have hbs : Blind ρ (fun z : Pos (n + 2) => sx (z 0)) := blind_fun G.ρ0 fun x _ => sx x
  refine ⟨Xg_sb G, fun z z' h => ?_, fun π z => ?_, fun z a ha => ?_, ?_⟩
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have e : sx (z 0) = sx (z' 0) := hbs.2 z z' h
      rw [Xg_zero, Xg_zero, (hb _).2 z z' h, e]
    · rw [Xg_succ, Xg_succ, (hb _).2 z z' h]
      refine Fin.cases ?_ (fun a => ?_) j
      · rw [gl_zero, gl_zero, h.2.1]
      · have e : grad3 (chi ρ) (spec z a) = grad3 (chi ρ) (spec z' a) := by
          by_cases ha : ‖spec z a‖ < 6 * ρ ∨ ‖spec z' a‖ < 6 * ρ
          · rw [h.2.2 a ha]
          · push Not at ha
            rw [grad3_chi_zero G.ρ0 ha.1, grad3_chi_zero G.ρ0 ha.2]
        rw [gl_succ, gl_succ, e]
  · funext i
    have h0 : (z ∘ liftP π) 0 = z 0 := rfl
    have h1 : (z ∘ liftP π) 1 = z 1 := rfl
    refine Fin.cases ?_ (fun j => ?_) i
    · change _ = Xg ρ r₀ δ z 0
      rw [Xg_zero, Xg_zero, (hb _).1 π z, h0]
    · refine Fin.cases ?_ (fun a => ?_) j
      · change _ = Xg ρ r₀ δ z (Fin.succ 0)
        rw [Xg_succ, Xg_succ, (hb _).1 π z, gl_zero, gl_zero, h1]
      · change _ = Xg ρ r₀ δ z (π a).succ.succ
        have h2 : spec (z ∘ liftP π) a = spec z (π a) := rfl
        rw [Xg_succ, Xg_succ, (hb _).1 π z, gl_succ, gl_succ, h2]
  · change Xg ρ r₀ δ z a.succ.succ = 0
    rw [Xg_succ, gl_succ, grad3_chi_zero G.ρ0 ha]
    simp
  · refine ⟨cutF ρ (fun p => ‖p.1‖ ^ 2 * (1 - qf r₀ δ p) / ll r₀ δ p),
      fun y => (1 / 2 : ℝ) • -grad3 (chi ρ) y, sb_cutF G.ρ0 (fX_smooth G), hb _,
      (grad3_contDiff (chi_contDiff ρ)).neg.const_smul _, fun y hy => ?_, fun z a => ?_⟩
    · simp [grad3_chi_zero G.ρ0 hy]
    · change Xg ρ r₀ δ z a.succ.succ = _
      rw [Xg_succ, gl_succ]

/-- The cut field equals `carX` in the region. -/
theorem Xg_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) : Xg ρ r₀ δ z = carX ρ z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Xg ρ r₀ δ z 0 = -(1 - qq ρ z) • z 0
    rw [Xg_zero, cutF_eq (h.le1 G), sx_eq (h.le1 G), qf_eq G h]
  · change Xg ρ r₀ δ z j.succ = WithLp.toLp 2 fun a =>
      ‖z 0‖ ^ 2 * ((1 - qq ρ z) / ell ρ z) * (wt j.succ * pd (ell ρ) j.succ a z)
    rw [Xg_succ, cutF_eq (h.le1 G)]
    ext a
    simp only [PiLp.smul_apply, smul_eq_mul, qf_eq G h, ll_eq G h, pd_ell, mul_div_assoc]

/-- `𝖷_{ja} = |x|² ω_j ∂_{ja}φ`. -/
theorem Xg_phi (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) (a : Fin 3) :
    Xg ρ r₀ δ z j a = wt j * ‖z 0‖ ^ 2 * pd (Phi ρ r₀ δ) j a z := by
  rw [Xg_eq G h, carX_eq G.ρ0 (h.ne G) (h.l G), carG, pd_phi G h]
  ring

/-- The smooth version of the coefficient `|x|² ω_j`. -/
def Gg {n : ℕ} (j : Fin (n + 2)) (z : Pos (n + 2)) : ℝ := wt j * ‖sx (z 0)‖ ^ 2

/-- The cut weight is smooth and bounded. -/
theorem Gg_sb (j : Fin (n + 2)) : SmoothBdd (Gg j : Pos (n + 2) → ℝ) :=
  sb_mul (sb_const (wt j)) (sb_comp (contDiff_norm_sq ℝ) sb_sx)

/-- The cut weight equals `carG` in the region. -/
theorem Gg_eq (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) : Gg j z = carG j z := by
  rw [Gg, sx_eq (h.le1 G), carG, mul_comm]

/-- The cut weight equals `carG` near points of the region. -/
theorem Gg_ev (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) :
    (Gg j : Pos (n + 2) → ℝ) =ᶠ[𝓝 z] carG j := by
  filter_upwards [U_nhds G h] with y hy
  exact Gg_eq G (InU.of_mem hy) j

/-- The cut field equals `carX` near points of the region. -/
theorem Xg_ev (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) :
    (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2)) =ᶠ[𝓝 z] carX ρ := by
  filter_upwards [U_nhds G h] with y hy
  exact Xg_eq G (InU.of_mem hy)

/-- `[j = 0]`. -/
def d0 {n : ℕ} (j : Fin (n + 2)) : ℝ := if j = 0 then 1 else 0

/-- Partial derivatives of the cut weight. -/
theorem pd_Gg (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) (j : Fin (n + 2)) (a : Fin 3) :
    pd (Gg j) j a z = d0 j * (2 * z 0 a) := by
  have e : (Gg j : Pos (n + 2) → ℝ) =ᶠ[𝓝 z] fun y => wt j * ‖y 0‖ ^ 2 := by
    filter_upwards [U_nhds G h] with y hy
    rw [Gg, sx_eq ((InU.of_mem hy).le1 G)]
  rw [pd_congr e, pd_const_mul _ (differentiableAt_normSq z), pd_normSq]
  unfold d0
  split_ifs with hj
  · subst hj; simp [wt]
  · simp

/-- Partial derivatives of the phase are differentiable. -/
theorem diff_pdPhi (G : Good ρ r₀ δ) (j : Fin (n + 2)) (a : Fin 3) (z : Pos (n + 2)) :
    DifferentiableAt ℝ (fun y => pd (Phi ρ r₀ δ) j a y) z := by
  have h : ContDiff ℝ ∞ (fderiv ℝ (Phi ρ r₀ δ : Pos (n + 2) → ℝ)) :=
    (Phi_smooth G).fderiv_right le_rfl
  exact ((h.clm_apply contDiff_const).differentiable (by simp)) z

/-- The divergence of the field. -/
theorem dvg_Xg (G : Good ρ r₀ δ) (h : InU ρ r₀ δ z) :
    dvg (Xg ρ r₀ δ) z = 2 * ∑ a, z 0 a * pd (Phi ρ r₀ δ) 0 a z
      + ∑ j : Fin (n + 2), wt j * ‖z 0‖ ^ 2 * ∑ a, pd (pd (Phi ρ r₀ δ) j a) j a z := by
  have hX : DifferentiableAt ℝ (Xg ρ r₀ δ : Pos (n + 2) → Pos (n + 2)) z :=
    ((Xg_sb G).1.differentiable (by simp)) z
  rw [dvg_eq hX]
  have key : ∀ j a, pd (fun y => Xg ρ r₀ δ y j a) j a z
      = d0 j * (2 * z 0 a) * pd (Phi ρ r₀ δ) j a z
        + wt j * ‖z 0‖ ^ 2 * pd (pd (Phi ρ r₀ δ) j a) j a z := by
    intro j a
    have e : (fun y => Xg ρ r₀ δ y j a) =ᶠ[𝓝 z]
        fun y => Gg j y * pd (Phi ρ r₀ δ) j a y := by
      filter_upwards [U_nhds G h] with y hy
      rw [Xg_phi G (InU.of_mem hy), Gg, sx_eq ((InU.of_mem hy).le1 G)]
    rw [pd_congr e, pd_mul (((Gg_sb j).1.differentiable (by simp)) z) (diff_pdPhi G j a z),
      pd_Gg G h, Gg, sx_eq (h.le1 G)]
  have h0 : ∑ j : Fin (n + 2), ∑ a, d0 j * (2 * z 0 a) * pd (Phi ρ r₀ δ) j a z
      = 2 * ∑ a, z 0 a * pd (Phi ρ r₀ δ) 0 a z := by
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [d0, hj]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [d0, ite_true]; ring
  simp only [key, Finset.sum_add_distrib, h0, Finset.mul_sum]

end Results.Wall.Carl
