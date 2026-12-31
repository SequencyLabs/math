/-
D69N formalization, the route to `WitnessHartree`: node M2a of `BLUEPRINT.md`, the neutral cell of a
good unit.  Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.CoreEnergy
public import D69N.Route.NeutralCellAuxCut
public import D69N.Route.NeutralCellAuxUpper
public import D69N.Route.StatementsStage2
public import D69N.Route.Tails

/-!
# Node M2a: the neutral cell of a good unit

`M2a_NeutralCell_holds`: the ground states `u_i` of a good unit, cut off to a ball of radius `b/2`
and normalised, satisfy all estimates of a neutral cell of radius `b`, with gap `¾ g`, energy
`E_Y(Z)` and an error `C e^{-b/C}`.

## Proof

`û_i = χ u_i/‖χ u_i‖`, `χ` the smooth symmetric cut-off, `1` if all `|x_j| ≤ b/4` and `0` if some
`|x_j| > b/2`.  By the scalar property `‖χ u_i‖² = κ` is the same for all `i`.  By T1 the mass `τ`
that the `u_i` have where `χ ≠ 1` is exponentially small, and `1 - τ ≤ κ ≤ 1`.

* *Frame, scalar property:* those of `u` for the functions `χ²`, `χ² F`.
* *Lower bound:* `form(f) ≥ E ‖f‖² + g defect_u(f)`; `‖u_i - û_i‖² ≤ 2 τ`, so `defect_u` may be
  replaced by `defect_û` at the cost of `C √τ ‖f‖²`; the debit `D` vanishes where the `û_i` live,
  hence `⟨∑_j D(x_j)⟩_f ≤ (Z A₀/b²) defect_û(f) ≤ (g/4) defect_û(f)`.
* *Trial states:* `form(û_0) ≤ E + C τ` by A7 and A8; then A10 (`M2a.exists_trial`).
* *Dipole:* `|⟨X⟩_û - ⟨X⟩_u| ≤ C (τ + δ + τ/δ)` for all `δ > 0`, since `∑_j |x_j|` has a second
  moment by T1; `δ = e^{-b/(8 C₁)}`, `τ = K δ²`.

`M2a.cell_of_good` is the statement for one `b`, with the smallness conditions as hypotheses.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace D69N

namespace M2a

open A9

variable {r Z : ℕ}

/-- **The neutral cell for one radius `b`.**  Let the states of a good unit have mass at most
`τ ≤ 1/2` where some `|x_j| > b/4`.  The hypotheses `h1`, `h2` say how large the error `η` has to
be; `L` is the constant of the gradient of the cut-off. -/
theorem cell_of_good {Y : Finset E3} {u : Fin (r + 1) → H1State Z} {g c lo hi A₀ : ℝ}
    (hU : GoodUnit Y Z u g c lo hi) {L : ℝ} (hL : ∀ (N : ℕ) (R : ℝ), 0 < R →
      ∀ (x : Pos N) (j : Fin N) (a : Fin 3),
        ‖partialDeriv (fun x => (cutoff N R x : ℂ)) j a x‖ ≤ L / R)
    (hW : ∀ s, Integrable fun x => sumNorm x ^ 2 * ‖(u 0).ψ s x‖ ^ 2)
    {b τ δ t η : ℝ} (hb : 0 < b) (hnear : ∀ a ∈ Y, ‖a‖ ≤ b / 8) (hD : Z * (A₀ / b ^ 2) ≤ g / 4)
    (hτ : τ ≤ 1 / 2) (hm : ∀ i, mass (u i).ψ (b / 4) ≤ τ) (hδ : 0 < δ) (ht : 0 ≤ t)
    (htτ : 2 * τ ≤ t ^ 2) (h1 : g * (2 * (r + 1) * t) ≤ η)
    (h2 : 6 * Z * (L / (b / 4)) ^ 2 * τ ≤ η) :
    ∃ û : Fin (r + 1) → Wavefn Z, IsNeutralCell (3 / 4 * g) A₀ b η 0 Y Z û (gsE Z Y) ∧
      ∀ a, |dip Y (û 0) a - dip Y (u 0).ψ a| ≤
        2 * τ * (1 + mean (u 0).ψ fun x => sumNorm x ^ 2)
          + δ * (mean (u 0).ψ fun x => sumNorm x ^ 2) + τ / δ := by
  have hR : 0 < b / 4 := by positivity
  have hu := hU.frame
  have hs := hU.scalar
  have hg := hU.gap_pos
  have hτ0 : 0 ≤ τ := le_trans (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    sq_nonneg _) (hm 0)
  have hu1 : ∀ i, nSq (u i).ψ = 1 := nSq_frame hu
  -- the common norm `κ` of the cut-off states
  set κ : ℝ := mean (u 0).ψ fun x => cutoff Z (b / 4) x ^ 2 with hκ
  have hκ1 : κ ≤ 1 := (mean_cutoff_sq (hu.1 0) (hu1 0) hR).2
  have hκτ : 1 - τ ≤ κ := by linarith [(mean_cutoff_sq (hu.1 0) (hu1 0) hR).1, hm 0]
  have hκ2 : 1 / 2 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκi : κ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hκ0 two_pos]
    linarith
  set F : Pos Z → ℝ := wt Z κ (b / 4) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_wt κ (b / 4)
  have hFm : Measurable F := hFs.continuous.measurable
  have hFM : ∃ M, ∀ x, |F x| ≤ M := ⟨_, abs_wt_le κ (b / 4)⟩
  have hFp : ∀ (π : Equiv.Perm (Fin Z)) x, F (x ∘ π) = F x := wt_comp_perm κ (b / 4)
  have hF1 : ∀ i, (mean (u i).ψ fun x => F x ^ 2) = 1 := fun i => by
    have h3 : (mean (u 0).ψ fun x => F x ^ 2) = 1 := by
      simp only [hF, wt_sq hκ0, mean, mul_assoc, integral_const_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hκ0.ne'
    have hM2 : ∃ M, ∀ x, |F x ^ 2| ≤ M := by simpa only [sq] using bdd_mul hFM hFM
    have h4 := scalar_eq hs (hFm.pow_const 2) hM2 (fun π x => by rw [hFp]) i i
    rw [ovl_mulW_self, ite_eq_left rfl, h3] at h4
    exact_mod_cast h4
  have hsupp : ∀ i, SuppIn (Metric.closedBall 0 (b / 2)) Finset.univ (mulW F (u i).ψ) :=
    fun i s x hx j _ => by
      have h3 : F x ≠ 0 := fun h => hx (by rw [mulW, h, Complex.ofReal_zero, zero_mul])
      rw [mem_closedBall_zero_iff]
      exact (wt_eq_zero hR h3 j).trans (by linarith)
  have hû : Frame fun i => mulW F (u i).ψ := frame_mulW hu hs hFm hFM hFp (hF1 0)
  refine ⟨fun i => mulW F (u i).ψ, ⟨hU.card_eq, hU.pos, fun a ha => ?_, hû,
    scalarOn_mulW hs hFm hFM hFp, hsupp, ?_, ?_⟩, fun a => ?_⟩
  · rw [sub_zero]
    exact hnear a ha
  · -- the lower bound
    intro D _ hD0 hDb f hf ha _
    have hfL : L2 f := fun s => (hf s).memLp_two
    have ha' := antisymm_iff_forall_perm.1 ha
    have hgap := (hU.gap (H1State.ofTestFunction f hf ha')).trans_eq
      (energy_ofTestFunction Y f hf ha')
    change gsE Z Y * nSq f + g * defect (fun i => (u i).ψ) f ≤ _ at hgap
    have h3 := defect_le_of_near hu hû ht (fun i => (nSq_sub_mulW_le (hu.1 i) (hu1 i) hFm hFM
      (hF1 i) (mul_wt_sq_le hκ0 hκ1 (b / 4))).trans (by linarith)) hfL
    have h4 := mean_le_defect hû (D := fun x => ∑ j, D (x j)) (B := Z * (A₀ / b ^ 2))
      (fun x => ⟨Finset.sum_nonneg fun j _ => (hD0 (x j)).1,
        (Finset.sum_le_sum fun j _ => (hD0 (x j)).2).trans (by simp)⟩)
      (fun i s x hx => Finset.sum_eq_zero fun j hj => hDb _ (mem_closedBall_iff_norm.1
        (hsupp i s x hx j hj))) hfL
    have h5 : 0 ≤ defect (fun i => mulW F (u i).ψ) f := by
      have h6 := mean_le_defect hû (D := fun _ => 0) (B := 1) (fun x => ⟨le_rfl, zero_le_one⟩)
        (fun _ _ _ _ => rfl) hfL
      simpa [mean] using h6
    have hn : 0 ≤ nSq f := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right hD h5
    have h7 := mul_le_mul_of_nonneg_left h3 hg.le
    have h8 := mul_le_mul_of_nonneg_right h1 hn
    push_cast at h7
    nlinarith
  · -- the trial states
    intro ε hε
    have hground : energy (1 / 2) 1 (ofFinset Y) (u 0) = gsE Z Y * (u 0).normSq := by
      rw [hU.ground 0, show (u 0).normSq = 1 from hu1 0, mul_one]
    obtain ⟨J, hJ, hE⟩ := exists_cut_state Y (u 0) hground hFs (abs_wt_le κ (b / 4))
      (measurableSet_out Z (b / 4)) fun x j a => norm_partialDeriv_wt hL κ hR x j a
    have hJ' : (fun s => (J s).ψ) = mulW F (u 0).ψ := funext hJ
    have hsq : (Real.sqrt κ)⁻¹ ^ 2 ≤ 2 := by rwa [inv_pow, Real.sq_sqrt hκ0.le]
    have hE' : ∑ s, sform (coulOn Y Finset.univ) (J s) ≤ gsE Z Y + η := by
      refine hE.trans ?_
      rw [nSq_mulW, hF1 0, mul_one, mul_pow]
      have hm0 := hm 0
      rw [mass] at hm0
      have h3 : 3 / 2 * Z * ((Real.sqrt κ)⁻¹ ^ 2 * (L / (b / 4)) ^ 2)
          * ∑ s, ∫ x in out Z (b / 4), ‖(u 0).ψ s x‖ ^ 2
          ≤ 3 / 2 * Z * (2 * (L / (b / 4)) ^ 2) * τ := by gcongr
      have h4 : 0 ≤ Z * (L / (b / 4)) ^ 2 * τ := by positivity
      linarith
    have hanti : Antisymm fun s => (J s).ψ := antisymm_iff_forall_perm.2 fun π s x => by
      rw [hJ, hJ, mulW, mulW, hFp, (u 0).antisymm]
      ring
    have h5 := exists_trial hanti hb (y := 0) (by rw [hJ']; exact hsupp 0)
      (by rw [hJ', nSq_mulW, hF1 0]) hE' hε
    rwa [hJ'] at h5
  · -- the dipole
    have hX : ∀ x : Pos Z, |∑ j, x j a| ≤ sumNorm x := fun x =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x j) a)
    have hF0 : ∀ x, 0 ≤ F x ^ 2 := fun x => sq_nonneg _
    have hF2 : ∀ x, F x ^ 2 ≤ κ⁻¹ := fun x => by
      have h := cutoff_mem_Icc' Z (b / 4) x
      rw [hF, wt_sq hκ0]
      exact mul_le_of_le_one_right (inv_pos.2 hκ0).le (pow_le_one₀ h.1 h.2)
    have h3 := abs_mean_sub_mulW_le (hu.1 0) (hu1 0) hFm
      (X := fun x => ∑ j, x j a) (by fun_prop) hX hW (measurableSet_out Z (b / 4)) hτ0 hδ
      (fun x => by
        have := hF0 x
        have := hF2 x
        rw [abs_le]
        constructor <;> linarith)
      (fun x hx => by
        have h4 : cutoff Z (b / 4) x = 1 := cutoff_eq_one Z hR x fun j => by
          by_contra hj
          exact hx ⟨j, not_le.1 hj⟩
        have h5 : κ⁻¹ - 1 ≤ 2 * τ := by
          have : κ⁻¹ - 1 = κ⁻¹ * (1 - κ) := by field_simp
          rw [this]
          exact mul_le_mul hκi (by linarith) (by linarith) two_pos.le
        have h6 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).2 hκ1
        rw [hF, wt_sq hκ0, h4, one_pow, mul_one, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact h5)
      (hm 0)
    refine le_trans (le_of_eq ?_) h3
    rw [dip, dip, ← abs_neg]
    congr 1
    ring

/-- The margin at `Z - 1` electrons: removing an electron costs at least `hi + c`. -/
theorem ionisation_ge {Y : Finset E3} {u : Fin (r + 1) → H1State Z} {g c lo hi : ℝ}
    (hU : GoodUnit Y Z u g c lo hi) (hle : lo ≤ hi) : hi + c ≤ gsE (Z - 1) Y - gsE Z Y := by
  have h := hU.margin (Z - 1) hi ⟨hle, le_rfl⟩
  have e : ((Z - 1 : ℕ) : ℝ) - Z = -1 := by
    rw [Nat.cast_sub hU.pos]
    push_cast
    ring
  rw [e, abs_neg, abs_one] at h
  linarith

/-- T1 for a good unit, with balls about `0`: the mass outside the ball of radius `a + r₀`, which
contains all points at distance `a` from some proton, is at most `C e^{-a/C}`. -/
theorem exists_tail (hT : T1_Tails) {Y : Finset E3} {u : Fin (r + 1) → H1State Z} {g c lo hi : ℝ}
    (hU : GoodUnit Y Z u g c lo hi) (hlo : 0 < lo) (hle : lo ≤ hi) {r₀ : ℝ}
    (hr : ∀ a ∈ Y, ‖a‖ ≤ r₀) : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin (r + 1)) (a : ℝ), 0 ≤ a →
      mass (u i).ψ (a + r₀) ≤ C * Real.exp (-a / C) := by
  obtain ⟨C, hC, h⟩ := hT Z (hi + c) hU.pos (by linarith [hU.margin_pos])
  refine ⟨C, hC, fun i a ha => le_trans (Finset.sum_le_sum fun s _ => ?_)
    (h Y hU.card_eq (ionisation_ge hU hle) (u i) (nSq_frame hU.frame i) (hU.ground i) a ha)⟩
  refine setIntegral_mono_set ((u i).integrable_norm_sq s).integrableOn
    (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ fun x hx => ?_)
  obtain ⟨j, hj⟩ := (show ∃ j, a + r₀ < ‖x j‖ from hx)
  exact ⟨j, fun y hy => by linarith [norm_sub_norm_le (x j) y, hr y hy]⟩

end M2a

open M2a in
/-- **M2a from T1**, the neutral cell of a good unit. -/
theorem M2a_NeutralCell_of (hT : T1_Tails) : M2a_NeutralCell := by
  intro Y Z r u g c lo hi A₀ hU hlo hle hA₀
  obtain ⟨L, hL0, hL⟩ := exists_cutoff_deriv_bound
  set r₀ : ℝ := ∑ a ∈ Y, ‖a‖ with hr₀
  have hr0 : 0 ≤ r₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hr : ∀ a ∈ Y, ‖a‖ ≤ r₀ := fun a ha =>
    Finset.single_le_sum (f := fun a : E3 => ‖a‖) (fun _ _ => norm_nonneg _) ha
  obtain ⟨C₁, hC₁, htail⟩ := exists_tail hT hU hlo hle hr
  have hW := integrable_sumNorm_sq (u 0).ψ_memLp hC₁ hr0 (htail 0)
  have hg := hU.gap_pos
  set M : ℝ := mean (u 0).ψ fun x => sumNorm x ^ 2 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  set K₀ : ℝ := C₁ * Real.exp (r₀ / C₁) with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  set k₁ : ℝ := g * (2 * (r + 1) * (1 + 2 * K₀)) with hk₁
  set k₂ : ℝ := 6 * Z * (4 * L) ^ 2 * K₀ with hk₂
  set k₃ : ℝ := 2 * K₀ * (1 + M) + M + K₀ with hk₃
  have hk₁0 : 0 ≤ k₁ := by positivity
  have hk₂0 : 0 ≤ k₂ := by positivity
  have hk₃0 : 0 ≤ k₃ := by positivity
  have hq0 : 0 ≤ 4 * Z * A₀ / g := by positivity
  have hq1 : 0 < 8 * K₀ * C₁ := by positivity
  set C : ℝ := 1 + 8 * C₁ + 8 * K₀ * C₁ + 8 * r₀ + 4 * Z * A₀ / g + (k₁ + k₂ + k₃) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  set δ : ℝ := Real.exp (-b / (8 * C₁)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity))
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hδ2 : δ ^ 2 = Real.exp (-(b / (4 * C₁))) := by
    rw [hδ, ← Real.exp_natCast_mul]
    congr 1
    field_simp
    ring
  -- `K δ ≤ C e^{-b/C}`
  have hη : ∀ x, 0 ≤ x → x ≤ k₁ + k₂ + k₃ → x * δ ≤ C * Real.exp (-b / C) := fun x hx0 hx => by
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC0.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hb0.le (by positivity) (by linarith)
  -- the mass removed
  have hτ : K₀ * δ ^ 2 ≤ 1 / 2 := by
    have h1 : b / (4 * C₁) ≤ Real.exp (b / (4 * C₁)) := by
      linarith [Real.add_one_le_exp (b / (4 * C₁))]
    have h2 : δ ^ 2 ≤ 4 * C₁ / b := by
      rw [show 4 * C₁ / b = (b / (4 * C₁))⁻¹ from (inv_div _ _).symm, hδ2, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    refine (mul_le_mul_of_nonneg_left h2 hK₀0.le).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hb0 two_pos]
    linarith
  have hmass : ∀ i, mass (u i).ψ (b / 4) ≤ K₀ * δ ^ 2 := fun i => by
    have h1 := htail i (b / 4 - r₀) (by linarith)
    rw [sub_add_cancel] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hδ2, hK₀, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  obtain ⟨û, hcell, hdip⟩ := cell_of_good (A₀ := A₀) (η := C * Real.exp (-b / C)) hU hL hW hb0
    (fun a ha => (hr a ha).trans (by linarith)) (by
      have h1 : A₀ / b ^ 2 ≤ A₀ / b :=
        div_le_div_of_nonneg_left hA₀.le hb0 (by nlinarith)
      have h2 : 4 * Z * A₀ / g ≤ b := by linarith
      rw [div_le_iff₀ hg] at h2
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Z)).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hb0 four_pos]
      linarith) hτ hmass hδ0 (t := (1 + 2 * K₀) * δ) (by positivity) (by nlinarith [sq_nonneg δ])
    (by
      refine le_of_eq_of_le ?_ (hη k₁ hk₁0 (by linarith))
      rw [hk₁]
      ring)
    (by
      refine le_trans ?_ (hη k₂ hk₂0 (by linarith))
      have h1 : L / (b / 4) ≤ 4 * L := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h2 : 0 ≤ L / (b / 4) := by positivity
      calc 6 * Z * (L / (b / 4)) ^ 2 * (K₀ * δ ^ 2) ≤ 6 * Z * (4 * L) ^ 2 * (K₀ * δ) := by gcongr
        _ = k₂ * δ := by rw [hk₂]; ring)
  refine ⟨û, hcell, fun a => (hdip a).trans (le_trans ?_ (hη k₃ hk₃0 (by linarith)))⟩
  rw [← hM]
  have h1 : K₀ * δ ^ 2 / δ = K₀ * δ := by field_simp
  have h2 : 2 * (K₀ * δ ^ 2) * (1 + M) ≤ 2 * (K₀ * δ) * (1 + M) := by gcongr
  rw [h1, hk₃]
  linarith

/-- **Node M2a, the neutral cell of a good unit.**  Let `Y` be a good unit on `[lo, hi]`,
`0 < lo ≤ hi`, with ground states `u_i` and gap `g`, and let `A₀ > 0`.  There is `C > 0` such that
for all `b ≥ C` there are normalised states `û_i` in the ball of radius `b/2` that satisfy all
estimates of a neutral cell of radius `b` at `0`, with gap `¾ g`, energy `E_Y(Z)` and error
`C e^{-b/C}`; and the dipole of `û_0` differs from that of `u_0` by at most `C e^{-b/C}`. -/
theorem M2a_NeutralCell_holds : M2a_NeutralCell := M2a_NeutralCell_of T1_Tails_holds

end D69N
