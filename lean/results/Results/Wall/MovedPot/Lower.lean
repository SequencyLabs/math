import Results.Wall.Moved
import Results.Wall.MovedKin
import Results.Wall.Forms
import Results.Wall.MovedPot.Real

/-! Package A35, helper: positivity of `H′ − E′` on the states moved back. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin FormSpace formIncl HasWeakPartial
  energy energyForm coulomb nuclearRepulsion E_hartree partialDeriv IsTestFunction IsFormWeight)

noncomputable section

namespace Results.Wall.MovedPot

/-- `H'` with a memory of windows is a nice Hamiltonian. -/
theorem sit_nice {P : Par} (S : Sit P) (m : ℕ) : (S.ham m).Nice := by
  refine molHam_nice S.mol (IsSelfAdjoint.smul (Complex.conj_ofReal S.γ) ?_)
  exact isSelfAdjoint_sum _ fun j _ => S.W.sa j m

/-- The expectation of the window operators changes by at most twice the norm. -/
theorem tot_moved {P : Par} (S : Sit P) {g : E3 → E3} (hg : IsMotion P.K g) {m : ℕ}
    (a : Sec m) :
    |(inner ℂ (moved g a) (S.W.tot m (moved g a)) : ℂ).re
        - (inner ℂ a (S.W.tot m a) : ℂ).re| ≤ 2 * ‖a‖ ^ 2 := by
  have hn : ‖moved g a‖ = ‖a‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_moved hg]
  have hb : ∀ b : Sec m, |(inner ℂ b (S.W.M S.j m b) : ℂ).re| ≤ ‖b‖ ^ 2 := fun b => by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [pow_two]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((S.W.M S.j m).le_opNorm b).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (S.W.norm S.j m)
  have hsplit : ∀ b : Sec m, (inner ℂ b (S.W.tot m b) : ℂ)
      = inner ℂ b (S.W.M S.j m b) + ∑ i ∈ Finset.univ.erase S.j, inner ℂ b (S.W.M i m b) := by
    intro b
    rw [Wins.tot, _root_.sum_apply, inner_sum,
      Finset.add_sum_erase _ (fun i => (inner ℂ b (S.W.M i m b) : ℂ)) (Finset.mem_univ S.j)]
  have hrem : ∀ i ∈ Finset.univ.erase S.j,
      (inner ℂ (moved g a) (S.W.M i m (moved g a)) : ℂ) = inner ℂ a (S.W.M i m a) := by
    intro i hi
    have hd : Disjoint P.K (win P.ρ (S.W.p i)) := (S.far i (Finset.ne_of_mem_erase hi)).symm
    rw [local_moved (measurableSet_K P) (show MeasurableSet (win P.ρ (S.W.p i)) from
      measurableSet_ball) hd hg (S.W.loc i), inner_moved hg]
  rw [hsplit, hsplit, Finset.sum_congr rfl hrem]
  simp only [Complex.add_re, add_sub_add_right_eq_sub]
  have h1 := abs_le.1 (hb (moved g a))
  have h2 := abs_le.1 (hb a)
  rw [hn] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The energy of `H'`. -/
theorem sit_en {P : Par} (S : Sit P) {m : ℕ} (Φ : H1State m) :
    (S.ham m).en Φ = Φ.kinetic / 2 + avg (coulomb S.mol m) Φ.ψ
      + S.γ * (inner ℂ Φ.toL2 (S.W.tot m Φ.toL2) : ℂ).re := by
  rw [Sit.ham, molHam_en, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  simp only [energy, H1State.potential, avg]
  ring

/-- The potential energy of a displaced configuration is bounded below by positivity. -/
theorem lower (P : Par) : ∃ Ck rk : ℝ, 0 ≤ Ck ∧ 0 < rk ∧ rk ≤ 1 / 4 ∧
    ∀ (S : Sit P) (w : E3 → ℝ) (e : E3), IsPush P.K S.mol w e →
      ∀ (v : H1State (S.n + 2)) (τ : E3), ‖τ‖ < rk →
        avg (coulomb S.mol (S.n + 2)) v.ψ - avg (pot S.mol w τ) v.ψ
          ≤ ((S.ham (S.n + 2)).en v - S.E * v.normSq) + Ck * loc P.K v + v.normSq / 2 := by
  obtain ⟨Ck, rk, hCk, hrk, -, hkin⟩ := moved_kin
  refine ⟨Ck, min (1 / 4) rk, hCk, lt_min (by norm_num) hrk, min_le_left _ _,
    fun S w e hpush v τ hτ => ?_⟩
  have hD : Disp S.mol w e := disp_of_push hpush
  have hτ4 : ‖τ‖ < 1 / 4 := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτk : ‖τ‖ < rk := lt_of_lt_of_le hτ (min_le_right _ _)
  have hn0 : 0 ≤ v.normSq := v.normSq_nonneg
  have hloc0 : 0 ≤ loc P.K v := by
    obtain ⟨h1, h2, -⟩ := local_nonneg P.K v
    exact add_nonneg h1 h2
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hpos := (sit_nice S (S.n + 2)).inf_le v
    have h0 : pot (N := S.n + 2) S.mol w 0 = coulomb S.mol (S.n + 2) :=
      funext fun x => pot_zero x
    rw [h0, sub_self]
    change S.E * v.normSq ≤ _ at hpos
    have := mul_nonneg hCk hloc0
    linarith
  -- move the state back
  set s : ℝ := ‖τ‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hτ0
  set u : E3 := s⁻¹ • τ with hu
  have hsu : s • u = τ := by rw [hu, smul_inv_smul₀ hs0.ne']
  have hunit : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, ← hs, inv_mul_cancel₀ hs0.ne']
  have hpu : IsPush P.K S.mol w u :=
    ⟨hpush.smooth, hpush.compact, hpush.supp, hpush.small, hpush.nuc, hunit⟩
  have hm : IsMotion P.K (push w u s) :=
    push_motion hpu (by rw [abs_of_pos hs0]; linarith)
  have hm0 : IsMotion P.K (push w u 0) := push_motion hpu (by norm_num)
  obtain ⟨g, hg, hgm, hmg⟩ := hm.inv
  obtain ⟨Φg, hΦg⟩ := moved_h1 (isBounded_K P) hg v
  have hback : v.toL2 = moved (push w u s) Φg.toL2 := by
    rw [hΦg, moved_inv hg hm hgm]
  have hid : v.toL2 = moved (push w u 0) v.toL2 := by
    have h0 : ∀ x, push w u 0 x = x := fun x => by simp [push]
    have h1 : push w u 0 = id := funext h0
    refine Subtype.ext (PiLp.ext fun σ => Lp.ext ?_)
    filter_upwards [moved_spec hm0 v.toL2 σ] with x hx
    have hj : ∀ i : Fin (S.n + 2), jac (push w u 0) (x i) = 1 := fun i => by
      rw [h1]
      simp [jac, ContinuousLinearMap.det]
    simp only [wf, hj, Finset.prod_const_one, Complex.ofReal_one, one_mul, h0] at hx
    exact hx.symm
  have hnorm : Φg.normSq = v.normSq := by
    rw [← Φg.norm_toL2_sq, ← v.norm_toL2_sq, hΦg, @norm_eq_sqrt_re_inner ℂ,
      @norm_eq_sqrt_re_inner ℂ _ _ _ _ v.toL2, inner_moved hg]
  -- the potential
  have hVm : avg (pot S.mol w τ) v.ψ = avg (coulomb S.mol (S.n + 2)) Φg.ψ := by
    have h1 := avg_moved hg v.toL2 (measurable_pot (mol := S.mol) (N := S.n + 2) hD.meas τ)
    rw [← hΦg, ← avg_wf, ← avg_wf] at h1
    refine h1.symm.trans (congrArg (fun F => avg F Φg.ψ) (funext fun x => ?_))
    refine congrArg (coulomb S.mol (S.n + 2)) (funext fun i => ?_)
    have e1 : g (x i) + w (g (x i)) • τ = push w u s (g (x i)) := by
      rw [push, mul_comm, ← smul_smul, hsu]
    rw [e1, hmg]
  -- the kinetic energy
  obtain ⟨Ak, -, hAk, hAkv⟩ := hkin P.K (measurableSet_K P) (isBounded_K P) (S.n + 2)
    S.mol w u hpu
  have hsk : s < rk := hτk
  have hk1 := hAkv s (by rwa [abs_of_pos hs0]) Φg Φg v v hback hback
  have hk0 := hAkv 0 (by simpa using hrk) v v v v hid hid
  have hkd := hAk (s : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact hsk) v v
  have hkf : ∀ Φ : H1State (S.n + 2),
      (1 / 2 : ℂ) * ∑ σ, ∑ j, ∑ a, ∫ x, starRingEnd ℂ (Φ.grad j a σ x) * Φ.grad j a σ x
        = ((Φ.kinetic / 2 : ℝ) : ℂ) := fun Φ => by
    simp only [D69N.conj_mul_self_eq, integral_complex_ofReal, ← Complex.ofReal_sum,
      H1State.kinetic]
    push_cast
    ring
  rw [hkf] at hk1 hk0
  rw [Complex.ofReal_zero] at hk0
  rw [hk1, hk0, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hs0.le, Real.norm_eq_abs] at hkd
  have hkin' : |Φg.kinetic / 2 - v.kinetic / 2| ≤ Ck * loc P.K v := by
    refine hkd.trans ?_
    rw [mul_assoc, Real.mul_self_sqrt hloc0]
    have hs1 : s ≤ 1 := by linarith
    refine mul_le_mul_of_nonneg_right ?_ hloc0
    exact mul_le_of_le_one_right hCk hs1
  -- positivity of `H' - E'`
  have hE := (sit_nice S (S.n + 2)).inf_le Φg
  have hg2 := tot_moved S hg v.toL2
  rw [← hΦg, v.norm_toL2_sq] at hg2
  have hγ : |S.γ * (inner ℂ Φg.toL2 (S.W.tot (S.n + 2) Φg.toL2) : ℂ).re
      - S.γ * (inner ℂ v.toL2 (S.W.tot (S.n + 2) v.toL2) : ℂ).re| ≤ v.normSq / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg S.γ0]
    calc _ ≤ 1 / 4 * (2 * v.normSq) := mul_le_mul S.γ1 hg2 (abs_nonneg _) (by norm_num)
      _ = v.normSq / 2 := by ring
  rw [hVm]
  rw [hnorm] at hE
  change S.E * v.normSq ≤ _ at hE
  rw [sit_en] at hE ⊢
  have h1 := (abs_le.1 hkin').2
  have h2 := (abs_le.1 hγ).2
  linarith

end Results.Wall.MovedPot
