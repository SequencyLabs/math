import Results.Wall.Carleman.Pointineq

/-! The integrals of the virial theorem are at least `τ²∫q|w|²` (package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ} {R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ}

/-- The bounds of `weight_bounds` at the points of the support. -/
structure WB (ρ r₀ δ C : ℝ) (n : ℕ) : Prop where
  form : ∀ z ∈ Sset ρ r₀ δ n, ∀ ξ : Fin (n + 2) → Fin 3 → ℂ,
    3 * qq ρ z * ‖∑ a, (z 0 a : ℂ) * ξ 0 a‖ ^ 2
        + 4 * (1 - qq ρ z) * ‖z 0‖ ^ 2 * (∑ j : Fin (n + 1), wt j.succ * ∑ a, ‖ξ j.succ a‖ ^ 2)
        - C * qq ρ z * ‖z 0‖ ^ 2 * nearSq ρ z ξ
      ≤ 4 * (∑ j, ∑ a, ∑ k, ∑ b, carG j z * pd (fun z => carX ρ z k b) j a z
          * (starRingEnd ℂ (ξ j a) * ξ k b).re)
        - 2 * ∑ j, ∑ a, fderiv ℝ (carG j) z (carX ρ z) * ‖ξ j a‖ ^ 2
  third : ∀ z ∈ Sset ρ r₀ δ n,
    |K3 ρ z| ≤ C * (qq ρ z + qq ρ z * ‖z 0‖ * nn (6 * ρ) z
      + qq ρ z ^ 2 * ‖z 0‖ ^ 2 * nn (6 * ρ) z ^ 2)
  energy : ∀ z ∈ Sset ρ r₀ δ n, qq ρ z ≤ fderiv ℝ (carE ρ) z (carX ρ z)
  gh : ∀ z ∈ Sset ρ r₀ δ n,
    ‖z 0‖ ^ 2 * gradZ (fun z => Real.sqrt (1 - qq ρ z)) z ≤ C * qq ρ z ^ 4
  gq : ∀ z ∈ Sset ρ r₀ δ n,
    ‖z 0‖ ^ 2 * gradZ (fun z => Real.sqrt (‖z 0‖ * qq ρ z)) z ≤ C * ‖z 0‖ * qq ρ z ^ 3
  gq' : ∀ z ∈ Sset ρ r₀ δ n,
    ‖z 0‖ ^ 2 * gradZ (fun z => Real.sqrt (16 * δ ^ 2 - ‖z 0‖ * qq ρ z)) z
      ≤ C * ‖z 0‖ * qq ρ z ^ 3

/-- Elementary bounds at a point of the support. -/
theorem S_facts (G : Good ρ r₀ δ) {z : Pos (n + 2)} (hz : z ∈ Sset ρ r₀ δ n) :
    0 < ‖z 0‖ ∧ 0 < ell ρ z ∧ ell ρ z ≤ 1 ∧ 0 < qq ρ z ∧ qq ρ z ≤ δ ∧ ‖z 0‖ ≤ qq ρ z
      ∧ ‖z 0‖ ≤ δ := by
  have hU := InU.of_mem (S_sub_U G hz)
  have hr := hU.r G
  have hl := hU.l G
  have hl1 := ell_le_one G.ρ0 hl
  have hq : qq ρ z ≤ δ := (div_le_iff₀ hl).2 hz.2
  have hrq : ‖z 0‖ ≤ qq ρ z := by
    refine (le_div_iff₀ hl).2 ?_
    exact mul_le_of_le_one_right hr.le hl1
  exact ⟨hr, hl, hl1, hU.q0 G, hq, hrq, hrq.trans hq⟩

/-- The ratio `q` is measurable. -/
theorem meas_qq (hρ : 0 < ρ) : Measurable (qq ρ : Pos (n + 2) → ℝ) :=
  (measurable_pi_apply 0).norm.div (cont_ell hρ).measurable

/-- `∫ q^k |w|²` converges. -/
theorem qpow_int (G : Good ρ r₀ δ) (h : H1Fun (n + 2))
    (hs : ∀ z, z ∉ Sset ρ r₀ δ n → h.u z = 0) (k : ℕ) :
    Integrable fun z => qq ρ z ^ k * ‖h.u z‖ ^ 2 := by
  refine int_of_le (u := h.u) h.u_memLp (((meas_qq G.ρ0).pow_const k).aestronglyMeasurable.mul
    (h.u_memLp.aestronglyMeasurable.norm.pow 2)) (δ ^ k) (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Sset ρ r₀ δ n
  · obtain ⟨-, -, -, hq0, hq, -, -⟩ := S_facts G hz
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le k) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0.le hq k) (sq_nonneg _)
  · simp [hs z hz]

/-- The sum of the virial integrals is at least `τ²∫q|w|²`. -/
theorem assembly (G : Good ρ r₀ δ) (hδρ : δ ≤ ρ) (hR : 6 * ρ ≤ R) (hK : 0 < K₀)
    (hC1 : 0 ≤ C₁) (A : PairSys ρ R C₁ K₀ ε u) (W : Lab r n → H2Fun (n + 2))
    (hanti : TailAnti fun l => (W l).u) (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun)
    {C Cx Cz κ e τ : ℝ} (hC : 0 ≤ C) (hCx : 0 ≤ Cx) (hCz : 0 ≤ Cz) (he : 0 < e)
    (h1 : (C + 4) * δ ≤ κ) (h2 : C * e + C * δ ≤ κ)
    (h3 : 4 * Cx * δ + 32 * Cz * δ ^ 2 + 3 * κ * K₀ ≤ 4)
    (h4 : C * (1 / (4 * e) + 9) + 12 * C * κ + 4 * C₁ + 4 * Cz * C ≤ τ ^ 2)
    (hw : WB ρ r₀ δ C n)
    (hx : ∀ v : E3 → E3, Measurable v → (∀ x, ‖v x‖ ≤ 1) → ∀ w : ZState r n,
      (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ ρ ∧ ‖z 1‖ ≤ 13 / 5 * ρ ∧ ∀ a, 4 * ρ ≤ ‖spec z a‖) →
        |∑ l, ∫ z, deriv (fun t : ℝ => wpot A.mol (z 0 + t • v (z 0)) (z 1) (spec z)) 0
          * ‖w.w l z‖ ^ 2| ≤ Cx * A.q id w)
    (hy : ∀ w : ZState r n, (∀ l z, w.w l z ≠ 0 → ‖z 0‖ ≤ ρ ∧ 0 < ell ρ z) →
        |∑ l, ∫ z, deriv (fun t : ℝ => zpot A.mol A.E ((z + t • ellField ρ z) 0)
            ((z + t • ellField ρ z) 1) (spec (z + t • ellField ρ z))) 0 * ‖w.w l z‖ ^ 2|
          ≤ Cz * A.q id w) :
    τ ^ 2 * (∑ l, ∫ z, qq ρ z * ‖(wE G τ W l).u z‖ ^ 2)
      ≤ (∑ l, ((∫ z, kinI G τ W l z)
          + (∫ z, sI G τ W (nuclearRepulsion A.mol - A.E) l z)
          + ∑ i, ∫ z, pI G τ W A.mol i l z))
        + 4 * (inner ℂ (av G τ W hanti) (A.𝔇 (av G τ W hanti))).re := by
  have hδ0 := G.δ0
  have hδ1 : δ ≤ 1 := by have := G.δ1; linarith
  have hκ : 0 ≤ κ := le_trans (by positivity) h1
  -- the states
  set v := vE G τ W with hv
  have hva : TailAnti fun l => (v l).u := vE_anti G τ hanti
  have hvs : Supp (Sset ρ r₀ δ n) fun l => (v l).toH1Fun := vE_supp G τ hs
  set v1 := famMul (Fs ρ r₀) (Fs_sb G) v with hv1
  set v1' := famMul (Fs' ρ r₀ δ) (Fs'_sb G) v with hv1'
  set v2 := famMul (Fq ρ r₀ δ) (Fq_sb G) v with hv2
  set v3 := famMul (Fq' ρ r₀ δ) (Fq'_sb G) v with hv3
  have a1 : TailAnti fun l => (v1 l).u := famMul_anti _ (blind_Fs G.ρ0) hva
  have a1' : TailAnti fun l => (v1' l).u := famMul_anti _ (blind_Fs' G.ρ0) hva
  have a2 : TailAnti fun l => (v2 l).u := famMul_anti _ (blind_Fq G.ρ0) hva
  have a3 : TailAnti fun l => (v3 l).u := famMul_anti _ (blind_Fq' G.ρ0) hva
  have s1 : Supp (Sset ρ r₀ δ n) fun l => (v1 l).toH1Fun := famMul_supp _ hvs
  have s1' : Supp (Sset ρ r₀ δ n) fun l => (v1' l).toH1Fun := famMul_supp _ hvs
  have s2 : Supp (Sset ρ r₀ δ n) fun l => (v2 l).toH1Fun := famMul_supp _ hvs
  have s3 : Supp (Sset ρ r₀ δ n) fun l => (v3 l).toH1Fun := famMul_supp _ hvs
  set qv := A.q id (zs (fun l => (v l).toH1Fun) hva) with hqv
  set q1 := A.q id (zs (fun l => (v1 l).toH1Fun) a1) with hq1
  set q2 := A.q id (zs (fun l => (v2 l).toH1Fun) a2) with hq2
  have qnn : ∀ (h : Lab r n → H1Fun (n + 2)) (ha : TailAnti fun l => (h l).u),
      Supp (Sset ρ r₀ δ n) h → 0 ≤ A.q id (zs h ha) := by
    intro h ha hsh
    have h5 := q_pos A G hδρ h ha hsh
    exact nonneg_of_mul_nonneg_right (le_trans (nrm_nonneg' R _) h5) hK
  have qv0 : 0 ≤ qv := qnn _ _ hvs
  set Q := ∑ l, ∫ z, qq ρ z * ‖(wE G τ W l).u z‖ ^ 2 with hQ
  have ws : ∀ l z, z ∉ Sset ρ r₀ δ n → (wE G τ W l).u z = 0 := fun l z hz =>
    wE_supp G τ hs l z hz
  have Q0 : 0 ≤ Q := by
    refine Finset.sum_nonneg fun l _ => integral_nonneg fun z => ?_
    by_cases hz : z ∈ Sset ρ r₀ δ n
    · exact mul_nonneg (S_facts G hz).2.2.2.1.le (sq_nonneg _)
    · simp [ws l z hz]
  -- integrability
  have i_q : ∀ l, Integrable fun z => qq ρ z * ‖(wE G τ W l).u z‖ ^ 2 := by
    intro l
    have h := qpow_int G (wE G τ W l).toH1Fun (ws l) 1
    simp only [pow_one] at h
    exact h
  have i_kd : ∀ l, Integrable (kd (v l).toH1Fun) := fun l => kd_int _
  have i_Z : ∀ l, Integrable fun z => (Zf A.mol A.E z + C₁) * ‖(v l).u z‖ ^ 2 := by
    intro l
    refine ((Zf_integrable A.mol A.E (v l).toH1Fun).add
      ((int_sq (v l).u_memLp).const_mul C₁)).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, add_mul]
  have i_x : ∀ l, Integrable fun z => fderiv ℝ (Zf A.mol A.E) z (Vx z) * ‖(v1 l).u z‖ ^ 2 :=
    fun l => dZf_integrable A.mol A.E (v1 l).toH1Fun Vx_meas Vx_le
  obtain ⟨CV, hCV⟩ := Vl_le (n := n) G.ρ0
  have i_y : ∀ l, Integrable fun z => fderiv ℝ (Zf A.mol A.E) z (Vl ρ z) * ‖(v2 l).u z‖ ^ 2 :=
    fun l => dZf_integrable A.mol A.E (v2 l).toH1Fun (Vl_meas G.ρ0) hCV
  have i_n : ∀ l, Integrable (nD R (v l).toH1Fun) := fun l => nD_int R _
  have i_kin : ∀ l, Integrable (kinI G τ W l) := by
    intro l
    refine kinI_int G τ W hs (C * (δ + δ * δ * (1 + n) + δ ^ 2 * δ ^ 2 * (1 + n) ^ 2))
      (fun z hz => (hw.third z hz).trans (mul_le_mul_of_nonneg_left ?_ hC)) l
    obtain ⟨hr, -, -, hq0, hq, -, hrd⟩ := S_facts G hz
    have hn0 : 0 ≤ nn (6 * ρ) z := zero_le_one.trans (one_le_nn _ _)
    have hn1 := nn_le (6 * ρ) z
    gcongr
  -- the constant in front of `q|w|²`
  set C3 : ℝ := C * (1 / (4 * e) + 9) + 12 * C * κ + 4 * C₁ with hC3
  set Lf : Lab r n → Pos (n + 2) → ℝ := fun l z =>
    4 * kd (v l).toH1Fun z + 4 * ((Zf A.mol A.E z + C₁) * ‖(v l).u z‖ ^ 2)
      + 2 * (fderiv ℝ (Zf A.mol A.E) z (Vx z) * ‖(v1 l).u z‖ ^ 2)
      - 2 * (fderiv ℝ (Zf A.mol A.E) z (Vl ρ z) * ‖(v2 l).u z‖ ^ 2)
      + (2 * τ ^ 2 - C3) * (qq ρ z * ‖(wE G τ W l).u z‖ ^ 2)
      - 3 * κ * nD R (v l).toH1Fun z with hLf
  have point : ∀ l, ∀ᵐ z, Lf l z ≤ kinI G τ W l z
      + sI G τ W (nuclearRepulsion A.mol - A.E) l z + ∑ i, pI G τ W A.mol i l z := by
    intro l
    have wsup : Supp (Sset ρ r₀ δ n) fun l => (wE G τ W l).toH1Fun := wE_supp G τ hs
    filter_upwards [ae_poles (n := n) A.mol, d_zero (isClosed_S G.ρ0) wsup,
      d_zero (isClosed_S G.ρ0) hvs] with z hp dw dv
    by_cases hz : z ∈ Sset ρ r₀ δ n
    · have hU := InU.of_mem (S_sub_U G hz)
      obtain ⟨hr, hl, hl1, hq0, hq, hrq, hrd⟩ := S_facts G hz
      have hq1 : qq ρ z ≤ 1 := hq.trans hδ1
      have h1q : 0 ≤ 1 - qq ρ z := by linarith
      set mw := ‖(wE G τ W l).u z‖ ^ 2 with hmw
      have mw0 : 0 ≤ mw := sq_nonneg _
      have nv : ‖(v l).u z‖ ^ 2 = (1 - qq ρ z) * ‖z 0‖ ^ 2 * mw := v_norm τ (W := W) G hz l
      have nv1 : ‖(v1 l).u z‖ ^ 2 = ‖z 0‖ * ‖(v l).u z‖ ^ 2 := by
        rw [hv1, famMul_u, Fs_eq G hU, norm_mul, Complex.norm_real, mul_pow,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr.le]
      have nv2 : ‖(v2 l).u z‖ ^ 2 = ‖z 0‖ * qq ρ z * ‖(v l).u z‖ ^ 2 := by
        rw [hv2, famMul_u, Fq_eq G hU, norm_mul, Complex.norm_real, mul_pow,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hr.le hq0.le)]
      -- potential terms
      have pot : sI G τ W (nuclearRepulsion A.mol - A.E) l z + ∑ i, pI G τ W A.mol i l z
          = (-(2 * fderiv ℝ (Bs ρ r₀ δ τ (nuclearRepulsion A.mol - A.E)) z (Xg ρ r₀ δ z))
            + ∑ i, -(2 * fderiv ℝ (fun y => kap A.mol i * B2 ρ r₀ y
              * cou ((pole A.mol i).L y + (pole A.mol i).b)) z (Xg ρ r₀ δ z))) * mw := by
        rw [add_mul, Finset.sum_mul]
        unfold sI pI
        rw [← hmw]
        refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
      rw [pot_id G τ A.mol A.E hz hp] at pot
      have dE := mul_le_mul_of_nonneg_left (hw.energy z hz)
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg τ)) mw0)
      have drop : 0 ≤ 2 * (1 - qq ρ z) * ‖z 0‖ * mw := by positivity
      -- kinetic terms
      have form := hw.form z hz (fun j a => (wE G τ W l).d j a z)
      have third := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hw.third z hz)) mw0
      obtain ⟨kl, k3⟩ := kin_loc G τ W hU l
      rw [k3] at kl
      have first : 0 ≤ 3 * qq ρ z * ‖∑ a, (z 0 a : ℂ) * (wE G τ W l).d 0 a z‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hq0.le) (sq_nonneg _)
      obtain ⟨ka, kb⟩ := kin_point (G := G) (τ := τ) (W := W) hz (hw.gh z hz) hR l
      rw [← hv, ← hmw] at ka kb
      have err := err_le (q := qq ρ z) (s := ‖z 0‖) (n6 := nn (6 * ρ) z)
        (N2 := nearSq ρ z (fun j a => (wE G τ W l).d j a z)) (mw := mw) (C := C) (κ := κ)
        (e := e) (δ := δ) hq0 hq hδ1
        (by rw [nearSq_eq]; exact Finset.sum_nonneg fun j _ => mul_nonneg (near_nonneg _ _ _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)) mw0 hC he h1 h2
      have kb' := mul_le_mul_of_nonneg_left kb hκ
      have q3 : qq ρ z ^ 3 ≤ qq ρ z := by
        have := pow_le_pow_of_le_one hq0.le hq1 (show 1 ≤ 3 by norm_num)
        simpa using this
      have q3m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q3 mw0)
        (show 0 ≤ 12 * C * κ by positivity)
      have vq : ‖(v l).u z‖ ^ 2 ≤ qq ρ z * mw := by
        rw [nv]
        refine mul_le_mul_of_nonneg_right ?_ mw0
        have h5 : ‖z 0‖ ^ 2 ≤ qq ρ z := by
          have : ‖z 0‖ ^ 2 ≤ ‖z 0‖ := pow_le_of_le_one hr.le (hrd.trans hδ1) two_ne_zero
          exact this.trans hrq
        exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans h5
      have vq' := mul_le_mul_of_nonneg_left vq (show 0 ≤ 4 * C₁ by positivity)
      have e1 : 4 * (1 - qq ρ z) * ‖z 0‖ ^ 2 * Zf A.mol A.E z * mw
          = 4 * (Zf A.mol A.E z * ‖(v l).u z‖ ^ 2) := by rw [nv]; ring
      have e2 : 2 * (1 - qq ρ z) * ‖z 0‖ ^ 3 * fderiv ℝ (Zf A.mol A.E) z (Vx z) * mw
          = 2 * (fderiv ℝ (Zf A.mol A.E) z (Vx z) * ‖(v1 l).u z‖ ^ 2) := by
        rw [nv1, nv]; ring
      have e3 : 2 * (1 - qq ρ z) * (‖z 0‖ ^ 3 * qq ρ z)
            * fderiv ℝ (Zf A.mol A.E) z (Vl ρ z) * mw
          = 2 * (fderiv ℝ (Zf A.mol A.E) z (Vl ρ z) * ‖(v2 l).u z‖ ^ 2) := by
        rw [nv2, nv]; ring
      have pot' : sI G τ W (nuclearRepulsion A.mol - A.E) l z + ∑ i, pI G τ W A.mol i l z
          = 2 * (1 - qq ρ z) * ‖z 0‖ * mw
            + 4 * (Zf A.mol A.E z * ‖(v l).u z‖ ^ 2)
            + 2 * (fderiv ℝ (Zf A.mol A.E) z (Vx z) * ‖(v1 l).u z‖ ^ 2)
            - 2 * (fderiv ℝ (Zf A.mol A.E) z (Vl ρ z) * ‖(v2 l).u z‖ ^ 2)
            + 2 * τ ^ 2 * mw * fderiv ℝ (carE ρ) z (carX ρ z) := by
        rw [pot, ← e1, ← e2, ← e3]
        ring
      simp only [hLf, hC3, ← hmw]
      rw [add_assoc (kinI G τ W l z), pot', kl]
      have form' := form
      linear_combination form' + third + 4 * ka + err + kb' + q3m + vq' + drop + dE + first
    · have w0 : (wE G τ W l).u z = 0 := ws l z hz
      have v0 : (v l).u z = 0 := hvs l z hz
      have v10 : (v1 l).u z = 0 := s1 l z hz
      have v20 : (v2 l).u z = 0 := s2 l z hz
      have dw0 : ∀ j a, (wE G τ W l).d j a z = 0 := fun j a => dw hz l j a
      have dv0 : ∀ j a, (v l).d j a z = 0 := fun j a => dv hz l j a
      have l0 : Lf l z = 0 := by simp [hLf, kd, nD, w0, v0, v10, v20, dv0]
      have k0 : kinI G τ W l z = 0 := by simp [kinI, w0, dw0]
      have s0 : sI G τ W (nuclearRepulsion A.mol - A.E) l z = 0 := by simp [sI, w0]
      have p0' : ∀ i, pI G τ W A.mol i l z = 0 := fun i => by simp [pI, w0]
      rw [l0, k0, s0, Finset.sum_eq_zero fun i _ => p0' i]
      simp
  -- integration
  set Px := ∑ l, ∫ z, fderiv ℝ (Zf A.mol A.E) z (Vx z) * ‖(v1 l).u z‖ ^ 2 with hPx
  set Py := ∑ l, ∫ z, fderiv ℝ (Zf A.mol A.E) z (Vl ρ z) * ‖(v2 l).u z‖ ^ 2 with hPy
  set N := ∑ l, ∫ z, nD R (v l).toH1Fun z with hN
  set K := ∑ l, ∫ z, kd (v l).toH1Fun z with hKK
  set P := ∑ l, ∫ z, (Zf A.mol A.E z + C₁) * ‖(v l).u z‖ ^ 2 with hP
  have int_l : ∀ l, ∫ z, Lf l z
      = 4 * (∫ z, kd (v l).toH1Fun z)
        + 4 * (∫ z, (Zf A.mol A.E z + C₁) * ‖(v l).u z‖ ^ 2)
        + 2 * (∫ z, fderiv ℝ (Zf A.mol A.E) z (Vx z) * ‖(v1 l).u z‖ ^ 2)
        - 2 * (∫ z, fderiv ℝ (Zf A.mol A.E) z (Vl ρ z) * ‖(v2 l).u z‖ ^ 2)
        + (2 * τ ^ 2 - C3) * (∫ z, qq ρ z * ‖(wE G τ W l).u z‖ ^ 2)
        - 3 * κ * (∫ z, nD R (v l).toH1Fun z) ∧ Integrable (Lf l) := by
    intro l
    have j1 := (i_kd l).const_mul 4
    have j2 := (i_Z l).const_mul 4
    have j3 := (i_x l).const_mul 2
    have j4 := (i_y l).const_mul 2
    have j5 := (i_q l).const_mul (2 * τ ^ 2 - C3)
    have j6 := (i_n l).const_mul (3 * κ)
    have k2 := Integrable.add j1 j2
    have k3 := Integrable.add k2 j3
    have k4 := Integrable.sub k3 j4
    have k5 := Integrable.add k4 j5
    refine ⟨?_, Integrable.sub k5 j6⟩
    simp only [hLf]
    rw [integral_sub, integral_add, integral_sub, integral_add, integral_add]
    · simp only [integral_const_mul]
    · exact j1
    · exact j2
    · exact k2
    · exact j3
    · exact k3
    · exact j4
    · exact k4
    · exact j5
    · exact k5
    · exact j6
  have sumL : ∑ l, ∫ z, Lf l z
      = 4 * K + 4 * P + 2 * Px - 2 * Py + (2 * τ ^ 2 - C3) * Q - 3 * κ * N := by
    simp only [fun l => (int_l l).1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← hKK, ← hP, ← hPx, ← hPy, ← hQ, ← hN]
  have le_T : ∑ l, ∫ z, Lf l z ≤ ∑ l, ((∫ z, kinI G τ W l z)
      + (∫ z, sI G τ W (nuclearRepulsion A.mol - A.E) l z)
      + ∑ i, ∫ z, pI G τ W A.mol i l z) := by
    refine Finset.sum_le_sum fun l _ => ?_
    have m1 := i_kin l
    have m2 := sI_int G τ W (nuclearRepulsion A.mol - A.E) l
    have m3 : Integrable fun z => ∑ i, pI G τ W A.mol i l z :=
      integrable_finsetSum _ fun i _ => pI_int G τ W A.mol i l
    have m12 := m1.fun_add m2
    rw [← integral_finsetSum _ fun i _ => pI_int G τ W A.mol i l, ← integral_add m1 m2,
      ← integral_add m12 m3]
    exact integral_mono_ae (int_l l).2 (m12.fun_add m3) (point l)
  -- the form `q`
  have qv_eq : qv = K + P + (inner ℂ (av G τ W hanti) (A.𝔇 (av G τ W hanti))).re :=
    q_eq A (fun l => (v l).toH1Fun) hva
  have nrm : N ≤ K₀ * qv := by
    have := q_pos A G hδρ (fun l => (v l).toH1Fun) hva hvs
    rw [nrm_eq] at this
    exact this
  have bx : |Px| ≤ Cx * q1 := by
    have h5 := hx (fun x => ‖x‖⁻¹ • x) (measurable_norm.inv.smul measurable_id) unit_le
      (zs (fun l => (v1 l).toH1Fun) a1) fun l z hz => by
        have hS : z ∈ Sset ρ r₀ δ n := by
          by_contra hn
          exact hz (s1 l z hn)
        obtain ⟨-, hl, -, -, -, -, hrd⟩ := S_facts G hS
        obtain ⟨-, hc, hsp⟩ := (ell_smooth G.ρ0 n).2.2 z hl
        have := G.ρ0
        refine ⟨hrd.trans hδρ, by linarith, fun a => ?_⟩
        have := hsp a
        linarith
    have e : Px = ∑ l, ∫ z, deriv (fun t : ℝ => wpot A.mol
        (z 0 + t • (‖z 0‖⁻¹ • z 0)) (z 1) (spec z)) 0 * ‖(v1 l).u z‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => integral_congr_ae ?_
      filter_upwards [ae_poles (n := n) A.mol] with z hp
      rw [deriv_wpot A.mol A.E hp]
    rw [e]
    exact h5
  have by' : |Py| ≤ Cz * q2 := by
    have h5 := hy (zs (fun l => (v2 l).toH1Fun) a2) fun l z hz => by
      have hS : z ∈ Sset ρ r₀ δ n := by
        by_contra hn
        exact hz (s2 l z hn)
      obtain ⟨-, hl, -, -, -, -, hrd⟩ := S_facts G hS
      exact ⟨hrd.trans hδρ, hl⟩
    have e : Py = ∑ l, ∫ z, deriv (fun t : ℝ => zpot A.mol A.E ((z + t • ellField ρ z) 0)
        ((z + t • ellField ρ z) 1) (spec (z + t • ellField ρ z))) 0 * ‖(v2 l).u z‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => integral_congr_ae ?_
      filter_upwards [ae_poles (n := n) A.mol] with z hp
      rw [deriv_zpot ρ A.mol A.E hp]
    rw [e]
    exact h5
  -- localisation
  have loc1 : q1 ≤ 2 * δ * qv := by
    have h5 := localisation G A v hva hvs (Fs_sb G) (Fs'_sb G) (blind_Fs G.ρ0) (blind_Fs' G.ρ0)
      (2 * δ) fun z hz => by
        have hU := InU.of_mem hz
        have h6 := hU.r1
        rw [Fs_eq G hU, Fs'_eq G hU, Real.sq_sqrt (norm_nonneg _),
          Real.sq_sqrt (by have := G.δ0; linarith)]
        ring
    have g0 : ∀ z : Pos (n + 2), gradZ (Fs ρ r₀) z + gradZ (Fs' ρ r₀ δ) z = 0 := by
      intro z
      have f1 : Differentiable ℝ fun p : E3 × ℝ => √(rr r₀ p) :=
        ((rr_smooth G).sqrt fun p => (rr_pos G p).ne').differentiable (by simp)
      have f2 : Differentiable ℝ fun p : E3 × ℝ => √(fl (δ / 2) (2 * δ - rr r₀ p)) :=
        (((fl_contDiff _).comp (contDiff_const.sub (rr_smooth G))).sqrt
          fun _ => (fl_pos (by have := G.δ0; positivity) _).ne').differentiable (by simp)
      have z1 : ∀ (j : Fin (n + 1)) a, pd (Fs ρ r₀) j.succ a z = 0 := fun j a =>
        pd_radial (g := fun x => √(√(fl (r₀ ^ 2 / 4) (‖x‖ ^ 2)))) G f1 (fun _ _ => rfl) j a z
      have z2 : ∀ (j : Fin (n + 1)) a, pd (Fs' ρ r₀ δ) j.succ a z = 0 := fun j a =>
        pd_radial (g := fun x => √(fl (δ / 2) (2 * δ - √(fl (r₀ ^ 2 / 4) (‖x‖ ^ 2))))) G f2
          (fun _ _ => rfl) j a z
      simp [gradZ, z1, z2]
    have n1' := qnn (fun l => (v1' l).toH1Fun) a1' s1'
    simp only [g0, zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at h5
    rw [← hqv] at h5
    exact le_trans (le_add_of_nonneg_right n1') h5.le
  have loc2 : q2 ≤ 16 * δ ^ 2 * qv + 2 * C * Q := by
    have h5 := localisation G A v hva hvs (Fq_sb G) (Fq'_sb G) (blind_Fq G.ρ0) (blind_Fq' G.ρ0)
      (16 * δ ^ 2) fun z hz => by
        have hU := InU.of_mem hz
        have h6 := hU.r1
        have h7 := hU.qlt G
        have h8 := hU.q0 G
        have h9 := norm_nonneg (z 0)
        have h10 : ‖z 0‖ * qq ρ z ≤ 3 * δ / 2 * (3 * δ / 2) :=
          mul_le_mul h6.le h7.le h8.le (by have := G.δ0; positivity)
        rw [Fq_eq G hU, Fq'_eq G hU, Real.sq_sqrt (mul_nonneg h9 h8.le),
          Real.sq_sqrt (by nlinarith)]
        ring
    have n3 := qnn (fun l => (v3 l).toH1Fun) a3 s3
    have grad : ∑ l, ∫ z, (gradZ (Fq ρ r₀ δ) z + gradZ (Fq' ρ r₀ δ) z) * ‖(v l).u z‖ ^ 2
        ≤ 2 * C * Q := by
      rw [hQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← integral_const_mul]
      refine integral_mono ?_ ((i_q l).const_mul _) fun z => ?_
      · refine ((gradZ_int (Fq_sb G) (v l).u_memLp).add
          (gradZ_int (Fq'_sb G) (v l).u_memLp)).congr (Eventually.of_forall fun z => ?_)
        simp only [Pi.add_apply, add_mul]
      by_cases hz : z ∈ Sset ρ r₀ δ n
      · have hU := InU.of_mem (S_sub_U G hz)
        obtain ⟨hr, hl, hl1, hq0, hq, hrq, hrd⟩ := S_facts G hz
        have hq1 : qq ρ z ≤ 1 := hq.trans hδ1
        have c1 : gradZ (Fq ρ r₀ δ) z = gradZ (fun z => Real.sqrt (‖z 0‖ * qq ρ z)) z := by
          refine gradZ_congr ?_
          filter_upwards [U_nhds G hU] with y hy
          exact Fq_eq G (InU.of_mem hy)
        have c2 : gradZ (Fq' ρ r₀ δ) z
            = gradZ (fun z => Real.sqrt (16 * δ ^ 2 - ‖z 0‖ * qq ρ z)) z := by
          refine gradZ_congr ?_
          filter_upwards [U_nhds G hU] with y hy
          exact Fq'_eq G (InU.of_mem hy)
        have g1 := hw.gq z hz
        have g2 := hw.gq' z hz
        rw [← c1] at g1
        rw [← c2] at g2
        have nv : ‖(v l).u z‖ ^ 2 = (1 - qq ρ z) * ‖z 0‖ ^ 2 * ‖(wE G τ W l).u z‖ ^ 2 :=
          v_norm τ (W := W) G hz l
        set gs := gradZ (Fq ρ r₀ δ) z + gradZ (Fq' ρ r₀ δ) z with hgs
        have gs0 : 0 ≤ gs := add_nonneg (gradZ_nonneg _ _) (gradZ_nonneg _ _)
        have gsle : gs * ‖z 0‖ ^ 2 ≤ 2 * C * qq ρ z := by
          have h6 : ‖z 0‖ * qq ρ z ^ 3 ≤ qq ρ z := by
            have a : qq ρ z ^ 3 ≤ qq ρ z := by
              have := pow_le_pow_of_le_one hq0.le hq1 (show 1 ≤ 3 by norm_num)
              simpa using this
            exact (mul_le_of_le_one_left (pow_nonneg hq0.le 3) (hrd.trans hδ1)).trans a
          have h7 := mul_le_mul_of_nonneg_left h6 hC
          rw [hgs]
          linear_combination g1 + g2 + 2 * h7
        have mw0 := sq_nonneg ‖(wE G τ W l).u z‖
        have h8 : gs * ‖(v l).u z‖ ^ 2 ≤ gs * ‖z 0‖ ^ 2 * ‖(wE G τ W l).u z‖ ^ 2 := by
          rw [nv, mul_assoc gs]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ mw0) gs0
          exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
        refine h8.trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right gsle mw0
      · have v0 : (v l).u z = 0 := hvs l z hz
        simp [v0, ws l z hz]
    rw [← hqv] at h5
    exact le_trans (le_add_of_nonneg_right n3) (h5.le.trans (add_le_add le_rfl grad))
  -- conclusion
  have B1 : |Px| ≤ Cx * (2 * δ * qv) := bx.trans (mul_le_mul_of_nonneg_left loc1 hCx)
  have B2' : |Py| ≤ Cz * (16 * δ ^ 2 * qv + 2 * C * Q) :=
    by'.trans (mul_le_mul_of_nonneg_left loc2 hCz)
  have B3 := mul_le_mul_of_nonneg_left nrm (show 0 ≤ 3 * κ by positivity)
  have B4 := mul_le_mul_of_nonneg_right h3 qv0
  have B5 := mul_le_mul_of_nonneg_right h4 Q0
  have B6 := neg_le_of_abs_le B1
  have B7 := (le_abs_self _).trans B2'
  rw [sumL] at le_T
  have : C3 + 4 * Cz * C ≤ τ ^ 2 := h4
  linear_combination le_T + 2 * B6 + 2 * B7 + B3 + B4 + B5 + 4 * qv_eq

end Results.Wall.Carl
