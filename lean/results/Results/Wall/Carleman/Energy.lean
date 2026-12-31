import Results.Wall.Carleman.Integrals

/-! The term with the remote operators, and the inequality `‖(𝔖+𝔄)w‖² ≥ 2⟨𝔖w,𝔄w⟩`
(package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule nuclearRepulsion)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ} {R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ}
  (G : Good ρ r₀ δ) (τ : ℝ) (A : PairSys ρ R C₁ K₀ ε u) (W : Lab r n → H2Fun (n + 2))
  (hanti : TailAnti fun l => (W l).u)

/-- `w` in the Hilbert space. -/
def aw : ZL r n := (zs (fun l => (wE G τ W l).toH1Fun) (wE_anti G τ hanti)).toZL

/-- `v` in the Hilbert space. -/
def av : ZL r n := (zs (fun l => (vE G τ W l).toH1Fun) (vE_anti G τ hanti)).toZL

/-- `|x|² 𝔇 w`. -/
def Df (l : Lab r n) (z : Pos (n + 2)) : ℂ :=
  (Fr ρ r₀ z : ℂ) ^ 2 * (A.𝔇 (aw G τ W hanti) l : Pos (n + 2) → ℂ) z

/-- The `ZL` element of `w` agrees a.e. with `w`. -/
theorem aw_ae (l : Lab r n) :
    (aw G τ W hanti l : Pos (n + 2) → ℂ) =ᵐ[volume] (wE G τ W l).u :=
  zs_ae (fun l => (wE G τ W l).toH1Fun) (wE_anti G τ hanti) l

/-- The `ZL` element of `v` agrees a.e. with `v`. -/
theorem av_ae (l : Lab r n) :
    (av G τ W hanti l : Pos (n + 2) → ℂ) =ᵐ[volume] (vE G τ W l).u :=
  zs_ae (fun l => (vE G τ W l).toH1Fun) (vE_anti G τ hanti) l

/-- The transformed `𝔇 w` is square integrable. -/
theorem Df_memLp (l : Lab r n) : MemLp (Df G τ A W hanti l) 2 volume := by
  obtain ⟨C, hC⟩ := sb_bound (sb_mul (Fr_sb (n := n) G) (Fr_sb G))
  have h := memLp_bdd (Lp.memLp (A.𝔇 (aw G τ W hanti) l))
    ((sb_mul (Fr_sb (n := n) G) (Fr_sb G)).1.continuous.aestronglyMeasurable) hC
  have e : Df G τ A W hanti l = fun z => ((Fr ρ r₀ z * Fr ρ r₀ z : ℝ) : ℂ)
      * (A.𝔇 (aw G τ W hanti) l : Pos (n + 2) → ℂ) z := by
    funext z
    unfold Df
    push_cast
    ring
  rw [e]
  exact h

/-! ### `𝔇` on the functions -/

/-- `𝔇` commutes with a smooth bounded blind factor. -/
theorem D_smooth {F : Pos (n + 2) → ℝ} (hF : SmoothBdd F) (hb : Blind ρ F) (a b : ZL r n)
    {w w' : Lab r n → Pos (n + 2) → ℂ} (ha : TailAnti w)
    (haw : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] w l)
    (hbw : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] w' l)
    (h : ∀ l z, w' l z = (F z : ℂ) * w l z) :
    ∀ᵐ z, ∀ l, (A.𝔇 b l : Pos (n + 2) → ℂ) z = (F z : ℂ) * (A.𝔇 a l : Pos (n + 2) → ℂ) z := by
  obtain ⟨C, hC⟩ := sb_bound hF
  refine D_mul A (F := fun z => (F z : ℂ))
    (Complex.measurable_ofReal.comp hF.1.continuous.measurable) (C := C)
    (fun z => by rw [Complex.norm_real]; exact hC z) ⟨fun π z => ?_, fun z z' hz => ?_⟩
    a b ha haw hbw h
  · simp only [hb.1 π z]
  · simp only [hb.2 z z' hz]

include G hanti in
/-- `𝔇 W` vanishes off the support of `W`. -/
theorem D_supp (a : ZL r n) (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (W l).u)
    (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun) :
    ∀ᵐ z, z ∉ Sset ρ r₀ δ n → ∀ l, (A.𝔇 a l : Pos (n + 2) → ℂ) z = 0 := by
  classical
  set F : Pos (n + 2) → ℂ := (Sset ρ r₀ δ n).indicator fun _ => 1 with hF
  have hm : Measurable F := measurable_const.indicator (isClosed_S G.ρ0).measurableSet
  have hb : Blind ρ F := by
    have h := blind_fun (n := n) G.ρ0 fun x l =>
      if r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ δ * l then (1 : ℂ) else 0
    have e : F = fun z : Pos (n + 2) =>
        if r₀ ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ δ * ell ρ z then (1 : ℂ) else 0 := by
      funext z
      rw [hF]
      unfold Set.indicator
      exact if_congr Iff.rfl rfl rfl
    rw [e]
    exact h
  have h := D_mul A hm (C := 1) (fun z => by
    rw [hF, Set.indicator_apply]
    split_ifs <;> simp) hb a a (w := fun l => (W l).u) (w' := fun l => (W l).u) hanti ha ha
    fun l z => by
      by_cases hz : z ∈ Sset ρ r₀ δ n
      · rw [hF, Set.indicator_of_mem hz, one_mul]
      · have h0 : (W l).u z = 0 := hs l z hz
        rw [h0, mul_zero]
  filter_upwards [h] with z hz hn l
  rw [hz l, hF, Set.indicator_of_notMem hn, zero_mul]

/-! ### The term with `𝔇` -/

include hanti in
/-- The `𝔇` term of the cross product is `4 Re⟨v, 𝔇 v⟩`. -/
theorem D_term (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun) :
    ∑ l, 2 * ∫ z, pr (Df G τ A W hanti l) (Af G τ W l) z
      = 4 * (inner ℂ (av G τ W hanti) (A.𝔇 (av G τ W hanti))).re := by
  set rw1 := famMul (Fr ρ r₀) (Fr_sb G) (wE G τ W) with hrw
  set ar : ZL r n := (zs (fun l => (rw1 l).toH1Fun) (rwE_anti G τ hanti)).toZL with har
  have har' : ∀ l, (ar l : Pos (n + 2) → ℂ) =ᵐ[volume] (rw1 l).u := fun l =>
    zs_ae (fun l => (rw1 l).toH1Fun) (rwE_anti G τ hanti) l
  set bf : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    2 * drift (Xg ρ r₀ δ) (rw1 l).toH1Fun z + (dvg (Xg ρ r₀ δ) z : ℂ) * (rw1 l).u z with hbf
  have hbm : ∀ l, MemLp (bf l) 2 volume := fun l => A_memLp G (rw1 l).toH1Fun
  set b : ZL r n := WithLp.toLp 2 fun l => (hbm l).toLp (bf l) with hb
  have hb' : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] bf l := fun l => (hbm l).coeFn_toLp
  have h0 := A.remote.comm_drift (Xg ρ r₀ δ) (Xg_near G) (fun l => (rw1 l).toH1Fun)
    (rwE_anti G τ hanti) ar b har' hb'
  have h1 := D_smooth A (Fr_sb G) (blind_Fr G.ρ0) (aw G τ W hanti) ar (wE_anti G τ hanti)
    (aw_ae G τ W hanti) har' fun l z => famMul_u _ _ _ _
  have h2 := D_smooth A (sb_mul (Fh_sb G) (Fr_sb G))
    ⟨fun π z => by
        simp only [(blind_Fh (δ := δ) G.ρ0).1 π z, (blind_Fr (r₀ := r₀) G.ρ0).1 π z],
      fun z z' hz => by
        simp only [(blind_Fh (δ := δ) G.ρ0).2 z z' hz, (blind_Fr (r₀ := r₀) G.ρ0).2 z z' hz]⟩
    (aw G τ W hanti) (av G τ W hanti) (wE_anti G τ hanti) (aw_ae G τ W hanti)
    (av_ae G τ W hanti) fun l z => by
      rw [vE_u]; push_cast; ring
  have h3 : ∀ᵐ z, z ∉ Sset ρ r₀ δ n → ∀ l,
      (A.𝔇 (aw G τ W hanti) l : Pos (n + 2) → ℂ) z = 0 := by
    have := D_supp G A (wE G τ W) (wE_anti G τ hanti) (aw G τ W hanti)
      (aw_ae G τ W hanti) (wE_supp G τ hs)
    exact this
  set d : Lab r n → Pos (n + 2) → ℂ := fun l => (A.𝔇 (aw G τ W hanti) l : Pos (n + 2) → ℂ)
    with hd
  set e : Lab r n → Pos (n + 2) → ℂ := fun l z =>
    ((1 - qq ρ z : ℝ) : ℂ) * (Fr ρ r₀ z : ℂ) ^ 2 * d l z * conj ((wE G τ W l).u z) with he
  have hv : ∀ l, ∀ᵐ z, (A.𝔇 (av G τ W hanti) l : Pos (n + 2) → ℂ) z
      * conj ((av G τ W hanti l : Pos (n + 2) → ℂ) z) = e l z := by
    intro l
    filter_upwards [h2, av_ae G τ W hanti l, h3] with z z2 zv z3
    rw [z2 l, zv, he]
    by_cases hz : z ∈ Sset ρ r₀ δ n
    · have hU := InU.of_mem (S_sub_U G hz)
      have hq : 0 ≤ 1 - qq ρ z := by
        have := hU.qlt G
        have := G.δ1
        linarith
      have hh : (Fh ρ r₀ δ z : ℂ) ^ 2 = ((1 - qq ρ z : ℝ) : ℂ) := by
        rw [Fh_eq G hU, ← Complex.ofReal_pow, Real.sq_sqrt hq]
      simp only [hd]
      rw [vE_u, ← hh, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.ofReal_mul]
      ring
    · simp only [hd]
      rw [z3 hz l]
      simp
  have hbe : ∀ l, ∀ᵐ z, (b l : Pos (n + 2) → ℂ) z * conj ((A.𝔇 ar l : Pos (n + 2) → ℂ) z)
      = ((Fr ρ r₀ z : ℂ) ^ 2 * (Af G τ W l z * conj (d l z)))
        - 2 * (((1 - qq ρ z : ℝ) : ℂ) * (Fr ρ r₀ z : ℂ) ^ 2 * (wE G τ W l).u z
          * conj (d l z)) := by
    intro l
    filter_upwards [h1, hb' l, h3] with z z1 zb z3
    rw [z1 l, zb]
    by_cases hz : z ∈ Sset ρ r₀ δ n
    · have hU := InU.of_mem (S_sub_U G hz)
      have hr := hU.r G
      have hX : ∑ j, ∑ a, ((Xg ρ r₀ δ z j a : ℝ) : ℂ) * (pd (Fr ρ r₀) j a z : ℂ)
          = -(((1 - qq ρ z : ℝ) : ℂ) * (Fr ρ r₀ z : ℂ)) := by
        have hpd : ∀ (j : Fin (n + 2)) (a : Fin 3),
            pd (Fr ρ r₀) j a z = d0 j * z 0 a / ‖z 0‖ := by
          intro j a
          have hsq : ‖z 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
          have ee : (Fr ρ r₀ : Pos (n + 2) → ℝ) =ᶠ[𝓝 z] fun y => √(‖y 0‖ ^ 2) := by
            filter_upwards [U_nhds G hU] with y hy
            rw [Fr_eq G (InU.of_mem hy), Real.sqrt_sq (norm_nonneg _)]
          rw [pd_congr ee, pd_sqrt (differentiableAt_normSq z) hsq, pd_normSq,
            Real.sqrt_sq (norm_nonneg _)]
          unfold d0
          split_ifs
          · field_simp
          · simp
        have hreal : ∑ j, ∑ a, Xg ρ r₀ δ z j a * pd (Fr ρ r₀) j a z
            = -((1 - qq ρ z) * Fr ρ r₀ z) := by
          rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hpd, d0, hj]) (by simp)]
          have hx : ∀ a, Xg ρ r₀ δ z 0 a = -(1 - qq ρ z) * z 0 a := by
            intro a
            rw [Xg_eq G hU]
            rfl
          have h01 : d0 (0 : Fin (n + 2)) = 1 := by simp [d0]
          simp only [hpd, h01, one_mul, hx]
          have : ∀ a, -(1 - qq ρ z) * z 0 a * (z 0 a / ‖z 0‖)
              = -(1 - qq ρ z) / ‖z 0‖ * z 0 a ^ 2 := fun a => by ring
          simp only [this, ← Finset.mul_sum, sum_sq_x, Fr_eq G hU]
          field_simp
        exact_mod_cast hreal
      have hdrift : drift (Xg ρ r₀ δ) (rw1 l).toH1Fun z
          = (Fr ρ r₀ z : ℂ) * drift (Xg ρ r₀ δ) (wE G τ W l).toH1Fun z
            + (-(((1 - qq ρ z : ℝ) : ℂ) * (Fr ρ r₀ z : ℂ))) * (wE G τ W l).u z := by
        rw [← hX]
        have ed : ∀ j a, (rw1 l).d j a z = (Fr ρ r₀ z : ℂ) * (wE G τ W l).d j a z
            + (pd (Fr ρ r₀) j a z : ℂ) * (wE G τ W l).u z := fun j a => by
          rw [hrw, famMul, prodH_d]
        unfold drift
        simp only [ed, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
      have eu : (rw1 l).u z = (Fr ρ r₀ z : ℂ) * (wE G τ W l).u z := famMul_u _ _ _ _
      simp only [hbf, hdrift, eu, Af, hd, map_mul, Complex.conj_ofReal]
      ring
    · simp only [hd]
      rw [z3 hz l]
      simp
  -- integrability
  have hDm : ∀ l, MemLp (d l) 2 volume := fun l => Lp.memLp _
  have i1 : ∀ l, Integrable fun z => (Fr ρ r₀ z : ℂ) ^ 2 * (Af G τ W l z * conj (d l z)) := by
    intro l
    have := (Df_memLp G τ A W hanti l).star.integrable_mul (Af_memLp G τ W l)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, Pi.star_apply, Df, hd, star_mul', star_pow, RCLike.star_def,
      Complex.conj_ofReal]
    ring
  have i2 : ∀ l, Integrable (e l) := by
    intro l
    have h4 := ((Lp.memLp (A.𝔇 (av G τ W hanti) l)).integrable_mul
      (Lp.memLp (av G τ W hanti l)).star)
    refine h4.congr ?_
    filter_upwards [hv l] with z hz
    exact hz
  have i2' : ∀ l, Integrable fun z => ((1 - qq ρ z : ℝ) : ℂ) * (Fr ρ r₀ z : ℂ) ^ 2
      * (wE G τ W l).u z * conj (d l z) := by
    intro l
    refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (i2 l)).congr
      (Eventually.of_forall fun z => ?_)
    change conj (e l z) = _
    simp only [he, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hsum : (inner ℂ (A.𝔇 ar) b).re = ∑ l, ((∫ z, (Fr ρ r₀ z : ℂ) ^ 2
        * (Af G τ W l z * conj (d l z))).re - 2 * (∫ z, e l z).re) := by
    rw [inner_ZL, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hconj : ∫ z, ((1 - qq ρ z : ℝ) : ℂ) * (Fr ρ r₀ z : ℂ) ^ 2
        * (wE G τ W l).u z * conj (d l z) = conj (∫ z, e l z) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [he, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
      ring
    rw [integral_congr_ae (hbe l), integral_sub (i1 l) ((i2' l).const_mul 2),
      integral_const_mul, hconj, Complex.sub_re, Complex.mul_re, Complex.conj_re]
    simp
  have hvv : (inner ℂ (av G τ W hanti) (A.𝔇 (av G τ W hanti))).re = ∑ l, (∫ z, e l z).re := by
    rw [inner_ZL, Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_congr_ae (hv l)]
  have hD : ∀ l, ∫ z, pr (Df G τ A W hanti l) (Af G τ W l) z
      = (∫ z, (Fr ρ r₀ z : ℂ) ^ 2 * (Af G τ W l z * conj (d l z))).re := by
    intro l
    have h5 := integral_re (i1 l)
    simp only [RCLike.re_to_complex] at h5
    rw [← h5]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [pr, Df, hd]
    rw [← Complex.conj_re ((Fr ρ r₀ z : ℂ) ^ 2 * (Af G τ W l z * _))]
    congr 1
    simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    ring
  rw [h0, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [hD]
  rw [hvv, ← Finset.mul_sum]
  linarith

/-! ### The main inequality -/

/-- `𝔖 w`. -/
def Tf (l : Lab r n) (z : Pos (n + 2)) : ℂ :=
  Kf G τ W l z + Sf G τ (nuclearRepulsion A.mol - A.E) W l z
    + (∑ i, Pf G τ A.mol i W l z) + Df G τ A W hanti l z

/-- The conjugated local operator applied to `W` is square integrable. -/
theorem Tf_memLp (l : Lab r n) : MemLp (Tf G τ A W hanti l) 2 volume :=
  (((Kf_memLp G τ W l).add (Sf_memLp G τ W _ l)).add
    (memLp_finsetSum _ fun i _ => Pf_memLp G τ W A.mol i l)).add (Df_memLp G τ A W hanti l)

/-- The conjugated operator splits into its local part and the `𝔇` part. -/
theorem op_eq (a : ZL r n) (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (W l).u)
    (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun) (l : Lab r n) :
    ∀ᵐ z, ‖Tf G τ A W hanti l z + τ * Af G τ W l z‖ ^ 2
      = Real.exp (2 * τ * phi ρ z) * ‖z 0‖ ^ 2 * ‖A.op W a l z‖ ^ 2 := by
  have h1 := D_smooth A (F0_sb G) (blind_F0 G.ρ0 τ) a (aw G τ W hanti) hanti ha
    (aw_ae G τ W hanti) fun l z => wE_u G τ l z
  filter_upwards [h1, D_supp G A W hanti a ha hs, d_zero (isClosed_S G.ρ0) hs,
    dd_zero (isClosed_S G.ρ0) hs] with z z1 z2 z3 z4
  by_cases hz : z ∈ Sset ρ r₀ δ n
  · have hU := InU.of_mem (S_sub_U G hz)
    have hr := hU.r G
    have key := main_id G τ A.mol A.E W l hz
    have hFr : Fr ρ r₀ z = ‖z 0‖ := Fr_eq G hU
    have hF0 : F0 ρ r₀ δ τ z = Real.exp (τ * phi ρ z) / ‖z 0‖ := F0_eq G hU
    have hD : Df G τ A W hanti l z = ((Real.exp (τ * phi ρ z) * ‖z 0‖ : ℝ) : ℂ)
        * (A.𝔇 a l : Pos (n + 2) → ℂ) z := by
      unfold Df
      rw [z1 l, hFr, hF0]
      have : (‖z 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      push_cast
      field_simp
    have hop : A.op W a l z
        = -(∑ j, ∑ i, (wt j : ℂ) * (W l).dd j i j i z)
          + ((cou (z 0) + Zf A.mol A.E z : ℝ) : ℂ) * (W l).u z
          + (A.𝔇 a l : Pos (n + 2) → ℂ) z := by
      have hsplit : ∑ j : Fin (n + 2), ∑ i, (wt j : ℂ) * (W l).dd j i j i z
          = (∑ i, (W l).dd 0 i 0 i z) + (1 / 4 : ℂ) * (∑ i, (W l).dd 1 i 1 i z)
            + (1 / 2 : ℂ) * (∑ j : Fin n, ∑ i, (W l).dd j.succ.succ i j.succ.succ i z) := by
        have w0 : wt (0 : Fin (n + 2)) = 1 := rfl
        have w1 : wt (Fin.succ 0 : Fin (n + 2)) = 1 / 4 := rfl
        have w2 : ∀ j : Fin n, wt j.succ.succ = 1 / 2 := fun j => by simp [wt]
        have three : ∀ f : Fin (n + 2) → ℂ, ∑ j, f j = f 0 + f 1 + ∑ j : Fin n, f j.succ.succ := by
          intro f
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          exact (add_assoc _ _ _).symm
        have w1' : wt (1 : Fin (n + 2)) = 1 / 4 := w1
        rw [three]
        simp only [w0, w1', w2]
        push_cast
        simp only [one_mul, Finset.mul_sum]
      unfold PairSys.op Zf
      rw [hsplit]
      ring
    have : Tf G τ A W hanti l z + τ * Af G τ W l z
        = ((Real.exp (τ * phi ρ z) * ‖z 0‖ : ℝ) : ℂ) * A.op W a l z := by
      rw [hop, Tf, hD]
      linear_combination key
    have hexp : Real.exp (2 * τ * phi ρ z) = Real.exp (τ * phi ρ z) ^ 2 := by
      rw [pow_two, ← Real.exp_add]; ring_nf
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hexp]
    ring
  · have hu : (W l).u z = 0 := hs l z hz
    obtain ⟨k1, k2, k3, k4⟩ := main_zero G τ A.mol (nuclearRepulsion A.mol - A.E) W l z hu
      (z3 hz l) (fun j a => z4 hz l j a j a)
    have hd : (A.𝔇 a l : Pos (n + 2) → ℂ) z = 0 := z2 hz l
    have hD : Df G τ A W hanti l z = 0 := by
      unfold Df
      rw [z1 l, hd, mul_zero, mul_zero]
    have hop : A.op W a l z = 0 := by
      have h3 := z4 hz l
      simp only [PairSys.op, h3, hu, hd, Finset.sum_const_zero, mul_zero, neg_zero, sub_zero,
        add_zero]
    simp [Tf, k1, k2, k3, k4, hD, hop]

/-- `‖e^{τφ}|x| P W‖² ≥ 2τ Re⟨𝔖w, (2𝖷·∇ + div 𝖷)w⟩`, evaluated by the virial theorem. -/
theorem energy_ineq (a : ZL r n)
    (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (W l).u)
    (hs : Supp (Sset ρ r₀ δ n) fun l => (W l).toH1Fun) :
    τ * ((∑ l, ((∫ z, kinI G τ W l z)
          + (∫ z, sI G τ W (nuclearRepulsion A.mol - A.E) l z)
          + ∑ i, ∫ z, pI G τ W A.mol i l z))
        + 4 * (inner ℂ (av G τ W hanti) (A.𝔇 (av G τ W hanti))).re)
      ≤ ∑ l, ∫ z, Real.exp (2 * τ * phi ρ z) * ‖z 0‖ ^ 2 * ‖A.op W a l z‖ ^ 2 := by
  rw [← D_term G τ A W hanti hs, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hT := Tf_memLp G τ A W hanti l
  have hA := Af_memLp G τ W l
  have i0 := pr_int hT hA
  have iK := pr_int (Kf_memLp G τ W l) hA
  have iS := pr_int (Sf_memLp G τ W (nuclearRepulsion A.mol - A.E) l) hA
  have iP := fun i => pr_int (Pf_memLp G τ W A.mol i l) hA
  have iD := pr_int (Df_memLp G τ A W hanti l) hA
  have iPs : Integrable fun z => ∑ i, pr (Pf G τ A.mol i W l) (Af G τ W l) z :=
    integrable_finsetSum _ fun i _ => iP i
  have split : ∫ z, pr (Tf G τ A W hanti l) (Af G τ W l) z
      = (∫ z, pr (Kf G τ W l) (Af G τ W l) z)
        + (∫ z, pr (Sf G τ (nuclearRepulsion A.mol - A.E) W l) (Af G τ W l) z)
        + (∑ i, ∫ z, pr (Pf G τ A.mol i W l) (Af G τ W l) z)
        + ∫ z, pr (Df G τ A W hanti l) (Af G τ W l) z := by
    have e : pr (Tf G τ A W hanti l) (Af G τ W l) = fun z =>
        pr (Kf G τ W l) (Af G τ W l) z
          + pr (Sf G τ (nuclearRepulsion A.mol - A.E) W l) (Af G τ W l) z
          + (∑ i, pr (Pf G τ A.mol i W l) (Af G τ W l) z)
          + pr (Df G τ A W hanti l) (Af G τ W l) z := by
      funext z
      simp only [pr, Tf, add_mul, Finset.sum_mul, Complex.add_re, Complex.re_sum]
    have i1 : Integrable fun z => pr (Kf G τ W l) (Af G τ W l) z
        + pr (Sf G τ (nuclearRepulsion A.mol - A.E) W l) (Af G τ W l) z := iK.add iS
    have i2 : Integrable fun z => pr (Kf G τ W l) (Af G τ W l) z
        + pr (Sf G τ (nuclearRepulsion A.mol - A.E) W l) (Af G τ W l) z
        + ∑ i, pr (Pf G τ A.mol i W l) (Af G τ W l) z := i1.add iPs
    rw [e, integral_add i2 iD, integral_add i1 iPs, integral_add iK iS,
      integral_finsetSum _ fun i _ => iP i]
  have hle : ∫ z, 2 * τ * pr (Tf G τ A W hanti l) (Af G τ W l) z
      ≤ ∫ z, ‖Tf G τ A W hanti l z + τ * Af G τ W l z‖ ^ 2 := by
    refine integral_mono (i0.const_mul _) (int_sq (hT.add (hA.const_mul _)))
      fun z => ?_
    simp only [pr]
    set s := Tf G τ A W hanti l z
    set t := Af G τ W l z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, map_mul, Complex.conj_ofReal, mul_left_comm,
      Complex.re_ofReal_mul]
    nlinarith [sq_nonneg ‖s‖, sq_nonneg ‖(τ : ℂ) * t‖]
  rw [integral_const_mul, integral_congr_ae (op_eq G τ A W hanti a ha hs l), split] at hle
  refine le_trans (le_of_eq ?_) hle
  have h2 : ∑ i, ∫ z, pI G τ W A.mol i l z
      = 2 * ∑ i, ∫ z, pr (Pf G τ A.mol i W l) (Af G τ W l) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (vir_P G τ W A.mol i l).symm
  rw [← vir_K, ← vir_S, h2]
  ring

end Results.Wall.Carl
