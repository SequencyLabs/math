import Results.Exchange.Lower.Residual

/-! Package B17, "Lower": the function `z` of section 8 is a subsolution on `Ω`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Low

variable {n : ℕ} {a A K C5 : ℝ} {c : Ch} {C : Fin n → E3} {p q : Fin n} {x : Pos n}

/-- The barriers `S_front + S_lat + S_3` as a function. -/
theorem barr_fun (c : Ch) (K : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) :
    barr c K C a p q = fun y =>
      a ^ (-c0 * K) * Real.exp (-c0 * a) * Yfun c C a (vfr p q) y
      + Real.exp (-c0 * Lam a / 4) * (Yfun c C a (vlat p q) y + Yfun c C a (vlat q p) y)
      + ∑ i ∈ (Finset.univ.erase p).erase q, a ^ (-c0 * K) * Yfun c C a (vone i) y := rfl

/-- The barriers are `C²`. -/
theorem contDiffAt_barr (hpq : p ≠ q)
    (hY : ∀ v : Fin n → Ver n, Vok v → ContDiffAt ℝ 2 (Yfun c C a v) x) :
    ContDiffAt ℝ 2 (barr c K C a p q) x := by
  rw [barr_fun]
  exact ((contDiffAt_const.mul (hY _ vfr_ok)).add
    (contDiffAt_const.mul ((hY _ (vlat_ok hpq)).add (hY _ (vlat_ok hpq.symm))))).add
    (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hY _ (vone_ok i)))

/-- A sum of supersolutions with positive weights is a supersolution. -/
theorem barr_super (ha : 0 < a) (hpq : p ≠ q) (V : Pos n → ℝ) (E : ℝ)
    (hY : ∀ v : Fin n → Ver n, Vok v → ContDiffAt ℝ 2 (Yfun c C a v) x)
    (hs : ∀ v : Fin n → Ver n, Vok v → 0 ≤ Hcl V (Yfun c C a v) x - E * Yfun c C a v x) :
    0 ≤ Hcl V (barr c K C a p q) x - E * barr c K C a p q x := by
  have c1 : ContDiffAt ℝ 2
      (fun y => a ^ (-c0 * K) * Real.exp (-c0 * a) * Yfun c C a (vfr p q) y) x :=
    contDiffAt_const.mul (hY _ vfr_ok)
  have c2 : ContDiffAt ℝ 2
      (fun y => Yfun c C a (vlat p q) y + Yfun c C a (vlat q p) y) x :=
    (hY _ (vlat_ok hpq)).add (hY _ (vlat_ok hpq.symm))
  have c2' : ContDiffAt ℝ 2 (fun y => Real.exp (-c0 * Lam a / 4)
      * (Yfun c C a (vlat p q) y + Yfun c C a (vlat q p) y)) x := contDiffAt_const.mul c2
  have c3 : ∀ i ∈ (Finset.univ.erase p).erase q,
      ContDiffAt ℝ 2 (fun y => a ^ (-c0 * K) * Yfun c C a (vone i) y) x :=
    fun i _ => contDiffAt_const.mul (hY _ (vone_ok i))
  rw [barr_fun, Hcl_add V (c1.add c2') (ContDiffAt.sum c3), Hcl_add V c1 c2',
    Hcl_const_mul V _ (hY _ vfr_ok), Hcl_const_mul V _ c2,
    Hcl_add V (hY _ (vlat_ok hpq)) (hY _ (vlat_ok hpq.symm)), Hcl_sum V _ c3]
  have h1 : 0 ≤ a ^ (-c0 * K) * Real.exp (-c0 * a)
      * (Hcl V (Yfun c C a (vfr p q)) x - E * Yfun c C a (vfr p q) x) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le) (hs _ vfr_ok)
  have h2 : 0 ≤ Real.exp (-c0 * Lam a / 4)
      * ((Hcl V (Yfun c C a (vlat p q)) x - E * Yfun c C a (vlat p q) x)
        + (Hcl V (Yfun c C a (vlat q p)) x - E * Yfun c C a (vlat q p) x)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (hs _ (vlat_ok hpq)) (hs _ (vlat_ok hpq.symm)))
  have h3 : 0 ≤ ∑ i ∈ (Finset.univ.erase p).erase q,
      (Hcl V (fun y => a ^ (-c0 * K) * Yfun c C a (vone i) y) x
        - E * (a ^ (-c0 * K) * Yfun c C a (vone i) x)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Hcl_const_mul V _ (hY _ (vone_ok i))]
    have := mul_nonneg (Real.rpow_nonneg ha.le (-c0 * K))
      (hs _ (vone_ok i))
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
  linarith

/-- `(H - E) z ≤ 0` on `Ω`, away from the singularities and from `K_s`. -/
theorem sub_sol {δ : ℝ} (L : Lg a A K) (hC : Equi a C) (hpq : p ≠ q) (T : TauOK A)
    (hn : n ≤ 3) (hx : x ∉ sing C) (hin : InOm C a K p q x)
    (hh : ContDiffAt ℝ 2 (hfun C a p q) x) (hk : ContDiffAt ℝ 2 (Kcor C5 C a p q) x)
    (hYc : ∀ v : Fin n → Ver n, Vok v → ContDiffAt ℝ 2 (Yfun c C a v) x)
    (hYs : ∀ v : Fin n → Ver n, Vok v →
      0 ≤ Hcl (pot1 C a) (Yfun c C a v) x - (δ - n / 2) * Yfun c C a v x)
    (hmain : Wpot C a x - δ
      + Lc C (fun y => hfun C a p q y - Kcor C5 C a p q y) x ≤ -(A0 a / 4))
    (hM : Uprod C x * Real.exp (-(Real.log a + A) - 1) ≤ Mt C5 C a p q x)
    (hδ : |δ| ≤ A0 a / 1000) (hE : E1 C a = δ - n / 2) :
    Hcl (pot1 C a) (lowF c C5 K C a p q) x ≤ E1 C a * lowF c C5 K C a p q x := by
  have ha := L.a0
  have hinj : Function.Injective C := fun i j hij => by
    by_contra h
    have := hC i j h
    rw [hij, sub_self, norm_zero] at this
    exact ha.ne this
  have hne : ∀ i j, x i ≠ C j := fun i j h => hx (Or.inl ⟨i, j, h⟩)
  have hpen := pen_zero L T hC hpq hin
  have hW := W_ge L T hC hpq hin hn
  have hhk : ContDiffAt ℝ 2 (fun y => hfun C a p q y - Kcor C5 C a p q y) x := hh.sub hk
  have cM : ContDiffAt ℝ 2 (Mt C5 C a p q) x :=
    (contDiffAt_Uprod fun i => hne i i).mul hhk.exp
  have cB : ContDiffAt ℝ 2 (barr c K C a p q) x := contDiffAt_barr hpq hYc
  have cS : ∀ u w : Fin n, ContDiffAt ℝ 2 (Sb C a u w) x := fun u w =>
    (contDiffAt_Uprod fun i => hne i i).mul (contDiffAt_Gb (hne u w)).exp
  have eF : lowF c C5 K C a p q
      = fun y => Mt C5 C a p q y - barr c K C a p q y - (Sb C a p q y + Sb C a q p y) :=
    funext fun y => lowF_eq c C5 K C a p q y
  have eH : Hcl (pot1 C a) (lowF c C5 K C a p q) x
      = Hcl (pot1 C a) (Mt C5 C a p q) x - Hcl (pot1 C a) (barr c K C a p q) x
        - (Hcl (pot1 C a) (Sb C a p q) x + Hcl (pot1 C a) (Sb C a q p) x) := by
    have c12 : ContDiffAt ℝ 2 (fun y => Mt C5 C a p q y - barr c K C a p q y) x := cM.sub cB
    have c34 : ContDiffAt ℝ 2 (fun y => Sb C a p q y + Sb C a q p y) x :=
      (cS p q).add (cS q p)
    rw [eF, Hcl_sub _ c12 c34, Hcl_sub _ cM cB, Hcl_add _ (cS p q) (cS q p)]
  -- the main term
  have h1 : Hcl (pot1 C a) (Mt C5 C a p q) x - (δ - n / 2) * Mt C5 C a p q x
      ≤ -(A0 a / 4) * Mt C5 C a p q x := by
    have e1 : Hcl (pot1 C a) (Mt C5 C a p q) x = Hcl (pot C a) (Mt C5 C a p q) x := by
      unfold Hcl pot1
      rw [hpen, add_zero]
    have e2 := hcl_exp hinj a hx (G := fun y => hfun C a p q y - Kcor C5 C a p q y) hhk
    have e3 : Hcl (pot1 C a) (Mt C5 C a p q) x - (δ - n / 2) * Mt C5 C a p q x
        = (Wpot C a x - δ + Lc C (fun y => hfun C a p q y - Kcor C5 C a p q y) x)
          * Mt C5 C a p q x := by
      rw [e1]
      unfold Mt
      rw [e2]
      ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right hmain
      (mul_pos (Uprod_pos C x) (Real.exp_pos _)).le
  -- the barriers of the channels
  have h2 := barr_super (K := K) ha hpq (pot1 C a) (δ - n / 2) hYc hYs
  -- the two barriers `S_p`, `S_q`
  have h3 := barrier_res L hC hpq hx hpen hin.mp hin.ep hW hδ
  have h4 := barrier_res L hC hpq.symm hx hpen hin.mq hin.eq hW hδ
  have h5 : (1 / 10) * Real.exp (-a / 200) * Uprod C x ≤ A0 a / 4 * Mt C5 C a p q x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (by have := L.A0_pos; linarith))
    have key : Real.exp (-a / 200)
        ≤ A0 a * Real.exp (-(Real.log a + A) - 1) := by
      unfold A0
      rw [Real.rpow_def_of_pos ha, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hKa := L.hKa
      have hK := L.hK
      have hl := L.hlog
      have hAl := L.hAl
      have : 40000 * Real.log a ≤ K * Real.log a := mul_le_mul_of_nonneg_right hK (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right key (Uprod_pos C x).le
    have : 0 ≤ Real.exp (-a / 200) * Uprod C x :=
      mul_nonneg (Real.exp_pos _).le (Uprod_pos C x).le
    linarith
  rw [eH, hE, lowF_eq]
  linarith

end Results.Exchange.Low
