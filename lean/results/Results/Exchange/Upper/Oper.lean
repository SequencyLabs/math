import Results.Exchange.Upper.Cut
import Results.Exchange.Comparison
import Results.Exchange.ChannelSize
import Results.Exchange.Channels

/-! The operator `-½Δ + V - E`, and the channel functions as barriers. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Up

variable {n : ℕ}

/-- `(-½Δ + V - E) f` at `x`. -/
def Qo (V : Pos n → ℝ) (E : ℝ) (f : Pos n → ℝ) (x : Pos n) : ℝ :=
  -(1 / 2) * lapR f x + (V x - E) * f x

/-- The operator is additive. -/
theorem Qo_add {V : Pos n → ℝ} {E : ℝ} {f g : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : Qo V E (fun y => f y + g y) x = Qo V E f x + Qo V E g x := by
  unfold Qo; rw [lapR_add hf hg]; ring

/-- The operator commutes with constants. -/
theorem Qo_smul {V : Pos n → ℝ} {E : ℝ} {f : Pos n → ℝ} {x : Pos n} (hf : ContDiffAt ℝ 2 f x)
    (c : ℝ) : Qo V E (fun y => c * f y) x = c * Qo V E f x := by
  unfold Qo; rw [lapR_const_mul hf]; ring

/-- The operator commutes with finite sums. -/
theorem Qo_sum {V : Pos n → ℝ} {E : ℝ} {ι : Type*} (s : Finset ι) {f : ι → Pos n → ℝ}
    {x : Pos n} (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Qo V E (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, Qo V E (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [Qo, lapR_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Qo_add (h i (Finset.mem_insert_self _ _)) (ContDiffAt.sum hs), ih hs]

/-- The operator is local. -/
theorem Qo_zero_of_eventually {V : Pos n → ℝ} {E : ℝ} {f : Pos n → ℝ} {x : Pos n}
    (h : f =ᶠ[𝓝 x] fun _ => 0) : Qo V E f x = 0 := by
  unfold Qo
  rw [lapR_congr h, lapR_const, h.eq_of_nhds]
  ring

/-- Coordinate directions have length one. -/
theorem norm_dir (j : Fin n) (b : Fin 3) : ‖dir j b‖ = 1 := by
  unfold dir
  rw [Pi.norm_single]
  simp

/-- The operator on a product `Φ η`, with `Φ = k e^ℓ` and `(H - E)Φ ≥ 0`. -/
theorem Qo_cut {V : Pos n → ℝ} {E k G L L0 : ℝ} {ℓ η Φ : Pos n → ℝ} {x : Pos n}
    (hΦ : Φ = fun y => k * Real.exp (ℓ y)) (hk : 0 ≤ k) (hℓ : ContDiffAt ℝ 2 ℓ x)
    (hη : Jt η x G L) (h0 : 0 ≤ η x) (hL0 : 0 ≤ L0) (hd : ‖fderiv ℝ ℓ x‖ ≤ L0)
    (hQ : 0 ≤ Qo V E Φ x) :
    -(Φ x * (L0 * G + L / 2)) ≤ Qo V E (fun y => Φ y * η y) x := by
  have cΦ : ContDiffAt ℝ 2 Φ x := by
    rw [hΦ]; exact contDiffAt_const.mul hℓ.exp
  have Φ0 : 0 ≤ Φ x := by rw [hΦ]; exact mul_nonneg hk (Real.exp_pos _).le
  have dΦ : ∀ j b, fderiv ℝ Φ x (dir j b) = Φ x * fderiv ℝ ℓ x (dir j b) := by
    intro j b
    have h := ((hℓ.differentiableAt two_ne_zero).hasFDerivAt.exp).const_mul k
    rw [hΦ, h.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have e : Qo V E (fun y => Φ y * η y) x = η x * Qo V E Φ x - 1 / 2 * (Φ x * lapR η x)
      - Φ x * ∑ j, ∑ b, fderiv ℝ ℓ x (dir j b) * fderiv ℝ η x (dir j b) := by
    have s : ∑ j, ∑ b, fderiv ℝ Φ x (dir j b) * fderiv ℝ η x (dir j b)
        = Φ x * ∑ j, ∑ b, fderiv ℝ ℓ x (dir j b) * fderiv ℝ η x (dir j b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dΦ]; ring
    unfold Qo
    rw [lapR_mul cΦ hη.cd, s]
    ring
  have c : |∑ j, ∑ b, fderiv ℝ ℓ x (dir j b) * fderiv ℝ η x (dir j b)| ≤ L0 * G := by
    refine (sum_mul_le_N1 (M := L0) fun j b => ?_).trans (mul_le_mul_of_nonneg_left hη.n1 hL0)
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_dir, mul_one]; exact hd
  have c1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans c) Φ0
  have c2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη.lp) Φ0
  have c3 := mul_nonneg h0 hQ
  rw [e]
  linarith

/-! ### The channel functions -/

/-- The plain choice is admissible. -/
theorem vok_const : Vok (fun _ : Fin n => Ver.plain) := fun _ => by simp

/-- The far choice is admissible. -/
theorem vok_vfr (p q : Fin n) : Vok (vfr p q) := fun i => by
  unfold vfr; split_ifs <;> simp

/-- The single choice is admissible. -/
theorem vok_vone (j : Fin n) : Vok (vone j) := fun i => by
  unfold vone; split_ifs <;> simp

/-- The late choice is admissible. -/
theorem vok_vlat {p q : Fin n} (h : p ≠ q) : Vok (vlat p q) := fun i => by
  unfold vlat
  split_ifs with hi
  · subst hi
    intro c
    injection c with c
    exact h c.symm
  · simp

/-- A channel term is nonnegative. -/
theorem Ychan_nonneg (c : Ch) (h8 : 0 ≤ c.C8) {a : ℝ} (ha : 1 ≤ a) (C : Fin n → E3)
    (v : Fin n → Ver n) (α : Fin n → Fin n) (x : Pos n) : 0 ≤ Ychan c C a v α x := by
  have h0 : 0 ≤ a := by linarith
  have hm : 0 ≤ mm a := Real.rpow_nonneg h0 _
  have hl : 0 ≤ Real.log a := Real.log_nonneg ha
  unfold Ychan
  refine mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h8 h0) hm) hl) _)
    (pow_nonneg h0 _)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- A nice function is good. -/
theorem good_of_nice {C : Fin n → E3} {S : Pos n → ℝ} (h : Nice C Set.univ S)
    (h2 : MemLp S 2 volume) (hd : MemLp (fun x => ‖fderiv ℝ S x‖) 2 volume) : Good C S := by
  refine ⟨fun x => ?_, fun x hx => h.smooth x (Set.mem_univ x) hx, h2, hd⟩
  obtain ⟨K, t, ht, hK⟩ := h.lip (Set.mem_univ x)
  rw [nhdsWithin_univ] at ht
  refine LipAt.loc (L := K) ⟨t, ht, fun y hy z hz => ?_⟩ K.2
  simpa only [dist_eq_norm] using hK.dist_le_mul y hy z hz

/-- A good function is nice. -/
theorem nice_of_good {C : Fin n → E3} {S : Pos n → ℝ} (h : Good C S) : Nice C Set.univ S :=
  ⟨(Loc.locallyLipschitz h.loc).locallyLipschitzOn, fun x _ hx => h.smooth x hx⟩

/-- Equilateral nuclei are distinct. -/
theorem equi_inj {a : ℝ} (ha : 0 < a) {C : Fin n → E3} (h : Equi a C) :
    Function.Injective C := by
  intro i j e
  by_contra hij
  have := h i j hij
  rw [e, sub_self, norm_zero] at this
  linarith

/-- `log((1 + ξ_pq*) / (1 + 2a))`. -/
def Lx (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Real.log ((1 + xij (C p) (C q) a (stars C a x p)) / (1 + 2 * a))

/-- The leading exponent is nonpositive. -/
theorem Lx_nonpos {C : Fin n → E3} {a : ℝ} (ha : 0 ≤ a) {p q : Fin n} (hc : ‖C p - C q‖ = a)
    (x : Pos n) : Lx C a p q x ≤ 0 := by
  have h0 := xij_nonneg hc (stars C a x p)
  have h1 := xij_le hc (stars C a x p)
  refine Real.log_nonpos (div_nonneg (by linarith) (by linarith)) ?_
  rw [div_le_one (by linarith)]; linarith

/-- The product of the hydrogen functions with the two attraction factors. -/
def G0 (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : ℝ :=
  Uprod C x * Real.exp (-Lx C a p q x - Lx C a q p x)

/-- The product of orbitals is positive. -/
theorem Uprod_pos (C : Fin n → E3) (x : Pos n) : 0 < Uprod C x := by
  unfold Uprod hyd
  exact Finset.prod_pos fun i _ => div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos)

/-- The leading profile is positive. -/
theorem G0_pos (C : Fin n → E3) (a : ℝ) (p q : Fin n) (x : Pos n) : 0 < G0 C a p q x :=
  mul_pos (Uprod_pos C x) (Real.exp_pos _)

end Results.Exchange.Up
