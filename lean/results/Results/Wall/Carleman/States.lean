import Results.Wall.Carleman.Region
import Results.Wall.Carleman.Poles
import Results.Wall.Regularity
import Results.Wall.PairDeriv

/-! Families of `H¹` and `H²` functions with support in `Sset`, and the form `q` on them
(package A44). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Molecule HasWeakPartial)

noncomputable section

namespace Results.Wall.Carl

variable {r n : ℕ} {ρ r₀ δ : ℝ}

/-- Integrability of a function that is bounded by a multiple of `|u|²`. -/
theorem int_of_le {m : ℕ} {f : Pos m → ℝ} {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hf : AEStronglyMeasurable f volume) (C : ℝ) (h : ∀ᵐ z, |f z| ≤ C * ‖u z‖ ^ 2) :
    Integrable f :=
  (((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).const_mul C).mono' hf h

/-- The square of the norm of an `L²` function is integrable. -/
theorem int_sq {m : ℕ} {u : Pos m → ℂ} (hu : MemLp u 2 volume) :
    Integrable fun z => ‖u z‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu

/-- A bounded measurable function times an `L²` function. -/
theorem memLp_bdd {m : ℕ} {B : Pos m → ℝ} {u : Pos m → ℂ} (hu : MemLp u 2 volume)
    (hB : AEStronglyMeasurable B volume) {C : ℝ} (hC : ∀ z, ‖B z‖ ≤ C) :
    MemLp (fun z => (B z : ℂ) * u z) 2 volume := by
  refine hu.of_le_mul (c := C)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hB).mul hu.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

/-! ### Products -/

/-- The product of a smooth bounded function and an `H²` function. -/
def prodH {m : ℕ} (F : Pos m → ℝ) (hF : SmoothBdd F) (W : H2Fun m) : H2Fun m :=
  (H2Fun.exists_mul W hF).choose

/-- Values of the product. -/
theorem prodH_u {m : ℕ} {F : Pos m → ℝ} (hF : SmoothBdd F) (W : H2Fun m) (z : Pos m) :
    (prodH F hF W).u z = (F z : ℂ) * W.u z :=
  (H2Fun.exists_mul W hF).choose_spec.1 z

/-- First derivatives of the product. -/
theorem prodH_d {m : ℕ} {F : Pos m → ℝ} (hF : SmoothBdd F) (W : H2Fun m) (j a) (z : Pos m) :
    (prodH F hF W).d j a z = (F z : ℂ) * W.d j a z + (pd F j a z : ℂ) * W.u z :=
  (H2Fun.exists_mul W hF).choose_spec.2.1 j a z

/-- Second derivatives of the product. -/
theorem prodH_dd {m : ℕ} {F : Pos m → ℝ} (hF : SmoothBdd F) (W : H2Fun m) (j a k b)
    (z : Pos m) :
    (prodH F hF W).dd j a k b z = (F z : ℂ) * W.dd j a k b z + (pd F k b z : ℂ) * W.d j a z
      + (pd F j a z : ℂ) * W.d k b z + (pd (pd F j a) k b z : ℂ) * W.u z :=
  (H2Fun.exists_mul W hF).choose_spec.2.2 j a k b z

/-! ### Antisymmetry -/

/-- A blind factor keeps antisymmetry. -/
theorem anti_mul {F : Pos (n + 2) → ℝ} {u v : Lab r n → Pos (n + 2) → ℂ} (hu : TailAnti u)
    (hF : ∀ (π : Equiv.Perm (Fin n)) (z : Pos (n + 2)), F (z ∘ liftP π) = F z)
    (h : ∀ l z, v l z = (F z : ℂ) * u l z) : TailAnti v := by
  intro π a s
  filter_upwards [hu π a s] with z hz
  rw [h, h, hz, hF]
  ring

/-! ### Supports -/

/-- All functions of the family vanish outside `S`. -/
def Supp (S : Set (Pos (n + 2))) (h : Lab r n → H1Fun (n + 2)) : Prop :=
  ∀ l z, z ∉ S → (h l).u z = 0

/-- First derivatives vanish a.e. outside the support. -/
theorem d_zero {S : Set (Pos (n + 2))} (hS : IsClosed S) {h : Lab r n → H1Fun (n + 2)}
    (hs : Supp S h) : ∀ᵐ z, z ∉ S → ∀ l j a, (h l).d j a z = 0 := by
  have : ∀ᵐ z, ∀ l j a, z ∈ Sᶜ → (h l).d j a z = 0 := by
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun j => ae_all_iff.2 fun a => ?_
    exact weak_zero hS.isOpen_compl (Eventually.of_forall fun z hz => hs l z hz)
      (((h l).d_memLp j a).locallyIntegrable one_le_two) ((h l).weak j a)
  filter_upwards [this] with z hz hn l j a
  exact hz l j a hn

/-- Second derivatives vanish a.e. outside the support. -/
theorem dd_zero {S : Set (Pos (n + 2))} (hS : IsClosed S) {W : Lab r n → H2Fun (n + 2)}
    (hs : Supp S fun l => (W l).toH1Fun) :
    ∀ᵐ z, z ∉ S → ∀ l j a k b, (W l).dd j a k b z = 0 := by
  have h1 := d_zero hS hs
  have : ∀ᵐ z, ∀ l j a k b, z ∈ Sᶜ → (W l).dd j a k b z = 0 := by
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun j => ae_all_iff.2 fun a =>
      ae_all_iff.2 fun k => ae_all_iff.2 fun b => ?_
    refine weak_zero hS.isOpen_compl ?_
      (((W l).dd_memLp j a k b).locallyIntegrable one_le_two) ((W l).weak2 j a k b)
    filter_upwards [h1] with z hz hn
    exact hz hn l j a
  filter_upwards [this] with z hz hn l j a k b
  exact hz l j a k b hn

/-! ### `ZState` and the form -/

/-- A family of `H¹` functions as a `ZState`. -/
def zs (h : Lab r n → H1Fun (n + 2)) (ha : TailAnti fun l => (h l).u) : ZState r n where
  w l := (h l).u
  g j a l := (h l).d j.succ a
  w_memLp l := (h l).u_memLp
  g_memLp j a l := (h l).d_memLp j.succ a
  weak j a l := (h l).weak j.succ a
  anti := ha

/-- The state agrees a.e. with the function. -/
theorem zs_ae (h : Lab r n → H1Fun (n + 2)) (ha : TailAnti fun l => (h l).u) (l : Lab r n) :
    ((zs h ha).toZL l : Pos (n + 2) → ℂ) =ᵐ[volume] (h l).u :=
  MemLp.coeFn_toLp ((zs h ha).w_memLp l)

/-- The density of the kinetic energy in `(c, y)`. -/
def kd (h : H1Fun (n + 2)) (z : Pos (n + 2)) : ℝ :=
  ∑ j : Fin (n + 1), wt j.succ * ∑ a, ‖h.d j.succ a z‖ ^ 2

/-- The weighted derivative density is integrable. -/
theorem kd_int (h : H1Fun (n + 2)) : Integrable (kd h) :=
  integrable_finsetSum _ fun j _ =>
    (integrable_finsetSum _ fun a _ => int_sq (h.d_memLp j.succ a)).const_mul _

/-- The kinetic form is the integral of `kd`. -/
theorem kin_eq (h : Lab r n → H1Fun (n + 2)) (ha : TailAnti fun l => (h l).u) :
    (zs h ha).kin = ∑ l, ∫ z, kd (h l) z := by
  unfold ZState.kin kd
  refine Finset.sum_congr rfl fun l _ => ?_
  have i1 : ∀ j a, Integrable fun z => ‖(h l).d j a z‖ ^ 2 := fun j a => int_sq ((h l).d_memLp j a)
  have i2 : ∀ j : Fin (n + 1), Integrable fun z => wt j.succ * ∑ a, ‖(h l).d j.succ a z‖ ^ 2 :=
    fun j => (integrable_finsetSum _ fun a _ => i1 j.succ a).const_mul _
  have e : ∀ j : Fin (n + 1), ∫ z, wt j.succ * ∑ a, ‖(h l).d j.succ a z‖ ^ 2
      = ∑ a, wt j.succ * ∫ z, ‖(h l).d j.succ a z‖ ^ 2 := by
    intro j
    rw [integral_const_mul, integral_finsetSum _ fun a _ => i1 j.succ a, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => i2 j]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succ]
  have w0 : wt (0 : Fin (n + 1)).succ = 1 / 4 := rfl
  have w1 : ∀ j : Fin n, wt j.succ.succ = 1 / 2 := fun j => by simp [wt]
  simp only [w0, w1]
  rfl

/-- The inner product of `ZL` as a sum of integrals. -/
theorem inner_ZL (a b : ZL r n) :
    inner ℂ a b = ∑ l, ∫ z, (b l : Pos (n + 2) → ℂ) z * conj ((a l : Pos (n + 2) → ℂ) z) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MeasureTheory.L2.inner_def]
  rfl

/-- `q` of a family of `H¹` functions. -/
theorem q_eq {ρ R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ} (A : PairSys ρ R C₁ K₀ ε u)
    (h : Lab r n → H1Fun (n + 2)) (ha : TailAnti fun l => (h l).u) :
    A.q id (zs h ha) = (∑ l, ∫ z, kd (h l) z)
      + (∑ l, ∫ z, (Zf A.mol A.E z + C₁) * ‖(h l).u z‖ ^ 2)
      + (inner ℂ (zs h ha).toZL (A.𝔇 (zs h ha).toZL)).re := by
  unfold PairSys.q ZState.q
  rw [kin_eq]
  rfl

/-- (7.3) on families with support in `Sset`. -/
theorem q_pos {ρ R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ} (A : PairSys ρ R C₁ K₀ ε u)
    (G : Good ρ r₀ δ) (hδ : δ ≤ ρ) (h : Lab r n → H1Fun (n + 2))
    (ha : TailAnti fun l => (h l).u) (hs : Supp (Sset ρ r₀ δ n) h) :
    (zs h ha).nrm R ≤ K₀ * A.q id (zs h ha) := by
  refine A.pos id measurable_id (zs h ha) fun l z hz => ?_
  have hS : z ∈ Sset ρ r₀ δ n := by
    by_contra hn
    exact hz (hs l z hn)
  have hU := InU.of_mem (S_sub_U G hS)
  have hl := hU.l G
  have hl1 := ell_le_one G.ρ0 hl
  have hc := ((ell_smooth G.ρ0 n).2.2 z hl).2.1
  refine ⟨?_, by have := G.ρ0; linarith⟩
  have := mul_le_mul_of_nonneg_left hl1 G.δ0.le
  have := hS.2
  have := G.ρ0
  simp only [id_eq]
  linarith

/-- The norm `nrm` is nonnegative. -/
theorem nrm_nonneg' (R : ℝ) (w : ZState r n) : 0 ≤ w.nrm R := by
  refine Finset.sum_nonneg fun l _ => add_nonneg (Finset.sum_nonneg fun a _ => add_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (Finset.sum_nonneg fun j _ =>
      integral_nonneg fun z => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (sq_nonneg _))) (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-! ### `𝔇` and multiplication -/

/-- `𝔇 (F a) = F 𝔇 a` for a bounded function that does not see the remote electrons. -/
theorem D_mul {ρ R C₁ K₀ ε : ℝ} {u : Lab r n → Pos (n + 2) → ℂ} (A : PairSys ρ R C₁ K₀ ε u)
    {F : Pos (n + 2) → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C)
    (hb : Blind ρ F) (a b : ZL r n) {w w' : Lab r n → Pos (n + 2) → ℂ}
    (ha : TailAnti w) (haw : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] w l)
    (hbw : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume] w' l)
    (h : ∀ l z, w' l z = F z * w l z) :
    ∀ᵐ z, ∀ l, (A.𝔇 b l : Pos (n + 2) → ℂ) z = F z * (A.𝔇 a l : Pos (n + 2) → ℂ) z := by
  have h1 : TailAnti fun l => (a l : Pos (n + 2) → ℂ) := by
    intro π m s
    have hp : MeasurePreserving (fun z : Pos (n + 2) => z ∘ liftP π) volume volume := by
      have hinj : Function.Injective (liftP π) := by
        intro i k hik
        have key : ∀ i, liftP π.symm (liftP π i) = i := by
          intro i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
          · rfl
          · rfl
          · change (π.symm (π i)).succ.succ = i.succ.succ
            rw [π.symm_apply_apply]
        rw [← key i, ← key k, hik]
      let e : Equiv.Perm (Fin (n + 2)) :=
        Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
      exact D69N.measurePreserving_comp_perm e
    filter_upwards [ha π m s, haw (m, s), hp.quasiMeasurePreserving.ae (haw (m, s ∘ liftP π))]
      with z e1 e2 e3
    rw [e3, e2, e1]
  have h2 := A.remote.comm_mul F hF ⟨C, hC⟩ hb a b h1 fun l => by
    filter_upwards [hbw l, haw l] with z e1 e2
    rw [e1, h, e2]
  exact ae_all_iff.2 h2

end Results.Wall.Carl
