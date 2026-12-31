import Results.Exchange.Limit.Cut

/-! Package B23: `Ψ = χ Φ`, a locally Lipschitz localisation of the main function `Φ`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff NNReal

namespace Results.Exchange.Limit

variable {n : ℕ} {C : Fin n → E3} {a d : ℝ} {p q : Fin n}

/-! ### Lipschitz continuity near a point -/

/-- `f` is Lipschitz near `x`. -/
def LipAt (f : Pos n → ℝ) (x : Pos n) : Prop := ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t

/-- A locally Lipschitz function is Lipschitz near every point. -/
theorem lipAt_of_locallyLipschitz {f : Pos n → ℝ} (h : LocallyLipschitz f) (x : Pos n) :
    LipAt f x := h x

/-- A product of functions that are Lipschitz near `x`. -/
theorem LipAt.mul {f g : Pos n → ℝ} {x : Pos n} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y => f y * g y) x := by
  obtain ⟨K, s, hs, hf⟩ := hf
  obtain ⟨L, t, ht, hg⟩ := hg
  have hm : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) (f x, g x) :=
    (contDiff_fst.mul contDiff_snd).contDiffAt
  obtain ⟨M, u, hu, hM⟩ := hm.exists_lipschitzOnWith
  have h2 := (hf.mono (Set.inter_subset_left (t := t))).prodMk
    (hg.mono (Set.inter_subset_right (s := s)))
  have hst : s ∩ t ∈ 𝓝 x := inter_mem hs ht
  have hc : ContinuousAt (fun y => (f y, g y)) x := h2.continuousOn.continuousAt hst
  have hv : (s ∩ t) ∩ (fun y => (f y, g y)) ⁻¹' u ∈ 𝓝 x := inter_mem hst (hc.preimage_mem_nhds hu)
  exact ⟨_, _, hv, hM.comp (h2.mono Set.inter_subset_left) fun y hy => hy.2⟩

/-! ### The singular set -/

/-- Away from the nuclei of the other electrons the core of `M_d` in the slab is regular. -/
theorem not_sing (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q) (hd : 0 < d)
    (hbig : 1 + 1 / d + √a / d < d * a) {y : Pos n} (hs : |slab C a p q y| ≤ 2)
    (hc : Core C a p q d y) (h3 : ∀ k, k ≠ p → k ≠ q → y k ≠ C k) : y ∉ sing C := by
  have he := Flux.norm_ax ha hC hpq
  set e := ax C a p q with hedef
  obtain ⟨h1, h2, h4, h5, h6, h7⟩ := hc
  rw [← hedef] at h4 h5 h6
  have hd1 : 0 < 1 / d := one_div_pos.2 hd
  have hsq : 0 ≤ √a / d := div_nonneg (Real.sqrt_nonneg _) hd.le
  have hsl : slab C a p q y = inner ℝ (y q - C p) e - inner ℝ (y p - C p) e := by
    rw [slab, ← inner_sub_left, sub_sub_sub_cancel_right]
  have hmid : mid C a p q y = (inner ℝ (y p - C p) e + inner ℝ (y q - C p) e) / 2 := rfl
  rw [abs_le] at hs
  have lp1 : d * a - 1 ≤ inner ℝ (y p - C p) e := by linarith [hs.2]
  have lp2 : inner ℝ (y p - C p) e ≤ (1 - d) * a + 1 := by linarith [hs.1]
  have lq1 : d * a - 1 ≤ inner ℝ (y q - C p) e := by linarith [hs.1]
  have lq2 : inner ℝ (y q - C p) e ≤ (1 - d) * a + 1 := by linarith [hs.2]
  have hqp : C q - C p = a • e := by
    rw [hedef, ax, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hqe : inner ℝ (y q - C q) e = inner ℝ (y q - C p) e - a := by
    have : y q - C q = (y q - C p) - a • e := by rw [← hqp]; abel
    rw [this, inner_sub_left, real_inner_smul_left, hee, mul_one]
  have dec : ∀ v : E3, v = (v - inner ℝ v e • e) + inner ℝ v e • e := fun v =>
    (sub_add_cancel _ _).symm
  have bnd : ∀ v : E3, ‖v‖ ≤ ‖v - inner ℝ v e • e‖ + |inner ℝ v e| := fun v => by
    conv_lhs => rw [dec v]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have np : ‖y p - C p‖ < a - 1 / d := by
    have h := bnd (y p - C p)
    have h' : |inner ℝ (y p - C p) e| ≤ (1 - d) * a + 1 := by
      rw [abs_le]; constructor <;> linarith
    change ‖y p - C p - inner ℝ (y p - C p) e • e‖ ≤ √a / d at h4
    linarith
  have nq : ‖y q - C q‖ < a - 1 / d := by
    have h := bnd (y q - C q)
    have h' : |inner ℝ (y q - C q) e| ≤ (1 - d) * a + 1 := by
      rw [abs_le, hqe]; constructor <;> linarith
    have e1 : y q - C q - inner ℝ (y q - C q) e • e = perp (C p) e (y q) := by
      have : y q - C q = (y q - C p) - a • e := by rw [← hqp]; abel
      rw [hqe, perp, this, sub_smul]; abel
    rw [e1] at h
    linarith
  have zp : y p ≠ C p := fun h => by
    rw [h, sub_self, inner_zero_left] at lp1
    linarith [hsq]
  have zq : y q ≠ C q := fun h => by
    have h0 : inner ℝ (y q - C q) e = 0 := by rw [h, sub_self, inner_zero_left]
    linarith [hsq]
  have zpq : y p ≠ y q := fun h => by
    rw [h, sub_self, norm_zero] at h6
    exact absurd h6 (not_le.2 (mul_pos hd (Real.sqrt_pos.2 ha)))
  have far : ∀ (z : E3) (i j : Fin n), i ≠ j → ‖z - C i‖ < a - 1 / d → ‖z - C j‖ > 1 / d := by
    intro z i j hij hz
    have h := norm_sub_le_norm_sub_add_norm_sub (C i) z (C j)
    rw [hC i j hij, norm_sub_rev (C i) z] at h
    linarith
  have main : ∀ i, (i = p ∨ i = q) → ‖y i - C i‖ < a - 1 / d ∧ y i ≠ C i := by
    rintro i (rfl | rfl)
    exacts [⟨np, zp⟩, ⟨nq, zq⟩]
  have other : ∀ i, ¬(i = p ∨ i = q) → ‖y i - C i‖ ≤ 1 / d ∧ y i ≠ C i := by
    intro i hi
    rw [not_or] at hi
    exact ⟨h7 i hi.1 hi.2, h3 i hi.1 hi.2⟩
  have hda : 1 / d + 1 / d < a := by
    have : d * a ≤ (1 - d) * a := h1.trans h2
    nlinarith
  rintro (⟨i, j, h⟩ | ⟨i, j, hij, h⟩)
  · by_cases hij : i = j
    · subst hij
      by_cases hi : i = p ∨ i = q
      · exact (main i hi).2 h
      · exact (other i hi).2 h
    · have h0 : ‖y i - C j‖ = 0 := by rw [h, sub_self, norm_zero]
      by_cases hi : i = p ∨ i = q
      · have := far _ _ _ hij (main i hi).1
        linarith
      · have h' := norm_sub_le_norm_sub_add_norm_sub (C i) (y i) (C j)
        rw [hC i j hij, norm_sub_rev (C i), h0] at h'
        linarith [(other i hi).1]
  · have key : ∀ i j : Fin n, i ≠ j → (i = p ∨ i = q) → ¬(j = p ∨ j = q) → y i ≠ y j := by
      intro i j hij hi hj h
      have h1 := far _ _ _ hij (main i hi).1
      rw [h] at h1
      linarith [(other j hj).1]
    by_cases hi : i = p ∨ i = q <;> by_cases hj : j = p ∨ j = q
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      exacts [hij rfl, zpq h, zpq h.symm, hij rfl]
    · exact key i j hij hi hj h
    · exact key j i hij.symm hj hi h.symm
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (C i) (y i) (C j)
      rw [hC i j hij, norm_sub_rev (C i)] at h1
      have h2 := (other j hj).1
      rw [← h] at h2
      linarith [(other i hi).1]

/-! ### `Φ` is Lipschitz near the core -/

/-- `h` depends only on the positions of `p` and `q`. -/
theorem hfun_congr {x y : Pos n} (hp : x p = y p) (hq : x q = y q) :
    hfun C a p q x = hfun C a p q y := by
  simp only [hfun, xiS, slab, stars, ti, hp, hq]

/-- The hydrogen function is Lipschitz near every point. -/
theorem lipAt_hyd (k : Fin n) (c : E3) (x : Pos n) : LipAt (fun z => hyd (z k - c)) x := by
  have h1 : LocallyLipschitz fun z : Pos n => -‖z k - c‖ := by
    have h : LipschitzWith 1 fun z : Pos n => -‖z k - c‖ := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, neg_sub_neg]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm]
      exact dist_le_pi_dist y z k
    exact h.locallyLipschitz
  have h2 : LocallyLipschitz fun t : ℝ => Real.exp t / √Real.pi :=
    (Real.contDiff_exp.div_const _).locallyLipschitz (𝕂 := ℝ)
  exact (h2.comp h1) x

/-- A finite product of hydrogen functions is Lipschitz near every point. -/
theorem lipAt_prod_hyd (s : Finset (Fin n)) (c : ℝ) (x : Pos n) :
    LipAt (fun z => ∏ k ∈ s, hyd (z k - C k) / c) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨0, Set.univ, univ_mem, (LipschitzWith.const (1 : ℝ)).lipschitzOnWith⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, div_eq_mul_inv] at ih ⊢
    exact ((lipAt_hyd i (C i) x).mul
      ⟨0, Set.univ, univ_mem, (LipschitzWith.const c⁻¹).lipschitzOnWith⟩).mul ih

/-- `Φ` is Lipschitz near every point of the core of `M_d` in the slab. -/
theorem lipAt_Phi (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q) (hd : 0 < d) (hd1 : d ≤ 1)
    (hbig : 1 + 1 / d + √a / d < d * a)
    (hreg : ∀ y ∈ Mdel C a p q d, y ∉ sing C → ContDiffAt ℝ 2 (Phi C a p q) y)
    {x : Pos n} (hs : |slab C a p q x| ≤ 2) (hc : Core C a p q d x) :
    LipAt (Phi C a p q) x := by
  classical
  set u : E3 := EuclideanSpace.single 0 1 with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, PiLp.norm_single, norm_one]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  set z' : Pos n → Pos n := fun z i => if i = p ∨ i = q then z i else C i + u with hz'
  set s := (Finset.univ.erase p).erase q with hsdef
  have hp : ∀ z, z' z p = z p := fun z => by simp [hz']
  have hq : ∀ z, z' z q = z q := fun z => by simp [hz']
  have eq : Phi C a p q = fun z => (∏ k ∈ s, hyd (z k - C k) / hyd u) * Phi C a p q (z' z) := by
    funext z
    unfold Phi
    rw [hfun_congr (x := z' z) (y := z) (hp z) (hq z), ← mul_assoc]
    congr 1
    unfold Uprod
    have hsub : s ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub (f := fun i => hyd (z' z i - C i))]
    have h1 : ∀ i ∈ Finset.univ \ s, hyd (z' z i - C i) = hyd (z i - C i) := by
      intro i hi
      have : i = p ∨ i = q := by
        simp only [hsdef, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and,
          and_true] at hi
        tauto
      simp [hz', this]
    have h2 : ∀ i ∈ s, hyd (z' z i - C i) = hyd u := by
      intro i hi
      have : ¬(i = p ∨ i = q) := by
        simp only [hsdef, Finset.mem_erase, Finset.mem_univ, and_true] at hi
        tauto
      simp [hz', this]
    have h0 : ∏ _i ∈ s, hyd u ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ =>
      (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 Real.pi_pos)).ne'
    rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_div_distrib,
      mul_left_comm, div_mul_cancel₀ _ h0]
  have hz1 : ContDiff ℝ 2 z' := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = p ∨ i = q
    · simp only [hz', ite_eq_left hi]
      exact contDiff_apply ℝ (fun _ : Fin n => E3) i
    · simp only [hz', ite_eq_right hi]
      exact contDiff_const
  have hsl : slab C a p q (z' x) = slab C a p q x := by simp only [slab, hp, hq]
  have h3 : ∀ k, k ≠ p → k ≠ q → z' x k = C k + u := fun k h1 h2 => by simp [hz', h1, h2]
  have hcore : Core C a p q d (z' x) := by
    obtain ⟨h1, h2, h4, h5, h6, -⟩ := hc
    have hm : mid C a p q (z' x) = mid C a p q x := by simp only [mid, hp, hq]
    refine ⟨hm ▸ h1, hm ▸ h2, by rwa [hp], by rwa [hq], by rwa [hp, hq], fun i hip hiq => ?_⟩
    rw [h3 i hip hiq, add_sub_cancel_left, hu1]
    exact (one_le_div hd).2 hd1
  have hns : z' x ∉ sing C := not_sing ha hC hpq hd hbig (by rw [hsl]; exact hs) hcore
    fun k h1 h2 h => hu0 (by rw [h3 k h1 h2] at h; exact add_eq_left.1 h)
  have hΦ := hreg (z' x) ⟨by rw [hsl]; exact hs, hcore⟩ hns
  obtain ⟨K, t, ht, hL⟩ := (hΦ.comp x hz1.contDiffAt).of_le one_le_two |>.exists_lipschitzOnWith
  rw [eq]
  exact (lipAt_prod_hyd s (hyd u) x).mul ⟨K, t, ht, hL⟩

/-! ### The localisation `Ψ` -/

/-- The cut-off `χ` around the support of `Θ ζ'`. -/
def chi (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) (x : Pos n) : ℝ :=
  cut C a p q (d / 4) x * bump (Flux.slabL C a p q) 0 (3 / 2) 2 x

/-- `Ψ = χ Φ`. -/
def Psi (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) (x : Pos n) : ℝ :=
  chi C a p q d x * Phi C a p q x

/-- The set where the factors of `Θ` are allowed to be positive is closed. -/
theorem isClosed_core (C : Fin n → E3) (a : ℝ) (p q : Fin n) (d : ℝ) :
    IsClosed {x : Pos n | |slab C a p q x| ≤ 2 ∧ Core C a p q d x} := by
  have h1 : Continuous fun x : Pos n => slab C a p q x := by
    simp only [← Flux.slabL_apply]
    exact (Flux.slabL C a p q).continuous
  have h2 : Continuous fun x : Pos n => mid C a p q x := by
    simp only [← midL_sub]
    exact (midL C a p q).continuous.sub continuous_const
  have h3 : ∀ i, Continuous fun x : Pos n => perp (C p) (ax C a p q) (x i) := fun i => by
    unfold perp
    fun_prop
  have e : {x : Pos n | |slab C a p q x| ≤ 2 ∧ Core C a p q d x}
      = {x | |slab C a p q x| ≤ 2} ∩ ({x | d * a ≤ mid C a p q x}
        ∩ ({x | mid C a p q x ≤ (1 - d) * a}
        ∩ ({x | ‖perp (C p) (ax C a p q) (x p)‖ ≤ √a / d}
        ∩ ({x | ‖perp (C p) (ax C a p q) (x q)‖ ≤ √a / d}
        ∩ ({x | d * √a ≤ ‖perp (C p) (ax C a p q) (x p) - perp (C p) (ax C a p q) (x q)‖}
        ∩ ⋂ i, ⋂ (_ : i ≠ p), ⋂ (_ : i ≠ q), {x | ‖x i - C i‖ ≤ 1 / d}))))) := by
    ext x
    simp only [Core, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine (isClosed_le h1.abs continuous_const).inter
    ((isClosed_le continuous_const h2).inter ((isClosed_le h2 continuous_const).inter
    ((isClosed_le (h3 p).norm continuous_const).inter
    ((isClosed_le (h3 q).norm continuous_const).inter
    ((isClosed_le continuous_const ((h3 p).sub (h3 q)).norm).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).sub continuous_const).norm continuous_const))))))

/-- The support of `χ`. -/
theorem core_of_chi (ha : 0 < a) (hd : 0 < d) (hd4 : d < 1) {x : Pos n}
    (h : chi C a p q d x ≠ 0) : |slab C a p q x| ≤ 2 ∧ Core C a p q (d / 4) x := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  refine ⟨?_, core_of_cut ha (by positivity) (by linarith) h1⟩
  have h := lt_of_bump_ne_zero (Flux.slabL C a p q) (0 : ℝ) (r := 3 / 2) (R := 2) (by norm_num)
    (by norm_num) h2
  rw [sub_zero, Real.norm_eq_abs, Flux.slabL_apply] at h
  exact h.le

/-- The topological support of `χ`. -/
theorem core_of_tsupport_chi (ha : 0 < a) (hd : 0 < d) (hd4 : d < 1) {x : Pos n}
    (h : x ∈ tsupport (chi C a p q d)) : |slab C a p q x| ≤ 2 ∧ Core C a p q (d / 4) x :=
  closure_minimal (s := Function.support (chi C a p q d)) (fun _ hy => core_of_chi ha hd hd4 hy)
    (isClosed_core C a p q (d / 4)) h

/-- `χ` is smooth. -/
theorem contDiff_chi (ha : 0 < a) (hd : 0 < d) (hd4 : d < 1) (had : 4 / (d / 4) ^ 2 ≤ a)
    (hC : Equi a C) (hpq : p ≠ q) : ContDiff ℝ ∞ (chi C a p q d) := by
  have h1 := (nice_cut (d := d / 4) (by positivity) (by linarith) had hC hpq).smooth
  have h2 := (nice_bump (Flux.slabL C a p q) (0 : ℝ) (r := 3 / 2) (R := 2)
    (ℓ := ‖Flux.slabL C a p q‖) (by norm_num) (by norm_num) (norm_nonneg _)
    (Flux.slabL C a p q).le_opNorm).smooth
  exact h1.mul h2

section

variable (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q) (hd : 0 < d) (hd4 : d < 1)
  (had : 4 / (d / 4) ^ 2 ≤ a) (hbig : 1 + 1 / (d / 4) + √a / (d / 4) < d / 4 * a)
  (hreg : ∀ y ∈ Mdel C a p q (d / 4), y ∉ sing C → ContDiffAt ℝ 2 (Phi C a p q) y)
include ha hC hpq hd hd4 had hbig hreg

/-- `Ψ` is locally Lipschitz. -/
theorem locallyLipschitz_Psi : LocallyLipschitz (Psi C a p q d) := by
  intro x
  have hχ := contDiff_chi ha hd hd4 had hC hpq
  by_cases h : x ∈ tsupport (chi C a p q d)
  · obtain ⟨hs, hc⟩ := core_of_tsupport_chi ha hd hd4 h
    have h1 : LipAt (chi C a p q d) x :=
      lipAt_of_locallyLipschitz ((hχ.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
        (𝕂 := ℝ)) x
    exact h1.mul (lipAt_Phi ha hC hpq (by positivity) (by linarith) hbig hreg hs hc)
  · have e := notMem_tsupport_iff_eventuallyEq.1 h
    refine ⟨0, {y | chi C a p q d y = 0}, e, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    simp only [Set.mem_ofPred_eq] at hy hz
    simp [Psi, hy, hz]

end

/-- `Ψ` has compact support. -/
theorem hasCompactSupport_Psi (ha : 0 < a) (hC : Equi a C) (hpq : p ≠ q) (hd : 0 < d)
    (hd4 : d < 1) : HasCompactSupport (Psi C a p q d) := by
  obtain ⟨M, hM⟩ := bounded_core (d := d / 4) ha hC hpq
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pos n) M)
    fun x hx => ?_
  have h := core_of_chi ha hd hd4 (left_ne_zero_of_mul hx)
  rw [mem_closedBall_zero_iff]
  exact hM x h.1 h.2

/-- `Ψ = Φ` near the core of `M_d` with `|s| ≤ 1`. -/
theorem Psi_eventuallyEq (ha : 0 < a) (hd : 0 < d) (hd4 : d < 1 / 4) {x : Pos n}
    (hs : |slab C a p q x| ≤ 1) (hc : Core C a p q d x) :
    Psi C a p q d =ᶠ[𝓝 x] Phi C a p q := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have h1 : Continuous fun x : Pos n => slab C a p q x := by
    simp only [← Flux.slabL_apply]
    exact (Flux.slabL C a p q).continuous
  have h2 : Continuous fun x : Pos n => mid C a p q x := by
    simp only [← midL_sub]
    exact (midL C a p q).continuous.sub continuous_const
  have h3 : ∀ i, Continuous fun x : Pos n => perp (C p) (ax C a p q) (x i) := fun i => by
    unfold perp
    fun_prop
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  have hda : 0 < d * a := mul_pos hd ha
  have e1 : d / 2 = 2 * (d / 4) := by ring
  have hsd : √a / d < √a / (d / 2) := div_lt_div_of_pos_left hsa (by positivity) (by linarith)
  have f0 : ∀ᶠ y in 𝓝 x, |slab C a p q y| < 3 / 2 :=
    h1.abs.continuousAt.eventually_lt continuousAt_const (lt_of_le_of_lt hs (by norm_num))
  have f1 : ∀ᶠ y in 𝓝 x, d / 2 * a < mid C a p q y :=
    continuousAt_const.eventually_lt h2.continuousAt (by linarith)
  have f2 : ∀ᶠ y in 𝓝 x, mid C a p q y < (1 - d / 2) * a :=
    h2.continuousAt.eventually_lt continuousAt_const (by linarith)
  have f3 : ∀ i, ‖perp (C p) (ax C a p q) (x i)‖ ≤ √a / d →
      ∀ᶠ y in 𝓝 x, ‖perp (C p) (ax C a p q) (y i)‖ < √a / (d / 2) := fun i h =>
    (h3 i).norm.continuousAt.eventually_lt continuousAt_const (lt_of_le_of_lt h hsd)
  have f5 : ∀ᶠ y in 𝓝 x, d / 2 * √a
      < ‖perp (C p) (ax C a p q) (y p) - perp (C p) (ax C a p q) (y q)‖ :=
    continuousAt_const.eventually_lt ((h3 p).sub (h3 q)).norm.continuousAt
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hsa) c5)
  have f6 : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ p → i ≠ q → ‖y i - C i‖ < 1 / (d / 2) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ≠ p ∧ i ≠ q
    · have h : ∀ᶠ y in 𝓝 x, ‖y i - C i‖ < 1 / (d / 2) :=
        ((continuous_apply i).sub continuous_const).norm.continuousAt.eventually_lt
          continuousAt_const (lt_of_le_of_lt (c6 i hi.1 hi.2)
          (div_lt_div_of_pos_left one_pos (by positivity) (by linarith)))
      exact h.mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ hi
  filter_upwards [f0, f1, f2, f3 p c3, f3 q c4, f5, f6] with y g0 g1 g2 g3 g4 g5 g6
  have hcore : Core C a p q (2 * (d / 4)) y := by
    rw [← e1]
    exact ⟨g1.le, g2.le, g3.le, g4.le, g5.le, fun i h1 h2 => (g6 i h1 h2).le⟩
  have hk := cut_eq_one (d := d / 4) ha (by positivity) (by linarith) hcore
  have hb := bump_eq_one (Flux.slabL C a p q) (0 : ℝ) (r := 3 / 2) (R := 2) (x := y) (by norm_num)
    (by norm_num) (by rw [sub_zero, Real.norm_eq_abs, Flux.slabL_apply]; exact g0.le)
  simp only [Psi, chi, hk, hb, one_mul]

end Results.Exchange.Limit
