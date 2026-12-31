import Results.Exchange.Integral.Conv
import Results.Exchange.Imports

/-! The reduction of the integral over `M_δ` to the integral in `(s, w, ν₁, ν₂)`, and the
value of the limit. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange.Integral

variable {n : ℕ}

/-- The mass of the hydrogen density within the radius `1/d`. -/
def kap (d : ℝ) : ℝ := ∫ y, (Metric.closedBall (0 : E3) (1 / d)).indicator
  (fun z => hyd z ^ 2) y

/-- The part of `M_δ` that concerns the two moving electrons. -/
def Mpair (c e : E3) (a d : ℝ) : Set (E3 × E3) :=
  {z | |inner ℝ (z.2 - z.1) e| ≤ 2 ∧
    d * a ≤ (inner ℝ (z.1 - c) e + inner ℝ (z.2 - c) e) / 2 ∧
    (inner ℝ (z.1 - c) e + inner ℝ (z.2 - c) e) / 2 ≤ (1 - d) * a ∧
    ‖perp c e z.1‖ ≤ √a / d ∧ ‖perp c e z.2‖ ≤ √a / d ∧
    d * √a ≤ ‖perp c e z.1 - perp c e z.2‖}

/-- The integrand of the two moving electrons; `b` is the second nucleus. -/
def Fpair (ζ' : ℝ → ℝ) (c b e : E3) (a : ℝ) (z : E3 × E3) : ℝ :=
  ζ' (inner ℝ (z.2 - z.1) e)
    * (hyd (z.1 - c) * hyd (z.2 - b) * hyd (z.2 - c) * hyd (z.1 - b))
    * Real.exp (hex a ‖z.1 - c‖ ‖z.2 - b‖ ‖z.1 - b‖ ‖z.2 - c‖
        (‖z.2 - z.1‖ + inner ℝ (z.2 - z.1) e))
    * Real.exp (hex a ‖z.2 - c‖ ‖z.1 - b‖ ‖z.2 - b‖ ‖z.1 - c‖
        (‖z.1 - z.2‖ + inner ℝ (z.1 - z.2) e))

/-- The pair conditions define a closed set. -/
theorem isClosed_Mpair (c e : E3) (a d : ℝ) : IsClosed (Mpair c e a d) := by
  have hp : ∀ f : E3 × E3 → E3, Continuous f → Continuous fun z => perp c e (f z) := by
    intro f hf
    unfold perp
    fun_prop
  have h1 : Continuous fun z : E3 × E3 => |inner ℝ (z.2 - z.1) e| := by fun_prop
  have h2 : Continuous fun z : E3 × E3 =>
      (inner ℝ (z.1 - c) e + inner ℝ (z.2 - c) e) / 2 := by fun_prop
  exact (isClosed_le h1 continuous_const).inter
    ((isClosed_le continuous_const h2).inter
    ((isClosed_le h2 continuous_const).inter
    ((isClosed_le (hp _ continuous_fst).norm continuous_const).inter
    ((isClosed_le (hp _ continuous_snd).norm continuous_const).inter
    (isClosed_le continuous_const ((hp _ continuous_fst).sub (hp _ continuous_snd)).norm)))))

/-- `M_δ` is closed. -/
theorem isClosed_Mdel (C : Fin n → E3) (a d : ℝ) (p q : Fin n) : IsClosed (Mdel C a p q d) := by
  have e : Mdel C a p q d = (fun x : Pos n => (x p, x q)) ⁻¹' Mpair (C p) (ax C a p q) a d
      ∩ ⋂ i, ⋂ (_ : i ≠ p), ⋂ (_ : i ≠ q), {x : Pos n | ‖x i - C i‖ ≤ 1 / d} := by
    ext x
    have hs : slab C a p q x = inner ℝ (x q - x p) (ax C a p q) := rfl
    have hm : mid C a p q x = (inner ℝ (x p - C p) (ax C a p q)
        + inner ℝ (x q - C p) (ax C a p q)) / 2 := rfl
    simp only [Mdel, Mpair, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, hs, hm, and_assoc]
  rw [e]
  refine ((isClosed_Mpair _ _ _ _).preimage (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
  exact isClosed_le (by fun_prop) continuous_const

/-- The integrand factorises. -/
theorem integrand_eq {ζ' : ℝ → ℝ} {d : ℝ} (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (hR : 0 < R0 a) (hR2 : 2 * R0 a ≤ d * a / 2) (hda : 2 ≤ d * a) {C : Fin n → E3}
    (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) (x : Pos n) :
    (Mdel C a p q d).indicator (fun x => ζ' (slab C a p q x) * Phi C a p q x
        * Phi C a p q (x ∘ Equiv.swap p q)) x
      = (Mpair (C p) (ax C a p q) a d).indicator (Fpair ζ' (C p) (C q) (ax C a p q) a)
          (x p, x q)
        * ∏ i ∈ (Finset.univ.erase p).erase q,
          (Metric.closedBall (C i) (1 / d)).indicator (fun y => hyd (y - C i) ^ 2) (x i) := by
  obtain ⟨he, hCq⟩ := ax_facts ha hC hpq
  have hmem : x ∈ Mdel C a p q d ↔ (x p, x q) ∈ Mpair (C p) (ax C a p q) a d ∧
      ∀ i ∈ (Finset.univ.erase p).erase q, x i ∈ Metric.closedBall (C i) (1 / d) := by
    have hs : slab C a p q x = inner ℝ (x q - x p) (ax C a p q) := rfl
    have hm : mid C a p q x = (inner ℝ (x p - C p) (ax C a p q)
        + inner ℝ (x q - C p) (ax C a p q)) / 2 := rfl
    simp only [Mdel, Mpair, Set.mem_ofPred_eq, hs, hm, and_assoc, Finset.mem_erase,
      Finset.mem_univ, and_true, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, fun i hi => h7 i hi.2 hi.1⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, fun i hip hiq => h7 i ⟨hiq, hip⟩⟩
  by_cases hx : x ∈ Mdel C a p q d
  swap
  · rw [Set.indicator_of_notMem hx]
    by_cases h1 : (x p, x q) ∈ Mpair (C p) (ax C a p q) a d
    · obtain ⟨i, hi, hn⟩ : ∃ i ∈ (Finset.univ.erase p).erase q,
          x i ∉ Metric.closedBall (C i) (1 / d) := by
        by_contra h
        push Not at h
        exact hx (hmem.2 ⟨h1, h⟩)
      rw [Finset.prod_eq_zero hi (Set.indicator_of_notMem hn _), mul_zero]
    · rw [Set.indicator_of_notMem h1, zero_mul]
  obtain ⟨h1, h2⟩ := hmem.1 hx
  rw [Set.indicator_of_mem hx, Set.indicator_of_mem h1,
    Finset.prod_congr rfl fun i hi => Set.indicator_of_mem (h2 i hi) _]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
  dsimp only at g1 g2 g3 g4 g5 g6
  unfold perp at g4 g5
  have hs : inner ℝ (x q - x p) (ax C a p q)
      = inner ℝ (x q - C p) (ax C a p q) - inner ℝ (x p - C p) (ax C a p q) := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have hsabs := abs_le.1 (hs ▸ g1)
  have hlp : d * a / 2 ≤ inner ℝ (x p - C p) (ax C a p q)
      ∧ inner ℝ (x p - C p) (ax C a p q) ≤ a - d * a / 2 := by
    constructor <;> linarith [hsabs.1, hsabs.2]
  have hlq : d * a / 2 ≤ inner ℝ (x q - C p) (ax C a p q)
      ∧ inner ℝ (x q - C p) (ax C a p q) ≤ a - d * a / 2 := by
    constructor <;> linarith [hsabs.1, hsabs.2]
  obtain ⟨p1, p2, -⟩ := one_geom he ha hd hlp.1 hlp.2 g4
  obtain ⟨q1, q2, -⟩ := one_geom he ha hd hlq.1 hlq.2 g5
  have hxpq : x p - C q = (x p - C p) - a • ax C a p q := by
    conv_lhs => rw [hCq]
    abel
  have hxqq : x q - C q = (x q - C p) - a • ax C a p q := by
    conv_lhs => rw [hCq]
    abel
  rw [← hxpq] at p2
  rw [← hxqq] at q2
  have sp : (x ∘ Equiv.swap p q) p = x q := by simp
  have sq : (x ∘ Equiv.swap p q) q = x p := by simp
  have so : ∀ i, i ∈ (Finset.univ.erase p).erase q → (x ∘ Equiv.swap p q) i = x i := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    simp [Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
  have H1 : hfun C a p q x = hex a ‖x p - C p‖ ‖x q - C q‖ ‖x p - C q‖ ‖x q - C p‖
      (‖x q - x p‖ + inner ℝ (x q - x p) (ax C a p q)) :=
    hfun_eq hR (by linarith) (by linarith)
  have H2 : hfun C a p q (x ∘ Equiv.swap p q) = hex a ‖x q - C p‖ ‖x p - C q‖ ‖x q - C q‖
      ‖x p - C p‖ (‖x p - x q‖ + inner ℝ (x p - x q) (ax C a p q)) := by
    have := hfun_eq (C := C) (a := a) (p := p) (q := q) (x := x ∘ Equiv.swap p q) hR
      (by rw [sp]; linarith) (by rw [sq]; linarith)
    rwa [sp, sq] at this
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩
  have U : ∀ z : Pos n, Uprod C z = hyd (z p - C p) * (hyd (z q - C q) *
      ∏ i ∈ (Finset.univ.erase p).erase q, hyd (z i - C i)) := by
    intro z
    rw [Uprod, Finset.mul_prod_erase _ (fun i => hyd (z i - C i)) hq,
      Finset.mul_prod_erase _ (fun i => hyd (z i - C i)) (Finset.mem_univ p)]
  have U2 : ∏ i ∈ (Finset.univ.erase p).erase q, hyd ((x ∘ Equiv.swap p q) i - C i)
      = ∏ i ∈ (Finset.univ.erase p).erase q, hyd (x i - C i) :=
    Finset.prod_congr rfl fun i hi => by rw [so i hi]
  rw [Phi, Phi, H1, H2, U x, U (x ∘ Equiv.swap p q), U2, sp, sq, Fpair, Finset.prod_pow]
  have hsl : slab C a p q x = inner ℝ (x q - x p) (ax C a p q) := rfl
  dsimp only
  rw [hsl]
  ring

/-- In the new coordinates the two-electron integrand is `pairK` on the box. -/
theorem Fpair_coords {ζ' : ℝ → ℝ} {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (c : E3)
    (R : E3 ≃ₗᵢ[ℝ] E3) (u : Uc) :
    (Mpair c (R e0) a d).indicator (Fpair ζ' c (c + a • R e0) (R e0) a)
        (c + R (y1 a u), c + R (y2 a u))
      = (box d).indicator (pairK ζ' a) u := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have i1 : ∀ y : E3, inner ℝ (R y) (R e0) = y 0 := fun y => by
    rw [R.inner_map_map, inner_e0]
  have s1 : ∀ y : E3, c + R y - c = R y := fun y => add_sub_cancel_left _ _
  have s2 : ∀ y : E3, c + R y - (c + a • R e0) = R (y - a • e0) := fun y => by
    rw [map_sub, map_smul]; abel
  have s3 : ∀ y z : E3, c + R y - (c + R z) = R (y - z) := fun y z => by
    rw [map_sub]; abel
  have hs : inner ℝ (R (y2 a u - y1 a u)) (R e0) = u.1.1 := by
    rw [i1, y_sub, emb_fst]
  have hs' : inner ℝ (R (y1 a u - y2 a u)) (R e0) = -u.1.1 := by
    rw [← neg_sub (y2 a u), map_neg, inner_neg_left, hs]
  have hl1 : y1 a u 0 = a * u.1.2 - u.1.1 / 2 := emb_fst _ _
  have hl2 : y2 a u 0 = a * u.1.2 + u.1.1 / 2 := emb_fst _ _
  have hperp : ∀ y : E3, perp c (R e0) (c + R y) = R (y - inner ℝ y e0 • e0) := by
    intro y
    rw [perp, s1, i1, ← inner_e0, map_sub, map_smul]
  have P1 : y1 a u - inner ℝ (y1 a u) e0 • e0 = emb 0 (√a • u.2.1) := perp_emb _ _
  have P2 : y2 a u - inner ℝ (y2 a u) e0 • e0 = emb 0 (√a • u.2.2) := perp_emb _ _
  have nP : ∀ ν : V2, ‖emb 0 (√a • ν)‖ = √a * ‖ν‖ := by
    intro ν
    rw [norm_emb, norm_smul, Real.norm_of_nonneg hsa.le, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (by positivity)]
  have nD : ‖emb 0 (√a • u.2.1) - emb 0 (√a • u.2.2)‖ = √a * ‖u.2.1 - u.2.2‖ := by
    rw [emb_sub, sub_zero, ← smul_sub, nP]
  have hdiv : ∀ ν : V2, √a * ‖ν‖ ≤ √a / d ↔ ‖ν‖ ≤ 1 / d := by
    intro ν
    rw [div_eq_mul_one_div (√a), mul_le_mul_iff_right₀ hsa]
  have hmem : (c + R (y1 a u), c + R (y2 a u)) ∈ Mpair c (R e0) a d ↔ u ∈ box d := by
    have m : (a * u.1.2 - u.1.1 / 2 + (a * u.1.2 + u.1.1 / 2)) / 2 = a * u.1.2 := by ring
    have w1 : d * a ≤ a * u.1.2 ↔ d ≤ u.1.2 := by
      rw [mul_comm d, mul_le_mul_iff_right₀ ha]
    have w2 : a * u.1.2 ≤ (1 - d) * a ↔ u.1.2 ≤ 1 - d := by
      rw [mul_comm (1 - d), mul_le_mul_iff_right₀ ha]
    have w3 : d * √a ≤ √a * ‖u.2.1 - u.2.2‖ ↔ d ≤ ‖u.2.1 - u.2.2‖ := by
      rw [mul_comm d, mul_le_mul_iff_right₀ hsa]
    simp only [Mpair, box, Set.mem_ofPred_eq, Set.mem_Icc, s3, hs, s1, i1, hl1, hl2, hperp, P1,
      P2, m, w1, w2, and_assoc]
    rw [R.norm_map, R.norm_map, ← map_sub, R.norm_map, nD, nP, nP, hdiv, hdiv, w3]
  by_cases hu : u ∈ box d
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.2 hu)]
    simp only [Fpair, pairK, hyd4, hA, hB, s3, s1, s2, hs, hs', hyd, R.norm_map,
      ← sub_eq_add_neg]
    rw [norm_sub_rev (y1 a u) (y2 a u)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hmem.1 h))]

/-- The integral over `M_δ` in the new coordinates. -/
theorem integral_Mdel {ζ' : ℝ → ℝ} {d : ℝ} (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (hR : 0 < R0 a) (hR2 : 2 * R0 a ≤ d * a / 2) (hda : 2 ≤ d * a) {C : Fin n → E3}
    (hC : Equi a C) {p q : Fin n} (hpq : p ≠ q) :
    ∫ x in Mdel C a p q d, ζ' (slab C a p q x) * Phi C a p q x
        * Phi C a p q (x ∘ Equiv.swap p q)
      = a ^ 3 * (∫ u, (box d).indicator (pairK ζ' a) u) * kap d ^ (n - 2) := by
  obtain ⟨he, hCq⟩ := ax_facts ha hC hpq
  have hg : ∀ i, ∫ y, (Metric.closedBall (C i) (1 / d)).indicator
      (fun y => hyd (y - C i) ^ 2) y = kap d := by
    intro i
    have e : ∀ y, (Metric.closedBall (C i) (1 / d)).indicator (fun y => hyd (y - C i) ^ 2) y
        = (Metric.closedBall (0 : E3) (1 / d)).indicator (fun z => hyd z ^ 2) (y - C i) := by
      intro y
      have h1 : y ∈ Metric.closedBall (C i) (1 / d)
          ↔ y - C i ∈ Metric.closedBall (0 : E3) (1 / d) := by
        rw [Metric.mem_closedBall, mem_closedBall_zero_iff, dist_eq_norm]
      by_cases h : y ∈ Metric.closedBall (C i) (1 / d)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.1 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt h1.2 h)]
    rw [integral_congr_ae (Eventually.of_forall e), kap]
    exact integral_sub_right_eq_self (μ := volume)
      (fun z => (Metric.closedBall (0 : E3) (1 / d)).indicator (fun z => hyd z ^ 2) z) (C i)
  rw [← integral_indicator (isClosed_Mdel C a d p q).measurableSet,
    integral_congr_ae (Eventually.of_forall (integrand_eq hd ha hR hR2 hda hC hpq)),
    split_two hpq (fun z w => (Mpair (C p) (ax C a p q) a d).indicator
      (Fpair ζ' (C p) (C q) (ax C a p q) a) (z, w)) _ hg]
  congr 1
  obtain ⟨R, hRe⟩ : ∃ R : E3 ≃ₗᵢ[ℝ] E3, R e0 = ax C a p q :=
    ⟨_, Submodule.reflection_sub (by rw [norm_e0, he])⟩
  rw [change _ (C p) R ha]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  rw [← hRe] at hCq ⊢
  rw [hCq]
  exact Fpair_coords hd ha (C p) R u

/-! ### The limit -/

/-- The derivative of a step has integral one. -/
theorem integral_step {ζ : ℝ → ℝ} (hζ : IsStep ζ) :
    ∫ s, (Set.Icc (-2 : ℝ) 2).indicator (deriv ζ) s = 1 := by
  obtain ⟨h1, h2, h3⟩ := hζ
  have hc : Continuous (deriv ζ) := h1.continuous_deriv (by simp)
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (h1.differentiable (by simp)) x) (hc.intervalIntegrable _ _),
    h3 2 (by norm_num), h2 (-2) (by norm_num), sub_zero]

/-- The limit integral factorises. -/
theorem integral_Llim {ζ : ℝ → ℝ} (hζ : IsStep ζ) (d : ℝ) :
    ∫ u, (box d).indicator (Llim (deriv ζ)) u
      = (Real.pi ^ 2)⁻¹ * ∫ z, (boxK d).indicator gl z := by
  set f : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (deriv ζ) with hf
  set g : ℝ × (V2 × V2) → ℝ := fun z => (Real.pi ^ 2)⁻¹ * (boxK d).indicator gl z with hg
  have e : ∀ u : Uc, (box d).indicator (Llim (deriv ζ)) u
      = (fun z => f z.1 * g z.2) (MeasurableEquiv.prodAssoc u) := by
    intro u
    change _ = f u.1.1 * g (u.1.2, u.2)
    have hm : u ∈ box d ↔ u.1.1 ∈ Set.Icc (-2 : ℝ) 2 ∧ (u.1.2, u.2) ∈ boxK d := by
      simp only [box, boxK, Set.mem_ofPred_eq, abs_le, Set.mem_Icc]
    by_cases hu : u ∈ box d
    · obtain ⟨u1, u2⟩ := hm.1 hu
      rw [Set.indicator_of_mem hu, hf, hg]
      dsimp only
      rw [Set.indicator_of_mem u1, Set.indicator_of_mem u2, Llim]
      ring
    · rw [Set.indicator_of_notMem hu, hf, hg]
      dsimp only
      by_cases u1 : u.1.1 ∈ Set.Icc (-2 : ℝ) 2
      · rw [Set.indicator_of_notMem (fun u2 => hu (hm.2 ⟨u1, u2⟩)), mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem u1, zero_mul]
  have mp : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × (V2 × V2) ≃ᵐ ℝ × ℝ × (V2 × V2)) volume volume :=
    volume_preserving_prodAssoc
  rw [integral_congr_ae (Eventually.of_forall e), mp.integral_comp' (fun z => f z.1 * g z.2),
    Measure.volume_eq_prod, integral_prod_mul, hf, integral_step hζ, one_mul, hg,
    integral_const_mul]

/-- The hydrogen mass within radius `1/d` tends to one. -/
theorem tendsto_kap : Tendsto kap (𝓝[>] 0) (𝓝 1) := by
  rw [← integral_hyd_sq]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => hyd z ^ 2)
    (Eventually.of_forall fun d => ?_) (Eventually.of_forall fun d => ?_)
    K8.integrable_sq (Eventually.of_forall fun z => ?_)
  · exact K8.integrable_sq.aestronglyMeasurable.indicator measurableSet_closedBall
  · refine Eventually.of_forall fun z => ?_
    refine (norm_indicator_le_norm_self _ _).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  · refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < 1 / (‖z‖ + 1) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [h1, self_mem_nhdsWithin] with d h2 (h3 : 0 < d)
    have h4 : z ∈ Metric.closedBall (0 : E3) (1 / d) := by
      rw [mem_closedBall_zero_iff, le_div_iff₀ h3]
      rw [lt_div_iff₀ (by positivity)] at h2
      nlinarith
    rw [Set.indicator_of_mem h4]

/-- The value of the limit is `γ/2`. -/
theorem limit_value : 2 * ((Real.pi ^ 2)⁻¹ * ∫ z, strip.indicator gl z)
    = 16 * √Real.pi *
      ∫ l in (0 : ℝ)..1 / 2, l ^ (3 / 2 : ℝ) * √(1 - l) * Real.exp (-2 * l) := by
  set w : ℝ → ℝ := fun w => Real.exp (-2 * lam w) * (lam w * √(lam w)) * √(1 - lam w) with hw
  set g : ℝ → ℝ := fun l => l ^ (3 / 2 : ℝ) * √(1 - l) * Real.exp (-2 * l) with hg
  have hc : Continuous w := by
    rw [hw]; unfold lam; fun_prop
  have key : ∀ l : ℝ, 0 ≤ l → l ≤ 1 / 2 → w l = g l ∧ w (1 - l) = g l := by
    intro l h0 h1
    have e1 : lam l = l := min_eq_left (by linarith)
    have e2 : lam (1 - l) = l := by
      rw [lam, sub_sub_cancel]; exact min_eq_right (by linarith)
    have e3 : l ^ (3 / 2 : ℝ) = l * √l := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg h0 zero_le_one
        (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    constructor
    · simp only [hw, hg, e1, e3]; ring
    · simp only [hw, hg, e2, e3]; ring
  have h01 : ∫ x in (0 : ℝ)..1, w x = 2 * ∫ l in (0 : ℝ)..1 / 2, g l := by
    have h1 : ∫ x in (0 : ℝ)..1 / 2, w x = ∫ l in (0 : ℝ)..1 / 2, g l := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact (key x hx.1 hx.2).1
    have h2 : ∫ x in (1 / 2 : ℝ)..1, w x = ∫ l in (0 : ℝ)..1 / 2, g l := by
      have h3 : ∫ x in (0 : ℝ)..1 / 2, w (1 - x) = ∫ x in (1 / 2 : ℝ)..1, w x := by
        rw [intervalIntegral.integral_comp_sub_left w 1]
        norm_num
      rw [← h3]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact (key x hx.1 hx.2).2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable (1 / 2) 1), h1, h2, two_mul]
  rw [integral_strip, h01]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Results.Exchange.Integral
