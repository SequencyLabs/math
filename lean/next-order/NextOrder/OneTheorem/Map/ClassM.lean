module

public import NextOrder.OneTheorem.Defs
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.OneTheorem.Checks.Examples

/-!
# The class `𝒟` in terms of `M_ρ = ⟨x⟩^d ρ`

Formulas (4.2) and (4.3) of `notes/onetheorem/PROOF.md`: `Mr_ray`, `Mr_bounds`, `Mr_deriv`, and the
derivatives of the powers of `⟨x⟩`, `jb_deriv`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ} {ρ : Pos d → ℝ}

namespace E1

/-! ## The bracket -/

theorem one_le_jb (x : Pos d) : 1 ≤ jb x := by
  rw [jb, Real.one_le_sqrt]; nlinarith [sq_nonneg ‖x‖]

theorem norm_le_jb (x : Pos d) : ‖x‖ ≤ jb x := Real.le_sqrt_of_sq_le (by linarith)

theorem jb_le (x : Pos d) : jb x ≤ 1 + ‖x‖ := (bracket_bounds x).1

theorem jb_smul_le (x : Pos d) {t : ℝ} (ht : 1 ≤ t) : jb (t • x) ≤ t * jb x := by
  have h0 : 0 ≤ t := by linarith
  rw [jb, jb, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), norm_smul,
    Real.norm_of_nonneg h0]
  nlinarith

theorem jb_rpow (p : ℝ) : (fun x : Pos d => jb x ^ p) = bpow (p / 2) := by
  funext x
  rw [jb, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), bpow]
  congr 1; ring

theorem Mr_pos (hρ : ClassD ρ) (x : Pos d) : 0 < Mr ρ x :=
  mul_pos (pow_pos (jb_pos x) d) (hρ.pos x)

/-! ## Rays -/

/-- `t^{d+ε} ρ(tx)` decreases for `t ≥ 1`, if `|x| ≥ r₀`. -/
theorem rho_ray (hρ : ClassD ρ) {ε r₀ : ℝ} (hr : 1 ≤ r₀)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) {x : Pos d} {t : ℝ} (hx : r₀ ≤ ‖x‖)
    (ht : 1 ≤ t) : t ^ (d + ε : ℝ) * ρ (t • x) ≤ ρ x := by
  set s : ℝ := d + ε with hs
  have hx0 : 0 < ‖x‖ := by linarith
  have hd : ∀ t, HasDerivAt (fun t : ℝ => ρ (t • x)) (fderiv ℝ ρ (t • x) x) t := fun t => by
    have := ((hρ.smooth.differentiable (by simp)).differentiableAt (x := t • x)).hasFDerivAt
    exact this.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const x)
  have hg : ∀ t, 0 < t → HasDerivAt (fun t : ℝ => t ^ s * ρ (t • x))
      (s * t ^ (s - 1) * ρ (t • x) + t ^ s * fderiv ℝ ρ (t • x) x) t := fun t ht =>
    (Real.hasDerivAt_rpow_const (.inl ht.ne')).mul (hd t)
  have anti : AntitoneOn (fun t : ℝ => t ^ s * ρ (t • x)) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun t ht => (hg t (by linarith [mem_Ici.1 ht])).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Ici] at ht <;>
      have ht0 : 0 < t := by linarith [mem_Ioi.1 ht]
    · exact (hg t ht0).differentiableAt.differentiableWithinAt
    · rw [(hg t ht0).deriv]
      have h2 := h (t • x) (by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        nlinarith [mem_Ioi.1 ht])
      rw [map_smul, smul_eq_mul] at h2
      have h3 : t ^ s = t ^ (s - 1) * t := by
        rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
      rw [h3]
      have h4 : 0 < t ^ (s - 1) := Real.rpow_pos_of_pos ht0 _
      nlinarith
  simpa using anti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- `M_ρ` is bounded. -/
theorem Mr_bdd (hρ : ClassD ρ) {ε r₀ : ℝ} (hε : 0 < ε) (hr : 1 ≤ r₀)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) : ∃ C : ℝ, 0 < C ∧ ∀ x,
      Mr ρ x ≤ C * jb x ^ (-ε) := by
  obtain ⟨M, M0, hM⟩ := hρ.bdd
  have hr0 : 0 < r₀ := by linarith
  set B : ℝ := (1 + r₀) ^ d * M with hB
  have hB0 : 0 < B := by positivity
  have h1 : ∀ x : Pos d, ‖x‖ ≤ r₀ → Mr ρ x ≤ B := fun x hx => by
    refine mul_le_mul ?_ (hM x) (hρ.pos x).le (by positivity)
    exact pow_le_pow_left₀ (jb_pos x).le ((jb_le x).trans (by linarith)) d
  refine ⟨B * (2 * r₀) ^ ε, by positivity, fun x => ?_⟩
  have hj := jb_pos x
  have e1 : B * (2 * r₀) ^ ε * jb x ^ (-ε) = B * (jb x / (2 * r₀)) ^ (-ε) := by
    rw [Real.div_rpow hj.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2 * r₀)]
    field_simp
  rw [e1]
  rcases le_total ‖x‖ r₀ with hx | hx
  · refine (h1 x hx).trans (le_mul_of_one_le_right hB0.le ?_)
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) ?_ (by linarith)
    rw [div_le_one (by positivity)]
    linarith [jb_le x]
  · have hx0 : 0 < ‖x‖ := by linarith
    set t : ℝ := ‖x‖ / r₀ with ht
    have ht1 : 1 ≤ t := (one_le_div hr0).2 hx
    have ht0 : 0 < t := by linarith
    set y : Pos d := t⁻¹ • x with hy
    have hyn : ‖y‖ = r₀ := by
      rw [hy, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, ht]; field_simp
    have hyx : t • y = x := by rw [hy, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    have h2 := rho_ray hρ hr h (x := y) hyn.ge ht1
    have h3 := jb_smul_le y ht1
    rw [hyx] at h2 h3
    have h4 : Mr ρ x ≤ t ^ (-ε) * Mr ρ y := by
      have h5 : jb x ^ d ≤ t ^ d * jb y ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hj.le h3 d
      have h6 : ρ x ≤ t ^ (-(d + ε) : ℝ) * ρ y := by
        rw [Real.rpow_neg ht0.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
        exact h2
      calc Mr ρ x ≤ (t ^ d * jb y ^ d) * (t ^ (-(d + ε) : ℝ) * ρ y) :=
            mul_le_mul h5 h6 (hρ.pos x).le (by have := jb_pos y; positivity)
        _ = (t ^ (d : ℝ) * t ^ (-(d + ε) : ℝ)) * Mr ρ y := by
            rw [Mr, Real.rpow_natCast]; ring
        _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring
    refine h4.trans ?_
    rw [mul_comm]
    refine mul_le_mul (h1 y hyn.le) ?_ (by positivity) hB0.le
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [ht, div_le_div_iff₀ (by positivity) hr0]
    nlinarith [jb_le x]

end E1

open E1

/-- (4.2), first part: `M_ρ` decreases along rays, `M_ρ(tx) ≤ t^{-ε}M_ρ(x)` for `|x| ≥ r₀`, `t ≥
1`. -/
theorem Mr_ray (hρ : ClassD ρ) {ε r₀ : ℝ} (hε : 0 < ε) (hr : 1 ≤ r₀)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) {x : Pos d} {t : ℝ} (hx : r₀ ≤ ‖x‖)
    (ht : 1 ≤ t) : Mr ρ (t • x) ≤ t ^ (-ε) * Mr ρ x := by
  have _ := hε
  have ht0 : 0 < t := by linarith
  have h2 := rho_ray hρ hr h hx ht
  have h5 : jb (t • x) ^ d ≤ t ^ d * jb x ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (jb_pos _).le (jb_smul_le x ht) d
  have h6 : ρ (t • x) ≤ t ^ (-(d + ε) : ℝ) * ρ x := by
    rw [Real.rpow_neg ht0.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact h2
  calc Mr ρ (t • x) ≤ (t ^ d * jb x ^ d) * (t ^ (-(d + ε) : ℝ) * ρ x) :=
        mul_le_mul h5 h6 (hρ.pos _).le (by have := jb_pos x; positivity)
    _ = (t ^ (d : ℝ) * t ^ (-(d + ε) : ℝ)) * Mr ρ x := by rw [Mr, Real.rpow_natCast]; ring
    _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring

/-- (4.2), second part: `M_ρ ≤ C⟨x⟩^{-ε}`, `⟨x⟩ ≤ C M_ρ^{-1/ε}`, `1/ρ ≤ C M_ρ^{-(1+d/ε)}`. -/
theorem Mr_bounds (hρ : ClassD ρ) {ε r₀ : ℝ} (hε : 0 < ε) (hr : 1 ≤ r₀)
    (h : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) : ∃ C : ℝ, 0 < C ∧ ∀ x,
      0 < Mr ρ x ∧ Mr ρ x ≤ C ∧ Mr ρ x ≤ C * jb x ^ (-ε) ∧ jb x ≤ C * Mr ρ x ^ (-(1 / ε)) ∧
        (ρ x)⁻¹ ≤ C * Mr ρ x ^ (-(1 + d / ε)) := by
  obtain ⟨C, C0, hC⟩ := Mr_bdd hρ hε hr h
  refine ⟨C + C ^ (1 / ε) + (C ^ (1 / ε)) ^ d, by positivity, fun x => ?_⟩
  have h0 := Mr_pos hρ x
  have hj := jb_pos x
  have hj1 := one_le_jb x
  have a1 : 0 < C ^ (1 / ε) := by positivity
  have a2 : 0 < (C ^ (1 / ε)) ^ d := by positivity
  have h1 : Mr ρ x ≤ C := (hC x).trans
    (mul_le_of_le_one_right C0.le (Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith)))
  have h2 : jb x ≤ C ^ (1 / ε) * Mr ρ x ^ (-(1 / ε)) := by
    have h3 : jb x ^ ε ≤ C / Mr ρ x := by
      rw [le_div_iff₀ h0, mul_comm, ← le_div_iff₀ (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg hj.le]
      exact hC x
    have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / ε)
    rwa [← Real.rpow_mul hj.le, mul_one_div_cancel hε.ne', Real.rpow_one,
      Real.div_rpow C0.le h0.le, div_eq_mul_inv, ← Real.rpow_neg h0.le] at h4
  refine ⟨h0, h1.trans (by linarith), (hC x).trans ?_, h2.trans ?_, ?_⟩
  · gcongr; linarith
  · gcongr; linarith
  · have h5 : (ρ x)⁻¹ = jb x ^ d * (Mr ρ x)⁻¹ := by
      have := (hρ.pos x).ne'
      rw [Mr]; field_simp
    have h6 : Mr ρ x ^ (-(1 + d / ε)) = (Mr ρ x ^ (-(1 / ε))) ^ d * (Mr ρ x)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_neg_one, ← Real.rpow_add h0]
      congr 1; ring
    rw [h5, h6, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc jb x ^ d ≤ (C ^ (1 / ε) * Mr ρ x ^ (-(1 / ε))) ^ d := pow_le_pow_left₀ hj.le h2 d
      _ = (C ^ (1 / ε)) ^ d * (Mr ρ x ^ (-(1 / ε))) ^ d := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith

/-- Real powers of `⟨x⟩` are smooth, and `|D^n⟨x⟩^p| ≤ C⟨x⟩^{p-n}`. -/
theorem jb_deriv (d : ℕ) (p : ℝ) : ContDiff ℝ ∞ (fun x : Pos d => jb x ^ p) ∧ ∀ n : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos d,
      ‖iteratedFDeriv ℝ n (fun x : Pos d => jb x ^ p) x‖ ≤ C * jb x ^ (p - n) := by
  refine ⟨by rw [jb_rpow]; exact contDiff_bpow _, fun n => ?_⟩
  obtain ⟨C, C0, hC⟩ := symK_bpow (d := d) (p / 2) n
  refine ⟨C, C0, fun x => ?_⟩
  have hj := jb_pos x
  have h1 : bpow (p / 2) x = jb x ^ p := (congrFun (jb_rpow (d := d) p) x).symm
  have h2 : gain x ≤ (jb x)⁻¹ := inv_anti₀ hj (jb_le x)
  rw [jb_rpow]
  refine (hC x).trans ?_
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  calc gain x ^ n * jb x ^ p ≤ (jb x)⁻¹ ^ n * jb x ^ p := by
        gcongr
        exact (gain_pos x).le
    _ = _ := by rw [Real.rpow_sub hj, Real.rpow_natCast, inv_pow]; field_simp

/-- (4.3): derivatives of `ρ` and of `M_ρ` cost a factor `1/⟨x⟩` and an arbitrarily small power of
`1/M_ρ`. -/
theorem Mr_deriv (hρ : ClassD ρ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    jb x ^ n * ‖iteratedFDeriv ℝ n ρ x‖ ≤ C * Mr ρ x ^ (-δ) * ρ x ∧
    jb x ^ n * ‖iteratedFDeriv ℝ n (Mr ρ) x‖ ≤ C * Mr ρ x ^ (1 - δ) := by
  obtain ⟨ε, r₀, hε, -, hr, h⟩ := hρ.decay
  obtain ⟨B, B0, hB⟩ := Mr_bounds hρ hε hr h
  -- the first inequality, for every order
  have h1 : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      jb x ^ m * ‖iteratedFDeriv ℝ m ρ x‖ ≤ C * Mr ρ x ^ (-δ) * ρ x := fun m => by
    have hq : 0 < 1 + d / ε := by positivity
    set δ' : ℝ := δ / (1 + d / ε) with hδ'
    have hδ0 : 0 < δ' := by positivity
    obtain ⟨C, C0, hC⟩ := hρ.deriv' m hδ0
    refine ⟨C * B ^ δ', by positivity, fun x => ?_⟩
    obtain ⟨b1, -, -, -, b5⟩ := hB x
    have hp := hρ.pos x
    calc jb x ^ m * ‖iteratedFDeriv ℝ m ρ x‖ ≤ (1 + ‖x‖) ^ m * ‖iteratedFDeriv ℝ m ρ x‖ := by
          gcongr
          · exact (jb_pos x).le
          · exact jb_le x
      _ ≤ C * ρ x ^ (1 - δ') := hC x
      _ = C * (ρ x)⁻¹ ^ δ' * ρ x := by
          rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, mul_assoc, ← Real.rpow_add_one hp.ne']
          congr 2; ring
      _ ≤ C * (B * Mr ρ x ^ (-(1 + d / ε))) ^ δ' * ρ x := by gcongr
      _ = _ := by
          have e0 : -(1 + d / ε) * δ' = -δ := by rw [hδ', neg_mul, mul_div_cancel₀ _ hq.ne']
          rw [Real.mul_rpow B0.le (by positivity), ← Real.rpow_mul b1.le, e0]
          ring
  choose C C0 hC using h1
  obtain ⟨g1, g2⟩ := jb_deriv d d
  choose G G0 hG using g2
  have eM : Mr ρ = fun x => jb x ^ (d : ℝ) * ρ x := by
    funext x; rw [Mr, Real.rpow_natCast]
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * G i * C (n - i) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (G0 i)) (C0 _)
  refine ⟨C n + S, add_nonneg (C0 n) hS0, fun x => ⟨(hC n x).trans ?_, ?_⟩⟩
  · have := hρ.pos x
    have := Mr_pos hρ x
    gcongr; linarith
  have hp := hρ.pos x
  have hm := Mr_pos hρ x
  have hj := jb_pos x
  have h2 : jb x ^ n * ‖iteratedFDeriv ℝ n (Mr ρ) x‖ ≤ S * Mr ρ x ^ (1 - δ) := by
    have h3 := norm_iteratedFDeriv_mul_le g1 hρ.smooth x (n := n) (by exact_mod_cast le_top)
    rw [eM]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [Finset.mul_sum, ← eM, hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e1 : jb x ^ n = jb x ^ (i : ℝ) * jb x ^ (n - i) := by
      rw [Real.rpow_natCast, ← pow_add, Nat.add_sub_cancel' hi']
    have e2 : Mr ρ x ^ (1 - δ) = Mr ρ x ^ (-δ) * (jb x ^ (d : ℝ) * ρ x) := by
      rw [Real.rpow_natCast, ← Mr, ← Real.rpow_add_one hm.ne']; congr 1; ring
    have e3 : jb x ^ (i : ℝ) * jb x ^ ((d : ℝ) - i) = jb x ^ (d : ℝ) := by
      rw [← Real.rpow_add hj]; congr 1; ring
    calc _ = (n.choose i : ℝ) * (jb x ^ (i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x : Pos d => jb x ^ (d : ℝ)) x‖) *
          (jb x ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) ρ x‖) := by rw [e1]; ring
      _ ≤ (n.choose i : ℝ) * (jb x ^ (i : ℝ) * (G i * jb x ^ ((d : ℝ) - i))) *
          (C (n - i) * Mr ρ x ^ (-δ) * ρ x) := by
          refine mul_le_mul ?_ (hC (n - i) x) (by positivity) ?_
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG i x) (by positivity))
              (by positivity)
          · have := G0 i
            positivity
      _ = (n.choose i : ℝ) * G i * C (n - i) * (Mr ρ x ^ (-δ) *
          (jb x ^ (i : ℝ) * jb x ^ ((d : ℝ) - i) * ρ x)) := by ring
      _ = _ := by rw [e3, e2]
  refine h2.trans ?_
  have := C0 n
  gcongr; linarith

end NextOrder.OneTheorem.Upper
