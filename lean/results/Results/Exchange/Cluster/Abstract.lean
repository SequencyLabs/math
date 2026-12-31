import Results.Exchange.Defs
import Results.Exchange.Imports

/-! Package B18, the abstract part: a form that is nearly diagonal on a finite family of functions
and has a gap on their orthogonal complement. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory D69N
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.Cluster

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite linear combination in `H¹`. -/
def lin (c : ι → ℂ) (g : ι → H1Fun n) : H1Fun n where
  ψ x := ∑ i, c i * (g i).ψ x
  grad j a x := ∑ i, c i * (g i).grad j a x
  ψ_memLp := memLp_finsetSum _ fun i _ => (g i).ψ_memLp.const_mul _
  grad_memLp j a := memLp_finsetSum _ fun i _ => ((g i).grad_memLp j a).const_mul _
  weak j a φ hφ := by
    have h1 : ∀ i, Integrable fun x => c i * ((g i).ψ x * partialDeriv φ j a x) := fun i =>
      ((g i).ψ_memLp.integrable_mul (hφ.partialDeriv j a).memLp_two).const_mul _
    have h2 : ∀ i, Integrable fun x => c i * ((g i).grad j a x * φ x) := fun i =>
      (((g i).grad_memLp j a).integrable_mul hφ.memLp_two).const_mul _
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => h1 i, integral_finsetSum _ fun i _ => h2 i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, (g i).weak j a φ hφ, mul_neg]

omit [DecidableEq ι] in
/-- `∫ conj p · (∑ cᵢ qᵢ)` for `L²` functions. -/
theorem integral_conj_sum {p : Pos n → ℂ} (hp : MemLp p 2 volume) (c : ι → ℂ)
    (q : ι → Pos n → ℂ) (hq : ∀ i, MemLp (q i) 2 volume) :
    ∫ x, conj (p x) * ∑ i, c i * q i x = ∑ i, c i * ∫ x, conj (p x) * q i x := by
  have h : ∀ i, Integrable fun x => c i * (conj (p x) * q i x) := fun i =>
    (integrable_conj_mul hp (hq i)).const_mul _
  have e : ∀ x, conj (p x) * ∑ i, c i * q i x = ∑ i, c i * (conj (p x) * q i x) := fun x => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => h i]
  simp only [integral_const_mul]

/-- The overlap is linear in the second argument. -/
theorem ovl_lin_right (h : H1Fun n) (c : ι → ℂ) (g : ι → H1Fun n) :
    H1Fun.ovl h (lin c g) = ∑ i, c i * H1Fun.ovl h (g i) :=
  integral_conj_sum h.ψ_memLp c (fun i => (g i).ψ) fun i => (g i).ψ_memLp

/-- The overlap is Hermitian. -/
theorem ovl_comm (h f : H1Fun n) : H1Fun.ovl h f = conj (H1Fun.ovl f h) := by
  unfold H1Fun.ovl
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [mul_comm]

/-- The overlap is antilinear in the first argument. -/
theorem ovl_lin_left (h : H1Fun n) (c : ι → ℂ) (g : ι → H1Fun n) :
    H1Fun.ovl (lin c g) h = ∑ i, conj (c i) * H1Fun.ovl (g i) h := by
  rw [ovl_comm, ovl_lin_right, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← ovl_comm]

/-- `⟨f, f⟩ = ‖f‖²`. -/
theorem h1_ovl_self (f : H1Fun n) : H1Fun.ovl f f = (f.nSq : ℂ) := by
  simp only [H1Fun.ovl, H1Fun.nSq, Complex.conj_mul', ← integral_complex_ofReal]
  push_cast
  rfl

/-- The squared norm is nonnegative. -/
theorem nSq_nonneg (f : H1Fun n) : 0 ≤ f.nSq := integral_nonneg fun _ => sq_nonneg _

/-- The form is linear in the second argument. -/
theorem bform_lin_right {V : Pos n → ℝ}
    (hV : ∀ f g : H1Fun n, Integrable fun x => (V x : ℂ) * (conj (f.ψ x) * g.ψ x))
    (h : H1Fun n) (c : ι → ℂ) (g : ι → H1Fun n) :
    bform V h (lin c g) = ∑ i, c i * bform V h (g i) := by
  have hgr : ∀ j a, ∫ x, conj (h.grad j a x) * (lin c g).grad j a x
      = ∑ i, c i * ∫ x, conj (h.grad j a x) * (g i).grad j a x := fun j a =>
    integral_conj_sum (h.grad_memLp j a) c (fun i => (g i).grad j a)
      fun i => (g i).grad_memLp j a
  have hpot : ∫ x, (V x : ℂ) * (conj (h.ψ x) * (lin c g).ψ x)
      = ∑ i, c i * ∫ x, (V x : ℂ) * (conj (h.ψ x) * (g i).ψ x) := by
    have e : ∀ x, (V x : ℂ) * (conj (h.ψ x) * (lin c g).ψ x)
        = ∑ i, c i * ((V x : ℂ) * (conj (h.ψ x) * (g i).ψ x)) := fun x => by
      change (V x : ℂ) * (conj (h.ψ x) * ∑ i, c i * (g i).ψ x) = _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => (hV h (g i)).const_mul _]
    simp only [integral_const_mul]
  have hk : ∑ j, ∑ a, ∫ x, conj (h.grad j a x) * (lin c g).grad j a x
      = ∑ i, c i * ∑ j, ∑ a, ∫ x, conj (h.grad j a x) * (g i).grad j a x := by
    simp only [hgr, Finset.mul_sum]
    rw [Finset.sum_comm (γ := ι)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  unfold bform
  rw [hk, hpot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The form is Hermitian. -/
theorem bform_comm (V : Pos n → ℝ) (h f : H1Fun n) : bform V h f = conj (bform V f h) := by
  have e : ∀ p q : Pos n → ℂ, ∫ x, conj (p x) * q x = conj (∫ x, conj (q x) * p x) := by
    intro p q
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have e' : ∫ x, (V x : ℂ) * (conj (h.ψ x) * f.ψ x)
      = conj (∫ x, (V x : ℂ) * (conj (f.ψ x) * h.ψ x)) := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  unfold bform
  rw [map_add, map_mul, e']
  congr 1
  congr 1
  · rw [map_div₀, map_one, Complex.conj_ofNat]
  · simp only [map_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => e _ _

/-- The form is antilinear in the first argument. -/
theorem bform_lin_left {V : Pos n → ℝ}
    (hV : ∀ f g : H1Fun n, Integrable fun x => (V x : ℂ) * (conj (f.ψ x) * g.ψ x))
    (h : H1Fun n) (c : ι → ℂ) (g : ι → H1Fun n) :
    bform V (lin c g) h = ∑ i, conj (c i) * bform V (g i) h := by
  rw [bform_comm, bform_lin_right hV, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← bform_comm]

/-- The energy of `v + w`. -/
theorem sform_split {V : Pos n → ℝ}
    (hV : ∀ f g : H1Fun n, Integrable fun x => (V x : ℂ) * (conj (f.ψ x) * g.ψ x))
    (f v : H1Fun n) :
    sform V f = sform V v + sform V (lin ![1, -1] ![f, v])
        + 2 * (bform V v (lin ![1, -1] ![f, v])).re ∧
    f.nSq = v.nSq + (lin ![1, -1] ![f, v]).nSq
        + 2 * (H1Fun.ovl v (lin ![1, -1] ![f, v])).re := by
  set w := lin ![1, -1] ![f, v] with hw
  have hf : lin ![1, 1] ![v, w] = f := by
    have h1 : (lin ![1, 1] ![v, w]).ψ = f.ψ := by
      funext x
      simp [lin, hw, Fin.sum_univ_two]
    have h2 : (lin ![1, 1] ![v, w]).grad = f.grad := by
      funext j a x
      simp [lin, hw, Fin.sum_univ_two]
    revert h1 h2
    generalize lin ![1, 1] ![v, w] = u
    intro h1 h2
    cases u
    cases f
    congr
  constructor
  · have h := bform_self V f
    rw [← hf] at h
    rw [bform_lin_left hV] at h
    simp only [bform_lin_right hV, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_one, one_mul] at h
    rw [hf, bform_self, bform_self, bform_comm V w v] at h
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at h'
    linarith
  · have h := h1_ovl_self f
    rw [← hf] at h
    rw [ovl_lin_left] at h
    simp only [ovl_lin_right, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_one, one_mul] at h
    rw [hf, h1_ovl_self, h1_ovl_self, ovl_comm w v] at h
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at h'
    linarith

/-- The Gram matrix is close to the identity: the norm of a combination. -/
theorem nSq_lin_near {g : ι → H1Fun n} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ r s, ‖H1Fun.ovl (g r) (g s) - if r = s then 1 else 0‖ ≤ ε) (c : ι → ℂ) :
    |(lin c g).nSq - ∑ r, ‖c r‖ ^ 2| ≤ Fintype.card ι * ε * ∑ r, ‖c r‖ ^ 2 := by
  have h1 : ((lin c g).nSq : ℂ) = ∑ r, ∑ s, conj (c r) * c s * H1Fun.ovl (g r) (g s) := by
    rw [← h1_ovl_self, ovl_lin_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ovl_lin_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ((∑ r, ‖c r‖ ^ 2 : ℝ) : ℂ)
      = ∑ r, ∑ s, conj (c r) * c s * if r = s then 1 else 0 := by
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Complex.conj_mul']
  have h3 : ‖(((lin c g).nSq - ∑ r, ‖c r‖ ^ 2 : ℝ) : ℂ)‖ ≤ ∑ r, ∑ s, ‖c r‖ * ‖c s‖ * ε := by
    rw [Complex.ofReal_sub, h1, h2, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hG r s) (by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  refine h3.trans ?_
  have h4 : ∑ r, ∑ s, ‖c r‖ * ‖c s‖ * ε = (∑ r, ‖c r‖) ^ 2 * ε := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  have h5 : (∑ r, ‖c r‖) ^ 2 ≤ Fintype.card ι * ∑ r, ‖c r‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => ‖c r‖)
  rw [h4]
  refine (mul_le_mul_of_nonneg_right h5 hε).trans (le_of_eq (by ring))

/-- A Gram matrix close to the identity is injective. -/
theorem gram_inj {g : ι → H1Fun n} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ r s, ‖H1Fun.ovl (g r) (g s) - if r = s then 1 else 0‖ ≤ ε)
    (hN : Fintype.card ι * ε ≤ 1 / 2) (c : ι → ℂ)
    (hc : ∀ r, H1Fun.ovl (g r) (lin c g) = 0) : c = 0 := by
  have h0 : (lin c g).nSq = 0 := by
    have : H1Fun.ovl (lin c g) (lin c g) = 0 := by
      rw [ovl_lin_left]
      simp [hc]
    rw [h1_ovl_self] at this
    exact_mod_cast this
  have h := nSq_lin_near hε hG c
  rw [h0, zero_sub, abs_neg] at h
  have hS : 0 ≤ ∑ r, ‖c r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg hS] at h
  have hS0 : ∑ r, ‖c r‖ ^ 2 = 0 := by
    have := mul_le_mul_of_nonneg_right hN hS
    linarith
  funext r
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hS0 r (Finset.mem_univ r)
  simpa using this

/-- The projection of `f` on the span of the family exists. -/
theorem gram_solve {g : ι → H1Fun n} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ r s, ‖H1Fun.ovl (g r) (g s) - if r = s then 1 else 0‖ ≤ ε)
    (hN : Fintype.card ι * ε ≤ 1 / 2) (f : H1Fun n) :
    ∃ c : ι → ℂ, ∀ r, H1Fun.ovl (g r) (lin c g) = H1Fun.ovl (g r) f := by
  let M : Matrix ι ι ℂ := Matrix.of fun r s => H1Fun.ovl (g r) (g s)
  have hM : ∀ c r, M.mulVecLin c r = H1Fun.ovl (g r) (lin c g) := fun c r => by
    rw [ovl_lin_right]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact gram_inj hε hG hN c fun r => by rw [← hM, hc, Pi.zero_apply]
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective hinj fun r => H1Fun.ovl (g r) f
  exact ⟨c, fun r => by rw [← hM, hc]⟩

/-- The level of a type, up to `δ`: the family `g` spans an almost invariant space on which the
form is `E + lam` up to `κ`, and there is a gap on the orthogonal complement. -/
theorem level_near {V : Pos n → ℝ}
    (hV : ∀ f g : H1Fun n, Integrable fun x => (V x : ℂ) * (conj (f.ψ x) * g.ψ x))
    (g : ι → H1Fun n) {E η ε κ lam δ : ℝ} (P : (Pos n → ℂ) → Prop) (T : (ι → ℂ) → Prop)
    (hη0 : 0 ≤ η) (hε0 : 0 ≤ ε) (hκ0 : 0 ≤ κ)
    (hη : ∀ r (w : H1Fun n), ‖bform V w (g r) - E * H1Fun.ovl w (g r)‖ ≤ η * √w.nSq)
    (hgap : ∀ w : H1Fun n, (∀ r, H1Fun.ovl (g r) w = 0) → (E + 1 / 10) * w.nSq ≤ sform V w)
    (hG : ∀ r s, ‖H1Fun.ovl (g r) (g s) - if r = s then 1 else 0‖ ≤ ε)
    (hN : Fintype.card ι * ε ≤ 1 / 2)
    (hQ : ∀ c, T c → |(∑ r, ∑ s, conj (c r) * c s
        * (bform V (g r) (g s) - E * H1Fun.ovl (g r) (g s))).re - lam * ∑ r, ‖c r‖ ^ 2|
          ≤ κ * ∑ r, ‖c r‖ ^ 2)
    (hlam : |lam| ≤ 1 / 20)
    (hT : ∀ f : H1Fun n, P f.ψ → ∀ c,
        (∀ r, H1Fun.ovl (g r) (lin c g) = H1Fun.ovl (g r) f) → T c)
    (hP : ∀ c, T c → P (lin c g).ψ)
    (hsm : ∀ c (t : ℂ), T c → T fun r => t * c r)
    (h0 : ∃ c, T c ∧ c ≠ 0)
    (hδ : 2 * (κ + |lam| * (Fintype.card ι * ε)) + 40 * Fintype.card ι * η ^ 2 ≤ δ) :
    |level P V - (E + lam)| ≤ δ := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN0 : 0 ≤ N := by positivity
  set δ₁ : ℝ := 2 * (κ + |lam| * (N * ε)) with hδ₁
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have h40 : 0 ≤ 40 * N * η ^ 2 := by positivity
  -- the form on the span
  have hspan : ∀ c, T c → |sform V (lin c g) - (E + lam) * (lin c g).nSq|
      ≤ δ₁ * (lin c g).nSq ∧ ∑ r, ‖c r‖ ^ 2 ≤ 2 * (lin c g).nSq := by
    intro c hc
    set S := ∑ r, ‖c r‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := nSq_lin_near hε0 hG c
    rw [← hS, ← hNdef] at hn
    have hS2 : S ≤ 2 * (lin c g).nSq := by
      have h1 := (abs_le.1 hn).1
      have h2 := mul_le_mul_of_nonneg_right hN hS0
      linarith
    refine ⟨?_, hS2⟩
    have hb : ((sform V (lin c g) - E * (lin c g).nSq : ℝ) : ℂ)
        = ∑ r, ∑ s, conj (c r) * c s
          * (bform V (g r) (g s) - E * H1Fun.ovl (g r) (g s)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, ← bform_self, ← h1_ovl_self,
        bform_lin_left hV, ovl_lin_left, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [bform_lin_right hV, ovl_lin_right, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hq := hQ c hc
    rw [← hb, Complex.ofReal_re, ← hS] at hq
    have e : sform V (lin c g) - (E + lam) * (lin c g).nSq
        = (sform V (lin c g) - E * (lin c g).nSq - lam * S)
          + lam * (S - (lin c g).nSq) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : |lam * (S - (lin c g).nSq)| ≤ |lam| * (N * ε) * S := by
      rw [abs_mul, mul_assoc, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    have h4 : (κ + |lam| * (N * ε)) * S ≤ δ₁ * (lin c g).nSq := by
      have h5 := mul_le_mul_of_nonneg_left hS2
        (show 0 ≤ κ + |lam| * (N * ε) by positivity)
      rw [hδ₁]
      linarith
    linarith
  -- the lower bound
  have hlow : ∀ f : H1Fun n, P f.ψ → f.nSq = 1 → E + lam - δ ≤ sform V f := by
    intro f hf h1
    obtain ⟨c, hc⟩ := gram_solve hε0 hG hN f
    have hTc := hT f hf c hc
    obtain ⟨hs, hS2⟩ := hspan c hTc
    set v := lin c g with hv
    obtain ⟨hsf, hnf⟩ := sform_split hV f v
    set w := lin ![1, -1] ![f, v] with hw
    have horth : ∀ r, H1Fun.ovl (g r) w = 0 := fun r => by
      rw [hw, ovl_lin_right]
      simp [Fin.sum_univ_two, hc r]
    have hovl : H1Fun.ovl v w = 0 := by
      rw [hv, ovl_lin_left]
      simp [horth]
    rw [hovl, Complex.zero_re, mul_zero, add_zero, h1] at hnf
    have hV0 := nSq_nonneg v
    have hW0 := nSq_nonneg w
    have hcross : ‖bform V v w‖ ≤ η * √w.nSq * ∑ r, ‖c r‖ := by
      have e : bform V v w = ∑ r, conj (c r) * conj (bform V w (g r) - E * H1Fun.ovl w (g r)) := by
        rw [hv, bform_lin_left hV]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_sub, map_mul, Complex.conj_ofReal, ← bform_comm, ← ovl_comm, horth,
          mul_zero, sub_zero]
      rw [e, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul, Complex.norm_conj, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hη r w) (norm_nonneg _)
    have hsum : ∑ r, ‖c r‖ ≤ √(2 * N) * √v.nSq := by
      have h5 : (∑ r, ‖c r‖) ^ 2 ≤ N * ∑ r, ‖c r‖ ^ 2 := by
        simpa [hNdef] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => ‖c r‖)
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le (h5.trans ?_)
      exact (mul_le_mul_of_nonneg_left hS2 hN0).trans (le_of_eq (by ring))
    have hre : -(η * √(2 * N) * √v.nSq * √w.nSq) ≤ (bform V v w).re := by
      have h6 := (abs_le.1 (Complex.abs_re_le_norm (bform V v w))).1
      have h7 : ‖bform V v w‖ ≤ η * √(2 * N) * √v.nSq * √w.nSq := by
        refine hcross.trans ?_
        refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq (by ring))
      linarith
    have hquad : -(40 * N * η ^ 2 * v.nSq)
        ≤ w.nSq / 20 - 2 * (η * √(2 * N) * √v.nSq * √w.nSq) := by
      have h8 := sq_nonneg (√w.nSq - 20 * (η * √(2 * N) * √v.nSq))
      have h9 : (√(2 * N)) ^ 2 = 2 * N := Real.sq_sqrt (by positivity)
      have h10 : (√v.nSq) ^ 2 = v.nSq := Real.sq_sqrt hV0
      have h11 : (√w.nSq) ^ 2 = w.nSq := Real.sq_sqrt hW0
      have e : (√w.nSq - 20 * (η * √(2 * N) * √v.nSq)) ^ 2
          = (√w.nSq) ^ 2 - 40 * (η * √(2 * N) * √v.nSq * √w.nSq)
            + 400 * (η ^ 2 * (√(2 * N)) ^ 2 * (√v.nSq) ^ 2) := by ring
      rw [e, h9, h10, h11] at h8
      linarith
    have hg := hgap w horth
    have hl : lam * w.nSq ≤ w.nSq / 20 := by
      have := mul_le_mul_of_nonneg_right ((le_abs_self lam).trans hlam) hW0
      linarith
    have hs1 := (abs_le.1 hs).1
    have hv1 : v.nSq ≤ 1 := by linarith
    have h12 : (δ₁ + 40 * N * η ^ 2) * v.nSq ≤ δ := by
      refine (mul_le_of_le_one_right (by positivity) hv1).trans ?_
      exact hδ
    have h13 : (E + lam) * v.nSq + (E + lam) * w.nSq = E + lam := by
      rw [← mul_add, ← hnf, mul_one]
    linarith
  -- the trial function
  have hup : ∃ f : H1Fun n, P f.ψ ∧ f.nSq = 1 ∧ sform V f ≤ E + lam + δ := by
    obtain ⟨c, hc, hc0⟩ := h0
    obtain ⟨-, hS2⟩ := hspan c hc
    have hpos : 0 < (lin c g).nSq := by
      obtain ⟨r, hr⟩ := Function.ne_iff.1 hc0
      have h1 : 0 < ∑ r, ‖c r‖ ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨r, Finset.mem_univ _, by simpa using pow_pos (norm_pos_iff.2 hr) 2⟩
      linarith
    set m := (lin c g).nSq with hm
    set t : ℂ := (((√m)⁻¹ : ℝ) : ℂ) with ht
    have ht2 : ‖t‖ ^ 2 = m⁻¹ := by
      rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    set c' : ι → ℂ := fun r => t * c r with hc'
    have hTc' : T c' := hsm c t hc
    have hψ : ∀ x, (lin c' g).ψ x = t * (lin c g).ψ x := fun x => by
      change ∑ i, t * c i * (g i).ψ x = t * ∑ i, c i * (g i).ψ x
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hn1 : (lin c' g).nSq = 1 := by
      unfold H1Fun.nSq
      simp only [hψ, norm_mul, mul_pow]
      rw [integral_const_mul, ht2]
      change m⁻¹ * (lin c g).nSq = 1
      rw [← hm, inv_mul_cancel₀ hpos.ne']
    obtain ⟨hs, -⟩ := hspan c' hTc'
    rw [hn1, mul_one, mul_one] at hs
    have h1 := (abs_le.1 hs).2
    exact ⟨_, hP _ hTc', hn1, by linarith⟩
  -- conclusion
  obtain ⟨f₀, hf₀, hn₀, he₀⟩ := hup
  have hmem : sform V f₀ ∈ {e | ∃ f : H1Fun n, P f.ψ ∧ f.nSq = 1 ∧ sform V f = e} :=
    ⟨f₀, hf₀, hn₀, rfl⟩
  have hlb : E + lam - δ ∈ lowerBounds
      {e | ∃ f : H1Fun n, P f.ψ ∧ f.nSq = 1 ∧ sform V f = e} := by
    rintro _ ⟨f, hf, h1, rfl⟩
    exact hlow f hf h1
  have h1 : level P V ≤ E + lam + δ := (csInf_le ⟨_, hlb⟩ hmem).trans he₀
  have h2 : E + lam - δ ≤ level P V := le_csInf ⟨_, hmem⟩ hlb
  rw [abs_le]
  constructor <;> linarith

end Results.Exchange.Cluster
