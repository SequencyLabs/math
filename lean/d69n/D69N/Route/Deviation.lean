/-
D69N formalization, the route to `WitnessHartree`: node A9, the deviation lemma.
Everything in this file is proved; nothing is assumed.
-/
module

public import D69N.Route.SliceTransfer

/-!
# Node A9: deviation of a mean from its value in the ground state

`S` is a group of `k` among `n` electrons, `u` an orthonormal frame with the scalar property, `X` a
bounded function symmetric in the electrons of `S`, and `X̄`, `(X²)‾` are the means of `X`, `X²`
over `S` in the state `u_0`.

* `A9.abs_inner_sub_le`: the inequality in a Hilbert space.  Write `f = p + q` with `p = P f` and
  `Y = X - a`.  Then `⟨p, Y p⟩ = 0`, so `⟨f, Y f⟩ = ⟨q, Y f⟩ + ⟨Y p, q⟩`, and
  `‖Y p‖² = (b - a²) ‖p‖²`; the rest is Cauchy–Schwarz and `a² ≤ b`.
* `A9.abs_mean_sub_le`: the inequality for one function of the `k` electrons.
* `A9.integrable_mul_sq`, `A9.abs_mean_le`, `A9.measurable_meanOver`, `A9.bdd_meanOver`,
  `A9.meanOver_glue`: the mean over a group is a bounded measurable function of the positions of the
  other electrons, for every reference state in `L²`.

`A9_Deviation_holds` applies the second item to almost every fibre and integrates.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace D69N.A9

variable {n k r : ℕ}

/-! ## The inequality in a Hilbert space -/

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `⟨x_i, y_j⟩ = a δ_{ij}`, then `⟨∑ c_i x_i, ∑ c_j y_j⟩ = a ∑ |c_i|²`. -/
theorem inner_sum_sum {x y : Fin r → H} {a : ℝ}
    (h : ∀ i j, inner ℂ (x i) (y j) = if i = j then (a : ℂ) else 0) (c : Fin r → ℂ) :
    inner ℂ (∑ i, c i • x i) (∑ j, c j • y j) = ((a * ∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), ite_eq_left rfl, ← Complex.conj_mul']
  ring

/-- **The inequality in a Hilbert space.**  Let `e_i` be orthonormal and let `d_i`, `g` play the
role of `X e_i`, `X f` for a bounded self-adjoint `X` with `⟨e_i, X e_j⟩ = a δ_{ij}` and
`⟨X e_i, X e_j⟩ = b δ_{ij}`.  Then for `θ > 0`
`|⟨f, X f⟩ - a ‖f‖²| ≤ θ (‖f‖² - ∑_i |⟨e_i, f⟩|²) + (2/θ) (‖X f‖² + b ‖f‖²)`. -/
theorem abs_inner_sub_le {e d : Fin (r + 1) → H} {f g : H} {a b θ : ℝ} (hθ : 0 < θ)
    (he : ∀ i j, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0)
    (hed : ∀ i j, inner ℂ (e i) (d j) = if i = j then (a : ℂ) else 0)
    (hdd : ∀ i j, inner ℂ (d i) (d j) = if i = j then (b : ℂ) else 0)
    (hs : ∀ i, inner ℂ (e i) g = inner ℂ (d i) f) :
    |(inner ℂ f g).re - a * ‖f‖ ^ 2| ≤ θ * (‖f‖ ^ 2 - ∑ i, ‖inner ℂ (e i) f‖ ^ 2)
      + 2 / θ * (‖g‖ ^ 2 + b * ‖f‖ ^ 2) := by
  have hre : ∀ v : H, inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  set c : Fin (r + 1) → ℂ := fun i => inner ℂ (e i) f with hc
  set p : H := ∑ i, c i • e i with hp
  set t : H := ∑ i, c i • d i with ht
  set m : ℝ := ∑ i, ‖c i‖ ^ 2 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the inner products of `p = P f`, `t = X p` and `f`, `g = X f`
  have hpp : inner ℂ p p = (m : ℂ) := by
    have h := inner_sum_sum (a := 1) (x := e) (y := e)
      (by simpa only [Complex.ofReal_one] using he) c
    rwa [one_mul] at h
  have hpt : inner ℂ p t = ((a * m : ℝ) : ℂ) := inner_sum_sum hed c
  have htt : inner ℂ t t = ((b * m : ℝ) : ℂ) := inner_sum_sum hdd c
  have htp : inner ℂ t p = ((a * m : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hpt, Complex.conj_ofReal]
  have hpf : inner ℂ p f = (m : ℂ) := by
    rw [hp, sum_inner, hm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, Complex.ofReal_pow, ← Complex.conj_mul']
  have hfp : inner ℂ f p = (m : ℂ) := by rw [← inner_conj_symm, hpf, Complex.conj_ofReal]
  have hpg : inner ℂ p g = inner ℂ t f := by
    rw [hp, ht, sum_inner, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left, inner_smul_left, hs]
  -- `a² ≤ b`
  have hd0 : ‖d 0‖ ^ 2 = b := by
    have h := hre (d 0)
    rw [hdd, ite_eq_left rfl] at h
    exact (Complex.ofReal_injective h).symm
  have he0 : ‖e 0‖ = 1 := by
    have h := hre (e 0)
    rw [he, ite_eq_left rfl] at h
    have h1 : ‖e 0‖ ^ 2 = 1 := by exact_mod_cast h.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hab : a ^ 2 ≤ b := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (e 0) (d 0)
    rw [hed, ite_eq_left rfl, he0, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    rw [← hd0, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hb0 : 0 ≤ b := (sq_nonneg a).trans hab
  -- the norms of `q = f - p` and `Y p`
  have hq : ‖f - p‖ ^ 2 = ‖f‖ ^ 2 - m := by
    have h := hre (f - p)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hpp, hpf, hfp, hre f] at h
    have h1 : ((‖f - p‖ ^ 2 : ℝ) : ℂ) = ((‖f‖ ^ 2 - m : ℝ) : ℂ) := by
      rw [← h]; push_cast; ring
    exact Complex.ofReal_injective h1
  have hyp : ‖t - (a : ℂ) • p‖ ^ 2 = (b - a ^ 2) * m := by
    have h := hre (t - (a : ℂ) • p)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, hpp, hpt, htp, htt, Complex.conj_ofReal] at h
    have h1 : ((‖t - (a : ℂ) • p‖ ^ 2 : ℝ) : ℂ) = (((b - a ^ 2) * m : ℝ) : ℂ) := by
      rw [← h]; push_cast; ring
    exact Complex.ofReal_injective h1
  have hmf : m ≤ ‖f‖ ^ 2 := by have := sq_nonneg ‖f - p‖; linarith
  -- `⟨f, Y f⟩ = ⟨q, Y f⟩ + ⟨Y p, q⟩`
  have hkey : ((inner ℂ f g).re - a * ‖f‖ ^ 2 : ℝ)
      = (inner ℂ (f - p) (g - (a : ℂ) • f) + inner ℂ (t - (a : ℂ) • p) (f - p)).re := by
    have h : inner ℂ (f - p) (g - (a : ℂ) • f) + inner ℂ (t - (a : ℂ) • p) (f - p)
        = inner ℂ f g - ((a * ‖f‖ ^ 2 : ℝ) : ℂ) := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hpp, hpf,
        htp, hpg, hre f, Complex.conj_ofReal]
      push_cast
      ring
    rw [h, Complex.sub_re, Complex.ofReal_re]
  have hyf : ‖g - (a : ℂ) • f‖ ≤ ‖g‖ + Real.sqrt b * ‖f‖ := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Real.abs_le_sqrt hab) (norm_nonneg _)
  have hyp' : ‖t - (a : ℂ) • p‖ ≤ Real.sqrt b * ‖f‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hyp, mul_pow, Real.sq_sqrt hb0]
    exact mul_le_mul (by have := sq_nonneg a; linarith) hmf hm0 hb0
  have h1 : |(inner ℂ f g).re - a * ‖f‖ ^ 2|
      ≤ ‖f - p‖ * (‖g‖ + 2 * (Real.sqrt b * ‖f‖)) := by
    rw [hkey]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have h2 := (norm_inner_le_norm (𝕜 := ℂ) (f - p) (g - (a : ℂ) • f)).trans
      (mul_le_mul_of_nonneg_left hyf (norm_nonneg _))
    have h3 := (norm_inner_le_norm (𝕜 := ℂ) (t - (a : ℂ) • p) (f - p)).trans
      (mul_le_mul_of_nonneg_right hyp' (norm_nonneg _))
    linarith
  have hsb : (Real.sqrt b * ‖f‖) ^ 2 = b * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hb0]
  rw [← hq, ← hsb]
  refine h1.trans ?_
  generalize ‖f - p‖ = Q
  generalize ‖g‖ = G
  generalize Real.sqrt b * ‖f‖ = B
  have h4 : θ * Q ^ 2 + 2 / θ * (G ^ 2 + B ^ 2) - Q * (G + 2 * B)
      = ((2 * θ * Q - (G + 2 * B)) ^ 2 + (2 * G - B) ^ 2 + 3 * G ^ 2 + 3 * B ^ 2) / (4 * θ) := by
    field_simp
    ring
  have h5 : 0 ≤ ((2 * θ * Q - (G + 2 * B)) ^ 2 + (2 * G - B) ^ 2 + 3 * G ^ 2 + 3 * B ^ 2)
      / (4 * θ) := by positivity
  linarith

end Hilbert

/-! ## The inequality for functions of the group -/

/-- The class of `f` in `L²((ℝ³ × {±1/2})^k)`. -/
noncomputable def cls (f : Wavefn k) (hf : L2 f) : L2Spin k :=
  WithLp.toLp 2 fun s => (hf s).toLp (f s)

theorem inner_cls {f g : Wavefn k} (hf : L2 f) (hg : L2 g) :
    inner ℂ (cls f hf) (cls g hg) = ovl f g := by
  simp only [cls, PiLp.inner_apply, ovl]
  exact Finset.sum_congr rfl fun s _ => inner_toLp (hf s) (hg s)

theorem ovl_self (f : Wavefn k) : ovl f f = (nSq f : ℂ) := by
  simp only [ovl, nSq, Complex.conj_mul', Complex.ofReal_sum, ← integral_complex_ofReal]
  push_cast
  rfl

theorem norm_cls_sq {f : Wavefn k} (hf : L2 f) : ‖cls f hf‖ ^ 2 = nSq f := by
  have h := inner_cls hf hf
  rw [inner_self_eq_norm_sq_to_K, ovl_self] at h
  exact Complex.ofReal_injective (by rw [← h]; push_cast; rfl)

/-- The states of an orthonormal frame are normalised. -/
theorem nSq_frame {u : Fin r → Wavefn k} (hu : Frame u) (i : Fin r) : nSq (u i) = 1 := by
  have h := hu.2 i i
  rw [ite_eq_left rfl, ovl_self] at h
  exact_mod_cast h

/-- The function `F f`. -/
noncomputable def mulW (F : Pos k → ℝ) (f : Wavefn k) : Wavefn k := fun s x => (F x : ℂ) * f s x

theorem l2_mulW {F : Pos k → ℝ} (hF : Measurable F) (hM : ∃ M, ∀ x, |F x| ≤ M) {f : Wavefn k}
    (hf : L2 f) : L2 (mulW F f) := fun s => by
  obtain ⟨M, hM⟩ := hM
  refine (hf s).of_le_mul (c := M)
    ((Complex.measurable_ofReal.comp hF).aestronglyMeasurable.mul (hf s).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [mulW, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- `⟨f, F g⟩` as in the definition of `ScalarOn`. -/
theorem ovl_mulW (F : Pos k → ℝ) (f g : Wavefn k) :
    ovl f (mulW F g) = ∑ s, ∫ x, conj (f s x) * (F x : ℂ) * g s x := by
  simp only [ovl, mulW, mul_assoc]

/-- `⟨F f, g⟩ = ⟨f, F g⟩`. -/
theorem ovl_mulW_left (F : Pos k → ℝ) (f g : Wavefn k) : ovl (mulW F f) g = ovl f (mulW F g) := by
  simp only [ovl, mulW, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun s _ => integral_congr_ae
    (Filter.Eventually.of_forall fun x => by ring)

theorem mulW_mulW (F : Pos k → ℝ) (f : Wavefn k) :
    mulW F (mulW F f) = mulW (fun x => F x ^ 2) f := by
  funext s x
  simp only [mulW]
  push_cast
  ring

/-- `⟨f, F f⟩ = mean f F`. -/
theorem ovl_mulW_self (F : Pos k → ℝ) (f : Wavefn k) : ovl f (mulW F f) = (mean f F : ℂ) := by
  rw [ovl_mulW, mean, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h := Complex.conj_mul' (f s x)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← h]
  ring

/-- For a frame with the scalar property the scalar is the mean in the state `u_0`. -/
theorem scalar_eq {u : Fin (r + 1) → Wavefn k} (hs : ScalarOn u) {F : Pos k → ℝ}
    (hF : Measurable F) (hM : ∃ M, ∀ x, |F x| ≤ M)
    (hsym : ∀ (π : Equiv.Perm (Fin k)) x, F (x ∘ π) = F x) (i j : Fin (r + 1)) :
    ovl (u i) (mulW F (u j)) = if i = j then (mean (u 0) F : ℂ) else 0 := by
  obtain ⟨a, ha⟩ := hs F hF hM hsym
  have h := ha 0 0
  rw [← ovl_mulW, ovl_mulW_self, ite_eq_left rfl] at h
  rw [ovl_mulW, ha i j, h]

/-- **The inequality for one fibre.**  For a bounded symmetric `F` and `f ∈ L²` of `k` electrons,
`|⟨F⟩_f - F̄ ‖f‖²| ≤ θ (‖f‖² - ‖P f‖²) + (2/θ) (⟨F²⟩_f + (F²)‾ ‖f‖²)`. -/
theorem abs_mean_sub_le {u : Fin (r + 1) → Wavefn k} (hu : Frame u) (hs : ScalarOn u)
    {F : Pos k → ℝ} (hF : Measurable F) (hM : ∃ M, ∀ x, |F x| ≤ M)
    (hsym : ∀ (π : Equiv.Perm (Fin k)) x, F (x ∘ π) = F x) {f : Wavefn k} (hf : L2 f) {θ : ℝ}
    (hθ : 0 < θ) :
    |mean f F - mean (u 0) F * nSq f| ≤ θ * defect u f
      + 2 / θ * (mean f (fun x => F x ^ 2) + mean (u 0) (fun x => F x ^ 2) * nSq f) := by
  have hF2 : Measurable fun x => F x ^ 2 := hF.pow_const 2
  have hM2 : ∃ M, ∀ x, |F x ^ 2| ≤ M := by
    obtain ⟨M, hM⟩ := hM
    exact ⟨M ^ 2, fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hg := l2_mulW hF hM hf
  have hd := fun i => l2_mulW hF hM (hu.1 i)
  have h := abs_inner_sub_le (e := fun i => cls (u i) (hu.1 i)) (d := fun i => cls _ (hd i))
    (f := cls f hf) (g := cls _ hg) (a := mean (u 0) F) (b := mean (u 0) fun x => F x ^ 2) hθ
    (fun i j => by rw [inner_cls, hu.2])
    (fun i j => by rw [inner_cls, scalar_eq hs hF hM hsym])
    (fun i j => by
      rw [inner_cls, ovl_mulW_left, mulW_mulW]
      exact scalar_eq hs hF2 hM2 (fun π x => by rw [hsym]) i j)
    (fun i => by rw [inner_cls, inner_cls, ovl_mulW_left])
  have hgg : nSq (mulW F f) = mean f fun x => F x ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [← ovl_self, ovl_mulW_left, mulW_mulW, ovl_mulW_self]
  simp only [inner_cls, norm_cls_sq, ovl_mulW_self, Complex.ofReal_re, hgg] at h
  exact h

/-! ## Means over the group -/

/-- `F |J_s|²` is integrable for bounded measurable `F` and `J ∈ L²`. -/
theorem integrable_mul_sq {F : Pos n → ℝ} (hF : Measurable F) (hM : ∃ M, ∀ x, |F x| ≤ M)
    {J : Wavefn n} (hJ : L2 J) (s : Spin n) : Integrable fun x => F x * ‖J s x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hM
  exact ((memLp_two_iff _).1 (hJ s)).2.bdd_mul hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hM)

/-- `|⟨F⟩_v| ≤ M ‖v‖²` if `|F| ≤ M`. -/
theorem abs_mean_le {v : Wavefn k} (hv : L2 v) {F : Pos k → ℝ} {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    |mean v F| ≤ M * nSq v := by
  rw [mean, nSq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((memLp_two_iff _).1 (hv s)).2.const_mul M)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖v s x‖)]
  exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)

/-- `x ↦ glue(y, x|_{S^c})` is measurable in `(x, y)`. -/
theorem measurable_glue (S : Finset (Fin n)) (h : S.card = k) :
    Measurable fun p : ({j // j ∉ S} → E3) × Pos k => glue S h p.2 p.1 := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j ∈ S
  · simp only [glue_of_mem h _ _ hj]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [glue_of_notMem h _ _ hj]
    exact (measurable_pi_apply _).comp measurable_fst

/-- The mean of `X` over the electrons of `S` is a measurable function of the positions of the
others, for `v ∈ L²`. -/
theorem measurable_mean_glue {v : Wavefn k} (hv : L2 v) (S : Finset (Fin n)) (h : S.card = k)
    {X : Pos n → ℝ} (hX : Measurable X) :
    Measurable fun z : {j // j ∉ S} → E3 => mean v fun y => X (glue S h y z) := by
  refine Finset.measurable_fun_sum _ fun s _ => ?_
  obtain ⟨w, hw, hvw⟩ := (hv s).aestronglyMeasurable
  have h1 : ∀ z : {j // j ∉ S} → E3, ∫ y, X (glue S h y z) * ‖v s y‖ ^ 2
      = ∫ y, X (glue S h y z) * ‖w y‖ ^ 2 := fun z => by
    refine integral_congr_ae ?_
    filter_upwards [hvw] with y hy
    rw [hy]
  simp only [h1]
  have h2 : Measurable fun p : ({j // j ∉ S} → E3) × Pos k =>
      X (glue S h p.2 p.1) * ‖w p.2‖ ^ 2 :=
    (hX.comp (measurable_glue S h)).mul ((hw.measurable.comp measurable_snd).norm.pow_const 2)
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

/-- `meanOver v S X` is measurable. -/
theorem measurable_meanOver {v : Wavefn k} (hv : L2 v) (S : Finset (Fin n)) (h : S.card = k)
    {X : Pos n → ℝ} (hX : Measurable X) : Measurable (meanOver v S h X) :=
  (measurable_mean_glue hv S h hX).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

/-- `meanOver v S X` is bounded if `X` is. -/
theorem bdd_meanOver {v : Wavefn k} (hv : L2 v) (S : Finset (Fin n)) (h : S.card = k)
    {X : Pos n → ℝ} (hM : ∃ M, ∀ x, |X x| ≤ M) : ∃ M, ∀ x, |meanOver v S h X x| ≤ M := by
  obtain ⟨M, hM⟩ := hM
  exact ⟨M * nSq v, fun x => abs_mean_le hv fun y => hM _⟩

/-- `meanOver v S X` does not depend on the electrons of `S`. -/
theorem meanOver_glue (v : Wavefn k) (S : Finset (Fin n)) (h : S.card = k) (X : Pos n → ℝ)
    (y : Pos k) (z : {j // j ∉ S} → E3) :
    meanOver v S h X (glue S h y z) = mean v fun y' => X (glue S h y' z) := by
  have h1 : (fun j : {j // j ∉ S} => glue S h y z j) = z :=
    funext fun j => glue_of_notMem h y z j.2
  rw [meanOver, h1]

theorem mean_const (f : Wavefn k) (c : ℝ) : (mean f fun _ => c) = c * nSq f := by
  simp only [mean, integral_const_mul, nSq, Finset.mul_sum]

end D69N.A9

namespace D69N

/-- **A9, deviation lemma.**  Let `u` be an orthonormal frame of functions of the `k` electrons of
`S` with the scalar property, `X` bounded, measurable and symmetric in the electrons of `S`, and
`X̄`, `(X²)‾` the means of `X`, `X²` over `S` in the state `u_0`.  For `J ∈ L²` and `θ > 0`
`|⟨X⟩_J - ⟨X̄⟩_J| ≤ θ excOn u S J + (2/θ) (⟨X²⟩_J + ⟨(X²)‾⟩_J)`. -/
theorem A9_Deviation_holds : A9_Deviation := by
  intro n k r S h u hu hs X hX hM hsym J hJ θ hθ
  have hX2 : Measurable fun x => X x ^ 2 := hX.pow_const 2
  have hM2 : ∃ M, ∀ x, |X x ^ 2| ≤ M := by
    obtain ⟨M, hM⟩ := hM
    exact ⟨M ^ 2, fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hv := hu.1 0
  obtain ⟨i1, e1⟩ := mean_fibre S h (A9.integrable_mul_sq hX hM hJ)
  obtain ⟨i2, e2⟩ := mean_fibre S h (A9.integrable_mul_sq hX2 hM2 hJ)
  obtain ⟨i3, e3⟩ := mean_fibre S h (A9.integrable_mul_sq (A9.measurable_meanOver hv S h hX)
    (A9.bdd_meanOver hv S h hM) hJ)
  obtain ⟨i4, e4⟩ := mean_fibre S h (A9.integrable_mul_sq (A9.measurable_meanOver hv S h hX2)
    (A9.bdd_meanOver hv S h hM2) hJ)
  have i5 := integrable_defect_fibre S h hu.1 hJ
  simp only [A9.meanOver_glue, A9.mean_const] at i3 e3 i4 e4
  have i6 := fun t' => ((i5 t').const_mul θ).add (((i2 t').add (i4 t')).const_mul (2 / θ))
  have e6 : θ * excOn u S h J
      + 2 / θ * (mean J (fun x => X x ^ 2) + mean J (meanOver (u 0) S h fun x => X x ^ 2))
      = ∑ t', ∫ z, (θ * defect u (fibre S h J t' z)
        + 2 / θ * (mean (fibre S h J t' z) (fun y => X (glue S h y z) ^ 2)
          + mean (u 0) (fun y => X (glue S h y z) ^ 2) * nSq (fibre S h J t' z))) := by
    rw [excOn, e2, e4, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [← integral_add (i2 t') (i4 t'), ← integral_const_mul, ← integral_const_mul]
    exact (integral_add ((i5 t').const_mul θ) (((i2 t').add (i4 t')).const_mul (2 / θ))).symm
  rw [e6, e1, e3, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
  rw [← integral_sub (i1 t') (i3 t'), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i6 t') ?_
  filter_upwards [ae_l2_fibre S h hJ t'] with z hz
  obtain ⟨M, hM⟩ := hM
  refine A9.abs_mean_sub_le hu hs (F := fun y => X (glue S h y z))
    (hX.comp ((A9.measurable_glue S h).comp measurable_prodMk_left)) ⟨M, fun y => hM _⟩
    (fun π y => ?_) hz hθ
  rw [glue_comp_perm]
  exact hsym _ (fun j hj => Equiv.Perm.extendDomain_apply_not_subtype _ _ hj) _

end D69N
