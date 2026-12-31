import Results.Wall.Locality
import Results.Wall.Hole.Cut

/-! Package A25, part 8: the cut-off state, the windows, a ball with few electrons. -/

set_option autoImplicit false

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.Hole

open Results.Wall.Loc

/-! ### The product cut-off -/

/-- `f(x) = Π_i h(x_i)`. -/
def prodCut (y₀ : E3) (r : ℝ) {n : ℕ} (x : Pos n) : ℝ := ∏ i, hole y₀ r (x i)

/-- The derivative of the product cut-off. -/
theorem df_prodCut (y₀ : E3) (r : ℝ) {n : ℕ} (j : Fin n) (a : Fin 3) (x : Pos n) :
    df (prodCut y₀ r) j a x = (∏ i ∈ Finset.univ.erase j, hole y₀ r (x i))
      * fderiv ℝ (hole y₀ r) (x j) (EuclideanSpace.single a 1) := by
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasFDerivAt (fun x : Pos n => hole y₀ r (x i))
      ((fderiv ℝ (hole y₀ r) (x i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i)) x := by
    intro i _
    have h1 : HasFDerivAt (hole y₀ r) (fderiv ℝ (hole y₀ r) (x i)) (x i) :=
      ((hole_smooth y₀ r).differentiable (by simp) _).hasFDerivAt
    exact h1.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i).hasFDerivAt
  have h := HasFDerivAt.finsetProd hd
  unfold df prodCut
  rw [h.fderiv, sum_apply, Finset.sum_eq_single j]
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul]
  · intro i _ hij
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_of_ne hij, map_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The square of the derivative of the product cut-off. -/
theorem df_prodCut_sq : ∃ c : ℝ, 0 ≤ c ∧ ∀ (y₀ : E3) (r : ℝ), 0 < r → ∀ (n : ℕ) (j : Fin n)
    (a : Fin 3) (x : Pos n), df (prodCut y₀ r) j a x ^ 2
      ≤ (c / r) ^ 2 * (ball y₀ (2 * r)).indicator (fun _ => (1 : ℝ)) (x j) := by
  obtain ⟨c, hc, h⟩ := hole_deriv
  refine ⟨c, hc, fun y₀ r hr n j a x => ?_⟩
  have h1 := h y₀ r hr (x j) (EuclideanSpace.single a 1) (by simp)
  have h2 : 0 ≤ ∏ i ∈ Finset.univ.erase j, hole y₀ r (x i) :=
    Finset.prod_nonneg fun i _ => (hole_mem _ _ _).1
  have h3 : ∏ i ∈ Finset.univ.erase j, hole y₀ r (x i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hole_mem _ _ _).1) fun i _ => (hole_mem _ _ _).2
  rw [df_prodCut, mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h2 h3)).trans h1

/-- The product cut-off is an admissible multiplier. -/
theorem mult_prodCut (y₀ : E3) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Mult (prodCut y₀ r : Pos n → ℝ) where
  smooth := contDiff_prod fun i _ => (hole_smooth y₀ r).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i).contDiff
  nonneg x := Finset.prod_nonneg fun i _ => (hole_mem _ _ _).1
  le_one x := Finset.prod_le_one₀ (fun i _ => (hole_mem _ _ _).1) fun i _ => (hole_mem _ _ _).2
  symm π x := Equiv.prod_comp π fun i => hole y₀ r (x i)
  bdd := by
    obtain ⟨c, hc, h⟩ := df_prodCut_sq
    refine ⟨c / r, fun j a x => ?_⟩
    have h1 := h y₀ r hr n j a x
    have h2 : (ball y₀ (2 * r)).indicator (fun _ => (1 : ℝ)) (x j) ≤ 1 :=
      indicator_le_self' (fun _ _ => zero_le_one) _
    have h3 := h1.trans (mul_le_of_le_one_right (sq_nonneg _) h2)
    exact abs_le_of_sq_le_sq h3 (by positivity)

/-- `f² ≥ 1 - n_B`. -/
theorem one_sub_cnt_le (y₀ : E3) {r : ℝ} (hr : 0 < r) {n : ℕ} (x : Pos n) :
    1 - cnt (ball y₀ (2 * r)) x ≤ prodCut y₀ r x ^ 2 := by
  have h0 : ∀ i, 0 ≤ (ball y₀ (2 * r)).indicator (fun _ => (1 : ℝ)) (x i) := fun i =>
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : ∃ i, x i ∈ ball y₀ (2 * r)
  · obtain ⟨i, hi⟩ := h
    have h1 : 1 ≤ cnt (ball y₀ (2 * r)) x := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ i))
      rw [indicator_of_mem hi]
    nlinarith [sq_nonneg (prodCut y₀ r x)]
  · push Not at h
    have h1 : prodCut y₀ r x = 1 := Finset.prod_eq_one fun i _ => hole_one hr (h i)
    have h2 : 0 ≤ cnt (ball y₀ (2 * r)) x := Finset.sum_nonneg fun i _ => h0 i
    rw [h1]
    linarith

/-! ### The cut-off state -/

/-- The class of `f Φ` is `f` times the class of `Φ`. -/
theorem toL2_cutState {n : ℕ} {f : Pos n → ℝ} (h : Mult f) {F : Pos n → ℂ}
    (hF : F = fun x => (f x : ℂ)) (hs : Sym F 1) (Φ : H1State n) :
    (cutState h Φ).toL2 = mulOp F Φ.toL2 := by
  refine sec_ext fun s => ?_
  filter_upwards [(cutState h Φ).coeFn_toL2 s, wf_mulOp hs Φ.toL2 s, Φ.coeFn_toL2 s]
    with x h1 h2 h3
  rw [h2, hF]
  unfold wf
  rw [h1, h3, cutState_ψ]

/-- The class of `c Φ`. -/
theorem toL2_smul {n : ℕ} (c : ℂ) (Φ : H1State n) : (Φ.smul c).toL2 = c • Φ.toL2 := by
  refine Subtype.ext (PiLp.ext fun s => Lp.ext ?_)
  have h1 := (Φ.smul c).coeFn_toL2 s
  have h2 := Φ.coeFn_toL2 s
  have h3 := Lp.coeFn_smul c ((Φ.toL2 : L2Spin n) s)
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [Pi.smul_apply, h2, smul_eq_mul, D69N.H1State.smul_ψ]

/-- The energy of `c Φ`. -/
theorem en_smul {n : ℕ} (H : Ham n) (c : ℂ) (Φ : H1State n) :
    H.en (Φ.smul c) = ‖c‖ ^ 2 * H.en Φ := by
  have h1 : kin H.α (Φ.smul c) = ‖c‖ ^ 2 * kin H.α Φ := by
    unfold kin
    simp only [Finset.mul_sum, ← integral_const_mul]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun x => ?_)
    simp only [D69N.H1State.smul_grad, norm_mul]
    ring
  have h2 : avg H.V (Φ.smul c).ψ = ‖c‖ ^ 2 * avg H.V Φ.ψ := by
    unfold avg
    simp only [Finset.mul_sum, ← integral_const_mul]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x => ?_)
    simp only [D69N.H1State.smul_ψ, norm_mul]
    ring
  have h3 : (inner ℂ (Φ.smul c).toL2 (H.B (Φ.smul c).toL2) : ℂ).re
      = ‖c‖ ^ 2 * (inner ℂ Φ.toL2 (H.B Φ.toL2) : ℂ).re := by
    rw [toL2_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [en_eq, en_eq, h1, h2, h3]
  ring

/-! ### The windows -/

/-- The contribution of the windows to the localisation formula is bounded. -/
theorem windows_le {P : Par} (A : Adm P) {C : ℕ}
    (hC : ∀ (W : Wins P.ρ) (z : E3), {j | (win P.ρ (W.p j) ∩ ball z 1).Nonempty}.ncard ≤ C)
    (y₀ : E3) {r : ℝ} (hr : 0 < r) (hr1 : 2 * r ≤ 1) {n : ℕ} (w : H1State n)
    (hw : w.normSq = 1) :
    (inner ℂ (cutState (mult_prodCut y₀ hr n) w).toL2
        (((A.γ : ℂ) • A.W.tot n) (cutState (mult_prodCut y₀ hr n) w).toL2) : ℂ).re
      - (inner ℂ (cutState (mult_prodCut y₀ hr n)
          (cutState (mult_prodCut y₀ hr n) w)).toL2
        (((A.γ : ℂ) • A.W.tot n) w.toL2) : ℂ).re ≤ 2 * C := by
  classical
  have hf := mult_prodCut y₀ hr n
  set F : Pos n → ℂ := fun x => (prodCut y₀ r x : ℂ) with hF
  have hsym : Sym F 1 := by
    refine ⟨Complex.measurable_ofReal.comp hf.smooth.continuous.measurable, fun x => ?_,
      fun π x => by simp only [hF, hf.symm]⟩
    simp only [hF]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf.abs_le x
  have hFc : (fun x => conj (F x)) = F := funext fun x => Complex.conj_ofReal _
  have adj : ∀ a b : Sec n, (inner ℂ (mulOp F a) b : ℂ) = inner ℂ a (mulOp F b) := by
    intro a b
    have h := inner_mulOp hsym a b
    rwa [hFc] at h
  have hnorm : ∀ a : Sec n, ‖mulOp F a‖ ≤ ‖a‖ := by
    intro a
    have h1 := (isMul_mulOp hsym.meas hsym.bound hsym.symm).2
    rw [max_eq_left zero_le_one] at h1
    refine ((mulOp F : Sec n →L[ℂ] Sec n).le_opNorm a).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  rw [toL2_cutState hf hF hsym (cutState hf w), toL2_cutState hf hF hsym w]
  set a : Sec n := w.toL2 with ha
  have ha1 : ‖a‖ = 1 := by
    have h : ‖a‖ ^ 2 = 1 := by rw [ha, w.norm_toL2_sq, hw]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  set t : Fin A.W.m → ℝ := fun j => (inner ℂ (mulOp F a) (A.W.M j n (mulOp F a)) : ℂ).re
    - (inner ℂ (mulOp F (mulOp F a)) (A.W.M j n a) : ℂ).re with ht
  have expand : ∀ u v : Sec n, (inner ℂ u (((A.γ : ℂ) • A.W.tot n) v) : ℂ).re
      = A.γ * ∑ j, (inner ℂ u (A.W.M j n v) : ℂ).re := by
    intro u v
    rw [smul_apply, inner_smul_right, Wins.tot, sum_apply, inner_sum, Complex.re_ofReal_mul,
      Complex.re_sum]
  rw [expand, expand, ← mul_sub, ← Finset.sum_sub_distrib]
  set s : Finset (Fin A.W.m) :=
    Finset.univ.filter fun j => (win P.ρ (A.W.p j) ∩ ball y₀ 1).Nonempty with hs
  have hcard : s.card ≤ C := by
    have e : {j | (win P.ρ (A.W.p j) ∩ ball y₀ 1).Nonempty} = (s : Set (Fin A.W.m)) := by
      ext j
      simp [hs]
    have h := hC A.W y₀
    rwa [e, ncard_coe_finset] at h
  have hz : ∀ j, j ∉ s → t j = 0 := by
    intro j hj
    have hdis : ∀ y ∈ win P.ρ (A.W.p j), y ∉ ball y₀ (2 * r) := by
      intro y hy h2
      refine hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, ?_⟩)
      exact ball_subset_ball hr1 h2
    have hcom := LocalIn.comm_mul (U := win P.ρ (A.W.p j)) measurableSet_ball (A.W.loc j)
      (n := n) (F := F) hsym.meas hsym.bound hsym.symm (by
        intro x x' h1 h2
        simp only [hF, prodCut]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : x i ∈ win P.ρ (A.W.p j)
        · rw [hole_one hr (hdis _ hi), hole_one hr (hdis _ ((h1 i).1 hi))]
        · rw [h2 i hi])
    have e : A.W.M j n (mulOp F a) = mulOp F (A.W.M j n a) := by
      have := congrArg (fun T : Sec n →L[ℂ] Sec n => T a) hcom.eq
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
    simp only [ht]
    rw [e, adj (mulOp F a) (A.W.M j n a), sub_self]
  have hb : ∀ j, t j ≤ 2 := by
    intro j
    have hM : ∀ v : Sec n, ‖A.W.M j n v‖ ≤ ‖v‖ := fun v =>
      ((A.W.M j n).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (A.W.norm j n))
    have bnd : ∀ u v : Sec n, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |(inner ℂ u (A.W.M j n v) : ℂ).re| ≤ 1 := by
      intro u v hu hv
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((hM v).trans hv)
    have h1 : ‖mulOp F a‖ ≤ 1 := (hnorm a).trans ha1.le
    have h2 : ‖mulOp F (mulOp F a)‖ ≤ 1 := (hnorm _).trans h1
    have h3 := (abs_le.1 (bnd _ _ h1 h1)).2
    have h4 := (abs_le.1 (bnd _ _ h2 ha1.le)).1
    simp only [ht]
    linarith
  have hsum : ∑ j, t j ≤ 2 * C := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hz j hj)]
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcard) zero_le_two
  change A.γ * ∑ j, t j ≤ 2 * C
  refine (mul_le_mul_of_nonneg_left hsum A.γ0).trans ?_
  exact mul_le_of_le_one_left (by positivity) A.γ1

/-! ### The hole -/

/-- The inner product of two states as integrals. -/
theorem L2Sum {n : ℕ} (Φ Ψ : H1State n) :
    (inner ℂ Φ.toL2 Ψ.toL2 : ℂ) = ∑ s, ∫ x, conj (Φ.ψ s x) * Ψ.ψ s x := by
  rw [inner_sec]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [Φ.coeFn_toL2 s, Ψ.coeFn_toL2 s] with x h1 h2
  unfold wf
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- Among many disjoint balls one contains few electrons. -/
theorem find_ball (B : ℝ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
    ∀ (z₀ : E3) (n : ℕ) (w : H1State n), avg (cnt (ball z₀ 2)) w.ψ ≤ B →
      ∃ y₀ : E3, ball y₀ r ⊆ ball z₀ 1 ∧ avg (cnt (ball y₀ (2 * r))) w.ψ ≤ 1 / 2 := by
  set K : ℕ := ⌈2 * B⌉₊ + 1 with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 1 ≤ K := by omega
    exact_mod_cast this
  have hKB : 2 * B ≤ K := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_succ _
  have hK0 : (0 : ℝ) < K := by linarith
  set r : ℝ := 1 / (8 * K) with hr
  have hr0 : 0 < r := by positivity
  have hrK : r * K = 1 / 8 := by
    rw [hr]
    field_simp
  have hr4 : r ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hK1 hr0.le
    linarith
  refine ⟨r, hr0, hr4, fun z₀ n w hw => ?_⟩
  set e : E3 := EuclideanSpace.single 0 1 with he
  have hne : ‖e‖ = 1 := by simp [he]
  set y : Fin K → E3 := fun k => z₀ + (4 * r * (k : ℕ)) • e with hy
  have hyz : ∀ k, dist (y k) z₀ ≤ 1 / 2 := by
    intro k
    rw [dist_eq_norm, hy]
    simp only [add_sub_cancel_left]
    rw [norm_smul, hne, mul_one, Real.norm_of_nonneg (by positivity)]
    have h1 : ((k : ℕ) : ℝ) ≤ K := Nat.cast_le.2 k.2.le
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    linarith
  have hsub : ∀ k, ball (y k) (2 * r) ⊆ ball z₀ 1 := fun k =>
    ball_subset_ball' (by linarith [hyz k])
  have hdis : ∀ k l, k ≠ l → Disjoint (ball (y k) (2 * r)) (ball (y l) (2 * r)) := by
    intro k l hkl
    refine ball_disjoint_ball ?_
    have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := by
      have h2 : ((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) ≠ 0 := by
        have : (k : ℕ) ≠ (l : ℕ) := fun h => hkl (Fin.ext h)
        omega
      have h3 := Int.one_le_abs h2
      exact_mod_cast h3
    have h4 : dist (y k) (y l) = 4 * r * |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := by
      rw [dist_eq_norm, hy]
      simp only [add_sub_add_left_eq_sub]
      rw [← sub_smul, ← mul_sub, norm_smul, hne, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * r)
    linarith
  have hρ : ∀ s, Integrable fun x => ‖w.ψ s x‖ ^ 2 := fun s => w.integrable_norm_sq s
  have icnt : ∀ (U : Set E3), MeasurableSet U → ∀ s, Integrable fun x : Pos n =>
      cnt U x * ‖w.ψ s x‖ ^ 2 := by
    intro U hU s
    refine (hρ s).bdd_mul (c := n) ?_ (.of_forall fun x => ?_)
    · exact (Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator hU).comp (measurable_pi_apply i)).aestronglyMeasurable
    · unfold cnt
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
      by_cases h : x i ∈ U
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
  have hpt : ∀ x : Pos n, ∑ k, cnt (ball (y k) (2 * r)) x ≤ cnt (ball z₀ 2) x := by
    intro x
    unfold cnt
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : ∃ k, x i ∈ ball (y k) (2 * r)
    · obtain ⟨k, hk⟩ := h
      have h2 : x i ∈ ball z₀ 2 := ball_subset_ball (by norm_num) (hsub k hk)
      rw [indicator_of_mem h2, Finset.sum_eq_single k]
      · rw [indicator_of_mem hk]
      · intro l _ hl
        exact indicator_of_notMem (fun h3 => Set.disjoint_left.1 (hdis l k hl) h3 hk) _
      · exact fun h => absurd (Finset.mem_univ _) h
    · push Not at h
      rw [Finset.sum_eq_zero fun k _ => indicator_of_notMem (h k) _]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hsum : ∑ k, avg (cnt (ball (y k) (2 * r))) w.ψ ≤ B := by
    refine le_trans ?_ hw
    unfold avg
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← integral_finsetSum _ fun k _ => icnt _ measurableSet_ball s]
    refine integral_mono (integrable_finsetSum _ fun k _ => icnt _ measurableSet_ball s)
      (icnt _ measurableSet_ball s) fun x => ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _)
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun k => avg (cnt (ball (y k) (2 * r))) w.ψ) (g := fun _ : Fin K => (1 / 2 : ℝ))
    Finset.univ_nonempty (by
      refine hsum.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith)
  exact ⟨y k, (ball_subset_ball (by linarith)).trans (hsub k), hk⟩

end Results.Wall.Hole
