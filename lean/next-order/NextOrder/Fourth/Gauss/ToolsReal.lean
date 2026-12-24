module

public import NextOrder.Fourth.DefsGauss

/-!
# Real-variable tools for Theorem G

Finished proofs of the plan `notes/plan4/GAUSS-A.md` and of its referee: the inequality for the
angle
function, the Riesz mean from counting, Jacobi's identity across zeros (with the boundary term at
the
left end), the shooting lemma, the integral of the integer part.
-/

set_option autoImplicit false

@[expose] public section

namespace NextOrder.Fourth.Gauss

section Angle

open Real

/-- Third order Taylor bound on the right. -/
theorem exp_gt_cubic {a : ℝ} (ha : 0 < a) : 1 + a + a ^ 2 / 2 + a ^ 3 / 6 < exp a := by
  have h := Real.sum_le_exp_of_nonneg ha.le 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have : 0 < a ^ 4 := by positivity
  linarith

theorem exp_neg_gt_cubic {b : ℝ} (hb : 0 < b) : 1 - b + b ^ 2 / 2 - b ^ 3 / 6 < exp (-b) := by
  have key : StrictMonoOn (fun x : ℝ => exp (-x) - (1 - x +
      x ^ 2 / 2 - x ^ 3 / 6)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx => ?_
    simp only [interior_Ici, Set.mem_Ioi] at hx
    have hd : HasDerivAt (fun x : ℝ => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
        (-exp (-x) + 1 - x + x ^ 2 / 2) x := by
      have h1 := (hasDerivAt_neg x).exp
      have h2 := (((((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 6)))
      refine (h1.sub h2).congr_deriv ?_
      norm_num; ring
    rw [hd.deriv]
    have h3 := Real.quadratic_le_exp_of_nonneg hx.le
    have h4 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    have h5 := exp_pos (-x)
    -- exp(-x) < 1 - x + x²/2
    have h6 : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) > 1 := by nlinarith [pow_pos hx 4]
    have h7 : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
    nlinarith
  have := key (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hb.le) hb
  simp at this; linarith

/-- The function `psi(u) = u (1/a + 1/b)` with `a - log(1+a) = nu = -b - log(1-b)`, `e^{-nu} =
1-u²`,
is decreasing: this is the sign of its derivative. -/
theorem psi_deriv_neg {a b nu : ℝ} (ha : 0 < a) (hb : 0 < b) (_hb1 : b < 1)
    (h1 : (1 + a) * exp nu = exp a) (h2 : (1 - b) * exp nu = exp (-b)) :
    1 / a + 1 / b - 2 * (exp nu - 1) * ((1 + a) / a ^ 3 + (1 - b) / b ^ 3) < 0 := by
  have e1 := exp_gt_cubic ha
  have e2 := exp_neg_gt_cubic hb
  have : 1 / a + 1 / b - 2 * (exp nu - 1) * ((1 + a) / a ^ 3 + (1 - b) / b ^ 3) =
      1 / a + 1 / b - 2 * ((exp a - 1 - a) / a ^ 3 + (exp (-b) - 1 + b) / b ^ 3) := by
    rw [← h1, ← h2]; field_simp; ring
  rw [this]
  have h3 : 1 / (2 * a) + 1 / 6 < (exp a - 1 - a) / a ^ 3 := by
    rw [lt_div_iff₀ (by positivity)]; field_simp; nlinarith
  have h4 : 1 / (2 * b) - 1 / 6 < (exp (-b) - 1 + b) / b ^ 3 := by
    rw [lt_div_iff₀ (by positivity)]; field_simp; nlinarith
  have h5 : 1 / a = 2 * (1 / (2 * a)) := by field_simp
  have h6 : 1 / b = 2 * (1 / (2 * b)) := by field_simp
  rw [h5, h6]; linarith

/-- the angle integral after the substitution: `u² = U² sin² φ / (1 - U² cos² φ)` increases in `U`.
-/
theorem u_sq_mono {s X Y : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hX : 0 ≤ X) (hXY : X < Y) (hY : Y < 1) :
    X * s / (1 - X * (1 - s)) ≤ Y * s / (1 - Y * (1 - s)) := by
  obtain ⟨h0, h1⟩ := hs
  have a1 : 0 < 1 - X * (1 - s) := by nlinarith
  have a2 : 0 < 1 - Y * (1 - s) := by nlinarith
  rw [div_le_div_iff₀ a1 a2]; nlinarith

end Angle

section Counting

open MeasureTheory Set

/-- **Riesz mean from a counting bound (finite dimension).**  `B` is a symmetric form on `ℝ^M`; for
every `t > 0` every subspace on which `B < -t` has dimension at most `n t`.  Then
`-tr B ≤ ∫ n`. -/
theorem neg_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (n : ℝ → ℕ) (hn : IntegrableOn (fun t => (n t : ℝ)) (Ioi 0))
    (h : ∀ t : ℝ, 0 < t → ∀ S : Submodule ℝ (EuclideanSpace ℝ ι),
      (∀ v ∈ S, v ≠ 0 → inner ℝ v (Matrix.toEuclideanLin B v) < -t * ‖v‖ ^ 2) →
      Module.finrank ℝ S ≤ n t) :
    -B.trace ≤ ∫ t in Ioi 0, (n t : ℝ) := by
  classical
  set μ := hB.eigenvalues
  have htr : B.trace = ∑ i, μ i := by simpa using hB.trace_eq_sum_eigenvalues
  have hcount (t : ℝ) (ht : 0 < t) : (Finset.univ.filter fun i => μ i < -t).card ≤ n t := by
    set F := Finset.univ.filter fun i => μ i < -t
    let e := hB.eigenvectorBasis
    have hli : LinearIndependent ℝ fun i : F => e i :=
      (e.orthonormal.comp _ Subtype.val_injective).linearIndependent
    have := finrank_span_eq_card hli
    rw [Fintype.card_coe] at this
    rw [← this]
    refine h t ht _ fun v hv hv0 => ?_
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    have hA (i : ι) : Matrix.toEuclideanLin B (e i) = μ i • e i := by
      have := hB.mulVec_eigenvectorBasis i
      ext j; exact congrFun this j
    have on : Orthonormal ℝ fun i : F => e i := e.orthonormal.comp _ Subtype.val_injective
    rw [map_sum]
    simp only [map_smul, hA, smul_smul]
    have e1 : inner ℝ (∑ i, c i • e i) (∑ i, (c i * μ i) • e i) = ∑ i : F, c i * (c i * μ i) := by
      have := on.inner_sum c (fun i => c i * μ i) Finset.univ
      simpa using this
    have e2 : ‖∑ i, c i • e i‖ ^ 2 = ∑ i : F, c i * c i := by
      rw [← real_inner_self_eq_norm_sq]
      have := on.inner_sum c c Finset.univ
      simpa using this
    rw [e1, e2, Finset.mul_sum]
    obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
      by_contra hc; push Not at hc; exact hv0 (by simp [hc])
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · have : μ i < -t := (Finset.mem_filter.1 i.2).2
      nlinarith [mul_self_nonneg (c i)]
    · have : μ i₀ < -t := (Finset.mem_filter.1 i₀.2).2
      nlinarith [mul_self_pos.2 hi₀]
  have hint (i : ι) : IntegrableOn (fun t : ℝ => if μ i < -t then (1 : ℝ) else 0) (Ioi 0) := by
    have : (fun t : ℝ => if μ i < -t then (1 : ℝ) else 0) = (Iio (-μ i)).indicator fun _ => 1 := by
      ext t; simp only [indicator, mem_Iio]; congr 1; simp; constructor <;> intro <;> linarith
    rw [this, ← integrable_indicator_iff measurableSet_Ioi, indicator_indicator,
      integrable_indicator_iff (measurableSet_Ioi.inter measurableSet_Iio)]
    rw [Ioi_inter_Iio]; simp
  have hval (i : ι) : -μ i ≤ ∫ t in Ioi (0:ℝ), if μ i < -t then (1 : ℝ) else 0 := by
    have : (fun t : ℝ => if μ i < -t then (1 : ℝ) else 0) = (Iio (-μ i)).indicator fun _ => 1 := by
      ext t; simp only [indicator, mem_Iio]; congr 1; simp; constructor <;> intro <;> linarith
    rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      Real.volume_real_Ioo, smul_eq_mul, mul_one, sub_zero]
    exact le_max_left _ _
  calc -B.trace = ∑ i, -μ i := by rw [htr, Finset.sum_neg_distrib]
    _ ≤ ∑ i, ∫ t in Ioi (0:ℝ), (if μ i < -t then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ => hval i
    _ = ∫ t in Ioi (0:ℝ), ∑ i, (if μ i < -t then (1 : ℝ) else 0) :=
        (integral_finsetSum _ fun i _ => hint i).symm
    _ ≤ _ := by
        refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => hint i) hn measurableSet_Ioi
          fun t ht => ?_
        rw [Finset.sum_boole]
        exact_mod_cast hcount t ht

end Counting

section Jacobi

open MeasureTheory Set Filter Topology intervalIntegral

/-- **Jacobi's identity across zeros, with the boundary term at the left end.**  `f a` need not
vanish, but `v a ≠ 0`. -/
theorem certificate_left {v v' p f f' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (p t * v t) t) (hf : ∀ t, HasDerivAt f (f' t) t)
    (cf' : Continuous f') (cp : Continuous p) (hS : {t | v t = 0}.Countable)
    (h0 : ∀ t, v t = 0 → f t = 0) (hnz : ∀ t, v t = 0 → v' t ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (va : v a ≠ 0) (fb : f b = 0) :
    -(f a ^ 2 * (v' a / v a)) ≤ ∫ t in a..b, (f' t ^ 2 + p t * f t ^ 2) := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have cv' : Continuous v' := continuous_iff_continuousAt.2 fun t => (hv' t).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  -- the quotient `f / v` has the limit `f'(z)/v'(z)` at a zero
  have hq (z : ℝ) (hz : v z = 0) : Tendsto (fun t => f t / v t) (𝓝[≠] z) (𝓝 (f' z / v' z)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 (hf z)
    have h2 := hasDerivAt_iff_tendsto_slope.1 (hv z)
    refine (h1.div h2 (hnz z hz)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t - z ≠ 0 := sub_ne_zero.2 ht
    simp only [slope_def_field, hz, h0 z hz, sub_zero, Pi.div_apply]
    field_simp
  let r : ℝ → ℝ := fun t => if v t = 0 then f' t / v' t else f t / v t
  have cr : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : v z = 0
    · rw [continuousAt_iff_punctured_nhds]
      have : r z = f' z / v' z := ite_eq_left hz
      rw [this]
      refine (hq z hz).congr' ?_
      have hd := (hv z).eventually_ne (c := 0) (hnz z hz)
      filter_upwards [hd] with t ht
      exact (ite_eq_right ht).symm
    · have : r =ᶠ[𝓝 z] fun t => f t / v t := by
        filter_upwards [cv.continuousAt.eventually_ne hz] with t ht using ite_eq_right ht
      exact ((cf.continuousAt.div cv.continuousAt hz)).congr this.symm
  have hr (t : ℝ) (ht : v t ≠ 0) : r t = f t / v t := ite_eq_right ht
  have hG : ∫ t in a..b, ((f' t ^ 2 + p t * f t ^ 2) - (f' t - r t * v' t) ^ 2) =
      f b * r b * v' b - f a * r a * v' a := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t => f t * r t * v' t) _ hab hS ((cf.mul cr).mul cv').continuousOn (fun t ht => ?_) ?_
    · have hvt : v t ≠ 0 := ht.2
      have e : (fun t => f t * r t * v' t) =ᶠ[𝓝 t] fun t => f t * (f t / v t) * v' t := by
        filter_upwards [cv.continuousAt.eventually_ne hvt] with x hx using by rw [hr x hx]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      refine (((hf t).mul ((hf t).div (hv t) hvt)).mul (hv' t)).congr_deriv ?_
      rw [hr t hvt]; simp only [Pi.div_apply, Pi.mul_apply]; field_simp; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [fb, hr a va] at hG
  have i1 : IntervalIntegrable (fun t => f' t ^ 2 + p t * f t ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => (f' t - r t * v' t) ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [integral_sub i1 i2] at hG
  have : 0 ≤ ∫ t in a..b, (f' t - r t * v' t) ^ 2 := integral_nonneg hab fun t _ => sq_nonneg _
  have e : f a * (f a / v a) * v' a = f a ^ 2 * (v' a / v a) := by ring
  rw [e] at hG
  linarith

end Jacobi

section Shooting

open Set Filter Topology

/-- **Shooting.**  `φ κ` is a family of functions with simple zeros, jointly continuous with its
derivative, positive at `0`; `φ 1` has no zero.  If `φ κ₀` has `n + 1` zeros in `(0,X)`, some `κ ≥
κ₀` has
a zero at `X` and `n` more zeros in `(0,X)`. -/
theorem shooting {φ φ' : ℝ → ℝ → ℝ} {κ₀ X : ℝ} (hκ₀ : κ₀ ≤ 1) (_hX : 0 < X)
    (hd : ∀ κ t, HasDerivAt (φ κ) (φ' κ t) t)
    (hc : Continuous fun p : ℝ × ℝ => φ p.1 p.2) (hc' : Continuous fun p : ℝ × ℝ => φ' p.1 p.2)
    (h0 : ∀ κ, 0 < φ κ 0) (hs : ∀ κ, κ₀ ≤ κ → κ ≤ 1 → ∀ t ∈ Ioc 0 X, φ κ t = 0 → φ' κ t ≠ 0)
    (h1 : ∀ t ∈ Ioc 0 X, φ 1 t ≠ 0) {n : ℕ}
    (hz : ∃ z : Fin (n + 1) → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo 0 X ∧ φ κ₀ (z i) = 0) :
    ∃ κ, κ₀ ≤ κ ∧ κ ≤ 1 ∧ φ κ X = 0 ∧
      ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo 0 X ∧ φ κ (z i) = 0 := by
  -- the set of parameters with `n + 1` zeros in `(0,X]`; it is closed
  let K : Set ℝ := {κ | κ ∈ Icc κ₀ 1 ∧ ∃ z : Fin (n + 1) → ℝ, StrictMono z ∧
    ∀ i, z i ∈ Ioc 0 X ∧ φ κ (z i) = 0}
  have hK0 : κ₀ ∈ K := by
    obtain ⟨z, h, hh⟩ := hz
    exact ⟨⟨le_rfl, hκ₀⟩, z, h, fun i => ⟨Ioo_subset_Ioc_self (hh i).1, (hh i).2⟩⟩
  have hKc : IsClosed K := by
    refine isClosed_of_closure_subset fun κ hκ => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hκ
    choose hu1 z hzm hzz using hu
    have hmem (m : ℕ) : z m ∈ Set.pi univ fun _ : Fin (n + 1) => Icc 0 X :=
      fun i _ => Ioc_subset_Icc_self (hzz m i).1
    obtain ⟨w, hw, ψ, hψ, hlw⟩ := (isCompact_univ_pi fun _ : Fin (n +
        1) => isCompact_Icc).tendsto_subseq hmem
    have hκI : κ ∈ Icc κ₀ 1 := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hu1)
    have hlu := hlim.comp hψ.tendsto_atTop
    have hli (i : Fin (n + 1)) : Tendsto (fun m => z (ψ m) i) atTop (𝓝 (w i)) :=
        (tendsto_pi_nhds.1 hlw) i
    have hw0 (i : Fin (n + 1)) : φ κ (w i) = 0 := by
      have a := (hc.tendsto (κ, w i)).comp (hlu.prodMk_nhds (hli i))
      refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun m => ?_)
      exact ((hzz (ψ m) i).2).symm
    have hwp (i : Fin (n + 1)) : w i ∈ Ioc 0 X := by
      have a := hw i (mem_univ _)
      refine ⟨lt_of_le_of_ne a.1 fun e => ?_, a.2⟩
      have := hw0 i; rw [← e] at this; exact (h0 κ).ne' this
    refine ⟨hκI, w, ?_, fun i => ⟨hwp i, hw0 i⟩⟩
    -- the limits stay distinct: otherwise a double zero
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    have le : w i.castSucc ≤ w i.succ :=
      le_of_tendsto_of_tendsto' (hli _) (hli _) fun m => (hzm (ψ m) i.castSucc_lt_succ).le
    refine lt_of_le_of_ne le fun e => hs κ hκI.1 hκI.2 _ (hwp i.castSucc) (hw0 _) ?_
    -- Rolle
    have hr (m : ℕ) : ∃ c ∈ Ioo (z (ψ m) i.castSucc) (z (ψ m) i.succ), φ' (u (ψ m)) c = 0 := by
      refine exists_hasDerivAt_eq_zero (hzm (ψ m) i.castSucc_lt_succ) ?_ ?_ fun x _ => hd _ x
      · exact fun x _ => (hd _ x).continuousAt.continuousWithinAt
      · rw [(hzz (ψ m) _).2, (hzz (ψ m) _).2]
    choose c hc1 hc2 using hr
    have hlc : Tendsto c atTop (𝓝 (w i.castSucc)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (hli _) (e ▸ hli i.succ) (fun m => (hc1 m).1.le)
        fun m => (hc1 m).2.le
    have a := (hc'.tendsto (κ, w i.castSucc)).comp (hlu.prodMk_nhds hlc)
    exact (tendsto_nhds_unique a (tendsto_const_nhds.congr fun m => (hc2 m).symm))
  have hKcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hKc fun κ h => h.1
  obtain ⟨κ, hκ, hmax⟩ := hKcomp.exists_isMaxOn ⟨κ₀, hK0⟩ continuousOn_id
  obtain ⟨hκI, z, hzm, hzz⟩ := hκ
  have hlt : κ < 1 := lt_of_le_of_ne hκI.2 fun e => by
    have := hzz 0; rw [e] at this; exact h1 _ this.1 this.2
  -- the last zero is at `X`: otherwise all zeros persist for a larger parameter
  have hlast : z (Fin.last n) = X := by
    by_contra hne
    have hin (i : Fin (n + 1)) : z i ∈ Ioo 0 X :=
      ⟨(hzz i).1.1, (hzm.monotone (Fin.le_last i)).trans_lt (lt_of_le_of_ne (hzz _).1.2 hne)⟩
    -- disjoint small intervals around the zeros with a sign change
    obtain ⟨δ, hδ, hδ1⟩ : ∃ δ > 0, ∀ i : Fin (n + 1), ∀ j, i < j → z i + δ < z j - δ := by
      have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : Fin (n + 1), ∀ j, i < j → z i + δ < z j - δ := by
        refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
        by_cases hij : i < j
        · have a : Tendsto (fun δ : ℝ => z j - δ - (z i + δ)) (𝓝[>] 0) (𝓝 (z j - 0 - (z i + 0))) :=
            (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
          have b : 0 < z j - 0 - (z i + 0) := by simpa using hzm hij
          filter_upwards [a.eventually (lt_mem_nhds b)] with δ h _ using by linarith
        · exact Eventually.of_forall fun δ h => absurd h hij
      obtain ⟨δ, h, h'⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨δ, h', h⟩
    have persist (i : Fin (n + 1)) : ∀ᶠ κ' in 𝓝 κ, ∃ t ∈ Ioo (z i - δ) (z i + δ), t ∈ Ioo 0 X ∧
        φ κ' t = 0 := by
      have hsi := hs κ hκI.1 hκI.2 _ (hzz i).1 (hzz i).2
      have nb : Ioo (z i - δ) (z i + δ) ∩ Ioo 0 X ∈ 𝓝 (z i) :=
        inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (hin i).1 (hin i).2)
      obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 nb
      have key : ∃ p ∈ Ioo a (z i), ∃ q ∈ Ioo (z i) b, φ κ p * φ κ q < 0 := by
        have sl := hasDerivAt_iff_tendsto_slope.1 (hd κ (z i))
        have pos : ∀ᶠ t in 𝓝[≠] z i, 0 < slope (φ κ) (z i) t * φ' κ (z i) := by
          have := sl.mul_const (φ' κ (z i))
          exact this.eventually (lt_mem_nhds (mul_self_pos.2 hsi))
        have l : ∀ᶠ t in 𝓝[<] z i, 0 < slope (φ κ) (z i) t * φ' κ (z i) :=
          pos.filter_mono (nhdsWithin_mono (z i) (show Iio
              (z i) ⊆ {z i}ᶜ from fun t ht => ne_of_lt (mem_Iio.1 ht)))
        have r : ∀ᶠ t in 𝓝[>] z i, 0 < slope (φ κ) (z i) t * φ' κ (z i) :=
          pos.filter_mono (nhdsWithin_mono (z i) (show Ioi
              (z i) ⊆ {z i}ᶜ from fun t ht => ne_of_gt (mem_Ioi.1 ht)))
        obtain ⟨p, hp1, hp2⟩ := (Eventually.and l (Ioo_mem_nhdsLT hab.1)).exists
        obtain ⟨q, hq1, hq2⟩ := (Eventually.and r (Ioo_mem_nhdsGT hab.2)).exists
        refine ⟨p, hp2, q, hq2, ?_⟩
        rw [slope_def_field, (hzz i).2, sub_zero] at hp1 hq1
        have p1 : p - z i < 0 := by linarith [hp2.2]
        have q1 : 0 < q - z i := by linarith [hq2.1]
        have e1 : φ κ p * φ' κ (z i) < 0 := by
          have : φ κ p * φ' κ (z i) = φ κ p / (p - z i) * φ' κ (z i) *
              (p - z i) := by have := p1.ne; field_simp
          rw [this]; exact mul_neg_of_pos_of_neg hp1 p1
        have e2 : 0 < φ κ q * φ' κ (z i) := by
          have : φ κ q * φ' κ (z i) = φ κ q / (q - z i) * φ' κ (z i) *
              (q - z i) := by have := q1.ne'; field_simp
          rw [this]; exact mul_pos hq1 q1
        have e3 := mul_neg_of_neg_of_pos e1 e2
        have e4 : φ κ p * φ' κ (z i) * (φ κ q * φ' κ (z i)) = φ κ p * φ κ q *
            φ' κ (z i) ^ 2 := by ring
        rw [e4] at e3
        exact neg_of_mul_neg_left e3 (sq_nonneg _)
      obtain ⟨p, hp, q, hq, hpq⟩ := key
      have cts : Continuous fun κ' => φ κ' p * φ κ' q :=
        (hc.comp (by fun_prop : Continuous fun κ' : ℝ => (κ', p))).mul
          (hc.comp (by fun_prop : Continuous fun κ' : ℝ => (κ', q)))
      filter_upwards [cts.continuousAt.eventually_lt_const hpq] with κ' hκ'
      have cφ : ContinuousOn (φ κ') (uIcc p q) := fun x _ =>
          (hd _ x).continuousAt.continuousWithinAt
      have hple : p ≤ q := by linarith [hp.2, hq.1]
      have : (0 : ℝ) ∈ φ κ' '' uIcc p q := by
        refine intermediate_value_uIcc cφ ?_
        rcases mul_neg_iff.1 hκ' with h | h
        · exact ⟨min_le_right _ _ |>.trans h.2.le, h.1.le.trans (le_max_left _ _)⟩
        · exact ⟨min_le_left _ _ |>.trans h.1.le, h.2.le.trans (le_max_right _ _)⟩
      obtain ⟨t, ht, ht0⟩ := this
      rw [uIcc_of_le hple] at ht
      have := hsub ⟨hp.1.trans_le ht.1, ht.2.trans_lt hq.2⟩
      exact ⟨t, this.1, this.2, ht0⟩
    have ev := (eventually_all.2 persist)
    have ev2 : ∀ᶠ κ' in 𝓝[>] κ, κ' < 1 := Ioo_mem_nhdsGT hlt |> fun h => by
      filter_upwards [h] with x hx using hx.2
    obtain ⟨κ', ⟨hh, h2⟩, h3⟩ := (((ev.filter_mono nhdsWithin_le_nhds).and ev2).and
        self_mem_nhdsWithin).exists
    choose z' hz1 hz2 hz3 using hh
    have : κ' ∈ K := ⟨⟨hκI.1.trans (le_of_lt h3), h2.le⟩, z', fun i j hij => by
      have := hδ1 i j hij; have := (hz1 i).2; have := (hz1 j).1; linarith,
      fun i => ⟨Ioo_subset_Ioc_self (hz2 i), hz3 i⟩⟩
    have := hmax this
    simp only [id, mem_ofPred_eq] at this
    exact absurd h3 (not_lt.2 this)
  refine ⟨κ, hκI.1, hκI.2, hlast ▸ (hzz (Fin.last n)).2, fun i => z i.castSucc,
    fun i j hij => hzm (Fin.castSucc_lt_castSucc_iff.2 hij), fun i => ⟨⟨(hzz _).1.1, ?_⟩,
        (hzz _).2⟩⟩
  rw [← hlast]; exact hzm (Fin.castSucc_lt_last i)

end Shooting

section IntegerPart

open MeasureTheory Set intervalIntegral

/-- The function `B₃`. -/
noncomputable def bern3 (x : ℝ) : ℝ :=
  Int.fract x ^ 3 - 3 / 2 * Int.fract x ^ 2 + 1 / 2 * Int.fract x

theorem continuous_bern2 : Continuous bern2 := by
  have : bern2 = (fun t : ℝ => t ^ 2 - t + 1 / 6) ∘ Int.fract := rfl
  rw [this]
  exact ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)

theorem continuous_bern3 : Continuous bern3 := by
  have : bern3 = (fun t : ℝ => t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t) ∘ Int.fract := rfl
  rw [this]
  exact ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)

theorem hasDerivAt_fract {x : ℝ} (hx : x ∉ range ((↑) : ℤ → ℝ)) : HasDerivAt Int.fract 1 x := by
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨_, h⟩
  have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have e : Int.fract =ᶠ[nhds x] fun t : ℝ => t - ⌊x⌋ := by
    filter_upwards [Ioo_mem_nhds h1 h2] with t ht
    rw [Int.fract, Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩]
  exact ((hasDerivAt_id x).sub_const _).congr_of_eventuallyEq e

/-- **Integration of the integer part.**  `U` is `C³` and strictly decreasing.  The integral of
`⌊U⌋` is
the integral of `U - 1/2`, two boundary terms with `B₂`, two with `B₃` and an absolutely convergent
remainder. -/
theorem integral_floor {a b : ℝ} (hab : a ≤ b) {U U₁ r r₁ k : ℝ → ℝ}
    (hU : ∀ x ∈ Icc a b, HasDerivAt U (U₁ x) x) (hneg : ∀ x ∈ Icc a b, U₁ x < 0)
    (_cU₁ : ContinuousOn U₁ (Icc a b))
    -- `r = 1/U'`, `k = r r'`
    (hr : ∀ x ∈ Icc a b, r x = 1 / U₁ x) (hr₁ : ∀ x ∈ Icc a b, HasDerivAt r (r₁ x) x)
    {k₁ : ℝ → ℝ} (hk : ∀ x ∈ Icc a b, k x = r x * r₁ x) (hk₁ : ∀ x ∈ Icc a b, HasDerivAt k (k₁ x) x)
    (cr₁ : ContinuousOn r₁ (Icc a b)) (ck₁ : ContinuousOn k₁ (Icc a b)) :
    ∫ x in a..b, (⌊U x⌋ : ℝ) = (∫ x in a..b, (U x - 1 / 2)) -
      (bern2 (U b) * r b - bern2 (U a) * r a) / 2 + (bern3 (U b) * k b - bern3 (U a) * k a) / 6 -
      1 / 6 * ∫ x in a..b, bern3 (U x) * k₁ x := by
  have cU : ContinuousOn U (Icc a b) := fun x hx => (hU x hx).continuousAt.continuousWithinAt
  have cr : ContinuousOn r (Icc a b) := fun x hx => (hr₁ x hx).continuousAt.continuousWithinAt
  have ck : ContinuousOn k (Icc a b) := fun x hx => (hk₁ x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn U (Icc a b) := strictAntiOn_of_deriv_neg
      (convex_Icc _ _) cU fun x hx => by
    rw [interior_Icc] at hx; rw [(hU x ⟨hx.1.le, hx.2.le⟩).deriv]; exact hneg x ⟨hx.1.le, hx.2.le⟩
  -- the exceptional set is countable
  have hS : (Icc a b ∩ U ⁻¹' range ((↑) : ℤ → ℝ)).Countable :=
    MapsTo.countable_of_injOn (f := U) (fun _ hx => hx.2) (hanti.injOn.mono inter_subset_left)
      (countable_range _)
  have b2 (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 - t + 1 / 6) (2 * x - 1) x := by
    simpa using ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).add_const (1 / 6 : ℝ)
  have b3 (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t) (3 * (x ^ 2 - x +
      1 / 6)) x := by
    refine (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (3 / 2))).add
      ((hasDerivAt_id x).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    norm_num; ring
  have fm : ContinuousOn (fun x => bern2 (U x) * r₁ x) (Icc a b) :=
      (continuous_bern2.comp_continuousOn cU).mul cr₁
  have i1 : IntervalIntegrable (fun x => Int.fract (U x)) volume a b := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_
        (Filter.Eventually.of_forall fun x => ?_)
    · rw [uIoc_of_le hab]
      exact (measurable_fract.comp_aemeasurable ((cU.mono Ioc_subset_Icc_self).aemeasurable
        measurableSet_Ioc)).aestronglyMeasurable
    · simp only [norm_one]
      rw [Real.norm_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have i2 : IntervalIntegrable (fun x => bern2 (U x) * r₁ x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact fm)
  have i3 : IntervalIntegrable (fun x => bern3 (U x) * k₁ x) volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; exact (continuous_bern3.comp_continuousOn cU).mul ck₁)
  have hfr (x : ℝ) (hx : x ∈ Ioo a b \ (Icc a b ∩ U ⁻¹' range ((↑) : ℤ → ℝ))) :
      HasDerivAt (fun x => Int.fract (U x)) (U₁ x) x := by
    have hI : x ∈ Icc a b := ⟨hx.1.1.le, hx.1.2.le⟩
    exact ((hasDerivAt_fract fun h => hx.2 ⟨hI, h⟩).comp x (hU x hI)).congr_deriv (one_mul _)
  -- first step
  have s1 : ∫ x in a..b, ((2 * Int.fract (U x) - 1) + bern2 (U x) * r₁ x) =
      bern2 (U b) * r b - bern2 (U a) * r a := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le (fun x => bern2 (U x) * r x) _ hab hS
      ((continuous_bern2.comp_continuousOn cU).mul cr) (fun x hx => ?_)
      (((i1.const_mul 2).sub intervalIntegrable_const).add i2)
    have hI : x ∈ Icc a b := ⟨hx.1.1.le, hx.1.2.le⟩
    refine (((b2 _).comp x (hfr x hx)).mul (hr₁ x hI)).congr_deriv ?_
    have := (hneg x hI).ne
    simp only [bern2, Function.comp_apply]; rw [hr x hI]; field_simp
  -- second step
  have s2 : ∫ x in a..b, (3 * (bern2 (U x) * r₁ x) + bern3 (U x) * k₁ x) =
      bern3 (U b) * k b - bern3 (U a) * k a := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le (fun x => bern3 (U x) * k x) _ hab hS
      ((continuous_bern3.comp_continuousOn cU).mul ck) (fun x hx => ?_) ((i2.const_mul 3).add i3)
    have hI : x ∈ Icc a b := ⟨hx.1.1.le, hx.1.2.le⟩
    refine (((b3 _).comp x (hfr x hx)).mul (hk₁ x hI)).congr_deriv ?_
    have := (hneg x hI).ne
    simp only [bern2, bern3, Function.comp_apply]; rw [hk x hI, hr x hI]; field_simp
  have iU : IntervalIntegrable U volume a b := ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le hab]; exact cU)
  have e : ∫ x in a..b, (⌊U x⌋ : ℝ) = (∫ x in a..b, U x) - ∫ x in a..b, Int.fract (U x) := by
    rw [← integral_sub iU i1]
    refine integral_congr fun x _ => ?_
    have := Int.self_sub_floor (U x); linarith
  rw [integral_add ((i1.const_mul 2).sub intervalIntegrable_const) i2,
    integral_sub (i1.const_mul 2) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at s1
  rw [integral_add (i2.const_mul 3) i3, intervalIntegral.integral_const_mul] at s2
  rw [e, integral_sub iU intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul] at *
  linarith

end IntegerPart

end NextOrder.Fourth.Gauss
