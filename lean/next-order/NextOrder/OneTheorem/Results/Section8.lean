module

public import NextOrder.OneTheorem.Nodes
public import NextOrder.OneTheorem.Results.TestSpace
public import NextOrder.OneTheorem.Results.Tail
public import NextOrder.OneTheorem.Results.Projection

/-!
# Section 8: Lemmas 11, 12, 13 from Lemmas 5, 6, 10

`n16_of_nodes`: `N10`, `N10w`, `N10g`, `N13`, `N14` imply `N16`.  The order of the choices is `R`;
the constants that do not depend on the test space; the test space; `h`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate Laplacian

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Section 8.**  Lemmas 5, 6 and 10 (and the interface of Lemma 1) imply Lemmas 11 to 13. -/
theorem n16_of_nodes (H10 : N10) (H10w : N10w) (H10g : N10g) (H13 : N13) (H14 : N14) : N16 := by
  classical
  intro d hd ρ hρ ε r₀ hε hr
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ1, p1, H10⟩ := H10 d hd ρ hρ ε r₀ hε hr
  obtain ⟨δ2, p2, H10w⟩ := H10w d hd ρ hρ ε r₀ hε hr
  obtain ⟨δ3, p3, H10g⟩ := H10g d hd ρ hρ ε r₀ hε hr
  obtain ⟨δ4, p4, H13⟩ := H13 d hd ρ hρ ε r₀ hε hr
  refine ⟨min (1 / 4) (min δ1 (min δ2 (min δ3 δ4))), by positivity, ?_⟩
  intro δ hδ hle A χ₀ x1 x2 x3 x4
  simp only [le_min_iff] at hle
  obtain ⟨l0, l1, l2, l3, l4⟩ := hle
  obtain ⟨A', H10⟩ := H10 δ hδ l1 A
  obtain ⟨b, b1, b2, b3⟩ := tail hd (ρ := ρ) hε hr hδ l0 A A'
  refine ⟨fun R => 2 * b R, by simpa using b2.const_mul 2, ?_⟩
  filter_upwards [eventually_ge_atTop r₀,
    b2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with R hRr hbR η hη
  have hR1 : 1 ≤ R := hr.trans hRr
  have hR0 : 0 < R := by linarith
  have hb0 := b1 R hR0
  have hρc : Continuous ρ := hρ.smooth.continuous
  have hχc : Continuous χ₀ := x1.continuous
  have hχR : tsupport χ₀ ⊆ BR d R := x2.trans (Metric.ball_subset_ball hR1)
  obtain ⟨c₁, C₁, hc₁, hC₁, hn⟩ := nz_bounds hd1 hρ.pos hρc hR0
  set be : ℝ := 1 - 1 / d - δ with hbe
  have hbe0 : 0 < be := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    rw [hbe]; linarith
  set a : ℝ := |A 0| + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [abs_nonneg (A 0)]
  have haA : A 0 ≤ a := by rw [ha]; linarith [le_abs_self (A 0)]
  set A₂ : ℝ := |A'| * (a ^ be * a ^ d) with hA₂
  have hA₂0 : 0 ≤ A₂ := by positivity
  set v := volume.real (BR d R) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  set X := √(∫ x in BR d R, χ₀ x ^ 2) with hX
  set A₁ : ℝ := C₁ * (A₂ * √v + X + 1) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  -- the constants that do not depend on the test space
  obtain ⟨g, lam, hlam, g1, g2, g3, H10g⟩ := H10g δ hδ l3 A R hR0
  obtain ⟨KK, AR, hKK, H13⟩ := H13 δ hδ l4 A R lam hR0 hlam
  obtain ⟨AW, H10w⟩ := H10w δ hδ l2 A R hR0
  set η' := min (η / 2) (b R / (4 * (√v + 1))) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  -- **the test space**
  obtain ⟨m, ψ, ε', q, hε', hq, hψ, hon, hsm⟩ := smallness hc₁ hC₁
    (nz_cont hρ.pos hρc).measurable hn (memB hχc) hKK AR hη'0
  refine ⟨m, ψ, A₁, hψ, ?_⟩
  obtain ⟨C, H10g⟩ := H10g m ψ A₁ hψ
  let lam₀ : ℝ → ℝ := fun s => if s = 0 then 1 else 0
  let a₀ : ℤ → ℝ := fun n => if n = 0 ∨ n = -1 then 1 else 0
  have w1 : ∀ s, 0 ≤ lam₀ s := fun s => by simp only [lam₀]; split_ifs <;> norm_num
  have w2 : Rapid lam₀ := fun n => ⟨1, fun s => by
    simp only [lam₀]; split_ifs with h0
    · simp [h0]
    · simp⟩
  have w3 : Summable a₀ := summable_of_ne_finset_zero (s := {0, -1}) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp only [a₀, ite_eq_right hn]
  have w4 : ∀ n : ℤ, ∀ s ∈ Icc (n : ℝ) (n + 1), lam₀ s ≤ a₀ n := fun n s hs => by
    simp only [lam₀, a₀]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · subst h1
      have h3 : n ≤ 0 := by exact_mod_cast hs.1
      have h4 : (0 : ℤ) ≤ n + 1 := by exact_mod_cast hs.2
      omega
    · norm_num
    · exact le_rfl
  have hle := detNhdsZero_le .whole ρ
  have hsm1 : ∀ᶠ h : ℝ in 𝓝[>] 0, v * (C * h) ^ 2 ≤ q ^ 2 := by
    have h1 : Tendsto (fun h : ℝ => v * (C * h) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun h : ℝ => v * (C * h) ^ 2).tendsto 0)
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (h1.eventually (gt_mem_nhds (by positivity : 0 < q ^ 2))).mono fun h hh => hh.le
  have hsm2 : ∀ᶠ h : ℝ in 𝓝[>] 0, |AW * ∑' n, a₀ n| * (h ^ (d - 1) * (m + 1)) ≤ (η / 2) ^ 2 := by
    have h1 : Tendsto (fun h : ℝ => |AW * ∑' n, a₀ n| * (h ^ (d - 1) * (m + 1))) (𝓝[>] 0)
        (𝓝 0) := by
      have := ((by fun_prop : Continuous fun h : ℝ =>
        |AW * ∑' n, a₀ n| * (h ^ (d - 1) * (m + 1))).tendsto 0)
      rw [zero_pow (by omega), zero_mul, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (h1.eventually (gt_mem_nhds (by positivity : 0 < (η / 2) ^ 2))).mono fun h hh => hh.le
  have hint : ∀ᶠ h : ℝ in detNhdsZero .whole ρ, Geom.whole.IntegerMass (mult (h ^ d)⁻¹ ρ) :=
    mem_inf_of_right (mem_principal_self _)
  -- **then `h`**
  filter_upwards [(H10 R m ψ A₁ hψ).filter_mono hle,
    (H10w m ψ A₁ lam₀ a₀ hψ w1 w2 w3 w4).filter_mono hle,
    H10g.filter_mono hle, (H13 m ψ A₁ ε' hψ hε').filter_mono hle, (b3 R hRr).filter_mono hle,
    (ball_in_Omega hd1 hρ R).filter_mono hle, hsm1.filter_mono hle, hsm2.filter_mono hle,
    hle self_mem_nhdsWithin, hint]
    with h k10 kw kg k13 kb kO ks1 ks2 (hh : 0 < h) kI ℓ f j F T
  have hℓ : 0 < ℓ := by linarith [T.side]
  have hcell : BR d R ⊆ centredCell d ℓ := ball_in_cell T hh kO
  have hfc : Continuous f := T.f_smooth.continuous
  have hfρ : ∀ x ∈ BR d R, nz d f x = nz d ρ x := fun x hx => by rw [nz, nz, (T.eq x (kO x hx)).1]
  have hhd : (0 : ℝ) < h ^ d := by positivity
  have hdd : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ]; congr 1; omega
  -- the number of particles
  obtain ⟨n, hn'⟩ := kI
  have hnρ : (n : ℝ) = (h ^ d)⁻¹ * ∫ x, ρ x := by
    have h2 : Continuous (mult (h ^ d)⁻¹ ρ) := continuous_const.mul hρc
    have h1 : ∫ x, mult (h ^ d)⁻¹ ρ x = n := by
      rw [integral_eq_lintegral_of_nonneg_ae (f := mult (h ^ d)⁻¹ ρ) (.of_forall fun x =>
        (mul_pos (inv_pos.2 hhd) (hρ.pos x)).le) h2.aestronglyMeasurable, hn']
      simp
    rw [← h1]; simp only [mult]; rw [integral_const_mul]
  -- from a potential of the ball `BB` to `Mix`
  have toMix : ∀ {c : Fin m → ℝ} {V' e φ θ}, Gd h ℓ f ψ c V' e φ θ →
      ∫ x in BR d R, V' x ^ 2 ≤ A₁ ^ 2 → Mix h ℓ f ψ A₁ c V' e φ θ := fun G s =>
    ⟨G, abs_coeff_le hψ hon hA₁0 G.smooth.continuous (fun x hx => G.eq x (hcell hx)) s⟩
  have apriori : ∀ (c : Fin m → ℝ) V' e φ θ, Gd h ℓ f ψ c V' e φ θ →
      ∫ x in BR d R, V' x ^ 2 ≤ A₁ ^ 2 →
      ∀ x ∈ BR d R, |rT h f φ θ x / h - nz d f x * V' x| ≤ A₂ := by
    intro c V' e φ θ G s x hx
    have h1 := (k10 ℓ f j F T c V' e φ θ (toMix G s) x (hcell hx)).1
    have h2 : rT h f φ θ x / h - nz d f x * V' x = (rT h f φ θ x - h * nz d f x * V' x) / h := by
      field_simp
    have hj := (T.pos x).2
    have h3 : 0 < Mt f j x := mul_pos (pow_pos hj d) (T.pos x).1
    have h4 : (j x ^ d)⁻¹ ≤ a ^ d := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      rw [inv_le_iff_one_le_mul₀ hj]
      have h5 := (T.j_comp x (hcell hx)).1
      have h6 : 1 ≤ jb x := by
        rw [jb]; exact Real.one_le_sqrt.2 (by nlinarith [norm_nonneg x])
      nlinarith
    rw [h2, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc _ ≤ A' * (h * Mt f j x ^ be * (j x ^ d)⁻¹) := h1
      _ ≤ |A'| * (h * a ^ be * a ^ d) := by
          gcongr
          · exact le_abs_self _
          · exact (T.upper x).trans haA
      _ = _ := by rw [hA₂]; ring
  obtain ⟨S1, S2, S3⟩ := H14 d hd h ℓ R A₁ A₂ f χ₀ m ψ hh hℓ hR0 hcell T.f_smooth
    (fun x => (T.pos x).1) T.f_per hψ hon x1 hχR apriori (fun x hx => by
      rw [hfρ x hx]
      have h1 := (hn x hx).2
      have h2 := nz_pos hd1 hρ.pos x
      rw [inv_le_iff_one_le_mul₀ h2] at h1
      have h3 : 0 ≤ A₂ * √v + X + 1 := by positivity
      calc A₂ * √v + X < 1 * (A₂ * √v + X + 1) := by linarith
        _ ≤ C₁ * nz d ρ x * (A₂ * √v + X + 1) := by gcongr
        _ = _ := by rw [hA₁]; ring)
  have solMix : ∀ {μ c V' e φ θ}, Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ → Mix h ℓ f ψ A₁ c V' e φ θ :=
    fun s => toMix s.toGd s.norm.le
  -- **Lemma 11**: the density errors of all solutions are small on `B_R`
  have small : ∀ {μ c V' e φ θ}, |μ| ≤ 1 → Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ →
      ∫ x in BR d R, (rT h f φ θ x / h - μ * χ₀ x) ^ 2 ≤ η' ^ 2 := by
    intro μ c V' e φ θ hμ s
    obtain ⟨u1, u2, u3⟩ := kg ℓ f j F T c V' e φ θ (solMix s)
    obtain ⟨N, hN⟩ := s.eig.exists_bound
    have sθ : ∀ x, Summable fun i => θ i * ‖φ i x‖ ^ 2 := fun x =>
      summable_of_ne_finset_zero (s := Finset.range N) fun i hi => by
        rw [s.occ.2.2 i (hN i (by simpa using hi)), zero_mul]
    let Y : Pos d → ℝ := fun x => h ^ (d - 1) * ∑' i, (θ i - g (e i / h)) * ‖φ i x‖ ^ 2
    have hY : ∀ x, Y x = (rT h f φ θ x + f x) / h -
        h ^ (d - 1) * ∑' i, g (e i / h) * ‖φ i x‖ ^ 2 := fun x => by
      simp only [Y, sub_mul]
      rw [(sθ x).tsum_sub (u1 x), rT, hdd]; field_simp; ring
    have hrTc := cont_rT s.eig s.occ hfc
    have hYc : Continuous Y := by
      rw [funext hY]; exact ((hrTc.add hfc).div_const h).sub (u2.const_mul _)
    have hV'c := s.smooth.continuous
    let r : Pos d → ℝ := fun x => rT h f φ θ x / h - μ * χ₀ x -
      (nz d ρ x * V' x - μ * χ₀ x + Y x)
    have hrc : Continuous r := ((hrTc.div_const h).sub (hχc.const_mul μ)).sub
      ((((nz_cont hρ.pos hρc).mul hV'c).sub (hχc.const_mul μ)).add hYc)
    refine hsm c μ (fun x => rT h f φ θ x / h - μ * χ₀ x) Y r hμ
      (memB ((hrTc.div_const h).sub (hχc.const_mul μ))) (memB hYc) (memB hrc) s.stat
      (fun x hx => ?_) ?_ (fun g' => ?_)
    · rw [← s.eq x (hcell hx)]; simp only [r]; ring
    · have h1 : ∀ x ∈ BR d R, r x ^ 2 ≤ (C * h) ^ 2 := fun x hx => by
        have h2 : r x =
            (h ^ d * ∑' i, g (e i / h) * ‖φ i x‖ ^ 2 - f x - h * nz d f x * V' x) / h := by
          simp only [r]; rw [hY, hfρ x hx, hdd]; field_simp; ring
        have h3 := u3 x hx
        have h4 : |r x| ≤ C * h := by
          rw [h2, abs_div, abs_of_pos hh, div_le_iff₀ hh]
          exact h3.trans_eq (by ring)
        exact sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
      calc ∫ x in BR d R, r x ^ 2 ≤ ∫ _x in BR d R, (C * h) ^ 2 :=
            setIntegral_mono_on (intB (hrc.pow 2)) (integrable_const _) measurableSet_ball h1
        _ = v * (C * h) ^ 2 := by simp [hv]
        _ ≤ _ := ks1
    · refine k13 ℓ f j F T c V' e φ θ (solMix s) (fun i => θ i - g (e i / h)) (fun i => ?_) g'
      rcases lt_trichotomy (e i) 0 with h1 | h1 | h1
      · rw [s.occ.2.1 i h1]; exact g1 _ (div_neg_of_neg_of_pos h1 hh)
      · rw [h1, zero_div]; exact g3 _ (s.occ.1 i)
      · rw [s.occ.2.2 i h1, zero_sub, abs_neg]; exact g2 _ (div_pos h1 hh)
  -- **Lemma 12**: the number of particles
  have number : ∀ {μ c V' e φ θ}, |μ| ≤ 1 → Sol h ℓ R A₁ f χ₀ ψ μ c V' e φ θ →
      |(h ^ d * ∑' i, θ i - ∫ x, ρ x) / h - μ| ≤ 5 / 4 * b R := by
    intro μ c V' e φ θ hμ s
    have hrTc := cont_rT (h := h) s.eig s.occ hfc
    have h1 := integral_rT (h := h) s.eig s.occ hℓ hfc T.f_per
    rw [T.mass] at h1
    have h2 : ∫ x in centredCell d ℓ, rT h f φ θ x =
        (∫ x in BR d R, rT h f φ θ x) + ∫ x in centredCell d ℓ \ BR d R, rT h f φ θ x := by
      have h3 := setIntegral_sdiff (μ := volume) (f := rT h f φ θ) measurableSet_ball
        (intCell hrTc) hcell
      rw [h3]; ring
    have h4 : ∫ x in BR d R, χ₀ x = 1 := by
      rw [← x4]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hχR h)
    have hec : Continuous fun x => rT h f φ θ x / h - μ * χ₀ x :=
      (hrTc.div_const h).sub (hχc.const_mul μ)
    have i1 : IntegrableOn (fun x => rT h f φ θ x / h) (BR d R) := intB (hrTc.div_const h)
    have i2 : IntegrableOn (fun x => μ * χ₀ x) (BR d R) := intB (hχc.const_mul μ)
    have h5 : ∫ x in BR d R, (rT h f φ θ x / h - μ * χ₀ x) =
        (∫ x in BR d R, rT h f φ θ x) / h - μ := by
      rw [integral_sub i1 i2, integral_div, integral_const_mul, h4, mul_one]
    have h6 : |∫ x in BR d R, (rT h f φ θ x / h - μ * χ₀ x)| ≤ 1 / 4 * b R := by
      refine (abs_integral_le hec hη'0.le (small hμ s)).trans ?_
      calc √v * η' ≤ √v * (b R / (4 * (√v + 1))) := by gcongr; exact min_le_right _ _
        _ = √v / (√v + 1) * (1 / 4 * b R) := by field_simp
        _ ≤ 1 * (1 / 4 * b R) := by
            gcongr
            exact (div_le_one (by positivity)).2 (by linarith)
        _ = _ := one_mul _
    have h7 : |(∫ x in centredCell d ℓ \ BR d R, rT h f φ θ x) / h| ≤ b R := by
      rw [← integral_div]
      refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on ?_ ?_ ?_ ?_).trans
        (kb ℓ f j F T))
      · exact ((intCell (hrTc.div_const h)).mono_set sdiff_subset).norm
      · have hjc : Continuous j := T.j_smooth.continuous
        have hMc : Continuous (Mt f j) := (hjc.pow d).mul hfc
        refine (intCell (F := fun x => |A'| * (Mt f j x ^ (1 - 1 / d - δ : ℝ) * (j x ^ d)⁻¹))
          ?_).mono_set sdiff_subset
        exact continuous_const.mul ((hMc.rpow_const fun x => .inl
          (mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1).ne').mul
            ((hjc.pow d).inv₀ fun x => (pow_pos (T.pos x).2 d).ne'))
      · exact (isTiling_centredCell (d := d) hℓ).measurableSet.diff measurableSet_ball
      · rintro x ⟨hx, hxR⟩
        have h8 := (k10 ℓ f j F T c V' e φ θ (solMix s) x hx).1
        have h9 : V' x = 0 := by
          rw [s.eq x hx]
          exact Finset.sum_eq_zero fun i _ => by
            rw [image_eq_zero_of_notMem_tsupport fun h => hxR (hψ.2 i h), mul_zero]
        rw [h9, mul_zero, sub_zero] at h8
        have h10 : 0 < Mt f j x := mul_pos (pow_pos (T.pos x).2 d) (T.pos x).1
        have h11 := (T.pos x).2
        rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
        calc _ ≤ A' * (h * Mt f j x ^ be * (j x ^ d)⁻¹) := h8
          _ ≤ |A'| * (h * Mt f j x ^ be * (j x ^ d)⁻¹) := by gcongr; exact le_abs_self _
          _ = _ := by rw [hbe]; ring
    have h12 : (h ^ d * ∑' i, θ i - ∫ x, ρ x) / h - μ =
        (∫ x in BR d R, (rT h f φ θ x / h - μ * χ₀ x)) +
          (∫ x in centredCell d ℓ \ BR d R, rT h f φ θ x) / h := by
      rw [h5, ← h1, h2]; ring
    rw [h12]
    exact (abs_add_le _ _).trans (by linarith)
  have hsign : ∀ t : ℝ, (h ^ d * t - ∫ x, ρ x) / h = h ^ d / h * (t - n) := fun t => by
    rw [hnρ]; field_simp
  have hq0 : 0 < h ^ d / h := by positivity
  obtain ⟨clp, clm⟩ := S3 n
  obtain ⟨μ, hμ, ⟨hμ1, c, V', e, φ, θ, s, hs⟩, ⟨-, c₂, V₂, e₂, φ₂, θ₂, s₂, hs₂⟩⟩ :=
    isPreconnected_closed_iff.1 (isPreconnected_Icc (a := -(2 * b R)) (b := 2 * b R)) _ _ clp clm
      (fun μ hμ => by
        have h1 : |μ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hμ.1, hμ.2]
        obtain ⟨c, V', e, φ, θ, s⟩ := S1 μ h1
        rcases le_total (n : ℝ) (∑' i, θ i) with h2 | h2
        · exact .inl ⟨h1, c, V', e, φ, θ, s, h2⟩
        · exact .inr ⟨h1, c, V', e, φ, θ, s, h2⟩)
      (by
        have h1 : |2 * b R| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
        obtain ⟨c, V', e, φ, θ, s⟩ := S1 _ h1
        have h2 := (abs_le.1 (number h1 s)).1
        rw [hsign] at h2
        have h3 : 0 < h ^ d / h * (∑' i, θ i - n) := by linarith
        exact ⟨2 * b R, ⟨by linarith, le_rfl⟩, h1, c, V', e, φ, θ, s,
          by linarith [(pos_iff_pos_of_mul_pos h3).1 hq0]⟩)
      (by
        have h1 : |-(2 * b R)| ≤ 1 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
        obtain ⟨c, V', e, φ, θ, s⟩ := S1 _ h1
        have h2 := (abs_le.1 (number h1 s)).2
        rw [hsign] at h2
        have h3 : 0 < h ^ d / h * (n - ∑' i, θ i) := by linarith
        exact ⟨-(2 * b R), ⟨le_rfl, by linarith⟩, h1, c, V', e, φ, θ, s,
          by linarith [(pos_iff_pos_of_mul_pos h3).1 hq0]⟩)
  obtain ⟨c, V', e, φ, θ, s, hs⟩ := S2 μ hμ1 _ _ _ _ _ _ _ _ _ _ s₂ s n ⟨hs₂, hs⟩
  -- **Lemma 13**: the projection
  obtain ⟨θ', S, Z, s', o1, o2, o3, o4, o5, o6⟩ := exists_rounding s hh hfc hχc hψ hs
  refine ⟨c, μ, V', e, φ, S, ⟨(solMix s').bd, s'.smooth, s'.per, s'.eq, s'.eig, o2, o3⟩,
    abs_le.2 hμ, by rw [o1, hnρ], ?_⟩
  have hsq := s'.eig.cont_sq
  have hrPc : Continuous (rP h f φ S) := by unfold rP; fun_prop
  have hrTc := cont_rT (h := h) s'.eig s'.occ hfc
  let E : Pos d → ℝ := fun x => h ^ (d - 1) * ∑ i ∈ Z, ‖φ i x‖ ^ 2
  have hEc : Continuous E := by simp only [E]; fun_prop
  have hE0 : ∀ x, 0 ≤ E x := fun x => by simp only [E]; positivity
  have hEW : ∀ x ∈ BR d R, E x ≤ |AW * ∑' n, a₀ n| := fun x hx => by
    refine le_trans ?_ ((kw ℓ f j F T c V' e φ θ' (solMix s') x hx).trans (le_abs_self _))
    simp only [E]
    gcongr
    obtain ⟨N, hN⟩ := s'.eig.exists_bound
    have hsum : Summable fun i => lam₀ (e i / h) * ‖φ i x‖ ^ 2 :=
      summable_of_ne_finset_zero (s := Finset.range N) fun i hi => by
        have h1 := div_pos (hN i (by simpa using hi)) hh
        simp only [lam₀, ite_eq_right h1.ne', zero_mul]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (hsum.sum_le_tsum Z fun i _ => mul_nonneg (w1 _) (by positivity))
    simp [lam₀, o5 i hi]
  have hE2 : ∫ x in BR d R, E x ^ 2 ≤ (η / 2) ^ 2 := by
    have h1 : ∫ x in BR d R, E x ≤ h ^ (d - 1) * (m + 1) := by
      have h2 : ∫ x in BR d R, E x ≤ ∫ x in centredCell d ℓ, E x :=
        setIntegral_mono_set (intCell hEc) (.of_forall hE0) (.of_forall fun x hx => hcell hx)
      have h3 : ∫ x in centredCell d ℓ, E x = h ^ (d - 1) * Z.card := by
        have hi : ∀ i, Integrable (fun x => ‖φ i x‖ ^ 2) (volume.restrict (centredCell d ℓ)) :=
          fun i => intCell (hsq i)
        simp only [E]
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
        simp_rw [s'.eig.integral_sq' hℓ]
        simp
      rw [h3] at h2
      refine h2.trans ?_
      gcongr
      exact_mod_cast o4
    calc ∫ x in BR d R, E x ^ 2 ≤ ∫ x in BR d R, |AW * ∑' n, a₀ n| * E x :=
          setIntegral_mono_on (intB (hEc.pow 2)) (intB (hEc.const_mul _)) measurableSet_ball
            fun x hx => by rw [sq]; exact mul_le_mul_of_nonneg_right (hEW x hx) (hE0 x)
      _ = |AW * ∑' n, a₀ n| * ∫ x in BR d R, E x := integral_const_mul _ _
      _ ≤ |AW * ∑' n, a₀ n| * (h ^ (d - 1) * (m + 1)) := by gcongr
      _ ≤ _ := ks2
  have hG : Continuous fun x => rT h f φ θ' x / h - μ * χ₀ x :=
    (hrTc.div_const h).sub (hχc.const_mul μ)
  have h1 : ∀ x ∈ BR d R, (rP h f φ S x / h - μ * χ₀ x) ^ 2 ≤
      2 * (rT h f φ θ' x / h - μ * χ₀ x) ^ 2 + 2 * E x ^ 2 := fun x _ => by
    have h2 : |(rP h f φ S x - rT h f φ θ' x) / h| ≤ E x := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
      refine (o6 x).trans_eq ?_
      simp only [E]; rw [hdd]; ring
    have h3 : ((rP h f φ S x - rT h f φ θ' x) / h) ^ 2 ≤ E x ^ 2 :=
      sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h4 : rP h f φ S x / h - μ * χ₀ x = (rT h f φ θ' x / h - μ * χ₀ x) +
        (rP h f φ S x - rT h f φ θ' x) / h := by field_simp; ring
    rw [h4]
    nlinarith [sq_nonneg ((rT h f φ θ' x / h - μ * χ₀ x) - (rP h f φ S x - rT h f φ θ' x) / h)]
  have i3 : IntegrableOn (fun x => 2 * (rT h f φ θ' x / h - μ * χ₀ x) ^ 2) (BR d R) :=
    intB ((hG.pow 2).const_mul 2)
  have i4 : IntegrableOn (fun x => 2 * E x ^ 2) (BR d R) := intB ((hEc.pow 2).const_mul 2)
  calc ∫ x in BR d R, (rP h f φ S x / h - μ * χ₀ x) ^ 2
      ≤ ∫ x in BR d R, (2 * (rT h f φ θ' x / h - μ * χ₀ x) ^ 2 + 2 * E x ^ 2) :=
        setIntegral_mono_on (intB (((hrPc.div_const h).sub (hχc.const_mul μ)).pow 2)) (i3.add i4)
          measurableSet_ball h1
    _ = 2 * (∫ x in BR d R, (rT h f φ θ' x / h - μ * χ₀ x) ^ 2) + 2 * ∫ x in BR d R, E x ^ 2 := by
        rw [integral_add i3 i4, integral_const_mul, integral_const_mul]
    _ ≤ 2 * (η / 2) ^ 2 + 2 * (η / 2) ^ 2 := by
        have h5 := small hμ1 s'
        have h6 : η' ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ hη'0.le (min_le_left _ _) 2
        gcongr
        exact h5.trans h6
    _ = η ^ 2 := by ring

end NextOrder.OneTheorem.Upper
