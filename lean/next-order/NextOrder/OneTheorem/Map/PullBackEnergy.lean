module

public import NextOrder.OneTheorem.Map.PullBack

/-!
# Pull-back of orbitals to `ℝ^d`: the energy (Lemma 2)

`n7 : N7`.  Source: `notes/onetheorem/PROOF.md`, Section 5.2.

On `{M_ρ > M₀}` the map `F` is the identity and `f = ρ`, so the orbitals are the functions `v_i`
themselves.  On `{M_ρ ≤ M₀}` the bounds `F_out`, `F_deriv` hold (`E4.out_bounds`: they are given for
`M_ρ < M₀`, and a point with `M_ρ = M₀` is a limit of such points on its ray), and the energy
density is at most `C (h² + M₀^{2/d}) M_ρ^{1-2δ} ⟨x⟩^{-d-2}` (`E4.kin_out`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace ComplexConjugate

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

namespace E4

/-- For small `h` the closed ball of radius `R` lies in the interior of `Ω`. -/
theorem ball_in_interior (hd : 1 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (R : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : Pos d, ‖x‖ ≤ R → M0 d h < Mr ρ x := by
  rcases (Metric.closedBall (0 : Pos d) R).eq_empty_or_nonempty with h0 | h0
  · exact .of_forall fun h x hx => by
      have : x ∈ Metric.closedBall (0 : Pos d) R := mem_closedBall_zero_iff.2 hx
      rw [h0] at this; exact this.elim
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : Pos d) R).exists_isMinOn h0
    (cont_Mr hρ.smooth.continuous).continuousOn
  filter_upwards [(M0_tendsto hd).eventually (gt_mem_nhds (E1.Mr_pos hρ x₀))] with h h2 x hx
  exact h2.trans_le (hx₀ (mem_closedBall_zero_iff.2 hx))

/-- A point with `M_ρ = M₀` is a limit of points with `M_ρ < M₀`. -/
theorem mem_closure_out {ρ : Pos d → ℝ} (hρ : ClassD ρ) {ε r₀ : ℝ} (hε : 0 < ε) (hr : 1 ≤ r₀)
    (hdec : ∀ x, r₀ ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε) * ρ x) {m : ℝ}
    (hb : ∀ x : Pos d, ‖x‖ ≤ r₀ → m < Mr ρ x) {x : Pos d} (hx : Mr ρ x ≤ m) :
    x ∈ closure {x | Mr ρ x < m} := by
  have hx0 : r₀ ≤ ‖x‖ := by
    by_contra h
    exact absurd (hb x (not_le.1 h).le) (not_lt.2 hx)
  have h1 : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  refine (Mr_ray hρ hε hr hdec hx0 ht.le).trans_lt ?_
  have h2 := E1.Mr_pos hρ x
  have h3 : t ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht (by linarith)
  nlinarith

/-- `F_out` and `F_deriv` hold on `{M_ρ ≤ M₀}`. -/
theorem out_bounds {ρ : Pos d → ℝ} (hρ : ClassD ρ) {ε r₀ ε' r' δ h ℓ : ℝ} {A : ℕ → ℝ}
    {f j : Pos d → ℝ} {F : Pos d → Pos d} (T : Torus ρ ε r₀ δ A h ℓ f j F) (hε : 0 < ε')
    (hr : 1 ≤ r') (hdec : ∀ x, r' ≤ ‖x‖ → fderiv ℝ ρ x x ≤ -(d + ε') * ρ x)
    (hb : ∀ x : Pos d, ‖x‖ ≤ r' → M0 d h < Mr ρ x) {x : Pos d} (hx : Mr ρ x ≤ M0 d h) :
    Mt f j (F x) ≤ A 0 * M0 d h ∧
      ‖fderiv ℝ F x‖ * jb x ≤ A 0 * Mr ρ x ^ (-δ) * j (F x) := by
  have hF := T.F_diff.continuous
  have hj := T.j_smooth.continuous
  have hf := T.f_smooth.continuous
  have hM := cont_Mr hρ.smooth.continuous
  have c1 : Continuous fun x => Mt f j (F x) := ((hj.pow d).mul hf).comp hF
  have c2 : Continuous fun x : Pos d => ‖fderiv ℝ F x‖ * jb x :=
    (T.F_diff.continuous_fderiv one_ne_zero).norm.mul (by unfold jb; fun_prop)
  have c3 : Continuous fun x => A 0 * Mr ρ x ^ (-δ) * j (F x) :=
    (continuous_const.mul (hM.rpow_const fun x => .inl (E1.Mr_pos hρ x).ne')).mul (hj.comp hF)
  have h1 : closure {x | Mr ρ x < M0 d h} ⊆ {x | Mt f j (F x) ≤ A 0 * M0 d h ∧
      ‖fderiv ℝ F x‖ * jb x ≤ A 0 * Mr ρ x ^ (-δ) * j (F x)} :=
    closure_minimal (fun x hx => ⟨T.F_out x hx, T.F_deriv x hx⟩)
      ((isClosed_le c1 continuous_const).inter (isClosed_le c2 c3))
  exact h1 (mem_closure_out hρ hε hr hdec hb hx)

/-- **The energy density outside `Ω`.** -/
theorem kin_out {ρ : Pos d → ℝ} (hρ : ClassD ρ) (hd : 1 ≤ d) {ε r₀ δ h ℓ A₁ C : ℝ} {A : ℕ → ℝ}
    {f j : Pos d → ℝ} {F : Pos d → Pos d} (T : Torus ρ ε r₀ δ A h ℓ f j F) (hh : 0 < h)
    {n : ℕ} {v : Fin n → Pos d → ℂ} (O : Orb h ℓ f A₁ n v) {x : Pos d}
    (h1 : Mt f j (F x) ≤ A 0 * M0 d h)
    (h2 : ‖fderiv ℝ F x‖ * jb x ≤ A 0 * Mr ρ x ^ (-δ) * j (F x))
    (h3 : jb x * ‖fderiv ℝ ρ x‖ ≤ C * Mr ρ x ^ (-δ) * ρ x) :
    h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (orb ρ f F (v i)) x (eb a)‖ ^ 2 ≤
      d * (C ^ 2 / 4 + |A₁| * A 0 ^ 2 * (|A 0| / L0 d) ^ (2 / d : ℝ)) *
        (h ^ 2 + M0 d h ^ (2 / d : ℝ)) * (Mr ρ x ^ (1 - 2 * δ) * jb x ^ (-(d + 2 : ℕ) : ℝ)) := by
  have hr := hρ.pos x
  have hJ := jb_pos x
  have hM := E1.Mr_pos hρ x
  have hm0 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  obtain ⟨hfy, hjy⟩ := T.pos (F x)
  have hL : 0 < L0 d := Sphere.L0_pos d
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set y := F x with hy
  set m := Mr ρ x ^ (-δ) with hm
  have hm1 : 0 < m := Real.rpow_pos_of_pos hM _
  set D := ‖fderiv ℝ F x‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  set a := |A 0| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  -- the last factor
  have e1 : Mr ρ x ^ (1 - 2 * δ) * jb x ^ (-(d + 2 : ℕ) : ℝ) = m ^ 2 * ρ x / jb x ^ 2 := by
    have a1 : Mr ρ x ^ (1 - 2 * δ) = m ^ 2 * (jb x ^ d * ρ x) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, ← Mr, ← Real.rpow_add_one hM.ne']
      congr 1; push_cast; ring
    rw [a1, Real.rpow_neg hJ.le, Real.rpow_natCast, pow_add]
    field_simp
  -- the term with `∇ρ`
  have s1 : ‖fderiv ℝ ρ x‖ ^ 2 / (4 * ρ x) ≤ C ^ 2 / 4 * (m ^ 2 * ρ x / jb x ^ 2) := by
    have a1 : ‖fderiv ℝ ρ x‖ ≤ C * m * ρ x / jb x := by
      rw [le_div_iff₀ hJ, mul_comm]; exact h3
    calc _ ≤ (C * m * ρ x / jb x) ^ 2 / (4 * ρ x) := by gcongr
      _ = _ := by field_simp
  -- the potential at `F x`
  have s2 : (f y / L0 d) ^ (2 / d : ℝ) ≤
      (a / L0 d) ^ (2 / d : ℝ) * M0 d h ^ (2 / d : ℝ) / j y ^ 2 := by
    have a1 : f y / L0 d = Mt f j y / L0 d / j y ^ d := by
      rw [Mt]; field_simp
    have a2 : (j y ^ d) ^ (2 / d : ℝ) = j y ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hjy.le, mul_div_cancel₀ _ hd0]
      exact_mod_cast Real.rpow_natCast (j y) 2
    have a3 : 0 < Mt f j y := mul_pos (pow_pos hjy d) hfy
    rw [a1, Real.div_rpow (by positivity) (by positivity), a2, ← Real.mul_rpow (by positivity)
      hm0.le]
    gcongr
    rw [div_mul_eq_mul_div]
    gcongr
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hm0.le)
  have s3 : D ^ 2 ≤ A 0 ^ 2 * (m ^ 2 * j y ^ 2 / jb x ^ 2) := by
    have a1 : D ≤ A 0 * m * j y / jb x := by rw [le_div_iff₀ hJ]; exact h2
    refine (pow_le_pow_left₀ hD0 a1 2).trans_eq ?_
    field_simp
  -- the term with `∇v_i`
  have s4 : ρ x / f y * D ^ 2 * (h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (v i) y (eb a)‖ ^ 2) ≤
      |A₁| * A 0 ^ 2 * (a / L0 d) ^ (2 / d : ℝ) * M0 d h ^ (2 / d : ℝ) *
        (m ^ 2 * ρ x / jb x ^ 2) := by
    have a1 : h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (v i) y (eb a)‖ ^ 2 ≤
        |A₁| * f y * ((a / L0 d) ^ (2 / d : ℝ) * M0 d h ^ (2 / d : ℝ) / j y ^ 2) := by
      refine (O.kin y).trans (mul_le_mul ?_ s2 (by positivity) (by positivity))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hfy.le
    calc _ ≤ ρ x / f y * (A 0 ^ 2 * (m ^ 2 * j y ^ 2 / jb x ^ 2)) *
          (|A₁| * f y * ((a / L0 d) ^ (2 / d : ℝ) * M0 d h ^ (2 / d : ℝ) / j y ^ 2)) := by
          gcongr
      _ = _ := by field_simp
  have hs : ContDiff ℝ 1 ρ := hρ.smooth.of_le (by exact_mod_cast le_top)
  have hfs : ContDiff ℝ 1 f := T.f_smooth.of_le (by exact_mod_cast le_top)
  refine (kin_orb_le hs hfs T.F_diff hρ.pos (fun x => (T.pos x).1) hh O.smooth O.dens x).trans ?_
  rw [e1, mul_assoc (d : ℝ), mul_assoc (d : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set q := m ^ 2 * ρ x / jb x ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  set w := |A₁| * A 0 ^ 2 * (a / L0 d) ^ (2 / d : ℝ) with hw
  have hw0 : 0 ≤ w := by positivity
  have hMd : 0 ≤ M0 d h ^ (2 / d : ℝ) := by positivity
  calc _ ≤ h ^ 2 * (C ^ 2 / 4 * q) + w * M0 d h ^ (2 / d : ℝ) * q :=
        add_le_add (mul_le_mul_of_nonneg_left s1 (sq_nonneg h)) s4
    _ ≤ h ^ 2 * (C ^ 2 / 4 * q) + w * M0 d h ^ (2 / d : ℝ) * q +
          (h ^ 2 * w * q + M0 d h ^ (2 / d : ℝ) * (C ^ 2 / 4) * q) :=
        le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- In the interior of `Ω` the orbitals are the functions `v_i`. -/
theorem fderiv_orb_in {ρ : Pos d → ℝ} (hρ : ClassD ρ) {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ}
    {f j : Pos d → ℝ} {F : Pos d → Pos d} (T : Torus ρ ε r₀ δ A h ℓ f j F) (v : Pos d → ℂ)
    {x : Pos d} (hx : M0 d h < Mr ρ x) : fderiv ℝ (orb ρ f F v) x = fderiv ℝ v x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_lt continuous_const (cont_Mr hρ.smooth.continuous)).mem_nhds hx] with z hz
  have hz' : M0 d h ≤ Mr ρ z := le_of_lt hz
  rw [orb, T.F_in z hz', (T.eq z hz').1, div_self (hρ.pos z).ne', Real.sqrt_one, Complex.ofReal_one,
    one_mul]

/-- The powers of `h`: `M₀^{2/d} M₀^{1-2δ} ≤ h^{2+1/(d+1)} h^{1/(2(d+1))}` for `δ ≤ 1/(8d)`. -/
theorem powers (hd : 1 ≤ d) {δ h : ℝ} (hδ : δ ≤ 1 / (8 * d)) (hh : 0 < h) (hh1 : h ≤ 1) :
    (h ^ 2 + M0 d h ^ (2 / d : ℝ)) * M0 d h ^ (1 - 2 * δ) ≤
      2 * (h ^ (2 + 1 / (d + 1) : ℝ) * h ^ (1 / (2 * (d + 1)) : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hm0 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  have e1 : M0 d h ^ (2 / d : ℝ) = h ^ (4 / (d + 1) : ℝ) := by
    rw [M0, ← Real.rpow_mul hh.le]; congr 1; field_simp; ring
  have e2 : M0 d h ^ (1 - 2 * δ) = h ^ (2 * d / (d + 1) * (1 - 2 * δ) : ℝ) := by
    rw [M0, ← Real.rpow_mul hh.le]
  have h1 : h ^ 2 ≤ M0 d h ^ (2 / d : ℝ) := by
    rw [e1, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  calc _ ≤ (M0 d h ^ (2 / d : ℝ) + M0 d h ^ (2 / d : ℝ)) * M0 d h ^ (1 - 2 * δ) := by gcongr
    _ = 2 * h ^ (4 / (d + 1) + 2 * d / (d + 1) * (1 - 2 * δ) : ℝ) := by
        rw [Real.rpow_add hh, ← e1, ← e2]; ring
    _ ≤ _ := by
        rw [← Real.rpow_add hh]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_) (by norm_num)
        have h2 : δ * (8 * d) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hδ
        have h3 : (4 / (d + 1) + 2 * d / (d + 1) * (1 - 2 * δ) : ℝ) -
            (2 + 1 / (d + 1) + 1 / (2 * (d + 1))) = (1 - δ * (8 * d)) / (2 * (d + 1)) := by
          field_simp; ring
        have h4 : 0 ≤ (1 - δ * (8 * d)) / (2 * (d + 1)) := div_nonneg (by linarith) (by positivity)
        linarith

end E4

open E4

/-- **N7 (Lemma 2, pull-back).**  Let `v_1, …, v_n` be orthonormal `C¹` functions on the torus with
the density `h^{-d}f` and the energy density `t_v ≤ A₁ f W`.  Then
`T_{S,h}(ρ) ≤ E_TT + h^{2+c}` for small `h`. -/
theorem n7 : N7 := by
  intro d hd ρ hρ ε r₀ _ _
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by positivity
  obtain ⟨ε', r', hε', -, hr', hdec⟩ := hρ.decay
  refine ⟨1 / (8 * d), by positivity, fun δ hδ hδ1 A A₁ => ⟨1 / (d + 1), by positivity, ?_⟩⟩
  obtain ⟨C, -, hC⟩ := Mr_deriv hρ 1 hδ
  set B : ℝ := d * (C ^ 2 / 4 + |A₁| * A 0 ^ 2 * (|A 0| / L0 d) ^ (2 / d : ℝ)) with hB
  have hL : 0 < L0 d := Sphere.L0_pos d
  have hB0 : 0 ≤ B := by positivity
  have hJi : Integrable fun x : Pos d => jb x ^ (-(d + 2 : ℕ) : ℝ) := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := Pos d) (μ := volume)
      (r := ((d + 2 : ℕ) : ℝ)) (by simp)
    have h2 := E1.jb_rpow (d := d) (-(d + 2 : ℕ) : ℝ)
    rw [h2]; exact h1
  set I : ℝ := ∫ x : Pos d, jb x ^ (-(d + 2 : ℕ) : ℝ) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => (Real.rpow_pos_of_pos (jb_pos x) _).le
  have hlim : Tendsto (fun h : ℝ => 2 * B * I * h ^ (1 / (2 * (d + 1)) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hp : (0 : ℝ) < 1 / (2 * (d + 1)) := by positivity
    have := (Real.continuousAt_rpow_const 0 _ (.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul (2 * B * I)
  filter_upwards [ball_in_interior hd1 hρ r', self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos),
    hlim.eventually (gt_mem_nhds one_pos)] with h hball (hh : 0 < h) hh1 hsm ℓ f j F T n v O
  have hm0 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  have hℓ : 0 < ℓ := by linarith [T.side]
  have hMc := cont_Mr hρ.smooth.continuous
  have hf0 : ∀ x, 0 < f x := fun x => (T.pos x).1
  have hfc := T.f_smooth.continuous
  have hs : ContDiff ℝ 1 ρ := hρ.smooth.of_le (by exact_mod_cast le_top)
  have hfs : ContDiff ℝ 1 f := T.f_smooth.of_le (by exact_mod_cast le_top)
  -- the energy density on the torus
  set tv : Pos d → ℝ := fun x => h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (v i) x (eb a)‖ ^ 2 with htv
  have ctv1 : ∀ i, Continuous fun x => ∑ a, ‖fderiv ℝ (v i) x (eb a)‖ ^ 2 := fun i =>
    continuous_finsetSum _ fun a _ => ((((O.smooth i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).norm).pow 2
  have ctv : Continuous tv := continuous_const.mul (continuous_finsetSum _ fun i _ => ctv1 i)
  have tv0 : ∀ x, 0 ≤ tv x := fun x => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _)
  have ptv : Geom.Invariant tv (.periodic ℓ) := fun k x => by
    have h1 : ∀ i, fderiv ℝ (v i) (x + latticeVec ℓ k) = fderiv ℝ (v i) x := fun i => by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun g => fderiv ℝ g x) (funext fun z => O.per i k z)
    simp only [htv, h1]
  have eTT : ∫ x in centredCell d ℓ, tv x = ETT h ℓ n v := by
    have i1 : ∀ i, IntegrableOn (fun x => ∑ a, ‖fderiv ℝ (v i) x (eb a)‖ ^ 2) (tcell d ℓ) :=
      fun i => by
        have hsub : tcell d ℓ ⊆ Metric.closedBall 0 (d * |ℓ|) := fun x hx => by
          rw [mem_closedBall_zero_iff]
          refine (norm_le_sum x).trans
            ((Finset.sum_le_sum (g := fun _ => |ℓ|) fun i _ => ?_).trans (by simp))
          have h4 := hx i
          rw [abs_of_nonneg h4.1, abs_of_pos hℓ]
          exact h4.2.le
        exact ((ctv1 i).continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set hsub
    rw [← integral_two_cells hℓ ctv ptv, ETT, htv, integral_const_mul,
      integral_finsetSum _ fun i _ => i1 i]
  -- the bound for the energy density on `ℝ^d`
  set S : Set (Pos d) := {x | M0 d h < Mr ρ x} with hS
  have mS : MeasurableSet S := (isOpen_lt continuous_const hMc).measurableSet
  have hSc : S ⊆ centredCell d ℓ := fun x hx i => by
    have h3 := T.inside x (by linarith [show M0 d h < Mr ρ x from hx])
    have h4 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    rw [abs_le] at h4
    constructor <;> linarith [h4.1, h4.2]
  set c' : ℝ := B * ((h ^ 2 + M0 d h ^ (2 / d : ℝ)) * M0 d h ^ (1 - 2 * δ)) with hc'
  have hc0 : 0 ≤ c' := by positivity
  have iS : Integrable (S.indicator tv) :=
    ((intCell ctv).mono_set hSc).integrable_indicator mS
  have key : ∀ x, h ^ (d + 2) * ∑ i, ∑ a, ‖fderiv ℝ (orb ρ f F (v i)) x (eb a)‖ ^ 2 ≤
      S.indicator tv x + c' * jb x ^ (-(d + 2 : ℕ) : ℝ) := fun x => by
    have hj : 0 < jb x ^ (-(d + 2 : ℕ) : ℝ) := Real.rpow_pos_of_pos (jb_pos x) _
    by_cases hx : M0 d h < Mr ρ x
    · rw [indicator_of_mem (show x ∈ S from hx)]
      simp only [fderiv_orb_in hρ T _ hx]
      exact le_add_of_nonneg_right (by positivity)
    · rw [indicator_of_notMem (show x ∉ S from hx), zero_add]
      have hx' : Mr ρ x ≤ M0 d h := not_lt.1 hx
      obtain ⟨a1, a2⟩ := out_bounds hρ T hε' hr' hdec hball hx'
      have a3 := (hC x).1
      rw [pow_one, norm_iteratedFDeriv_one] at a3
      refine (kin_out hρ hd1 T hh O a1 a2 a3).trans ?_
      have a4 : Mr ρ x ^ (1 - 2 * δ) ≤ M0 d h ^ (1 - 2 * δ) := by
        refine Real.rpow_le_rpow (E1.Mr_pos hρ x).le hx' ?_
        have h2 : δ * (8 * d) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hδ1
        have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        nlinarith
      calc _ ≤ B * (h ^ 2 + M0 d h ^ (2 / d : ℝ)) *
            (M0 d h ^ (1 - 2 * δ) * jb x ^ (-(d + 2 : ℕ) : ℝ)) := by gcongr
        _ = _ := by rw [hc']; ring
  -- the orbitals are square integrable
  have hdens := dens_orb (F := F) hρ.pos hf0 O.dens
  have hsm1 : ∀ i, ContDiff ℝ 1 (orb ρ f F (v i)) := fun i =>
    contDiff_orb hs hfs T.F_diff hρ.pos hf0 (O.smooth i)
  have hL2 : ∀ i, MemLp (orb ρ f F (v i)) 2 volume := fun i => by
    refine (memLp_two_iff_integrable_sq_norm (hsm1 i).continuous.aestronglyMeasurable).2 ?_
    refine (hρ.inClass.isH1Density.integrable.const_mul (h ^ d)⁻¹).mono'
      ((hsm1 i).continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    have hp : 0 < h ^ d := by positivity
    rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm, ← hdens x]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖orb ρ f F (v i) x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hp.le
  refine (semiTDet_le_of_orbitals hh hsm1 hL2 (fun i i' => ?_) hdens
    (iS.add (hJi.const_mul c')) key).trans ?_
  · rw [integral_orb hρ.pos hf0 hfc T.f_per T.map (O.smooth i).continuous (O.smooth i').continuous
      (O.per i) (O.per i')]
    exact O.orth i i'
  simp only [Pi.add_apply]
  rw [integral_add iS (hJi.const_mul c'), integral_const_mul, integral_indicator mS]
  refine add_le_add ?_ ?_
  · rw [← eTT]
    exact setIntegral_mono_set (intCell ctv) (.of_forall tv0) (.of_forall hSc)
  · have h1 := powers hd1 hδ1 hh hh1.le
    have h2 : 0 < h ^ (2 + 1 / (d + 1) : ℝ) := Real.rpow_pos_of_pos hh _
    calc c' * I ≤ B * (2 * (h ^ (2 + 1 / (d + 1) : ℝ) * h ^ (1 / (2 * (d + 1)) : ℝ))) * I := by
          rw [hc']; gcongr
      _ = h ^ (2 + 1 / (d + 1) : ℝ) * (2 * B * I * h ^ (1 / (2 * (d + 1)) : ℝ)) := by ring
      _ ≤ h ^ (2 + 1 / (d + 1) : ℝ) * 1 := by gcongr
      _ = _ := mul_one _

end NextOrder.OneTheorem.Upper
