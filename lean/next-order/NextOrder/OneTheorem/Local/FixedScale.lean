module

public import NextOrder.OneTheorem.DefsLocal
public import NextOrder.OneTheorem.Results.CellTools
public import NextOrder.Class.Frame

/-!
# The estimates on `B_R`, at the scale `1` (package B7)

* `exists_extension`: a potential on `ℝ^d` with bounded derivatives and a positive lower bound that
  is equal to `potential ρ` on `B_{R+3}`: `W = 1 + θ(potential ρ - 1)`, `θ` a cut-off function;
* `fixed_local`: the setting `LocalAt` of the local comparison at all points of `B_{R+1}`, with
  `k = h`.

For small `h` the ball `B_{R+3}` lies in `Ω`, so on it `f = ρ` and `(f/L₀)^{2/d} = potential ρ`.
The potential `hV`, `V = ∑ c_i ψ_i`, changes the derivatives of order `n` by at most
`h A₁ ∑ sup|D^nψ_i|`.  For `n = 1` this is at most `1` for small `h`; so the bound `B 1` does not
depend on `ψ`, `A₁`.  On the whole torus the potential is bounded: `j ≥ 1/A₀`, and `j^d f ≤ A₀`, so
`f ≤ A₀^{d+1}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open Kinetic (Pos)
open scoped ContDiff

namespace NextOrder.OneTheorem.Upper

variable {d : ℕ}

/-! ## 1. Classes of bounded functions -/

/-- Smooth functions of compact support have bounded derivatives. -/
theorem B7.exists_cbB_of_compact {F : Pos d → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∃ B : ℕ → ℝ, CbB 1 B F :=
  exists_cbB hF fun n => (hF.continuous_iteratedFDeriv (m := n)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv n)

/-- Finite sums. -/
theorem B7.cbB_sum {ι : Type*} (s : Finset ι) {B : ι → ℕ → ℝ} {F : ι → Pos d → ℝ}
    (h : ∀ i ∈ s, CbB 1 (B i) (F i)) : CbB 1 (fun n => ∑ i ∈ s, B i n) fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CbB.const (d := d) 1 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add zero_le_one
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **The space of test potentials**: common bounds for all `∑ c_i ψ_i` with `|c_i| ≤ A₁`. -/
theorem B7.exists_test_bounds {R : ℝ} {m : ℕ} {ψ : Fin m → Pos d → ℝ} (hψ : Test R ψ) (A₁ : ℝ) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧ ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ A₁) →
      CbB 1 D fun x => ∑ i, c i * ψ i x := by
  have h1 : ∀ i, ∃ B : ℕ → ℝ, CbB 1 B (ψ i) := fun i =>
    B7.exists_cbB_of_compact (hψ.1 i) ((isCompact_closedBall (0 : Pos d) R).of_isClosed_subset
      (isClosed_tsupport _) ((hψ.2 i).trans Metric.ball_subset_closedBall))
  choose B hB using h1
  refine ⟨fun n => ∑ i, |A₁| * B i n, fun n => Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) ((hB i).nonneg zero_le_one n), fun c hc => ?_⟩
  refine B7.cbB_sum _ fun i _ => ((hB i).const_mul (c i)).mono fun n => ?_
  exact mul_le_mul_of_nonneg_right ((hc i).trans (le_abs_self _)) ((hB i).nonneg zero_le_one n)

/-- The potential of a density of the class `𝒟` is smooth. -/
theorem B7.contDiff_potential {ρ : Pos d → ℝ} (hρ : ClassD ρ) : ContDiff ℝ ∞ (potential ρ) :=
  (hρ.smooth.div_const _).rpow_const_of_ne fun x => (div_pos (hρ.pos x) (Dyn.L0_pos d)).ne'

theorem B7.potential_pos {ρ : Pos d → ℝ} (hρ : ClassD ρ) (x : Pos d) : 0 < potential ρ x :=
  Real.rpow_pos_of_pos (div_pos (hρ.pos x) (Dyn.L0_pos d)) _

/-! ## 2. The comparison potential -/

/-- **The comparison potential on `ℝ^d`**: smooth with bounded derivatives, `≥ 3v₀`, equal to
`potential ρ` on `B_{R+3}`. -/
theorem exists_extension (_hd : 1 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) (R : ℝ) :
    ∃ (W : Pos d → ℝ) (v₀ V₁ : ℝ) (B₁ : ℕ → ℝ), 0 < v₀ ∧ CbB 1 B₁ W ∧
      (∀ x, 3 * v₀ ≤ W x ∧ W x ≤ V₁) ∧ ∀ x, ‖x‖ ≤ R + 3 → W x = potential ρ x := by
  have hW := B7.contDiff_potential hρ
  let f : ContDiffBump (0 : Pos d) := ⟨|R| + 3, |R| + 4, by positivity, by linarith⟩
  have hK : IsCompact (Metric.closedBall (0 : Pos d) (|R| + 4)) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : Pos d) (|R| + 4)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x₁, -, h1⟩ := hK.exists_isMinOn hne hW.continuous.continuousOn
  obtain ⟨x₂, -, h2⟩ := hK.exists_isMaxOn hne hW.continuous.continuousOn
  have hs : ContDiff ℝ ∞ fun x => f x * (potential ρ x - 1) :=
    f.contDiff.mul (hW.sub contDiff_const)
  obtain ⟨B, hB⟩ := B7.exists_cbB_of_compact hs f.hasCompactSupport.mul_right
  have h0 := B7.potential_pos hρ x₁
  refine ⟨fun x => f x * (potential ρ x - 1) + 1, min 1 (potential ρ x₁) / 3,
    max 1 (potential ρ x₂), _, by positivity, hB.add zero_le_one (CbB.const 1 1), fun x => ?_,
    fun x hx => ?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    have f0 : 0 ≤ f x := f.nonneg
    have f1 : f x ≤ 1 := f.le_one
    have m1 := min_le_left 1 (potential ρ x₁)
    have m2 := min_le_right 1 (potential ρ x₁)
    have m3 := le_max_left 1 (potential ρ x₂)
    have m4 := le_max_right 1 (potential ρ x₂)
    by_cases hx : x ∈ Metric.closedBall (0 : Pos d) (|R| + 4)
    · have h3 : potential ρ x₁ ≤ potential ρ x := h1 hx
      have h4 : potential ρ x ≤ potential ρ x₂ := h2 hx
      constructor <;> nlinarith
    · have h3 : f x = 0 := f.zero_of_le_dist (not_le.1 hx).le
      dsimp only
      rw [h3, zero_mul, zero_add]
      exact ⟨m1, m3⟩
  · have h3 : f x = 1 := f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      change ‖x‖ ≤ |R| + 3
      linarith [le_abs_self R]))
    dsimp only
    rw [h3]; ring

/-! ## 3. The torus on `B_{R+3}`, and an upper bound for the potential -/

section Torus

variable {ρ : Pos d → ℝ} {ε r₀ δ h ℓ : ℝ} {A : ℕ → ℝ} {f j : Pos d → ℝ} {F : Pos d → Pos d}

/-- If the ball of radius `2` lies in `Ω`, then the side of the torus is at least `8`. -/
theorem B7.side_ge (hd : 1 ≤ d) (T : Torus ρ ε r₀ δ A h ℓ f j F) (hh : 0 < h)
    {R : ℝ} (hR : 1 < R) (h1 : ∀ x ∈ BR d R, M0 d h ≤ Mr ρ x) : 8 ≤ ℓ := by
  have h2 : 0 < M0 d h := Real.rpow_pos_of_pos hh _
  let x : Pos d := EuclideanSpace.single ⟨0, hd⟩ 1
  have h3 : ‖x‖ = 1 := by simp [x]
  have h4 := T.inside x (by linarith [h1 x (by rw [mem_ball_zero_iff, h3]; exact hR)])
  rw [h3] at h4
  linarith

/-- The density on the torus is bounded: `f ≤ A₀^{d+1}`. -/
theorem B7.f_le (T : Torus ρ ε r₀ δ A h ℓ f j F) {x : Pos d} (hx : x ∈ centredCell d ℓ) :
    f x ≤ A 0 ^ (d + 1) := by
  have h1 : 1 ≤ jb x := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖x‖])
  have h2 := h1.trans (T.j_comp x hx).1
  have h3 := (T.pos x).2
  have h4 := (T.pos x).1
  have h5 : 0 < A 0 := pos_of_mul_pos_left (zero_lt_one.trans_le h2) h3.le
  have h6 : j x ^ d * f x ≤ A 0 := T.upper x
  calc f x ≤ (A 0 * j x) ^ d * f x := le_mul_of_one_le_left h4.le (one_le_pow₀ h2)
    _ = A 0 ^ d * (j x ^ d * f x) := by ring
    _ ≤ A 0 ^ d * A 0 := by gcongr
    _ = A 0 ^ (d + 1) := by ring

/-- An upper bound for the potential on the whole torus. -/
theorem B7.pot_le (T : Torus ρ ε r₀ δ A h ℓ f j F) (hh : 0 < h) (hh1 : h ≤ 1) {V' : Pos d → ℝ}
    (hp : Geom.Invariant V' (.periodic ℓ)) {C : ℝ} (hC : ∀ x ∈ centredCell d ℓ, |V' x| ≤ C)
    (x : Pos d) : pot d f h V' x ≤ (A 0 ^ (d + 1) / L0 d) ^ (2 / d : ℝ) + C := by
  have hℓ : 0 < ℓ := zero_lt_one.trans_le T.side
  obtain ⟨a, ha, -⟩ := (isTiling_centredCell (d := d) hℓ).existsUnique x
  have e1 : f (x + latt ℓ a) = f x := T.f_per a x
  have e2 : V' (x + latt ℓ a) = V' x := hp a x
  have h1 := B7.f_le T ha
  have h2 := (le_abs_self _).trans (hC _ ha)
  have h3 := (T.pos x).1
  have hL := Dyn.L0_pos d
  rw [e1] at h1
  rw [e2] at h2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC _ ha)
  rw [pot]
  refine add_le_add (Real.rpow_le_rpow (div_pos h3 hL).le (by gcongr) (by positivity)) ?_
  exact (mul_le_mul_of_nonneg_left h2 hh.le).trans (mul_le_of_le_one_left hC0 hh1)

theorem B7.contDiff_pot (T : Torus ρ ε r₀ δ A h ℓ f j F) {V' : Pos d → ℝ} (hV : ContDiff ℝ ∞ V') :
    ContDiff ℝ ∞ (pot d f h V') :=
  ((T.f_smooth.div_const _).rpow_const_of_ne fun x =>
    (div_pos (T.pos x).1 (Dyn.L0_pos d)).ne').add (contDiff_const.mul hV)

theorem B7.per_pot (T : Torus ρ ε r₀ δ A h ℓ f j F) {V' : Pos d → ℝ}
    (hV : Geom.Invariant V' (.periodic ℓ)) : Geom.Invariant (pot d f h V') (.periodic ℓ) :=
  fun a x => by simp only [pot, T.f_per a x, hV a x]

/-- On the part of the ball that lies in `Ω` the potential of the torus is `potential ρ + hV`. -/
theorem B7.pot_eq (T : Torus ρ ε r₀ δ A h ℓ f j F) (hh : 0 < h) {R : ℝ}
    (h1 : ∀ x ∈ BR d R, M0 d h ≤ Mr ρ x) {m : ℕ} {ψ : Fin m → Pos d → ℝ} {A₁ : ℝ}
    {c : Fin m → ℝ} {V' : Pos d → ℝ} {e : ℕ → ℝ} {φ : ℕ → Pos d → ℂ} {θ : ℕ → ℝ}
    (M : Mix h ℓ f ψ A₁ c V' e φ θ) {x : Pos d} (hx : x ∈ BR d R) :
    f x = ρ x ∧ V' x = ∑ i, c i * ψ i x ∧
      pot d f h V' x = potential ρ x + h * ∑ i, c i * ψ i x := by
  have h2 := (T.eq x (h1 x hx)).1
  have h3 := M.eq x (ball_in_cell T hh h1 hx)
  exact ⟨h2, h3, by rw [pot, potential, h2, h3]⟩

end Torus

/-! ## 4. The setting of Lemma 4 -/

/-- **The setting of Lemma 4 at the points of `B_{R+1}`, with `k = h`.** The frame (that is `K`,
`v₀` and `B 1`) does not depend on the test space `ψ` and on `A₁`. -/
theorem fixed_local (hd : 2 ≤ d) {ρ : Pos d → ℝ} (hρ : ClassD ρ) {R : ℝ} (hR : 0 < R)
    {W : Pos d → ℝ} {v₀ V₁ : ℝ} {B₁ B : ℕ → ℝ} {K : ℝ} (hv : 0 < v₀) (hW : CbB 1 B₁ W)
    (hW1 : ∀ x, 3 * v₀ ≤ W x ∧ W x ≤ V₁) (hW2 : ∀ x, ‖x‖ ≤ R + 3 → W x = potential ρ x)
    (hK : V₁ + 3 ≤ K ^ 2) (hB : ∀ n, B₁ n ≤ B n) (hB1 : B₁ 1 + 1 ≤ B 1)
    (ε r₀ δ : ℝ) (A : ℕ → ℝ) {n : ℕ} {ψ : Fin n → Pos d → ℝ} (hψ : Test R ψ) (A₁ : ℝ) :
    ∃ (B' : ℕ → ℝ) (q : ℕ), (∀ n, B n ≤ B' n) ∧ B' 1 = B 1 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ ℓ f j F, Torus ρ ε r₀ δ A h ℓ f j F → ∀ c V' e φ θ, Mix h ℓ f ψ A₁ c V' e φ θ →
        ∀ z, ‖z‖ ≤ R + 1 →
          LocalAt B' K v₀ q ℓ h z (pot d f h V') (fun x => W x + h * ∑ i, c i * ψ i x) e φ := by
  obtain ⟨D, hD0, hD⟩ := B7.exists_test_bounds hψ A₁
  set MU : ℝ := (A 0 ^ (d + 1) / L0 d) ^ (2 / d : ℝ) + D 0 with hMU
  -- a small number times a constant
  have hsmall : ∀ C a : ℝ, 0 < a → ∀ᶠ h : ℝ in 𝓝[>] 0, h * C ≤ a := fun C a ha => by
    have h1 : Tendsto (fun h : ℝ => h * C) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => h * C) (𝓝 0) (𝓝 (0 * C)) :=
        (continuous_id.mul continuous_const).tendsto _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (h1.eventually (gt_mem_nhds ha)).mono fun h hh => hh.le
  refine ⟨fun n => if n = 1 then B 1 else B n + D n, ⌈A 0⌉₊ + 1, fun n => ?_, ite_eq_left rfl, ?_⟩
  · dsimp only
    split_ifs with h
    · rw [h]
    · linarith [hD0 n]
  filter_upwards [self_mem_nhdsWithin, hsmall 1 1 one_pos, hsmall (D 1) 1 one_pos,
    hsmall (D 0) _ (lt_min one_pos hv), hsmall MU 1 one_pos,
    ball_in_Omega (by omega) hρ (R + 3)] with h hh hh1 h2 h3 h4 h5
    ℓ f j F T c V' e φ θ M z hz
  rw [mem_Ioi] at hh
  rw [mul_one] at hh1
  have hcB := hD c M.bd
  have hsum : ∀ x, |h * ∑ i, c i * ψ i x| ≤ min 1 v₀ := fun x => by
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left (hcB.abs_le x) hh.le).trans h3
  have hpow : h ^ (⌈A 0⌉₊ + 1) ≤ h := pow_le_of_le_one hh.le hh1 (by omega)
  have hpow0 : 0 < h ^ (⌈A 0⌉₊ + 1) := pow_pos hh _
  exact
    { side := by linarith [B7.side_ge (by omega) T hh (by linarith : 1 < R + 3) h5]
      side_le := by
        refine T.side_le.trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_neg hh.le]
        refine Real.rpow_le_rpow_of_exponent_ge hh hh1 (neg_le_neg ?_)
        push_cast
        linarith [Nat.le_ceil (A 0)]
      smooth := B7.contDiff_pot T M.smooth
      per := B7.per_pot T M.per
      up := fun x => by
        refine (B7.pot_le T hh hh1 M.per (C := D 0) (fun y hy => ?_) x).trans ?_
        · rw [M.eq y hy]; exact hcB.abs_le y
        · refine (?_ : MU ≤ h⁻¹).trans (inv_anti₀ hpow0 hpow)
          rwa [← one_div, le_div_iff₀' hh]
      pot :=
        { cb := (hW.add zero_le_one (hcB.const_mul h)).mono fun n => by
            rw [abs_of_pos hh]
            split_ifs with hn
            · subst hn; linarith
            · exact add_le_add (hB n) (mul_le_of_le_one_left (hD0 n) hh1)
          lower := fun x => by
            linarith [(hW1 x).1, (abs_le.1 (hsum x)).1, min_le_right 1 v₀]
          upper := fun x => by
            linarith [(hW1 x).2, (abs_le.1 (hsum x)).2, min_le_left 1 v₀] }
      low := fun x => by linarith [(hW1 x).1, (abs_le.1 (hsum x)).1, min_le_right 1 v₀]
      high := fun x => by linarith [(hW1 x).2, (abs_le.1 (hsum x)).2, min_le_left 1 v₀]
      eq := fun x hx => by
        have h6 : ‖x‖ ≤ R + 2 := by linarith [norm_le_norm_add_norm_sub' x z]
        rw [(B7.pot_eq T hh h5 M (mem_ball_zero_iff.2 (by linarith))).2.2, hW2 x (by linarith)]
      eig := M.eig }

end NextOrder.OneTheorem.Upper
