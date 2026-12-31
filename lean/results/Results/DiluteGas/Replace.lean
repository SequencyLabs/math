import Results.DiluteGas.Defs
import Results.DiluteGas.Background
import Results.DiluteGas.OneBody
import Results.DiluteGas.Replace.Packet
import Results.DiluteGas.Replace.Slice
import Results.DiluteGas.Replace.Laws

/-! Package C4: particles are frozen at a point and replaced by separated packets. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- `Q`, `ψ` is a state whose particles in `B` are separated and inside `S`. -/
structure Placed {M : ℕ} (S : Set E3) (b : ℝ) (B : Finset (Fin M)) (Q : Fin M → Set E3)
    (ψ : Pos M → ℂ) : Prop where
  unit1 : Unit1 ψ
  compact : ∀ j, IsCompact (Q j)
  diam : ∀ j, ∀ u ∈ Q j, ∀ v ∈ Q j, ‖u - v‖ ≤ b
  supp : ∀ x, ψ x ≠ 0 → ∀ j, x j ∈ Q j
  inside : tsupport ψ ⊆ {x | ∀ j ∈ B, x j ∈ interior S}
  sep : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ u ∈ Q i, ∀ v ∈ Q j, 1 / 25 ≤ ‖u - v‖

namespace Replace

/-- The energy density of `extW` is integrable for every test function. -/
theorem integrable_extW {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S) {N : ℕ}
    {w : Fin N → E3 → ℝ} (hw : ∀ i, Continuous (w i)) (B : Finset (Fin N)) {ψ : Pos N → ℂ}
    (hψ : IsTestFunction ψ) : Integrable fun x => extW S w B x * ‖ψ x‖ ^ 2 := by
  have h1 : Integrable fun x : Pos N => (∑ i ∈ Bᶜ, w i (x i)) * ‖ψ x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_finsetSum _ fun i _ => (hw i).comp (continuous_apply i)).mul
        (hψ.1.continuous.norm.pow 2)
    · exact (hψ.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  simp only [extW, add_mul]
  exact (integrable_jell hm hb hψ).add h1

/-- `extW` with particle `i`, which is not in `B`, at `t`. -/
theorem extW_insertNth (S : Set E3) {m : ℕ} (w : Fin (m + 1) → E3 → ℝ) {i : Fin (m + 1)}
    {B : Finset (Fin (m + 1))} {B' : Finset (Fin m)} (hB' : ∀ j, j ∈ B' ↔ i.succAbove j ∈ B)
    (hi : i ∉ B) (t : E3) (y : Pos m) :
    extW S w B (i.insertNth t y)
      = extW S (fun j => w (i.succAbove j)) B' y + ((∑ j, 1 / ‖t - y j‖) - bg S t) + w i t ∧
    extW S w (insert i B) (i.insertNth t y)
      = extW S (fun j => w (i.succAbove j)) B' y + ((∑ j, 1 / ‖t - y j‖) - bg S t) := by
  have hsum : ∀ (C : Finset (Fin (m + 1))), (∀ j, i.succAbove j ∈ C ↔ i.succAbove j ∈ B) →
      ∑ k ∈ Cᶜ, w k ((i.insertNth t y : Pos (m + 1)) k)
        = (if i ∈ C then 0 else w i t) + ∑ j ∈ B'ᶜ, w (i.succAbove j) (y j) := by
    intro C hC
    have e : ∀ {n : ℕ} (D : Finset (Fin n)) (f : Fin n → ℝ),
        ∑ k ∈ Dᶜ, f k = ∑ k, if k ∈ D then 0 else f k := by
      intro n D f
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    rw [e, e, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hC, hB']
  have hj : jell S (i.insertNth t y : Pos (m + 1))
      = jell S y + ((∑ j, 1 / ‖t - y j‖) - bg S t) := by
    simp only [jell, coul_insertNth, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    ring
  constructor
  · rw [extW, extW, hsum B fun _ => Iff.rfl, ite_eq_right hi, hj]
    ring
  · rw [extW, extW, hsum (insert i B) fun j => by simp [Fin.succAbove_ne],
      ite_eq_left (Finset.mem_insert_self _ _), hj]
    ring

/-- Selection: if `∫ E = e ∫ n` and `E = 0` where `n = 0`, then `E t ≤ e n t` at some `t`
with `n t > 0`. -/
theorem exists_select {α : Type*} [MeasurableSpace α] {μ : Measure α} {n E : α → ℝ} {e : ℝ}
    (hn : Integrable n μ) (hE : Integrable E μ) (h1 : ∫ t, n t ∂μ = 1) (h2 : ∫ t, E t ∂μ = e)
    (h0 : ∀ t, 0 ≤ n t) (hz : ∀ t, n t = 0 → E t = 0) : ∃ t, 0 < n t ∧ E t ≤ e * n t := by
  by_contra h
  push Not at h
  have hF : Integrable (fun t => E t - e * n t) μ := hE.sub (hn.const_mul e)
  have hF0 : 0 ≤ fun t => E t - e * n t := by
    intro t
    rcases (h0 t).lt_or_eq with ht | ht
    · exact (sub_pos.2 (h t ht)).le
    · simp [hz t ht.symm, ← ht]
  have hI : ∫ t, (E t - e * n t) ∂μ = 0 := by
    rw [integral_sub hE (hn.const_mul e), integral_const_mul, h1, h2, mul_one, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg hF0 hF).1 hI
  have : ∫ t, n t ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with t ht
    rcases (h0 t).lt_or_eq with hp | hp
    · exact absurd ht (sub_pos.2 (h t hp)).ne'
    · exact hp.symm
  rw [h1] at this
  exact one_ne_zero this

/-- Freeze particle `i` at a good point `t`: the normalised slice `χ` has energy at most that of
`ψ`, in the form `A + V(t) + w_i(t) ≤ e`. -/
theorem exists_freeze {m : ℕ} {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    {h : ℝ} {w : Fin (m + 1) → E3 → ℝ} (hw : ∀ i, Continuous (w i)) {i : Fin (m + 1)}
    {B : Finset (Fin (m + 1))} {B' : Finset (Fin m)} (hB' : ∀ j, j ∈ B' ↔ i.succAbove j ∈ B)
    (hi : i ∉ B) {ψ : Pos (m + 1) → ℂ} (hψ : Unit1 ψ) :
    ∃ t : E3, ∃ r : ℝ, 0 < r ∧ (∃ y : Pos m, ψ (i.insertNth t y) ≠ 0) ∧
      Unit1 (fun y : Pos m => (r : ℂ) * ψ (i.insertNth t y)) ∧
      en h (extW S (fun j => w (i.succAbove j)) B') B'
          (fun y : Pos m => (r : ℂ) * ψ (i.insertNth t y))
        + pot S (fun y : Pos m => (r : ℂ) * ψ (i.insertNth t y)) t + w i t
      ≤ en h (extW S w B) B ψ := by
  have hB : B = B'.map i.succAboveEmb := by
    ext k
    rw [Finset.mem_map]
    constructor
    · intro hk
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := k) (y := i) fun e => hi (e ▸ hk)
      exact ⟨j, (hB' j).2 hk, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hB' j).1 hj
  set n : E3 → ℝ := fun t => ∫ y : Pos m, ‖ψ (i.insertNth t y)‖ ^ 2 with hn
  set T : Fin m → Fin 3 → E3 → ℝ := fun j a t =>
    ∫ y : Pos m, ‖partialDeriv ψ (i.succAbove j) a (i.insertNth t y)‖ ^ 2 with hT
  set U : E3 → ℝ := fun t =>
    ∫ y : Pos m, extW S w B (i.insertNth t y) * ‖ψ (i.insertNth t y)‖ ^ 2 with hU
  set E : E3 → ℝ := fun t => h ^ 2 * (∑ j ∈ B', ∑ a, T j a t) + U t with hE
  have hK := integrable_extW hm hb hw B hψ.test
  have hn1 : Integrable n :=
    integrable_slice i (K := fun x => ‖ψ x‖ ^ 2) (integrable_norm_sq hψ.test)
  have hT1 : ∀ j a, Integrable (T j a) := fun j a =>
    integrable_slice i (K := fun x => ‖partialDeriv ψ (i.succAbove j) a x‖ ^ 2)
      (integrable_norm_sq_partial hψ.test _ a)
  have hU1 : Integrable U :=
    integrable_slice i (K := fun x => extW S w B x * ‖ψ x‖ ^ 2) hK
  have hS1 : Integrable fun t => ∑ j ∈ B', ∑ a, T j a t :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hT1 j a
  have hn2 : ∫ t, n t = 1 := by
    rw [← hψ.mass, integral_ins i (K := fun x => ‖ψ x‖ ^ 2) (integrable_norm_sq hψ.test)]
  have hE2 : ∫ t, E t = en h (extW S w B) B ψ := by
    have e1 : ∫ t, ∑ j ∈ B', ∑ a, T j a t = kinS B ψ := by
      rw [kinS, hB, Finset.sum_map, integral_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun a _ => hT1 j a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun a _ => hT1 j a]
      exact Finset.sum_congr rfl fun a _ =>
        (integral_ins i (K := fun x => ‖partialDeriv ψ (i.succAbove j) a x‖ ^ 2)
          (integrable_norm_sq_partial hψ.test _ a)).symm
    rw [en, integral_ins i (K := fun x => extW S w B x * ‖ψ x‖ ^ 2) hK, ← e1, ← integral_const_mul,
      ← integral_add (hS1.const_mul _) hU1]
  have hsl := fun t => isTestFunction_slice i hψ.test t
  have hz : ∀ t, n t = 0 → E t = 0 := by
    intro t ht
    have h3 : (fun y : Pos m => ψ (i.insertNth t y)) = 0 := by
      have h4 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (integrable_norm_sq (hsl t))).1 ht
      have h5 := (Continuous.ae_eq_iff_eq volume ((hsl t).1.continuous.norm.pow 2)
        continuous_const).1 h4
      funext y
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h5 y))
    have h6 : ∀ j a, T j a t = 0 := by
      intro j a
      simp only [hT, ← partialDeriv_slice i hψ.test, h3]
      simp [partialDeriv]
    have h7 : U t = 0 := by
      simp only [hU, show ∀ y : Pos m, ψ (i.insertNth t y) = 0 from fun y => congrFun h3 y]
      simp
    simp [hE, h6, h7]
  obtain ⟨t, hnt, hEt⟩ := exists_select (e := en h (extW S w B) B ψ) hn1
    ((hS1.const_mul _).add hU1) hn2 hE2 (fun t => integral_nonneg fun _ => sq_nonneg _) hz
  set r : ℝ := (Real.sqrt (n t))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hnt)
  have hr2 : r ^ 2 = (n t)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hnt.le]
  set χ : Pos m → ℂ := fun y => (r : ℂ) * ψ (i.insertNth t y) with hχ
  have hχn : ∀ y, ‖χ y‖ ^ 2 = r ^ 2 * ‖ψ (i.insertNth t y)‖ ^ 2 := by
    intro y
    rw [hχ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hχt : IsTestFunction χ :=
    ⟨contDiff_const.mul (hsl t).1, (hsl t).2.mul_left⟩
  have hχm : ∫ y, ‖χ y‖ ^ 2 = 1 := by
    simp only [hχn]
    rw [integral_const_mul, hr2]
    exact inv_mul_cancel₀ hnt.ne'
  have hχd : ∀ j a y, ‖partialDeriv χ j a y‖ ^ 2
      = r ^ 2 * ‖partialDeriv ψ (i.succAbove j) a (i.insertNth t y)‖ ^ 2 := by
    intro j a y
    have e1 : partialDeriv χ j a y
        = (r : ℂ) * partialDeriv (fun y => ψ (i.insertNth t y)) j a y := by
      rw [partialDeriv, hχ, fderiv_const_mul ((hsl t).1.differentiable (by simp) y)]
      rfl
    rw [e1, partialDeriv_slice i hψ.test, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  refine ⟨t, r, hr0, ?_, ⟨hχt, hχm⟩, ?_⟩
  · by_contra h8
    push Not at h8
    exact hnt.ne' (by simp [hn, h8])
  set W0 := extW S (fun j => w (i.succAbove j)) B' with hW0
  have hW := integrable_extW hm hb (w := fun j => w (i.succAbove j)) (fun _ => hw _) B' hχt
  have hI := integral_inter hχt hχm S t
  have hmass := (integrable_norm_sq hχt).const_mul (w i t)
  have key : r ^ 2 * U t = (∫ y, W0 y * ‖χ y‖ ^ 2) + pot S χ t + w i t := by
    have e1 : ∀ y, r ^ 2 * (extW S w B (i.insertNth t y) * ‖ψ (i.insertNth t y)‖ ^ 2)
        = W0 y * ‖χ y‖ ^ 2 + ((∑ j, 1 / ‖t - y j‖) - bg S t) * ‖χ y‖ ^ 2
          + w i t * ‖χ y‖ ^ 2 := by
      intro y
      rw [(extW_insertNth S w hB' hi t y).1, hχn, hW0]
      ring
    have hsum12 : Integrable fun y => W0 y * ‖χ y‖ ^ 2
        + ((∑ j, 1 / ‖t - y j‖) - bg S t) * ‖χ y‖ ^ 2 := hW.add hI.1
    rw [hU]
    simp only
    rw [← integral_const_mul]
    simp only [e1]
    rw [integral_add hsum12 hmass, integral_add hW hI.1, hI.2,
      integral_const_mul, hχm, mul_one]
  have kin : kinS B' χ = r ^ 2 * ∑ j ∈ B', ∑ a, T j a t := by
    simp only [kinS, hχd, integral_const_mul, hT, Finset.mul_sum]
  have h9 : r ^ 2 * E t ≤ en h (extW S w B) B ψ := by
    rw [hr2, inv_mul_le_iff₀ hnt, mul_comm (n t)]
    exact hEt
  calc en h W0 B' χ + pot S χ t + w i t = r ^ 2 * E t := by
        rw [en, kin, hE]
        linear_combination -key
    _ ≤ _ := h9

end Replace

open Replace

/-- One step: particle `i` is frozen at a point `t` and replaced by a packet. -/
theorem exists_replace_one : ∃ C₂ > 0, ∀ {M : ℕ} {S : Set E3} {b s h : ℝ}
    {w : Fin M → E3 → ℝ} {B : Finset (Fin M)} {Q : Fin M → Set E3} {ψ : Pos M → ℂ} {i : Fin M},
    Region S M → Roomy S → (∀ i, Continuous (w i)) → (∀ i y, 0 ≤ w i y) → b ≤ 1 / 1000 →
    0 < s → s ≤ b / 2 → 0 ≤ h → Placed S b B Q ψ → i ∉ B →
    ∃ t ∈ Q i, ∃ c, ∃ ψ' : Pos M → ℂ, Metric.closedBall c s ⊆ interior S ∧
      Placed S b (insert i B) (Function.update Q i (Metric.closedBall c s)) ψ' ∧
      ∀ γ : ℝ, (γ ≤ w i t ∨
          γ ≤ 13 ∧ ∃ j, j ≠ i ∧ Q j ⊆ Metric.closedBall t (6 / 100)) →
        en h (extW S w (insert i B)) (insert i B) ψ'
          ≤ en h (extW S w B) B ψ + C₂ * (s ^ 2 + h ^ 2 / s ^ 2) - γ := by
  set K : ℝ := 648 / 5 * Real.pi ^ 2 * thetaNorm⁻¹ with hKdef
  have hK0 : 0 ≤ K := by
    have := thetaNorm_pos
    positivity
  have hA0 := thetaKin_nonneg
  refine ⟨thetaKin + K + 1, by positivity, ?_⟩
  intro M S b s h w B Q ψ i hR hroom hwc hw0 hb hs hsb hh hP hiB
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by have := i.pos; omega⟩
  set B' : Finset (Fin m) := Finset.univ.filter (fun j => i.succAbove j ∈ B) with hB'def
  have hB' : ∀ j, j ∈ B' ↔ i.succAbove j ∈ B := fun j => by simp [hB'def]
  obtain ⟨t, r, hr, ⟨y₀, hy₀⟩, hχ, hen⟩ :=
    exists_freeze (h := h) hR.meas hR.bdd hwc hB' hiB hP.unit1
  set χ : Pos m → ℂ := fun y => (r : ℂ) * ψ (i.insertNth t y) with hχdef
  have htQ : t ∈ Q i := by simpa using hP.supp _ hy₀ i
  have hχsupp : ∀ y, χ y ≠ 0 → ∀ j, y j ∈ Q (i.succAbove j) := by
    intro y hy j
    simpa using hP.supp _ (right_ne_zero_of_mul hy) (i.succAbove j)
  -- the laws of the other particles and the minimum of their potential
  have hprob : ∀ j, IsProbabilityMeasure (law χ j) :=
    fun j => isProbabilityMeasure_law hχ.test hχ.mass j
  have hlaw : ∀ (j : Fin m) (K : Set E3), MeasurableSet K → Q (i.succAbove j) ⊆ K →
      law χ j K = 1 := fun j K hK hQK =>
    law_eq_one hχ.test hχ.mass hK fun y hy => hQK (hχsupp y hy j)
  obtain ⟨y', hy'S, hmin, -⟩ := exists_isMinPt (μ := law χ) hR (by simp)
  have hfar : ∀ j, ∀ z ∈ Q (i.succAbove j), 36 / 100 - b ≤ ‖z - y'‖ := fun j =>
    hmin.far hR.meas hR.bdd (hP.compact _)
      (hlaw j _ (hP.compact _).measurableSet subset_rfl) (hP.diam _)
  obtain ⟨c, hcy, hcS⟩ := hroom y' hy'S s hs (by linarith)
  have hpk := hmin.packet hR.meas hR.bdd hs hcy (p := fun z => ‖packet c s z‖ ^ 2)
    (D := thetaNorm⁻¹ / s ^ 3)
    ((contDiff_packet c s).continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (norm_sq_packet_le c hs) (fun z hz => packet_ne_zero hs fun h0 => hz (by simp [h0]))
    (integral_norm_sq_packet c hs)
  simp only [rep_law_toReal_sub hχ.test] at hpk
  obtain ⟨hpi, hple⟩ := hpk
  have hpC := contDiff_packet c s
  have hpS := hasCompactSupport_packet c hs
  set ψ' := prodFn i χ (packet c s) with hψ'
  have htest : IsTestFunction ψ' := isTestFunction_prodFn i hχ.test hpC hpS
  have hnorm : ∀ x, ‖ψ' x‖ ^ 2 = ‖χ (i.removeNth x)‖ ^ 2 * ‖packet c s (x i)‖ ^ 2 := by
    intro x
    rw [hψ', prodFn, norm_mul, mul_pow]
  have hmass : ∫ x, ‖ψ' x‖ ^ 2 = 1 := by
    simp only [hnorm]
    rw [integral_removeNth_mul i (fun y => ‖χ y‖ ^ 2) (fun z => ‖packet c s z‖ ^ 2), hχ.mass,
      integral_norm_sq_packet c hs, one_mul]
  refine ⟨t, htQ, c, ψ', hcS, ?_, ?_⟩
  · -- the new state is placed
    have hsupp' : ∀ x, ψ' x ≠ 0 → χ (i.removeNth x) ≠ 0 ∧ x i ∈ Metric.closedBall c s :=
      fun x hx => ⟨left_ne_zero_of_mul hx, packet_ne_zero hs (right_ne_zero_of_mul hx)⟩
    refine ⟨⟨htest, hmass⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact isCompact_closedBall _ _
      · rw [Function.update_of_ne hj]
        exact hP.compact j
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        intro u hu v hv
        rw [← dist_eq_norm]
        have := dist_triangle_right u v c
        rw [Metric.mem_closedBall] at hu hv
        linarith
      · rw [Function.update_of_ne hj]
        exact hP.diam j
    · intro x hx k
      obtain ⟨h1, h2⟩ := hsupp' x hx
      rcases eq_or_ne k i with rfl | hk
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hk]
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        exact hχsupp _ h1 j
    · intro x hx k hk
      rcases eq_or_ne k i with rfl | hki
      · refine hcS ?_
        exact closure_minimal (fun x hx => (hsupp' x hx).2)
          (Metric.isClosed_closedBall.preimage (continuous_apply k)) hx
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        have hkB : i.succAbove j ∈ B := (Finset.mem_insert.1 hk).resolve_left hki
        have h1 : i.removeNth x ∈ tsupport χ := by
          have : tsupport ψ' ⊆ (fun x : Pos (m + 1) => (i.removeNth x : Pos m)) ⁻¹' tsupport χ :=
            closure_minimal (fun x hx => subset_tsupport _ (hsupp' x hx).1)
              ((isClosed_tsupport χ).preimage (continuous_removeNth i))
          exact this hx
        have h2 : i.insertNth t (i.removeNth x) ∈ tsupport ψ := by
          have : tsupport χ ⊆ (fun y : Pos m => (i.insertNth t y : Pos (m + 1))) ⁻¹' tsupport ψ :=
            closure_minimal (fun y hy => subset_tsupport ψ (right_ne_zero_of_mul hy))
              ((isClosed_tsupport ψ).preimage (contDiff_insertNth i t).continuous)
          exact this h1
        simpa [Fin.removeNth] using hP.inside h2 (i.succAbove j) hkB
    · have hnew : ∀ k ∈ insert i B, k ≠ i → ∀ u ∈ Metric.closedBall c s, ∀ v ∈ Q k,
          1 / 25 ≤ ‖u - v‖ := by
        intro k _ hki u hu v hv
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        have h1 := hfar j v hv
        have h2 : ‖u - y'‖ ≤ 3 * s := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hu
          have := norm_sub_le_norm_sub_add_norm_sub u c y'
          linarith
        have h3 := norm_sub_le_norm_sub_add_norm_sub v u y'
        rw [norm_sub_rev v u] at h3
        linarith
      intro k hk l hl hkl u hu v hv
      rcases eq_or_ne k i with rfl | hki
      · rw [Function.update_self] at hu
        rw [Function.update_of_ne hkl.symm] at hv
        exact hnew l hl hkl.symm u hu v hv
      · rw [Function.update_of_ne hki] at hu
        rcases eq_or_ne l i with rfl | hli
        · rw [Function.update_self] at hv
          rw [norm_sub_rev]
          exact hnew k hk hki v hv u hu
        · rw [Function.update_of_ne hli] at hv
          exact hP.sep k ((Finset.mem_insert.1 hk).resolve_left hki) l
            ((Finset.mem_insert.1 hl).resolve_left hli) hkl u hu v hv
  · -- the energy
    intro γ hγ
    set W0 := extW S (fun j => w (i.succAbove j)) B' with hW0
    have hW := integrable_extW hR.meas hR.bdd (w := fun j => w (i.succAbove j))
      (fun _ => hwc _) B' hχ.test
    -- kinetic energy
    have hkin : kinS (insert i B) ψ' = thetaKin / s ^ 2 + kinS B' χ := by
      have hins : insert i B = insert i (B'.map i.succAboveEmb) := by
        ext k
        rcases eq_or_ne k i with rfl | hk
        · simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          have : (∃ a ∈ B', i.succAboveEmb a = i.succAbove j) ↔ i.succAbove j ∈ B := by
            rw [← hB' j]
            constructor
            · rintro ⟨a, ha, e⟩
              rwa [← Fin.succAbove_right_injective e]
            · exact fun hj => ⟨j, hj, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_map, this]
      have hni : i ∉ B'.map i.succAboveEmb := by
        simp [Fin.succAbove_ne]
      rw [kinS, hins, Finset.sum_insert hni, Finset.sum_map]
      congr 1
      · rw [← integral_kin_packet c hs]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hψ', partialDeriv_prodFn_same i hχ.test hpC, norm_mul, mul_pow]
        rw [integral_removeNth_mul i (fun y => ‖χ y‖ ^ 2)
          (fun z => ‖fderiv ℝ (packet c s) z (EuclideanSpace.single a 1)‖ ^ 2), hχ.mass, one_mul]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
        simp only [Fin.succAboveEmb_apply, hψ', partialDeriv_prodFn_other i hχ.test hpC,
          norm_mul, mul_pow]
        rw [integral_removeNth_mul i (fun y => ‖partialDeriv χ j a y‖ ^ 2)
          (fun z => ‖packet c s z‖ ^ 2), integral_norm_sq_packet c hs, mul_one]
    -- potential energy
    have hpot : ∫ x, extW S w (insert i B) x * ‖ψ' x‖ ^ 2
        = (∫ y, W0 y * ‖χ y‖ ^ 2) + ∫ z, pot S χ z * ‖packet c s z‖ ^ 2 := by
      have hint := integrable_extW hR.meas hR.bdd hwc (insert i B) htest
      have hin : ∀ z, ∫ y, extW S w (insert i B) (i.insertNth z y) * ‖ψ' (i.insertNth z y)‖ ^ 2
          = ‖packet c s z‖ ^ 2 * (∫ y, W0 y * ‖χ y‖ ^ 2)
            + pot S χ z * ‖packet c s z‖ ^ 2 := by
        intro z
        have hI := integral_inter hχ.test hχ.mass S z
        have e1 : ∀ y, extW S w (insert i B) (i.insertNth z y) * ‖ψ' (i.insertNth z y)‖ ^ 2
            = ‖packet c s z‖ ^ 2 * (W0 y * ‖χ y‖ ^ 2
              + ((∑ j, 1 / ‖z - y j‖) - bg S z) * ‖χ y‖ ^ 2) := by
          intro y
          rw [(extW_insertNth S w hB' hiB z y).2, hnorm, Fin.removeNth_insertNth,
            Fin.insertNth_apply_same, hW0]
          ring
        simp only [e1]
        rw [integral_const_mul, integral_add hW hI.1, hI.2]
        ring
      have hp1 : Integrable fun z => ‖packet c s z‖ ^ 2 * ∫ y, W0 y * ‖χ y‖ ^ 2 := by
        refine Integrable.mul_const ?_ _
        exact (memLp_two_iff_integrable_sq_norm hpC.continuous.aestronglyMeasurable).1
          (hpC.continuous.memLp_of_hasCompactSupport hpS)
      rw [integral_ins i (K := fun x => extW S w (insert i B) x * ‖ψ' x‖ ^ 2) hint]
      simp only [hin]
      rw [integral_add hp1 hpi, integral_mul_const, integral_norm_sq_packet c hs, one_mul]
    -- the gain
    have hmono : pot S χ y' ≤ pot S χ t := by
      have := hmin.2 t (rep_law_ne_top hχ.test t)
      rwa [rep_law_toReal_sub hχ.test, rep_law_toReal_sub hχ.test] at this
    have hgain : pot S χ y' + γ ≤ pot S χ t + w i t := by
      rcases hγ with h1 | ⟨h1, k, hki, hk⟩
      · linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        have := hmin.gain hR.meas hR.bdd (rep_law_ne_top hχ.test t)
          (hlaw j _ Metric.isClosed_closedBall.measurableSet hk)
        rw [rep_law_toReal_sub hχ.test, rep_law_toReal_sub hχ.test] at this
        have := hw0 i t
        linarith
    have hcost : 648 / 5 * Real.pi ^ 2 * (thetaNorm⁻¹ / s ^ 3) * s ^ 5 = K * s ^ 2 := by
      have := hs.ne'
      rw [hKdef]
      field_simp
    have htot : h ^ 2 * (thetaKin / s ^ 2) + K * s ^ 2
        ≤ (thetaKin + K + 1) * (s ^ 2 + h ^ 2 / s ^ 2) := by
      have h1 : 0 ≤ h ^ 2 / s ^ 2 := by positivity
      have h2 : h ^ 2 * (thetaKin / s ^ 2) = thetaKin * (h ^ 2 / s ^ 2) := by ring
      rw [h2]
      nlinarith [mul_nonneg hA0 (sq_nonneg s), mul_nonneg hK0 h1, sq_nonneg s]
    rw [hcost] at hple
    rw [en, hkin, hpot]
    rw [en] at hen
    linarith

/-- Lemma 2: all particles of `F` are replaced. -/
theorem exists_replace : ∃ C₂ > 0, ∀ {M : ℕ} {S : Set E3} {b s h : ℝ}
    {w : Fin M → E3 → ℝ} {B F : Finset (Fin M)} {Q : Fin M → Set E3} {ψ : Pos M → ℂ}
    {γ : Fin M → ℝ},
    Region S M → Roomy S → (∀ i, Continuous (w i)) → (∀ i y, 0 ≤ w i y) → b ≤ 1 / 1000 →
    0 < s → s ≤ b / 2 → 0 ≤ h → Placed S b B Q ψ → Disjoint B F →
    (∀ i ∈ F, ∀ t ∈ Q i, γ i ≤ w i t ∨
      γ i ≤ 13 ∧ ∃ j ∉ F, Q j ⊆ Metric.closedBall t (6 / 100)) →
    ∃ (Q' : Fin M → Set E3) (ψ' : Pos M → ℂ), Placed S b (B ∪ F) Q' ψ' ∧
      (∀ j ∉ F, Q' j = Q j) ∧
      (∀ j ∈ F, ∃ c, Q' j = Metric.closedBall c s ∧ Metric.closedBall c s ⊆ interior S) ∧
      en h (extW S w (B ∪ F)) (B ∪ F) ψ'
        ≤ en h (extW S w B) B ψ + ∑ i ∈ F, (C₂ * (s ^ 2 + h ^ 2 / s ^ 2) - γ i) := by
  obtain ⟨C₂, hC, H⟩ := exists_replace_one
  refine ⟨C₂, hC, ?_⟩
  intro M S b s h w B F Q ψ γ hR hS hwc hw0 hb hs hsb hh hP hBF hγ
  induction F using Finset.induction_on with
  | empty => exact ⟨Q, ψ, by simpa using hP, by simp, by simp, by simp⟩
  | insert i F hi ih =>
    obtain ⟨hiB, hBF'⟩ := Finset.disjoint_insert_right.1 hBF
    obtain ⟨Q₁, ψ₁, hP₁, hQ₁, hF₁, he₁⟩ := ih hBF' fun k hk t ht => by
      rcases hγ k (Finset.mem_insert_of_mem hk) t ht with h1 | ⟨h1, j, hj, h2⟩
      · exact .inl h1
      · exact .inr ⟨h1, j, fun h => hj (Finset.mem_insert_of_mem h), h2⟩
    have hiBF : i ∉ B ∪ F := by simp [hiB, hi]
    obtain ⟨t, ht, c, ψ₂, hc, hP₂, he₂⟩ := H hR hS hwc hw0 hb hs hsb hh hP₁ hiBF
    have e : B ∪ insert i F = insert i (B ∪ F) := Finset.union_insert _ _ _
    refine ⟨_, ψ₂, e ▸ hP₂, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := not_or.1 (mt Finset.mem_insert.2 hj)
      rw [Function.update_of_ne h1, hQ₁ j h2]
    · rcases eq_or_ne j i with rfl | hji
      · exact ⟨c, Function.update_self .., hc⟩
      · rw [Function.update_of_ne hji]
        exact hF₁ j ((Finset.mem_insert.1 hj).resolve_left hji)
    · have h3 := he₂ (γ i) (by
        rw [hQ₁ i hi] at ht
        rcases hγ i (Finset.mem_insert_self _ _) t ht with h1 | ⟨h1, j, hj, h2⟩
        · exact .inl h1
        · obtain ⟨h4, h5⟩ := not_or.1 (mt Finset.mem_insert.2 hj)
          exact .inr ⟨h1, j, h4, by rwa [hQ₁ j h5]⟩)
      rw [e, Finset.sum_insert hi]
      linarith

/-- Small bumps at distinct points: a start for `exists_replace` with `B = ∅`. -/
theorem exists_bumps {M : ℕ} {S : Set E3} (hm : MeasurableSet S) (hb : Bornology.IsBounded S)
    {x : Pos M} (hx : Function.Injective x) {b δ : ℝ} (hb0 : 0 < b) (hδ : 0 < δ) (h : ℝ) :
    ∃ (Q : Fin M → Set E3) (ψ : Pos M → ℂ), Placed S b ∅ Q ψ ∧
      en h (extW S 0 ∅) ∅ ψ ≤ jell S x + δ := by
  have hcont : ContinuousAt (fun y : Pos M => jell S y) x := by
    have hbg := continuous_bg hm hb
    have hc : ContinuousAt (fun y : Pos M => coul y) x := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
      have hij : x i ≠ x j := fun e => (Finset.mem_filter.1 hj).2.ne (hx e)
      have hd : Continuous fun y : Pos M => y i - y j :=
        (continuous_apply i).sub (continuous_apply j)
      exact continuousAt_const.div hd.norm.continuousAt (norm_ne_zero_iff.2 (sub_ne_zero.2 hij))
    exact (hc.sub (continuous_finsetSum _ fun i _ =>
      hbg.comp (continuous_apply i)).continuousAt).add continuousAt_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hcont δ hδ
  set r := min (ρ / 2) (b / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hrρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrb : r ≤ b / 2 := min_le_right _ _
  set ψ : Pos M → ℂ := fun y => ∏ i, packet (x i) r (y i) with hψ
  have hsupp : ∀ y, ψ y ≠ 0 → ∀ j, y j ∈ Metric.closedBall (x j) r := by
    intro y hy j
    exact packet_ne_zero hr0 fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  have htest : IsTestFunction ψ := by
    refine ⟨?_, ?_⟩
    · exact contDiff_prod fun i _ => (contDiff_packet (x i) r).comp
        (contDiff_apply ℝ (fun _ => E3) i)
    · refine HasCompactSupport.intro (isCompact_univ_pi fun j => isCompact_closedBall (x j) r)
        fun y hy => ?_
      by_contra h0
      exact hy fun j _ => hsupp y h0 j
  have hmass : ∫ y, ‖ψ y‖ ^ 2 = 1 := by
    simp only [hψ, norm_prod, ← Finset.prod_pow]
    rw [integral_fintype_prod_volume_eq_prod (fun i z => ‖packet (x i) r z‖ ^ 2)]
    exact Finset.prod_eq_one fun i _ => integral_norm_sq_packet (x i) hr0
  refine ⟨fun j => Metric.closedBall (x j) r, ψ, ⟨⟨htest, hmass⟩, fun _ => isCompact_closedBall _ _,
    fun j u hu v hv => ?_, hsupp, fun _ _ j hj => by simp at hj, fun i hi => by simp at hi⟩, ?_⟩
  · rw [← dist_eq_norm]
    have := dist_triangle_right u v (x j)
    rw [Metric.mem_closedBall] at hu hv
    linarith
  have hw : extW S (0 : Fin M → E3 → ℝ) ∅ = jell S := by
    funext y
    simp [extW]
  have hk : kinS (∅ : Finset (Fin M)) ψ = 0 := by simp [kinS]
  rw [en, hk, hw, mul_zero, zero_add]
  have hn := integrable_norm_sq htest
  calc ∫ y, jell S y * ‖ψ y‖ ^ 2
      ≤ ∫ y, (jell S x + δ) * ‖ψ y‖ ^ 2 := by
        refine integral_mono (integrable_jell hm hb htest) (hn.const_mul _) fun y => ?_
        by_cases h0 : ψ y = 0
        · simp [h0]
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 : dist y x < ρ := by
            refine lt_of_le_of_lt ((dist_pi_le_iff hr0.le).2 fun j => ?_) hrρ
            exact hsupp y h0 j
          have h2 := hball h1
          rw [Real.dist_eq, abs_lt] at h2
          linarith [h2.2]
    _ = jell S x + δ := by rw [integral_const_mul, hmass, mul_one]

end Results.DiluteGas
