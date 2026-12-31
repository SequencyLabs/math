/-
D69N formalization, node K10 (`K10_MeanField`): the mean field of an array of neutral cells.  Proved
here from the nodes K2 (`K2_FieldLemma`) and K3 (`K3_ChargeBounds`), which are proved.
-/
module

public import D69N.Route.ChargeBounds
public import D69N.Route.MeanFieldAux

/-!
# K10: the mean field of an array of cells

The reference charge of a site is the mean of `chg (Y i) univ c` over configurations `c` in the
state `u i 0`, so the potentials, the numbers `v_{il}` and the integrals `∫ refPot_i dρ` are means
of `pot w (chg …)` and `D_w(chg …, ρ)`.

1. K3 inside the mean bounds `v_{il}` and `refPot_i`.
2. `K10.field_sum`: the field lemma K2 with `A_{il} = C b² |y_i - y_l|⁻³` off the diagonal and
   `C/d` on it bounds `∑_i D_w(σ_i, ρ)²` for neutral charges `σ_i` in the balls.  For the mean over
   the reference states one chooses for every site a configuration at which the integrand is at
   least its mean.
3. `∑_{i neutral} ∫ refPot_i dρ = ∫ B_w dρ - ∑_{i charged} ∫ refPot_i dρ`.  The last sum is at most
   `∑_{i charged} D_w(σ_i(c_i), ρ)` for suitable configurations `c_i`, hence at most
   `D_w(ρ,ρ)/8 + 2 C κ' |charged|`; and `B_w` varies by at most `C κ'` over a ball.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace K10

variable {n k r Z : ℕ} {q : Quality} {b η e c₀ s : ℝ} {y : E3} {Y : Finset E3} {w : E3 → ℝ}
  {u : Fin (r + 1) → Wavefn Z}

/-! ## One cell -/

/-- The charge of a cell with the right number of electrons is neutral, in the ball, and has total
variation at most `2 Z₀`. -/
theorem chg_cell (hc : IsCell q b η y Y Z u e) (hb : 0 < b) {S : Finset (Fin n)} (hS : S.card = Z)
    {x : Pos n} (hx : ∀ j ∈ S, ‖x j - y‖ ≤ b) :
    NeutralIn y b (chg Y S x) ∧ absCharge (chg Y S x) ≤ 2 * q.Z₀ := by
  refine ⟨neutralIn_chg (hS.trans hc.card_eq.symm) (fun a ha => (hc.near a ha).trans (by linarith))
    hx, (absCharge_chg_le Y S x).trans ?_⟩
  have h : (Z : ℝ) ≤ q.Z₀ := by exact_mod_cast hc.card_le
  rw [hS, hc.card_eq]
  linarith

/-- The reference state lives on configurations in the ball of radius `b`. -/
theorem mem_ball_of_ne (hc : IsCell q b η y Y Z u e) (hb : 0 < b) (t : Spin Z) (c : Pos Z)
    (h : u 0 t c ≠ 0) : c ∈ {c : Pos Z | ∀ j, ‖c j - y‖ ≤ b} := fun j => by
  have h1 := hc.supp 0 t c h j (Finset.mem_univ j)
  rw [Metric.mem_closedBall, dist_eq_norm] at h1
  linarith

theorem measurable_pot_chg (hw : IsKernel c₀ s w) (z : E3) :
    Measurable fun c : Pos k => pot w (chg Y Finset.univ c) z := by
  simp only [pot_chg]
  exact measurable_const.sub
    (Finset.measurable_sum _ fun j _ => hw.meas.comp (measurable_const.sub (measurable_pi_apply j)))

/-- `D_w(chg, ρ) = ∫ (potential of chg) dρ`. -/
theorem Dw_chg_eq (hw : IsKernel c₀ s w) (Y : Finset E3) (c : Pos k) (ρ : Charge) :
    Dw w (chg Y Finset.univ c) ρ = ∑ a ∈ ρ.support, ρ a * pot w (chg Y Finset.univ c) a :=
  Dw_comm hw.even _ ρ

theorem measurable_Dw_chg (hw : IsKernel c₀ s w) (ρ : Charge) :
    Measurable fun c : Pos k => Dw w (chg Y Finset.univ c) ρ := by
  simp only [Dw_chg_eq hw]
  exact Finset.measurable_sum _ fun a _ => (measurable_pot_chg hw a).const_mul _

theorem ratio_nonneg (hw : IsKernel c₀ s w) : 0 ≤ c₀ / s := (hw.nonneg 0).trans (hw.le_const 0)

theorem absCharge_univ_le (Y : Finset E3) (c : Pos k) :
    absCharge (chg Y Finset.univ c) ≤ Y.card + k := by
  simpa using absCharge_chg_le Y Finset.univ c

theorem integrable_pot (hc : IsCell q b η y Y Z u e) (hw : IsKernel c₀ s w) (z : E3) (t : Spin Z) :
    Integrable fun c => pot w (chg Y Finset.univ c) z * ‖u 0 t c‖ ^ 2 :=
  integrable_mean (hc.frame.1 0) (measurable_pot_chg hw z) (fun c => (abs_pot_le hw _ z).trans
    (mul_le_mul_of_nonneg_left (absCharge_univ_le Y c) (ratio_nonneg hw))) t

theorem abs_Dw_chg_le (hw : IsKernel c₀ s w) (Y : Finset E3) (ρ : Charge) (c : Pos k) :
    |Dw w (chg Y Finset.univ c) ρ| ≤ c₀ / s * ((Y.card + k) * absCharge ρ) :=
  (abs_Dw_le hw _ ρ).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (absCharge_univ_le Y c) (absCharge_nonneg ρ)) (ratio_nonneg hw))

theorem integrable_Dw (hc : IsCell q b η y Y Z u e) (hw : IsKernel c₀ s w) (ρ : Charge)
    (t : Spin Z) : Integrable fun c => Dw w (chg Y Finset.univ c) ρ * ‖u 0 t c‖ ^ 2 :=
  integrable_mean (hc.frame.1 0) (measurable_Dw_chg hw ρ) (abs_Dw_chg_le hw Y ρ) t

theorem integrable_Dw_sq (hc : IsCell q b η y Y Z u e) (hw : IsKernel c₀ s w) (ρ : Charge)
    (t : Spin Z) : Integrable fun c => Dw w (chg Y Finset.univ c) ρ ^ 2 * ‖u 0 t c‖ ^ 2 :=
  integrable_mean (hc.frame.1 0) ((measurable_Dw_chg hw ρ).pow_const 2)
    (fun c => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_Dw_chg_le hw Y ρ c) 2) t

/-! ## The array -/

variable {A : Arr} {d row : ℝ}

/-- The reference potential is the mean of the potentials of the configurations. -/
theorem refPot_eq (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (i : Fin A.m) (z : E3) :
    A.refPot w i z = mean (A.u i 0) fun c => pot w (chg (A.Y i) Finset.univ c) z := by
  have hc := hA.cell i
  have h1 := nSq_eq_one hc.frame 0
  have hi : ∀ t, Integrable fun c : Pos (A.Z i) =>
      (∑ a ∈ A.Y i, w (z - a)) * ‖A.u i 0 t c‖ ^ 2 := fun t =>
    (integrable_sq (hc.frame.1 0) t).const_mul _
  have h2 := mean_sub hi fun t => ((hi t).sub (integrable_pot hc hw z t)).congr
    (Filter.Eventually.of_forall fun c => (sub_mul _ _ _).symm)
  rw [mean_const h1] at h2
  simp only [pot_chg, sub_sub_cancel] at h2 ⊢
  rw [h2, Arr.refPot]

/-- `∫ refPot_i dρ` is the mean of `D_w(σ_i, ρ)` over the reference state. -/
theorem sum_refPot (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (i : Fin A.m) (ρ : Charge) :
    (ρ.sum fun a t => t * A.refPot w i a)
      = mean (A.u i 0) fun c => Dw w (chg (A.Y i) Finset.univ c) ρ := by
  simp only [Dw_chg_eq hw, Finsupp.sum, refPot_eq hA hw]
  exact (mean_sum _ _ fun a _ => integrable_pot (hA.cell i) hw a).symm

theorem abs_refPot_le (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (i : Fin A.m) (z : E3) :
    |A.refPot w i z| ≤ c₀ / s * (2 * q.Z₀) := by
  have hc := hA.cell i
  rw [refPot_eq hA hw]
  refine abs_mean_le (Ω := Set.univ) (hc.frame.1 0) (nSq_eq_one hc.frame 0)
    (fun _ _ _ => Set.mem_univ _) fun c _ => (abs_pot_le hw _ z).trans
      (mul_le_mul_of_nonneg_left ((absCharge_univ_le _ c).trans ?_) (ratio_nonneg hw))
  have h : (A.Z i : ℝ) ≤ q.Z₀ := by exact_mod_cast hc.card_le
  rw [hc.card_eq]
  linarith

theorem measurable_refPot (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (i : Fin A.m) :
    Measurable (A.refPot w i) := by
  unfold Arr.refPot mean
  refine Measurable.sub (Finset.measurable_sum _ fun a _ =>
    hw.meas.comp (measurable_id.sub_const a)) (Finset.measurable_sum _ fun t _ => ?_)
  have hm := ((hA.cell i).frame.1 0 t).aestronglyMeasurable
  have h : ∀ z : E3, ∫ c, (∑ j, w (z - c j)) * ‖A.u i 0 t c‖ ^ 2
      = ∫ c, (∑ j, w (z - c j)) * ‖hm.mk _ c‖ ^ 2 := fun z =>
    integral_congr_ae (hm.ae_eq_mk.mono fun c hc => by simp only [hc])
  simp only [h]
  have hf : Measurable fun p : E3 × Pos (A.Z i) =>
      (∑ j, w (p.1 - p.2 j)) * ‖hm.mk _ p.2‖ ^ 2 :=
    (Finset.measurable_sum _ fun j _ => hw.meas.comp
      (measurable_fst.sub ((measurable_pi_apply j).comp measurable_snd))).mul
      ((hm.stronglyMeasurable_mk.measurable.comp measurable_snd).norm.pow_const 2)
  exact hf.stronglyMeasurable.integral_prod_right.measurable

/-- `v_{il}` is a mean over the reference states of both sites. -/
theorem v_eq (hA : A.Ok q b η d row) (hw : IsKernel c₀ s w) (i l : Fin A.m) :
    A.v w i l = mean (A.u i 0) fun c => mean (A.u l 0) fun c' =>
      Dw w (chg (A.Y l) Finset.univ c') (chg (A.Y i) Finset.univ c) := by
  have hc := hA.cell i
  simp only [← sum_refPot hA hw, sum_chg]
  rw [mean_sub (fun t => (integrable_sq (hc.frame.1 0) t).const_mul _), mean_const
    (nSq_eq_one hc.frame 0), Arr.v]
  refine integrable_mean (hc.frame.1 0) (Finset.measurable_sum _ fun j _ =>
    (measurable_refPot hA hw l).comp (measurable_pi_apply j)) fun c =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_refPot_le hA hw l _)

/-! ## The estimates -/

/-- The interaction of the mean charges of two sites is `O(b²/r³)`. -/
theorem abs_v_le {C : ℝ} (hC : 0 ≤ C) (hA : A.Ok q b η d row) (hb : 0 < b)
    (hw : IsKernel c₀ s w)
    (h2 : ∀ (y y' : E3) (σ ρ : Charge), NeutralIn y b σ → NeutralIn y' b ρ → d ≤ ‖y - y'‖ →
      |Dw w σ ρ| ≤ C * (absCharge σ * absCharge ρ) * b ^ 2 / ‖y - y'‖ ^ 3)
    {i l : Fin A.m} (hil : i ≠ l) :
    |A.v w i l| ≤ C * (2 * q.Z₀) ^ 2 * b ^ 2 / ‖A.y i - A.y l‖ ^ 3 := by
  rw [v_eq hA hw]
  have hi := hA.cell i
  have hl := hA.cell l
  refine abs_mean_le (hi.frame.1 0) (nSq_eq_one hi.frame 0) (mem_ball_of_ne hi hb) fun c hc =>
    abs_mean_le (hl.frame.1 0) (nSq_eq_one hl.frame 0) (mem_ball_of_ne hl hb) fun c' hc' => ?_
  have h3 := chg_cell hi hb (Finset.card_fin _) fun j _ => hc j
  have h4 := chg_cell hl hb (Finset.card_fin _) fun j _ => hc' j
  rw [Dw_comm hw.even]
  refine (h2 _ _ _ _ h3.1 h4.1 (hA.sep i l hil)).trans ?_
  have := absCharge_nonneg (chg (A.Y i) Finset.univ c)
  have := absCharge_nonneg (chg (A.Y l) Finset.univ c')
  rw [sq (2 * (q.Z₀ : ℝ))]
  gcongr
  · exact h3.2
  · exact h4.2

/-- The mean potential of a site is `O(b/r²)` on the ball of another site. -/
theorem abs_refPot_far {C : ℝ} (hC : 0 ≤ C) (hA : A.Ok q b η d row) (hb : 0 < b)
    (hd : 16 * b ≤ d) (hw : IsKernel c₀ s w)
    (h1 : ∀ (y z : E3) (ρ : Charge), NeutralIn y b ρ → d / 2 ≤ ‖z - y‖ →
      |pot w ρ z| ≤ C * absCharge ρ * b / ‖z - y‖ ^ 2)
    {i l : Fin A.m} (hil : i ≠ l) {z : E3} (hz : ‖z - A.y l‖ ≤ b) :
    |A.refPot w i z| ≤ C * (8 * q.Z₀) * b / ‖A.y i - A.y l‖ ^ 2 := by
  have hi := hA.cell i
  have hs := hA.sep i l hil
  have hr : ‖A.y i - A.y l‖ / 2 ≤ ‖z - A.y i‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (A.y i) z (A.y l)
    rw [norm_sub_rev (A.y i) z] at this
    linarith
  have hr0 : 0 < ‖A.y i - A.y l‖ := by linarith
  rw [refPot_eq hA hw]
  refine abs_mean_le (hi.frame.1 0) (nSq_eq_one hi.frame 0) (mem_ball_of_ne hi hb) fun c hc => ?_
  have h3 := chg_cell hi hb (Finset.card_fin _) fun j _ => hc j
  refine (h1 _ z _ h3.1 (by linarith)).trans ?_
  have := absCharge_nonneg (chg (A.Y i) Finset.univ c)
  calc _ ≤ C * (2 * q.Z₀) * b / (‖A.y i - A.y l‖ / 2) ^ 2 := by
        gcongr
        exact h3.2
    _ = _ := by field_simp; ring

/-- `κ' = 1/d + b² row` bounds the row sums. -/
theorem sum_row_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hA : A.Ok q b η d row) (hd : 0 < d)
    (i : Fin A.m) : a / d + ∑ l with l ≠ i, c * b ^ 2 / ‖A.y i - A.y l‖ ^ 3
      ≤ (a + c) * (1 / d + b ^ 2 * row) := by
  have h : ∑ l with l ≠ i, c * b ^ 2 / ‖A.y i - A.y l‖ ^ 3 ≤ c * b ^ 2 * row := by
    calc _ = c * b ^ 2 * ∑ l with l ≠ i, 1 / ‖A.y i - A.y l‖ ^ 3 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => (mul_one_div _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA.row_le i) (by positivity)
  have h1 : 0 ≤ a * (b ^ 2 * row) := mul_nonneg ha (mul_nonneg (sq_nonneg b) hA.row_nonneg)
  have h2 : 0 ≤ c * (1 / d) := by positivity
  rw [div_eq_mul_one_div]
  nlinarith

/-- The field lemma for neutral charges in the balls of the sites. -/
theorem field_sum {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hA : A.Ok q b η d row) (hd : 0 < d)
    (hw : IsKernel c₀ (d / 4) w)
    (h2 : ∀ (y y' : E3) (σ ρ : Charge), NeutralIn y b σ → NeutralIn y' b ρ → d ≤ ‖y - y'‖ →
      |Dw w σ ρ| ≤ C * (absCharge σ * absCharge ρ) * b ^ 2 / ‖y - y'‖ ^ 3)
    (I : Finset (Fin A.m)) (σ : Fin A.m → Charge) (ρ : Charge)
    (hσ : ∀ i ∈ I, NeutralIn (A.y i) b (σ i) ∧ absCharge (σ i) ≤ N) :
    ∑ i ∈ I, Dw w (σ i) ρ ^ 2
      ≤ (4 * c₀ * N ^ 2 + C * N ^ 2) * (1 / d + b ^ 2 * row) * Dw w ρ ρ := by
  classical
  have hc₀ : 0 ≤ c₀ := by
    have h := ratio_nonneg hw
    by_contra! hc
    exact absurd h (not_le.2 (div_neg_of_neg_of_pos hc (by positivity)))
  obtain ⟨-, -, -, -, -, h6⟩ := K2_FieldLemma_holds c₀ (d / 4) w hw
  have hκ : 0 ≤ 1 / d + b ^ 2 * row :=
    add_nonneg (by positivity) (mul_nonneg (sq_nonneg b) hA.row_nonneg)
  refine h6 (Fin A.m) I σ ρ (fun i l => if i = l then 4 * c₀ * N ^ 2 / d else
    C * N ^ 2 * b ^ 2 / ‖A.y i - A.y l‖ ^ 3) _ (fun i hi l hl => ?_) (fun i _ l _ => ?_)
    (mul_nonneg (by positivity) hκ) fun i hi => ?_
  · have hpi := absCharge_nonneg (σ i)
    have hpl := absCharge_nonneg (σ l)
    split_ifs with h
    · subst h
      calc _ ≤ c₀ / (d / 4) * (absCharge (σ i) * absCharge (σ i)) := abs_Dw_le hw _ _
        _ ≤ c₀ / (d / 4) * (N * N) := by gcongr <;> exact (hσ i hi).2
        _ = _ := by field_simp
    · refine (h2 _ _ _ _ (hσ i hi).1 (hσ l hl).1 (hA.sep i l h)).trans ?_
      rw [sq N]
      gcongr
      · exact (hσ i hi).2
      · exact (hσ l hl).2
  · simp only [eq_comm (a := i), norm_sub_rev (A.y i)]
  · refine le_trans ?_ (sum_row_le (a := 4 * c₀ * N ^ 2) (c := C * N ^ 2) (by positivity)
      (by positivity) hA hd i)
    calc _ ≤ ∑ l, if i = l then 4 * c₀ * N ^ 2 / d else
          C * N ^ 2 * b ^ 2 / ‖A.y i - A.y l‖ ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun l _ _ => by
            split_ifs <;> positivity
      _ = _ := by
          rw [Finset.sum_ite, Finset.filter_eq, ite_eq_left (Finset.mem_univ i),
            Finset.sum_singleton]
          simp only [eq_comm (a := i)]

/-- The mean potential varies by at most `C κ'` over the ball of a site. -/
theorem abs_B_sub_le {C : ℝ} (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hA : A.Ok q b η d row) (hb : 0 < b)
    (hd : 16 * b ≤ d) (hw : IsKernel c₀ (d / 4) w)
    (h3 : ∀ (y z z' : E3) (ρ : Charge), NeutralIn y b ρ → ‖z - z'‖ ≤ 2 * b → d ≤ ‖z - y‖ →
      |pot w ρ z - pot w ρ z'| ≤ C * absCharge ρ * b ^ 2 / ‖z - y‖ ^ 3)
    (i : Fin A.m) {z : E3} (hz : ‖z - A.y i‖ ≤ b) :
    |A.B w (A.y i) - A.B w z|
      ≤ (16 * c₀ * q.Z₀ + 2 * C * q.Z₀) * (1 / d + b ^ 2 * row) := by
  classical
  have hd0 : 0 < d := by linarith
  refine le_trans ?_ (sum_row_le (a := 16 * c₀ * q.Z₀) (c := 2 * C * q.Z₀) (by positivity)
      (by positivity) hA hd0 i)
  rw [Arr.B, Arr.B, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h4 := abs_refPot_le hA hw i (A.y i)
    have h5 := abs_refPot_le hA hw i z
    calc _ ≤ |A.refPot w i (A.y i)| + |A.refPot w i z| := abs_sub _ _
      _ ≤ c₀ / (d / 4) * (2 * q.Z₀) + c₀ / (d / 4) * (2 * q.Z₀) := add_le_add h4 h5
      _ = _ := by field_simp; ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.filter_ne' Finset.univ i]
    refine Finset.sum_le_sum fun l hl => ?_
    have hc := hA.cell l
    have hil : i ≠ l := (Finset.ne_of_mem_erase hl).symm
    rw [refPot_eq hA hw, refPot_eq hA hw, ← mean_sub (integrable_pot hc hw _)
      (integrable_pot hc hw _)]
    refine abs_mean_le (hc.frame.1 0) (nSq_eq_one hc.frame 0) (mem_ball_of_ne hc hb) fun c hx => ?_
    have h4 := chg_cell hc hb (Finset.card_fin _) fun j _ => hx j
    refine (h3 _ _ _ _ h4.1 (by rw [norm_sub_rev]; linarith) (hA.sep i l hil)).trans ?_
    have := hA.sep i l hil
    calc _ ≤ C * (2 * q.Z₀) * b ^ 2 / ‖A.y i - A.y l‖ ^ 3 := by gcongr; exact h4.2
      _ = _ := by ring

/-- `∫ f dρ` for the charged defects `ρ` of a labelled configuration. -/
theorem sum_defects {m : ℕ} (Y : Fin m → Finset E3) (Z : Fin m → ℕ)
    (lab : Fin n → Option (Fin m)) (x : Pos n) (f : E3 → ℝ) :
    ((defects Y Z lab x).sum fun a t => t * f a)
      = ∑ i with (grp lab (some i)).card ≠ Z i,
          (∑ a ∈ Y i, f a - ∑ j ∈ grp lab (some i), f (x j)) - ∑ j ∈ grp lab none, f (x j) := by
  have h : ∀ ρ : Charge, (ρ.sum fun a t => t * f a) = Finsupp.linearCombination ℝ f ρ :=
    fun ρ => by rw [Finsupp.linearCombination_apply]; rfl
  simp only [← sum_chg, h]
  rw [defects, map_sub, map_sum, map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]

/-- `∑_{i ∈ I} ∫ refPot_i dρ ≤ U/8 + 2 T |I|`, if `∑_{i ∈ I} D_w(σ_i, ρ)² ≤ T U` for all neutral
charges `σ_i` of the cells. -/
theorem sum_refPot_le {T U : ℝ} (hT : 0 < T) (hA : A.Ok q b η d row) (hb : 0 < b)
    (hw : IsKernel c₀ s w) (I : Finset (Fin A.m)) (ρ : Charge)
    (h : ∀ σ : Fin A.m → Charge,
      (∀ i ∈ I, NeutralIn (A.y i) b (σ i) ∧ absCharge (σ i) ≤ 2 * q.Z₀) →
      ∑ i ∈ I, Dw w (σ i) ρ ^ 2 ≤ T * U) :
    ∑ i ∈ I, (ρ.sum fun a t => t * A.refPot w i a) ≤ U / 8 + 2 * T * I.card := by
  have hex : ∀ i, ∃ σ : Charge, (NeutralIn (A.y i) b σ ∧ absCharge σ ≤ 2 * q.Z₀) ∧
      (ρ.sum fun a t => t * A.refPot w i a) ≤ Dw w σ ρ := fun i => by
    have hc := hA.cell i
    obtain ⟨c, hx, hle⟩ := exists_mean_le (hc.frame.1 0) (nSq_eq_one hc.frame 0)
      (mem_ball_of_ne hc hb) (integrable_Dw hc hw ρ)
    exact ⟨_, chg_cell hc hb (Finset.card_fin _) fun j _ => hx j,
      (sum_refPot hA hw i ρ).trans_le hle⟩
  choose σ hσ hle using hex
  have h1 := h σ fun i _ => hσ i
  have h2 : ∀ t : ℝ, t ≤ t ^ 2 / (8 * T) + 2 * T := fun t => by
    rw [← sub_nonneg, show t ^ 2 / (8 * T) + 2 * T - t = (t - 4 * T) ^ 2 / (8 * T) by
      field_simp; ring]
    positivity
  calc _ ≤ ∑ i ∈ I, (Dw w (σ i) ρ ^ 2 / (8 * T) + 2 * T) :=
        Finset.sum_le_sum fun i _ => (hle i).trans (h2 _)
    _ = (∑ i ∈ I, Dw w (σ i) ρ ^ 2) / (8 * T) + 2 * T * I.card := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
          mul_comm (2 * T)]
    _ ≤ T * U / (8 * T) + 2 * T * I.card := by gcongr
    _ = _ := by field_simp

/-- `∫ f dσ ≥ (Z - k) f(y) - (1 + Z₀) (1 + k) V` for the charge `σ` of a site with `k` electrons, if
`f` varies by at most `V` over the ball of the site. -/
theorem site_ge {V : ℝ} (hV : 0 ≤ V) (hc : IsCell q b η y Y Z u e) (hb : 0 < b)
    {S : Finset (Fin n)} {x : Pos n} (hx : ∀ j ∈ S, ‖x j - y‖ ≤ b) {f : E3 → ℝ}
    (hf : ∀ z, ‖z - y‖ ≤ b → |f y - f z| ≤ V) :
    ((Z : ℝ) - S.card) * f y - (1 + q.Z₀) * V * (1 + S.card) ≤ ∑ a ∈ Y, f a - ∑ j ∈ S, f (x j) := by
  have h1 : (Y.card : ℝ) * (f y - V) ≤ ∑ a ∈ Y, f a := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun a ha => by
      linarith [(abs_le.1 (hf a ((hc.near a ha).trans (by linarith)))).2]
  have h2 : ∑ j ∈ S, f (x j) ≤ (S.card : ℝ) * (f y + V) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j hj => by
      linarith [(abs_le.1 (hf (x j) (hx j hj))).1]
  have h3 : (Z : ℝ) ≤ q.Z₀ := by exact_mod_cast hc.card_le
  rw [hc.card_eq] at h1
  have h4 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h5 : (Z : ℝ) * V ≤ q.Z₀ * V := mul_le_mul_of_nonneg_right h3 hV
  have h6 : 0 ≤ (q.Z₀ : ℝ) * V * S.card := by positivity
  nlinarith

end K10

/-- **K10, mean field.**  For an array of cells with `16b ≤ d`, kernel length `d/4`,
`κ' = 1/d + b² row`, and a constant `C` depending only on the `Quality`:

1. `|v_{il}| ≤ C b² |y_i - y_l|⁻³`, and `|refPot_i(z)| ≤ C b |y_i - y_l|⁻²` for `|z - y_l| ≤ b`,
   `l ≠ i`;
2. for a labelled configuration whose electrons with label `i` are within `b` of `y_i`, with
   `ρ = defects`: `∑_{i neutral} D_w(σ_i,ρ)² ≤ C κ' D_w(ρ,ρ)`, both for the actual charges `σ_i` and
   in the mean over the reference states;
3. `∑_{i neutral} ∫ refPot_i dρ ≥ ∑_{i charged} (Z_i - k_i) B_w(y_i) - ∑_{ext} B_w(x_j) - D_w(ρ,ρ)/8
   - C κ' ∑_{i charged} (1 + k_i)`. -/
theorem K10_MeanField_holds : K10_MeanField := by
  intro q hq
  obtain ⟨C₁, hC₁, hK⟩ := K3_ChargeBounds_holds
  have hc₀ := hq.c₀
  obtain ⟨K, hK0⟩ : ∃ K : ℝ, K = 4 * q.c₀ * (2 * q.Z₀) ^ 2 + C₁ * (2 * q.Z₀) ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL0⟩ : ∃ L : ℝ, L = 16 * q.c₀ * q.Z₀ + 2 * C₁ * q.Z₀ := ⟨_, rfl⟩
  have hK' : 0 ≤ K := by rw [hK0]; positivity
  have hL' : 0 ≤ L := by rw [hL0]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = C₁ * (8 * q.Z₀) + 2 * (K + 1) + (1 + q.Z₀) * L := ⟨_, rfl⟩
  have hZL : 0 ≤ (1 + (q.Z₀ : ℝ)) * L := by positivity
  have hCZ : 0 ≤ C₁ * (8 * (q.Z₀ : ℝ)) := by positivity
  refine ⟨C, by rw [hC]; linarith, fun A b η d row w hA hb hd hw => ?_⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨hK1, hK2, hK3⟩ := hK q.c₀ (d / 4) b w hw (by positivity) hb
  have hv2 : ∀ (y y' : E3) (σ ρ : Charge), NeutralIn y b σ → NeutralIn y' b ρ → d ≤ ‖y - y'‖ →
      |Dw w σ ρ| ≤ C₁ * (absCharge σ * absCharge ρ) * b ^ 2 / ‖y - y'‖ ^ 3 :=
    fun y y' σ ρ hσ hρ h => hK2 y y' σ ρ hσ hρ (by linarith) (by linarith)
  have hκ0 : 0 < 1 / d + b ^ 2 * row :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sq_nonneg b) hA.row_nonneg)
  have hsum := fun I σ ρ hσ => K10.field_sum (N := 2 * q.Z₀) hC₁.le (by positivity) hA hd0 hw hv2
    I σ ρ hσ
  rw [← hK0] at hsum
  refine ⟨fun i l hil => ⟨(K10.abs_v_le hC₁.le hA hb hw hv2 hil).trans ?_, fun z hz =>
    (K10.abs_refPot_far hC₁.le hA hb hd hw (fun y z ρ hρ h => (hK1 y z ρ hρ (by linarith)
      (by linarith)).1) hil hz).trans ?_⟩, fun n lab x hx => ?_⟩
  · gcongr
    have : 0 ≤ 4 * q.c₀ * (2 * (q.Z₀ : ℝ)) ^ 2 := by positivity
    linarith
  · gcongr
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / d + b ^ 2 * row := ⟨_, rfl⟩
  rw [← hκ] at hκ0 hsum ⊢
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = defects A.Y A.Z lab x := ⟨_, rfl⟩
  have hU := Dw_self_nonneg hw ρ
  have hmem : ∀ i, ∀ j ∈ grp lab (some i), ‖x j - A.y i‖ ≤ b := fun i j hj =>
    hx j i (Finset.mem_filter.1 hj).2
  have hKC : K * κ * Dw w ρ ρ ≤ C * κ * Dw w ρ ρ := by
    gcongr
    linarith
  rw [← hρ]
  refine ⟨(hsum _ _ ρ fun i hi => K10.chg_cell (hA.cell i) hb (Finset.mem_filter.1 hi).2
    (hmem i)).trans hKC, ?_, ?_⟩
  · have hex : ∀ i, ∃ σ : Charge, (NeutralIn (A.y i) b σ ∧ absCharge σ ≤ 2 * q.Z₀) ∧
        (mean (A.u i 0) fun y => Dw w (chg (A.Y i) Finset.univ y) ρ ^ 2) ≤ Dw w σ ρ ^ 2 :=
      fun i => by
        have hc := hA.cell i
        obtain ⟨c, hx, hle⟩ := K10.exists_mean_le (hc.frame.1 0) (K10.nSq_eq_one hc.frame 0)
          (K10.mem_ball_of_ne hc hb) (K10.integrable_Dw_sq hc hw ρ)
        exact ⟨_, K10.chg_cell hc hb (Finset.card_fin _) fun j _ => hx j, hle⟩
    choose σ hσ hle using hex
    exact (Finset.sum_le_sum fun i _ => hle i).trans ((hsum _ σ ρ fun i _ => hσ i).trans hKC)
  · have h1 := K10.sum_refPot_le (T := (K + 1) * κ) (U := Dw w ρ ρ) (by positivity) hA hb hw
      (Finset.univ.filter fun i => (grp lab (some i)).card ≠ A.Z i) ρ fun σ hσ =>
        (hsum _ σ ρ hσ).trans (by gcongr; linarith)
    have h2 : ∑ i, (ρ.sum fun a t => t * A.refPot w i a) = ρ.sum fun a t => t * A.B w a := by
      simp only [Finsupp.sum, Arr.B, Finset.mul_sum]
      exact Finset.sum_comm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      fun i => (grp lab (some i)).card = A.Z i, hρ, K10.sum_defects, ← hρ] at h2
    have h3 := Finset.sum_le_sum (s := Finset.univ.filter fun i =>
      (grp lab (some i)).card ≠ A.Z i) fun i _ => K10.site_ge (V := L * κ) (by positivity)
        (hA.cell i) hb (hmem i) (f := A.B w) fun z hz => by
          rw [hκ, hL0]
          exact K10.abs_B_sub_le hC₁.le hc₀.le hA hb hd hw (fun y z z' ρ hρ h h' =>
            hK3 y z z' ρ hρ h (by linarith) (by linarith)) i hz
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    have h4 : ((Finset.univ.filter fun i => (grp lab (some i)).card ≠ A.Z i).card : ℝ)
        ≤ ∑ i with (grp lab (some i)).card ≠ A.Z i, (1 + ((grp lab (some i)).card : ℝ)) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => by simp
    set M : ℝ := ∑ i with (grp lab (some i)).card ≠ A.Z i, (1 + ((grp lab (some i)).card : ℝ))
    have h5 : 2 * ((K + 1) * κ) * ((Finset.univ.filter fun i =>
        (grp lab (some i)).card ≠ A.Z i).card : ℝ) ≤ 2 * ((K + 1) * κ) * M := by gcongr
    have hM : 0 ≤ M := (Nat.cast_nonneg _).trans h4
    have h6 : 0 ≤ C₁ * (8 * (q.Z₀ : ℝ)) * κ * M := by positivity
    have h7 : C * κ * M = C₁ * (8 * q.Z₀) * κ * M + 2 * ((K + 1) * κ) * M
        + (1 + q.Z₀) * (L * κ) * M := by rw [hC]; ring
    rw [h7]
    simp only [ne_eq] at *
    linarith

end D69N
