import Results.Exchange.SlabSize.Kernel

/-! The two integrals behind the main term (part of package B20). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N Set
open scoped ENNReal

namespace Results.Exchange
namespace Slab

variable {n : ℕ}

/-- The transverse weight `e^(-b χ(h, r))`. -/
def Tr (b h r : ℝ) : ℝ := Real.exp (-(b * chi h r))

/-- The transverse weight is positive. -/
theorem Tr_pos (b h r : ℝ) : 0 < Tr b h r := Real.exp_pos _

/-- The transverse weight is at most one. -/
theorem Tr_le_one {b h r : ℝ} (hb : 0 ≤ b) : Tr b h r ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb chi_nonneg))

/-- The transverse weight is continuous. -/
theorem continuous_Tr (b : ℝ) : Continuous (fun w : ℝ × ℝ => Tr b w.1 w.2) := by
  unfold Tr chi; fun_prop

attribute [local irreducible] Hl Tr

/-- Where the main kernel lives. -/
def Sm (a M : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {v | |v.2.2.1 - v.1| ≤ 2 ∧ v.1 ∈ Icc 0 a ∧ 1 ≤ Hl a v.1 ∧ Hl a v.1 ≤ M}

/-- The main weight. -/
def wm (b a : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (Hl a v.1)⁻¹ * (1 + v.2.1 + v.2.2.2) * Tr b (Hl a v.1) v.2.1 * Tr b (Hl a v.2.2.1) v.2.2.2

/-- The main kernel. -/
def kM (b M a : ℝ) : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := (Sm a M).indicator fun v => ENNReal.ofReal (wm b a v)

/-- The set of the main term is measurable. -/
theorem measurableSet_Sm (a M : ℝ) : MeasurableSet (Sm a M) := by
  have h := (continuous_Hl a).measurable
  have h1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Hl a v.1) := h.comp measurable_fst
  refine (measurableSet_le (by fun_prop : Measurable fun v : ℝ × ℝ × ℝ × ℝ => |v.2.2.1 - v.1|)
    measurable_const).inter ((measurable_fst measurableSet_Icc).inter
    ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))

/-- The kernel of the main term is measurable. -/
theorem measurable_kM (b M a : ℝ) : Measurable (kM b M a) := by
  have h := (continuous_Hl a).measurable
  have hT := (continuous_Tr b).measurable
  have h1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Hl a v.1) := h.comp measurable_fst
  have r1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => v.2.1) := by fun_prop
  have r2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.2) := by fun_prop
  have h2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Hl a v.2.2.1) :=
    h.comp (by fun_prop : Measurable fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1)
  have T1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Tr b (Hl a v.1) v.2.1) :=
    hT.comp (h1.prodMk r1)
  have T2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ => Tr b (Hl a v.2.2.1) v.2.2.2) :=
    hT.comp (h2.prodMk r2)
  refine Measurable.indicator ?_ (measurableSet_Sm a M)
  exact (((h1.inv.mul ((measurable_const.add r1).add r2)).mul T1).mul T2).ennreal_ofReal

/-- The kernel of the main term vanishes outside the window. -/
theorem kM_zero {b M a l r l' r' : ℝ}
    (h : ¬ (|l' - l| ≤ 2 ∧ l ∈ Icc 0 a ∧ 1 ≤ Hl a l ∧ Hl a l ≤ M)) :
    kM b M a (l, r, l', r') = 0 := indicator_of_notMem (show (l, r, l', r') ∉ Sm a M from h) _

/-- A kernel of the coordinates is measurable as a function of the two positions. -/
theorem measurable_ker2 (k : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (hk : Measurable k) (C : Fin n → E3)
    (a : ℝ) (p q : Fin n) : Measurable (Function.uncurry (fun y y' : E3 =>
      k (lon C a p q y, rad C a p q y, lon C a p q y', rad C a p q y'))) :=
  Measurable.comp hk (measurable_lon_rad C a p q)

/-- The main kernel as a function of the positions of the moving electrons. -/
def GM (b M : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) : E3 → E3 → ℝ≥0∞ := fun y y' =>
  kM b M a (lon C a p q y, rad C a p q y, lon C a p q y', rad C a p q y')

/-- The main kernel as a function of the positions is measurable. -/
theorem measurable_GM (b M : ℝ) (C : Fin n → E3) (a : ℝ) (p q : Fin n) :
    Measurable (Function.uncurry (GM b M C a p q)) := by
  have h := measurable_ker2 (n := n) (kM b M a) (measurable_kM b M a) C a p q
  unfold GM
  exact h

/-- The bounds of the transverse integrals with real weights. -/
def TrOK (A b : ℝ) : Prop := 0 < A ∧ ∀ h : ℝ, 0 ≤ h →
  (∫⁻ w : E2, ENNReal.ofReal (Tr b h ‖w‖) ≤ ENNReal.ofReal (A * (1 + h))) ∧
  ∫⁻ w : E2, ENNReal.ofReal (Tr b h ‖w‖ * (1 + ‖w‖))
    ≤ ENNReal.ofReal (A * (1 + h) ^ (3 / 2 : ℝ))

/-- The transverse bounds have a constant. -/
theorem exists_TrOK {b : ℝ} (hb : 0 < b) : ∃ A, TrOK A b := by
  unfold TrOK Tr
  exact transverse' hb

/-- The transverse weight of a point is measurable. -/
theorem measurable_Tr_norm (b h : ℝ) : Measurable (fun w : E2 => Tr b h ‖w‖) := by
  refine Continuous.measurable ?_
  unfold Tr chi
  fun_prop

/-- `(1 + H)^(3/2) ≤ 3 H^(3/2)` and the like. -/
theorem rpow32 {H c K : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) (hK : 0 ≤ K) (h : c ^ 3 ≤ K ^ 2) :
    (c * H) ^ (3 / 2 : ℝ) ≤ K * H ^ (3 / 2 : ℝ) := by
  rw [Real.mul_rpow hc hH]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hH _)
  refine (sq_le_sq₀ (Real.rpow_nonneg hc _) hK).1 ?_
  rw [← Real.rpow_natCast (c ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hc,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h

/-- The power three halves. -/
theorem rpow32_eq {H : ℝ} (hH : 0 < H) : H ^ (3 / 2 : ℝ) = H * √H := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH,
    Real.rpow_one]

/-- A kernel bound supported where `l` is in `[0, a]`. -/
theorem lintegral_Icc_bound {a c : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ≥0∞)
    (h : ∀ l, f l ≤ (Icc 0 a).indicator (fun _ => ENNReal.ofReal c) l) :
    ∫⁻ l, f l ≤ ENNReal.ofReal (c * a) := by
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul' ha]

/-- The integral of the main kernel. -/
theorem main_int {A b : ℝ} (hA : TrOK A b) {a M : ℝ} (ha : 0 ≤ a) {C : Fin n → E3}
    {p q : Fin n} (F : Frame C a p q) (hpq : p ≠ q) (g : Fin n → E3 → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Pos n, GM b M C a p q (x p) (x q) * ∏ i ∈ others p q, g i (x i)
      ≤ ENNReal.ofReal (112 * A ^ 2 * M ^ (3 / 2 : ℝ) * a)
        * ∏ i ∈ others p q, ∫⁻ y, g i y := by
  obtain ⟨A0', hT⟩ := hA
  set Q : ℝ → E2 → ℝ≥0∞ := fun l ρ =>
    if l ∈ Icc 0 a ∧ 1 ≤ Hl a l ∧ Hl a l ≤ M then
      ENNReal.ofReal (A * Tr b (Hl a l) ‖ρ‖ * (4 * (1 + ‖ρ‖) + 8 * √(Hl a l))) else 0 with hQ
  have Gf : ∀ z z' : Cyl, GM b M C a p q (F.φ z) (F.φ z')
      = kM b M a (z.1, ‖z.2‖, z'.1, ‖z'.2‖) := fun z z' => by
    unfold GM; rw [F.lon_eq, F.lon_eq, F.rad_eq, F.rad_eq]
  refine (kernel_le F hpq (measurable_GM b M C a p q) Q ?_ ?_ g hg).trans
    (mul_le_mul_left ?_ _)
  · intro z z' h
    rw [Gf]
    exact kM_zero fun hm => not_le.2 h hm.1
  · intro z l' hl
    obtain ⟨l, ρ⟩ := z
    simp only [Gf]
    simp only at hl
    by_cases hc : l ∈ Icc 0 a ∧ 1 ≤ Hl a l ∧ Hl a l ≤ M
    swap
    · have z0 : ∀ ρ' : E2, kM b M a (l, ‖ρ‖, l', ‖ρ'‖) = 0 := fun ρ' =>
        kM_zero fun hm => hc hm.2
      simp [z0]
    have Qe : Q l ρ = ENNReal.ofReal (A * Tr b (Hl a l) ‖ρ‖
        * (4 * (1 + ‖ρ‖) + 8 * √(Hl a l))) := by
      simp only [hQ]; exact ite_eq_left hc
    rw [Qe]
    set H := Hl a l with hH
    set H' := Hl a l' with hH'
    have H1 : 1 ≤ H := hc.2.1
    have H0 : 0 < H := by linarith
    have H'0 : 0 ≤ H' := Hl_nonneg a l'
    have H'H : H' ≤ H + 2 := Hl_window hl
    have mem : (l, ‖ρ‖, l', (0 : ℝ)) ∈ Sm a M := ⟨hl, hc⟩
    set c := H⁻¹ * Tr b H ‖ρ‖ with hcd
    have c0 : 0 ≤ c := mul_nonneg (inv_nonneg.2 H0.le) (Tr_pos _ _ _).le
    have e : ∀ ρ' : E2, kM b M a (l, ‖ρ‖, l', ‖ρ'‖)
        ≤ ENNReal.ofReal (c * (1 + ‖ρ‖)) * ENNReal.ofReal (Tr b H' ‖ρ'‖)
          + ENNReal.ofReal c * ENNReal.ofReal (Tr b H' ‖ρ'‖ * (1 + ‖ρ'‖)) := by
      intro ρ'
      have m : (l, ‖ρ‖, l', ‖ρ'‖) ∈ Sm a M := mem
      rw [kM, indicator_of_mem m, ← ENNReal.ofReal_mul (mul_nonneg c0 (by positivity)),
        ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg c0 (by positivity)) (Tr_pos _ _ _).le)
          (mul_nonneg c0 (mul_nonneg (Tr_pos _ _ _).le (by positivity)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have t : 0 ≤ c * Tr b H' ‖ρ'‖ := mul_nonneg c0 (Tr_pos _ _ _).le
      unfold wm
      simp only [← hH, ← hH']
      rw [hcd] at t ⊢
      nlinarith
    have m1 : Measurable (fun ρ' : E2 => ENNReal.ofReal (c * (1 + ‖ρ‖))
        * ENNReal.ofReal (Tr b H' ‖ρ'‖)) :=
      (measurable_Tr_norm b H').ennreal_ofReal.const_mul _
    refine (lintegral_mono e).trans ?_
    rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right (hT H' H'0).1 _)
      (mul_le_mul_right (hT H' H'0).2 _)).trans ?_
    have p1 : 0 ≤ A * (1 + H') := mul_nonneg A0'.le (by linarith)
    have p2 : 0 ≤ A * (1 + H') ^ (3 / 2 : ℝ) :=
      mul_nonneg A0'.le (Real.rpow_nonneg (by linarith) _)
    rw [← ENNReal.ofReal_mul (mul_nonneg c0 (by positivity)), ← ENNReal.ofReal_mul c0,
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg c0 (by positivity)) p1) (mul_nonneg c0 p2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : 1 + H' ≤ 4 * H := by linarith
    have b2 : (1 + H') ^ (3 / 2 : ℝ) ≤ 8 * (H * √H) := by
      refine (Real.rpow_le_rpow (by linarith) b1 (by norm_num)).trans ?_
      rw [← rpow32_eq H0]
      exact rpow32 H0.le (by norm_num) (by norm_num) (by norm_num)
    have s1 : c * (1 + ‖ρ‖) * (A * (1 + H')) ≤ c * (1 + ‖ρ‖) * (A * (4 * H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 A0'.le)
        (mul_nonneg c0 (by positivity))
    have s2 : c * (A * (1 + H') ^ (3 / 2 : ℝ)) ≤ c * (A * (8 * (H * √H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 A0'.le) c0
    refine (add_le_add s1 s2).trans (le_of_eq ?_)
    rw [hcd]
    field_simp
  · rw [show 112 * A ^ 2 * M ^ (3 / 2 : ℝ) * a = (112 * A ^ 2 * M ^ (3 / 2 : ℝ)) * a by ring]
    refine lintegral_Icc_bound ha _ fun l => ?_
    by_cases hc : l ∈ Icc 0 a ∧ 1 ≤ Hl a l ∧ Hl a l ≤ M
    swap
    · have z0 : ∀ ρ : E2, Q l ρ = 0 := fun ρ => by simp only [hQ]; exact ite_eq_right hc
      simp [z0]
    have Qe : ∀ ρ : E2, Q l ρ = ENNReal.ofReal (A * Tr b (Hl a l) ‖ρ‖
        * (4 * (1 + ‖ρ‖) + 8 * √(Hl a l))) := fun ρ => by simp only [hQ]; exact ite_eq_left hc
    rw [indicator_of_mem hc.1]
    set H := Hl a l with hH
    have H1 : 1 ≤ H := hc.2.1
    have H0 : 0 < H := by linarith
    have e : ∀ ρ : E2, 4 * Q l ρ
        = ENNReal.ofReal (16 * A) * ENNReal.ofReal (Tr b H ‖ρ‖ * (1 + ‖ρ‖))
          + ENNReal.ofReal (32 * A * √H) * ENNReal.ofReal (Tr b H ‖ρ‖) := by
      intro ρ
      have t := (Tr_pos b H ‖ρ‖).le
      have A0'' := A0'.le
      rw [Qe, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have m1 : Measurable (fun ρ : E2 => ENNReal.ofReal (16 * A)
        * ENNReal.ofReal (Tr b H ‖ρ‖ * (1 + ‖ρ‖))) :=
      (((measurable_Tr_norm b H).mul (measurable_const.add measurable_norm)).ennreal_ofReal
        ).const_mul _
    simp only [e]
    rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right (hT H H0.le).2 _)
      (mul_le_mul_right (hT H H0.le).1 _)).trans ?_
    have A0'' := A0'.le
    have p1 : 0 ≤ (1 + H) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : (1 + H) ^ (3 / 2 : ℝ) ≤ 3 * (H * √H) := by
      refine (Real.rpow_le_rpow (by linarith) (show 1 + H ≤ 2 * H by linarith)
        (by norm_num)).trans ?_
      rw [← rpow32_eq H0]
      exact rpow32 H0.le (by norm_num) (by norm_num) (by norm_num)
    have b2 : H * √H ≤ M ^ (3 / 2 : ℝ) := by
      rw [← rpow32_eq H0]
      exact Real.rpow_le_rpow H0.le hc.2.2 (by norm_num)
    have s := Real.sqrt_nonneg H
    have s1 : 16 * A * (A * (1 + H) ^ (3 / 2 : ℝ)) ≤ 16 * A * (A * (3 * (H * √H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 A0'') (by positivity)
    have s2 : 32 * A * √H * (A * (1 + H)) ≤ 32 * A * √H * (A * (2 * H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) A0'')
        (by positivity)
    have s3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 112 * A ^ 2 by positivity)
    refine (add_le_add s1 s2).trans (le_trans (le_of_eq ?_) s3)
    ring

/-- The integral of the main kernel over the set where the two transverse parts are close. -/
theorem near_int {A : ℝ} (hA : TrOK A 1) {a d : ℝ} (ha : 1 ≤ a) (hd : 0 < d) (hd1 : d ≤ 1)
    {C : Fin n → E3} {p q : Fin n} (F : Frame C a p q) (hpq : p ≠ q) (g : Fin n → E3 → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Pos n, (if ‖perp (C p) (ax C a p q) (x p) - perp (C p) (ax C a p q) (x q)‖
          < d * √a then GM 1 a C a p q (x p) (x q) else 0) * ∏ i ∈ others p q, g i (x i)
      ≤ ENNReal.ofReal (32 * Real.pi * A * d ^ 2 * a ^ (5 / 2 : ℝ))
        * ∏ i ∈ others p q, ∫⁻ y, g i y := by
  obtain ⟨A0', hT⟩ := hA
  have a0 : 0 ≤ a := by linarith
  have sa : 1 ≤ √a := Real.one_le_sqrt.2 ha
  set r := d * √a with hr
  have r0 : 0 ≤ r := by positivity
  set pp := perp (C p) (ax C a p q) with hpp
  have pm : Measurable pp := by
    refine Continuous.measurable ?_
    rw [hpp]; unfold perp; fun_prop
  set G : E3 → E3 → ℝ≥0∞ := fun y y' =>
    if ‖pp y - pp y'‖ < r then GM 1 a C a p q y y' else 0 with hG
  have Gm : Measurable (Function.uncurry G) := by
    have m : Measurable (fun w : E3 × E3 => ‖pp w.1 - pp w.2‖) :=
      ((pm.comp measurable_fst).sub (pm.comp measurable_snd)).norm
    exact Measurable.ite (measurableSet_lt m measurable_const) (measurable_GM 1 a C a p q)
      measurable_const
  set Q : ℝ → E2 → ℝ≥0∞ := fun l ρ =>
    if l ∈ Icc 0 a ∧ 1 ≤ Hl a l ∧ Hl a l ≤ a then
      ENNReal.ofReal ((Hl a l)⁻¹ * Tr 1 (Hl a l) ‖ρ‖ * (1 + 2 * ‖ρ‖ + r) * (Real.pi * r ^ 2))
    else 0 with hQ
  have Gf : ∀ z z' : Cyl, G (F.φ z) (F.φ z')
      = if ‖z.2 - z'.2‖ < r then kM 1 a a (z.1, ‖z.2‖, z'.1, ‖z'.2‖) else 0 := fun z z' => by
    have e : ‖pp (F.φ z) - pp (F.φ z')‖ = ‖z.2 - z'.2‖ := F.per2 z z'
    simp only [hG, e]
    unfold GM; rw [F.lon_eq, F.lon_eq, F.rad_eq, F.rad_eq]
  refine (kernel_le F hpq Gm Q ?_ ?_ g hg).trans (mul_le_mul_left ?_ _)
  · intro z z' h
    rw [Gf]
    have : kM 1 a a (z.1, ‖z.2‖, z'.1, ‖z'.2‖) = 0 := kM_zero fun hm => not_le.2 h hm.1
    rw [this, ite_self]
  · intro z l' hl
    obtain ⟨l, ρ⟩ := z
    simp only [Gf]
    simp only at hl
    by_cases hc : l ∈ Icc 0 a ∧ 1 ≤ Hl a l ∧ Hl a l ≤ a
    swap
    · have z0 : ∀ ρ' : E2, kM 1 a a (l, ‖ρ‖, l', ‖ρ'‖) = 0 := fun ρ' =>
        kM_zero fun hm => hc hm.2
      simp [z0]
    have Qe : Q l ρ = ENNReal.ofReal ((Hl a l)⁻¹ * Tr 1 (Hl a l) ‖ρ‖ * (1 + 2 * ‖ρ‖ + r)
        * (Real.pi * r ^ 2)) := by
      simp only [hQ]; exact ite_eq_left hc
    rw [Qe]
    set H := Hl a l with hH
    have H0 : 0 < H := by linarith [hc.2.1]
    set c := H⁻¹ * Tr 1 H ‖ρ‖ * (1 + 2 * ‖ρ‖ + r) with hcd
    have c0 : 0 ≤ c := mul_nonneg (mul_nonneg (inv_nonneg.2 H0.le) (Tr_pos _ _ _).le)
      (by positivity)
    have e : ∀ ρ' : E2, (if ‖ρ - ρ'‖ < r then kM 1 a a (l, ‖ρ‖, l', ‖ρ'‖) else 0)
        ≤ (Metric.ball ρ r).indicator (fun _ => ENNReal.ofReal c) ρ' := by
      intro ρ'
      split_ifs with h
      swap
      · exact zero_le
      have h' : ρ' ∈ Metric.ball ρ r := by
        rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      have m : (l, ‖ρ‖, l', ‖ρ'‖) ∈ Sm a a := ⟨hl, hc⟩
      rw [kM, indicator_of_mem m, indicator_of_mem h']
      refine ENNReal.ofReal_le_ofReal ?_
      have n1 : ‖ρ'‖ ≤ ‖ρ‖ + r := by
        have := norm_le_norm_add_norm_sub ρ ρ'
        linarith
      unfold wm
      simp only [← hH]
      have t1 := (Tr_pos 1 H ‖ρ‖).le
      have t2 : Tr 1 (Hl a l') ‖ρ'‖ ≤ 1 := Tr_le_one zero_le_one
      have i0 := inv_nonneg.2 H0.le
      have s1 : H⁻¹ * (1 + ‖ρ‖ + ‖ρ'‖) * Tr 1 H ‖ρ‖ ≤ c := by
        rw [hcd, mul_right_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg i0 t1)
      have := mul_le_mul s1 t2 (Tr_pos _ _ _).le c0
      rwa [mul_one] at this
    refine (lintegral_mono e).trans (le_of_eq ?_)
    rw [lintegral_indicator_const measurableSet_ball, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow r0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul c0]
    congr 1
    ring
  · rw [show 32 * Real.pi * A * d ^ 2 * a ^ (5 / 2 : ℝ)
        = (32 * Real.pi * A * d ^ 2 * (a * √a)) * a by
      rw [← rpow32_eq (by linarith : 0 < a), show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
        Real.rpow_add (by linarith : 0 < a), Real.rpow_one]; ring]
    refine lintegral_Icc_bound a0 _ fun l => ?_
    by_cases hc : l ∈ Icc 0 a ∧ 1 ≤ Hl a l ∧ Hl a l ≤ a
    swap
    · have z0 : ∀ ρ : E2, Q l ρ = 0 := fun ρ => by simp only [hQ]; exact ite_eq_right hc
      simp [z0]
    have Qe : ∀ ρ : E2, Q l ρ = ENNReal.ofReal ((Hl a l)⁻¹ * Tr 1 (Hl a l) ‖ρ‖
        * (1 + 2 * ‖ρ‖ + r) * (Real.pi * r ^ 2)) := fun ρ => by
      simp only [hQ]; exact ite_eq_left hc
    rw [indicator_of_mem hc.1]
    set H := Hl a l with hH
    have H1 : 1 ≤ H := hc.2.1
    have H0 : 0 < H := by linarith
    have Ha : H ≤ a := hc.2.2
    have P0 : 0 ≤ Real.pi := Real.pi_pos.le
    set c := H⁻¹ * (Real.pi * r ^ 2) with hcd
    have c0 : 0 ≤ c := mul_nonneg (inv_nonneg.2 H0.le) (by positivity)
    have e : ∀ ρ : E2, 4 * Q l ρ
        ≤ ENNReal.ofReal (8 * c) * ENNReal.ofReal (Tr 1 H ‖ρ‖ * (1 + ‖ρ‖))
          + ENNReal.ofReal (4 * c * r) * ENNReal.ofReal (Tr 1 H ‖ρ‖) := by
      intro ρ
      have t := (Tr_pos 1 H ‖ρ‖).le
      have i0 := inv_nonneg.2 H0.le
      rw [Qe, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_nonneg c0 t
      rw [hcd] at this ⊢
      nlinarith
    have m1 : Measurable (fun ρ : E2 => ENNReal.ofReal (8 * c)
        * ENNReal.ofReal (Tr 1 H ‖ρ‖ * (1 + ‖ρ‖))) :=
      (((measurable_Tr_norm 1 H).mul (measurable_const.add measurable_norm)).ennreal_ofReal
        ).const_mul _
    refine (lintegral_mono e).trans ?_
    rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right (hT H H0.le).2 _)
      (mul_le_mul_right (hT H H0.le).1 _)).trans ?_
    have A0'' := A0'.le
    have p1 : 0 ≤ (1 + H) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : (1 + H) ^ (3 / 2 : ℝ) ≤ 3 * (H * √H) := by
      refine (Real.rpow_le_rpow (by linarith) (show 1 + H ≤ 2 * H by linarith)
        (by norm_num)).trans ?_
      rw [← rpow32_eq H0]
      exact rpow32 H0.le (by norm_num) (by norm_num) (by norm_num)
    have s1 : 8 * c * (A * (1 + H) ^ (3 / 2 : ℝ)) ≤ 8 * c * (A * (3 * (H * √H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 A0'') (by positivity)
    have s2 : 4 * c * r * (A * (1 + H)) ≤ 4 * c * r * (A * (2 * H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) A0'')
        (by positivity)
    have e2 : 8 * c * (A * (3 * (H * √H))) + 4 * c * r * (A * (2 * H))
        = Real.pi * r ^ 2 * A * (24 * √H + 8 * r) := by
      rw [hcd]; field_simp; ring
    have sH : √H ≤ √a := Real.sqrt_le_sqrt Ha
    have rs : r ≤ √a := by
      have := mul_le_mul_of_nonneg_right hd1 (Real.sqrt_nonneg a)
      rwa [one_mul] at this
    have r2 : r ^ 2 = d ^ 2 * a := by rw [hr, mul_pow, Real.sq_sqrt a0]
    refine (add_le_add s1 s2).trans (e2.le.trans ?_)
    have := mul_le_mul_of_nonneg_left (show 24 * √H + 8 * r ≤ 32 * √a by linarith)
      (show 0 ≤ Real.pi * r ^ 2 * A by positivity)
    refine this.trans (le_of_eq ?_)
    rw [r2]; ring

end Slab
end Results.Exchange
