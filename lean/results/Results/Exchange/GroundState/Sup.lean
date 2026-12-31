import Results.Exchange.GroundState.Close
import Results.Exchange.SupBound

/-! Package B5: the corollary of the local sup bound. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N D69N.ScalarSpace
open scoped ContDiff ComplexConjugate

namespace Results.Exchange.GS

variable {n : ℕ} {C : Fin n → E3} {a : ℝ}

/-! ## The potential -/

/-- The potential of `H` is measurable. -/
theorem measurable_pot (C : Fin n → E3) (a : ℝ) : Measurable (pot C a) := by
  classical
  exact F5.measurable_labPot _ _ _

/-- The potential of `H₁` is measurable. -/
theorem measurable_pot1 (C : Fin n → E3) (a : ℝ) : Measurable (pot1 C a) :=
  (measurable_pot C a).add (measurable_pen C a)

/-- The atomic potential is measurable. -/
theorem measurable_atomsPot (C : Fin n → E3) : Measurable (atomsPot C) := by
  unfold atomsPot
  fun_prop

/-- The number of pairs of electrons. -/
theorem card_pairs (hn : n = 2 ∨ n = 3) : ((allPairs n).card : ℝ) = n * (n - 1) / 2 := by
  rcases hn with rfl | rfl
  · rw [show (allPairs 2).card = 1 by decide]
    norm_num
  · rw [show (allPairs 3).card = 3 by decide]
    norm_num

/-- A crude bound of the potential with Coulomb poles. -/
theorem abs_pot1_le (hn : n = 2 ∨ n = 3) (ha : 1 ≤ a) {e : ℝ} (he : |e| ≤ 5 / 2) (z : Pos n) :
    |pot1 C a z - e| ≤ 10 + (∑ i, ∑ j, 10 / ‖z i - C j‖)
      + ∑ p ∈ allPairs n, 10 / ‖z p.1 - z p.2‖ := by
  classical
  have hn3 : (n : ℝ) ≤ 3 := by rcases hn with rfl | rfl <;> norm_num
  have hn2 : (2 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
  set A := ∑ i, ∑ c ∈ Finset.univ.image C, 1 / ‖z i - c‖ with hA
  set R := ∑ p ∈ allPairs n, 1 / ‖z p.1 - z p.2‖ with hR
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
  have hA1 : A ≤ ∑ i, ∑ j, 10 / ‖z i - C j‖ := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_
    exact Finset.sum_le_sum fun j _ => by gcongr; norm_num
  have hR1 : R ≤ ∑ p ∈ allPairs n, 10 / ‖z p.1 - z p.2‖ :=
    Finset.sum_le_sum fun p _ => by gcongr; norm_num
  have hc0 : 0 ≤ (n : ℝ) * (n - 1) / (2 * a) := by
    have : (0 : ℝ) ≤ n - 1 := by linarith
    positivity
  have hc1 : (n : ℝ) * (n - 1) / (2 * a) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hpot : pot C a z = -A + R + n * (n - 1) / (2 * a) := rfl
  have h1 := pen_nonneg C a z
  have h2 := pen_le C a z
  have h3 := abs_le.1 he
  rw [pot1, hpot, abs_le]
  constructor <;> linarith

/-- No penalty near the identity configuration. -/
theorem pen_eq_zero {ρ : ℝ} (hC : Equi a C) (hρ : 8 * ρ < a) {z : Pos n}
    (hz : ∀ i, ‖z i - C i‖ ≤ ρ) : pen C a z = 0 := by
  unfold pen
  refine ite_eq_right ?_
  rintro ⟨q, hq, hN⟩
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ i := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hq (Equiv.ext h)
  have h1 := hN i
  have h2 := hC (q i) i hi
  have h3 := norm_sub_le_norm_sub_add_norm_sub (C (q i)) (z i) (C i)
  rw [h2, norm_sub_rev (C (q i))] at h3
  have h4 := hz i
  have h5 := norm_nonneg (z i - C i)
  linarith

/-- `1/d` is close to `1/r` if `d` is close to `r`. -/
theorem abs_inv_sub_inv_le {d r ρ : ℝ} (hρ : 4 * ρ ≤ r) (hr : 0 < r) (h : |d - r| ≤ 2 * ρ) :
    |1 / d - 1 / r| ≤ 4 * ρ / r ^ 2 := by
  have h1 := abs_le.1 h
  have hd : r / 2 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hρ0 : 0 ≤ ρ := by linarith [abs_nonneg (d - r)]
  rw [div_sub_div _ _ hd0.ne' hr.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos hd0 hr),
    abs_sub_comm, div_le_div_iff₀ (mul_pos hd0 hr) (pow_pos hr 2)]
  calc |d - r| * r ^ 2 ≤ 2 * ρ * r ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg r)
    _ = 4 * ρ * (r / 2 * r) := by ring
    _ ≤ 4 * ρ * (d * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hr.le) (by linarith)

/-- Near the identity configuration the potential `W` is small. -/
theorem abs_W_le (hn : n = 2 ∨ n = 3) (hC : Equi a C) (ha : 0 < a) {ρ : ℝ} (hρ : 4 * ρ ≤ a)
    {z : Pos n} (hz : ∀ i, ‖z i - C i‖ ≤ ρ) :
    |pot C a z + ∑ i, 1 / ‖z i - C i‖| ≤ 36 * ρ / a ^ 2 := by
  classical
  have hρ0 : 0 ≤ ρ := by
    have i : Fin n := ⟨0, by omega⟩
    exact (norm_nonneg _).trans (hz i)
  have hinj : Function.Injective C := fun i j h => by
    by_contra hne
    have := hC i j hne
    rw [h, sub_self, norm_zero] at this
    linarith
  -- the distances
  have d1 : ∀ i j, i ≠ j → |‖z i - C j‖ - a| ≤ 2 * ρ := fun i j hij => by
    have h1 : ‖(z i - C j) - (C i - C j)‖ ≤ ρ := by
      rw [sub_sub_sub_cancel_right]
      exact hz i
    have h2 := (abs_norm_sub_norm_le (z i - C j) (C i - C j)).trans h1
    rw [hC i j hij] at h2
    linarith
  have d2 : ∀ i j, i ≠ j → |‖z i - z j‖ - a| ≤ 2 * ρ := fun i j hij => by
    have h1 : ‖(z i - z j) - (C i - C j)‖ ≤ 2 * ρ := by
      have e : (z i - z j) - (C i - C j) = (z i - C i) - (z j - C j) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith [hz i, hz j]
    have h2 := (abs_norm_sub_norm_le (z i - z j) (C i - C j)).trans h1
    rwa [hC i j hij] at h2
  have hsplit : ∀ i : Fin n, ∑ c ∈ Finset.univ.image C, 1 / ‖z i - c‖
      = 1 / ‖z i - C i‖ + ∑ j ∈ Finset.univ.erase i, 1 / ‖z i - C j‖ := fun i => by
    rw [Finset.sum_image hinj.injOn,
      Finset.add_sum_erase _ (fun j => 1 / ‖z i - C j‖) (Finset.mem_univ i)]
  set P := ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / ‖z i - C j‖ - 1 / a) with hP
  set R := ∑ p ∈ allPairs n, (1 / ‖z p.1 - z p.2‖ - 1 / a) with hR
  have hPb : |P| ≤ n * (n - 1) * (4 * ρ / a ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ i : Fin n, |∑ j ∈ Finset.univ.erase i, (1 / ‖z i - C j‖ - 1 / a)|
        ≤ ((n : ℝ) - 1) * (4 * ρ / a ^ 2) := fun i => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ρ / a ^ 2) fun j hj => ?_).trans_eq ?_
      · exact abs_inv_sub_inv_le hρ ha (d1 i j (Finset.ne_of_mem_erase hj).symm)
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hRb : |R| ≤ n * (n - 1) / 2 * (4 * ρ / a ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (4 * ρ / a ^ 2) fun p hp => ?_).trans_eq ?_
    · have hlt : p.1 < p.2 := by simpa [allPairs] using hp
      exact abs_inv_sub_inv_le hρ ha (d2 p.1 p.2 hlt.ne)
    · rw [nsmul_eq_mul, card_pairs hn]
  have hmain : pot C a z + ∑ i, 1 / ‖z i - C i‖ = -P + R := by
    have hpot : pot C a z = -(∑ i, ∑ c ∈ Finset.univ.image C, 1 / ‖z i - c‖)
        + (∑ p ∈ allPairs n, 1 / ‖z p.1 - z p.2‖) + n * (n - 1) / (2 * a) := rfl
    have eP : P = (∑ i, ∑ j ∈ Finset.univ.erase i, 1 / ‖z i - C j‖) - n * (n - 1) * (1 / a) := by
      have h : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, (1 / ‖z i - C j‖ - 1 / a)
          = (∑ j ∈ Finset.univ.erase i, 1 / ‖z i - C j‖) - ((n : ℝ) - 1) * (1 / a) := fun i => by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      simp only [hP, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have eR : R = (∑ p ∈ allPairs n, 1 / ‖z p.1 - z p.2‖) - n * (n - 1) / 2 * (1 / a) := by
      rw [hR, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_pairs hn]
    rw [hpot, eP, eR]
    simp only [hsplit, Finset.sum_add_distrib]
    ring
  have hn3 : (n : ℝ) ≤ 3 := by rcases hn with rfl | rfl <;> norm_num
  have hn2 : (2 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have hq : 0 ≤ 4 * ρ / a ^ 2 := by positivity
  have hnn : (n : ℝ) * (n - 1) ≤ 6 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hnn hq
  have e : 36 * ρ / a ^ 2 = 9 * (4 * ρ / a ^ 2) := by ring
  rw [hmain, e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-! ## The equations -/

/-- The equation of a ground state, tested with `β` and without conjugation. -/
theorem ground_test (G : Ground C a) {β : Pos n → ℂ} (hβ : IsTestFunction β) :
    1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv β j b x * G.u.grad j b x)
      + ∫ x, (pot1 C a x : ℂ) * (β x * G.u.ψ x) = (E1 C a : ℂ) * ∫ x, β x * G.u.ψ x := by
  have h := G.eq (H1Fun.ofTest _ hβ.conj)
  simpa only [bform, H1Fun.ovl, H1Fun.ofTest, partialDeriv_conj hβ,
    Complex.conj_conj] using h

/-- The equation of `U`, tested with `β` and without conjugation. -/
theorem atoms_test {t : H1Fun n} (ht : WeakEq (atomsPot C) t fun _ => 0) {β : Pos n → ℂ}
    (hβ : IsTestFunction β) :
    1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv β j b x * t.grad j b x)
      + ∫ x, (atomsPot C x : ℂ) * (β x * t.ψ x) = 0 := by
  have h := ht _ hβ.conj
  simpa only [partialDeriv_conj hβ, Complex.conj_conj, mul_zero,
    integral_zero] using h

/-- The mixed atomic potential term is integrable. -/
theorem integrable_atoms_cross (f g : H1Fun n) :
    Integrable fun x => (atomsPot C x : ℂ) * (conj (f.ψ x) * g.ψ x) := by
  have h1 := (isWeight_attr fun i => {C i}).integrable_conj_mul f g
  have h2 := ((integrable_conj_mul f.ψ_memLp g.ψ_memLp).const_mul ((n / 2 : ℝ) : ℂ)).sub h1
  refine h2.congr (.of_forall fun x => ?_)
  simp only [atomsPot, attr, Finset.sum_singleton, Pi.sub_apply]
  push_cast
  ring

/-- The source in the equation of `φ - U`. -/
def src (C : Fin n → E3) (a : ℝ) (x : Pos n) : ℝ :=
  (atomsPot C x + E1 C a - pot1 C a x) * Uprod C x

/-- The equation of `φ - U`. -/
theorem diff_test (G : Ground C a) {t : H1Fun n} (htψ : ∀ x, t.ψ x = (Uprod C x : ℂ))
    (ht : WeakEq (atomsPot C) t fun _ => 0) {β : Pos n → ℂ} (hβ : IsTestFunction β) :
    1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv β j b x * (H1Fun.comb 1 (-1) G.u t).grad j b x)
      + ∫ x, ((pot1 C a x - E1 C a : ℝ) : ℂ) * (β x * (H1Fun.comb 1 (-1) G.u t).ψ x)
      = ∫ x, β x * (src C a x : ℂ) := by
  set b₀ : H1Fun n := H1Fun.ofTest _ hβ.conj with hb
  have hb0 : ∀ x, conj (b₀.ψ x) = β x := fun x => Complex.conj_conj _
  have iu : Integrable fun x => (pot1 C a x : ℂ) * (β x * G.u.ψ x) := by
    simpa only [hb0] using integrable_pot1_cross C a b₀ G.u
  have it : Integrable fun x => (pot1 C a x : ℂ) * (β x * t.ψ x) := by
    simpa only [hb0] using integrable_pot1_cross C a b₀ t
  have ia : Integrable fun x => (atomsPot C x : ℂ) * (β x * t.ψ x) := by
    simpa only [hb0] using integrable_atoms_cross b₀ t
  have ju : Integrable fun x => β x * G.u.ψ x := hβ.memLp_two.integrable_mul G.u.ψ_memLp
  have jt : Integrable fun x => β x * t.ψ x := hβ.memLp_two.integrable_mul t.ψ_memLp
  have k : ∀ (f : H1Fun n) j b, Integrable fun x => partialDeriv β j b x * f.grad j b x :=
    fun f j b => (hβ.partialDeriv j b).memLp_two.integrable_mul (f.grad_memLp j b)
  have hK : ∑ j, ∑ b, ∫ x, partialDeriv β j b x * (H1Fun.comb 1 (-1) G.u t).grad j b x
      = (∑ j, ∑ b, ∫ x, partialDeriv β j b x * G.u.grad j b x)
        - ∑ j, ∑ b, ∫ x, partialDeriv β j b x * t.grad j b x := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← integral_sub (k G.u j b) (k t j b)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change partialDeriv β j b x * (1 * G.u.grad j b x + -1 * t.grad j b x) = _
    ring
  have hV : ∫ x, ((pot1 C a x - E1 C a : ℝ) : ℂ) * (β x * (H1Fun.comb 1 (-1) G.u t).ψ x)
      = ((∫ x, (pot1 C a x : ℂ) * (β x * G.u.ψ x))
          - ∫ x, (pot1 C a x : ℂ) * (β x * t.ψ x))
        - (E1 C a : ℂ) * ((∫ x, β x * G.u.ψ x) - ∫ x, β x * t.ψ x) := by
    have i1 : Integrable fun x => (pot1 C a x : ℂ) * (β x * G.u.ψ x)
        - (pot1 C a x : ℂ) * (β x * t.ψ x) := iu.sub it
    have i2 : Integrable fun x => (E1 C a : ℂ) * (β x * G.u.ψ x - β x * t.ψ x) :=
      (ju.sub jt).const_mul _
    rw [← integral_sub iu it, ← integral_sub ju jt, ← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ((pot1 C a x - E1 C a : ℝ) : ℂ) * (β x * (1 * G.u.ψ x + -1 * t.ψ x)) = _
    push_cast
    ring
  have hS : ∫ x, β x * (src C a x : ℂ)
      = ((∫ x, (atomsPot C x : ℂ) * (β x * t.ψ x)) + (E1 C a : ℂ) * ∫ x, β x * t.ψ x)
        - ∫ x, (pot1 C a x : ℂ) * (β x * t.ψ x) := by
    have i1 : Integrable fun x => (atomsPot C x : ℂ) * (β x * t.ψ x)
        + (E1 C a : ℂ) * (β x * t.ψ x) := ia.add (jt.const_mul _)
    rw [← integral_const_mul, ← integral_add ia (jt.const_mul _), ← integral_sub i1 it]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [src, htψ]
    push_cast
    ring
  have h1 := ground_test G hβ
  have h2 := atoms_test ht hβ
  rw [hK, hV, hS]
  linear_combination h1 - h2

/-! ## Covering by balls -/

/-- A property that holds a.e. on the unit balls about the points of a dense sequence. -/
theorem ae_of_balls {P Q R : Pos n → Prop} (h : ∀ x₀, Q x₀ → ∀ᵐ x, x ∈ Metric.closedBall x₀ 1 → P x)
    (hR : ∀ x x₀, R x → dist x x₀ ≤ 1 → Q x₀) : ∀ᵐ x, R x → P x := by
  have h' : ∀ᵐ x : Pos n, ∀ m : ℕ, Q (TopologicalSpace.denseSeq (Pos n) m) →
      x ∈ Metric.closedBall (TopologicalSpace.denseSeq (Pos n) m) 1 → P x := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hm : Q (TopologicalSpace.denseSeq (Pos n) m)
    · exact (h _ hm).mono fun x hx _ => hx
    · exact .of_forall fun x hq => (hm hq).elim
  refine h'.mono fun x hx hRx => ?_
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (Pos n)).exists_dist_lt x one_pos
  exact hx m (hR x _ hRx hm.le) hm.le

/-! ## The bounds -/

/-- The bound of `φ`. -/
theorem sup_phi (hn : n = 2 ∨ n = 3) (ha : 1 ≤ a) (hE : |E1 C a| ≤ 5 / 2) (G : Ground C a)
    {As : ℝ} (hs : ∀ (u : H1Fun n) (V F : Pos n → ℝ) (M : ℝ) (x₀ : Pos n), Measurable V →
      Measurable F →
      (∀ z ∈ Metric.closedBall x₀ 2, |V z| ≤ 10 + (∑ i, ∑ j, 10 / ‖z i - C j‖)
        + ∑ p ∈ allPairs n, 10 / ‖z p.1 - z p.2‖) →
      (∀ z ∈ Metric.closedBall x₀ 2, |F z| ≤ M) →
      (∀ β : Pos n → ℂ, IsTestFunction β → tsupport β ⊆ Metric.closedBall x₀ 2 →
        1 / 2 * (∑ j, ∑ b, ∫ x, partialDeriv β j b x * u.grad j b x)
          + ∫ x, (V x : ℂ) * (β x * u.ψ x) = ∫ x, β x * (F x : ℂ)) →
      ∀ᵐ x, x ∈ Metric.closedBall x₀ 1 →
        ‖u.ψ x‖ ^ 2 ≤ As * ((∫ z in Metric.closedBall x₀ 2, ‖u.ψ z‖ ^ 2) + M ^ 2)) :
    ∀ᵐ x, G.φ x ≤ 1 + |As| := by
  have key : ∀ x₀ : Pos n, True → ∀ᵐ x, x ∈ Metric.closedBall x₀ 1 → G.φ x ≤ 1 + |As| := by
    intro x₀ _
    have h := hs G.u (fun x => pot1 C a x - E1 C a) (fun _ => 0) 0 x₀
      ((measurable_pot1 C a).sub_const _) measurable_const
      (fun z _ => abs_pot1_le hn ha hE z) (fun z _ => by rw [abs_zero]) (fun β hβ _ => by
        have h1 := ground_test G hβ
        have b₀ : ∀ x, conj ((H1Fun.ofTest _ hβ.conj).ψ x) = β x := fun x => Complex.conj_conj _
        have iu : Integrable fun x => (pot1 C a x : ℂ) * (β x * G.u.ψ x) := by
          simpa only [b₀] using integrable_pot1_cross C a (H1Fun.ofTest _ hβ.conj) G.u
        have ju : Integrable fun x => (E1 C a : ℂ) * (β x * G.u.ψ x) :=
          (hβ.memLp_two.integrable_mul G.u.ψ_memLp).const_mul _
        have e : ∫ x, ((pot1 C a x - E1 C a : ℝ) : ℂ) * (β x * G.u.ψ x)
            = (∫ x, (pot1 C a x : ℂ) * (β x * G.u.ψ x))
              - (E1 C a : ℂ) * ∫ x, β x * G.u.ψ x := by
          rw [← integral_const_mul, ← integral_sub iu ju]
          refine integral_congr_ae (.of_forall fun x => ?_)
          change ((pot1 C a x - E1 C a : ℝ) : ℂ) * (β x * G.u.ψ x) = _
          push_cast
          ring
        rw [e]
        simp only [Complex.ofReal_zero, mul_zero, integral_zero]
        linear_combination h1)
    refine h.mono fun x hx hxb => ?_
    have h2 := hx hxb
    have h3 : ∫ z in Metric.closedBall x₀ 2, ‖G.u.ψ z‖ ^ 2 ≤ 1 := by
      rw [← G.unit]
      exact setIntegral_le_integral (integrable_norm_sq G.u) (.of_forall fun _ => sq_nonneg _)
    have h4 : 0 ≤ ∫ z in Metric.closedBall x₀ 2, ‖G.u.ψ z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [G.u_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero] at h2
    have h5 : G.φ x ^ 2 ≤ |As| :=
      calc _ ≤ As * ∫ z in Metric.closedBall x₀ 2, ‖G.u.ψ z‖ ^ 2 := h2
        _ ≤ |As| * 1 := mul_le_mul (le_abs_self _) h3 h4 (abs_nonneg _)
        _ = |As| := mul_one _
    nlinarith [sq_nonneg (G.φ x - 1), abs_nonneg As]
  exact (ae_of_balls (R := fun _ => True) key fun _ _ _ _ => trivial).mono fun x hx => hx trivial

/-- The lower bound of `U` on `K_s`. -/
theorem Uprod_ge (hn : n = 2 ∨ n = 3) (ha : 1 ≤ a) {x : Pos n} (hx : x ∈ Ks C a) :
    a ^ (-(1 / 10) : ℝ) / 8 ≤ Uprod C x := by
  have ha0 : 0 < a := by linarith
  have hn3 : n ≤ 3 := by omega
  have hs : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_le_four]⟩
  have hs0 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h1 : ∀ i : Fin n, a ^ (-(1 / 30) : ℝ) / 2 ≤ hyd (x i - C i) := fun i => by
    have e : a ^ (-(1 / 30) : ℝ) = Real.exp (-(2 * Rs a)) := by
      rw [Real.rpow_def_of_pos ha0, Rs]
      congr 1
      ring
    rw [e, hyd]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg (hx i))) hs0 hs
  have h2 : (a ^ (-(1 / 30) : ℝ) / 2) ^ n ≤ Uprod C x := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin n =>
      a ^ (-(1 / 30) : ℝ) / 2) (g := fun i => hyd (x i - C i))
      (fun _ _ => by positivity) fun i _ => h1 i
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine le_trans ?_ h2
  have h3 : a ^ (-(1 / 30) : ℝ) / 2 ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num : (-(1 / 30) : ℝ) ≤ 0)
    linarith
  have h4 : (a ^ (-(1 / 30) : ℝ) / 2) ^ 3 = a ^ (-(1 / 10) : ℝ) / 8 := by
    rw [div_pow, ← Real.rpow_mul_natCast ha0.le]
    norm_num
  rw [← h4]
  exact pow_le_pow_of_le_one (by positivity) h3 hn3

/-- Eventually `2 R_s + 3` is below `a^(2/3) / 16`. -/
theorem eventually_radius : ∀ᶠ a : ℝ in atTop, 2 * Rs a + 3 ≤ a ^ (2 / 3 : ℝ) / 16 := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).bound
    (by norm_num : (0 : ℝ) < 15 / 16)
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop 96
  filter_upwards [h1, h2, eventually_ge_atTop 1] with a h3 h4 h5
  rw [Real.norm_of_nonneg (Real.log_nonneg h5),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h3
  unfold Rs
  linarith

/-- The corollary: `φ` is bounded, and `φ/U` is close to `1` on `K_s`. -/
theorem ground_sup' (hn : n = 2 ∨ n = 3) : ∃ A : ℝ, ∀ᶠ a in atTop, ∀ C : Fin n → E3, Equi a C →
    ∀ G : Ground C a, (∀ᵐ x, G.φ x ≤ A) ∧
      ∀ᵐ x, x ∈ Ks C a → |G.φ x - Uprod C x| ≤ (√a)⁻¹ * Uprod C x := by
  obtain ⟨As, hs⟩ := sup_bound n 10
  obtain ⟨A1, h1⟩ := form_gap hn
  obtain ⟨Ac, hAc, hc⟩ := ground_close' hn
  set B : ℝ := |As| * (Ac + (3 + |A1|) ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 + |As|, ?_⟩
  have e1 : ∀ᶠ a : ℝ in atTop, |A1| * a ^ (-(4 / 3) : ℝ) ≤ 1 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).const_mul |A1|
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  have e2 : ∀ᶠ a : ℝ in atTop, 8 * √B ≤ a ^ (1 / 15 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).eventually_ge_atTop _
  filter_upwards [h1, hc, e1, e2, eventually_radius, eventually_ge_atTop 1] with a hE hcl ha1 ha2
    hrad ha
  intro C hC G
  have ha0 : 0 < a := by linarith
  have hp : (0 : ℝ) ≤ a ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg ha0.le _
  have hEn : |E1 C a + n / 2| ≤ |A1| * a ^ (-(4 / 3) : ℝ) :=
    (hE C hC).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp)
  have hE' : |E1 C a| ≤ 5 / 2 := by
    have hn3 : (n : ℝ) ≤ 3 := by rcases hn with rfl | rfl <;> norm_num
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := abs_le.1 (hEn.trans ha1)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hs' := hs C
  refine ⟨sup_phi hn ha hE' G hs', ?_⟩
  obtain ⟨t, htψ, ht⟩ := atoms hn C
  set w := H1Fun.comb 1 (-1) G.u t with hw
  have hwψ : ∀ x, w.ψ x = ((G.φ x - Uprod C x : ℝ) : ℂ) := fun x => by
    change 1 * G.u.ψ x + -1 * t.ψ x = _
    rw [G.u_eq, htψ]
    push_cast
    ring
  have hwn : ∀ x, ‖w.ψ x‖ ^ 2 = (G.φ x - Uprod C x) ^ 2 := fun x => by
    rw [hwψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set ρ : ℝ := 2 * Rs a + 3 with hρ
  have h23 : a ^ (2 / 3 : ℝ) ≤ a := by
    have h := Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (2 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have h23' : 0 < a ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
  set M : ℝ := (3 + |A1|) * a ^ (-(4 / 3) : ℝ) with hM
  have hsrc : Measurable (src C a) :=
    (((measurable_atomsPot C).add_const _).sub (measurable_pot1 C a)).mul (measurable_Uprod C)
  have hF : ∀ z : Pos n, (∀ i, ‖z i - C i‖ ≤ ρ) → |src C a z| ≤ M := by
    intro z hz
    have hpen : pen C a z = 0 := pen_eq_zero hC (by linarith) hz
    have hW := abs_W_le hn hC ha0 (by linarith) hz
    have hW' : 36 * ρ / a ^ 2 ≤ 3 * a ^ (-(4 / 3) : ℝ) := by
      have e : a ^ (-(4 / 3) : ℝ) = a ^ (2 / 3 : ℝ) / a ^ 2 := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha0]
        norm_num
      rw [e, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)
    have e : src C a z
        = (E1 C a + n / 2 - (pot C a z + ∑ i, 1 / ‖z i - C i‖)) * Uprod C z := by
      rw [src, pot1, hpen, atomsPot]
      ring
    rw [e, abs_mul, abs_of_pos (Uprod_pos C z)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Uprod_le_one C z)).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [hM, add_mul]
    linarith [hW.trans hW']
  have key : ∀ x₀ : Pos n, (∀ i, ‖x₀ i - C i‖ ≤ 2 * Rs a + 1) →
      ∀ᵐ x, x ∈ Metric.closedBall x₀ 1 → ‖w.ψ x‖ ^ 2 ≤ B * a ^ (-(4 / 3) : ℝ) := by
    intro x₀ hx₀
    have hball : ∀ z ∈ Metric.closedBall x₀ 2, ∀ i, ‖z i - C i‖ ≤ ρ := by
      intro z hz i
      have h2 : ‖z i - x₀ i‖ ≤ 2 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        exact (norm_le_pi_norm (z - x₀) i).trans hz
      have h3 := norm_sub_le_norm_sub_add_norm_sub (z i) (x₀ i) (C i)
      have h4 := hx₀ i
      linarith
    have h := hs' w (fun x => pot1 C a x - E1 C a) (src C a) M x₀
      ((measurable_pot1 C a).sub_const _) hsrc (fun z _ => abs_pot1_le hn ha hE' z)
      (fun z hz => hF z (hball z hz)) (fun β hβ _ => diff_test G htψ ht hβ)
    refine h.mono fun x hx hxb => (hx hxb).trans ?_
    have h2 : ∫ z in Metric.closedBall x₀ 2, ‖w.ψ z‖ ^ 2 ≤ Ac * a ^ (-(4 / 3) : ℝ) := by
      refine (setIntegral_le_integral (integrable_norm_sq w)
        (.of_forall fun _ => sq_nonneg _)).trans ?_
      simp only [hwn]
      exact hcl C hC G
    have h3 : M ^ 2 ≤ (3 + |A1|) ^ 2 * a ^ (-(4 / 3) : ℝ) := by
      rw [hM, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine pow_le_of_le_one hp ?_ two_ne_zero
      exact Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have h4 : 0 ≤ (∫ z in Metric.closedBall x₀ 2, ‖w.ψ z‖ ^ 2) + M ^ 2 :=
      add_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (le_abs_self As) h4).trans ?_
    rw [hB, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [add_mul]
    exact add_le_add h2 h3
  have hae := ae_of_balls (R := fun x => x ∈ Ks C a) key fun x x₀ hx hd i => by
    have h2 : ‖x₀ i - x i‖ ≤ 1 := by
      rw [dist_comm, dist_eq_norm] at hd
      exact (norm_le_pi_norm (x₀ - x) i).trans hd
    have h3 := norm_sub_le_norm_sub_add_norm_sub (x₀ i) (x i) (C i)
    have h4 : ‖x i - C i‖ ≤ 2 * Rs a := hx i
    linarith
  refine hae.mono fun x hx hxK => ?_
  have h2 := hx hxK
  rw [hwn] at h2
  have h3 : |G.φ x - Uprod C x| ≤ √B * a ^ (-(2 / 3) : ℝ) := by
    refine abs_le_of_sq_le_sq (h2.trans_eq ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hB0, ← Real.rpow_mul_natCast ha0.le]
    norm_num
  refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Uprod_ge hn ha hxK)
    (inv_nonneg.2 (Real.sqrt_nonneg a))))
  have e3 : (√a)⁻¹ * (a ^ (-(1 / 10) : ℝ) / 8)
      = a ^ (1 / 15 : ℝ) / 8 * a ^ (-(2 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha0.le, ← mul_div_assoc, ← Real.rpow_add ha0,
      div_mul_eq_mul_div, ← Real.rpow_add ha0]
    norm_num
  rw [e3]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ha0.le _)

end Results.Exchange.GS
