module

public import NextOrder.Assembly.ThomasFermi

/-!
# Expansions in a small parameter, uniformly in `x`

For functions `F(ε,x)`, `0 < ε < ε₀ ≤ 1`:

* `E3 ε₀ F f₀ f₁ f₂`: `F = f₀ + εf₁ + ε²f₂ + O(ε³)`, uniformly in `x`, with bounded coefficients;
* `E2 ε₀ F f₀ f₁`: `F = f₀ + εf₁ + O(ε²)`, in the same sense;
* `E2D ε₀ F f₀ f₁`: the same, also for the derivatives in `x`.

These relations are compatible with sums, products, and with powers of `V = W + εU`, `V ≥ a₀ > 0`
(`E3.mN`, `E2D.mN`).  With them the expansion of a long expression in the derivatives of `V` is
computed term by term.  `E2D.lipschitz` says that the error of an `E2D` expansion has a Lipschitz
constant `O(ε²)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Set Filter Topology

namespace NextOrder.Fourth.OV

/-- `F = f₀ + εf₁ + ε²f₂ + O(ε³)`, uniformly in `x`. -/
def E3 (ε₀ : ℝ) (F : ℝ → ℝ → ℝ) (f0 f1 f2 : ℝ → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ (∀ x, |f0 x| ≤ C ∧ |f1 x| ≤ C ∧ |f2 x| ≤ C) ∧
    ∀ ε ∈ Ioo 0 ε₀, ∀ x, |F ε x - (f0 x + ε * f1 x + ε^2 * f2 x)| ≤ C * ε^3

/-- `F = f₀ + εf₁ + O(ε²)`, uniformly in `x`. -/
def E2 (ε₀ : ℝ) (F : ℝ → ℝ → ℝ) (f0 f1 : ℝ → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ (∀ x, |f0 x| ≤ C ∧ |f1 x| ≤ C) ∧
    ∀ ε ∈ Ioo 0 ε₀, ∀ x, |F ε x - (f0 x + ε * f1 x)| ≤ C * ε^2

/-- `F = f₀ + εf₁ + O(ε²)`, and the same for the derivatives in `x`. -/
def E2D (ε₀ : ℝ) (F : ℝ → ℝ → ℝ) (f0 f1 : ℝ → ℝ) : Prop :=
  ∃ (F' : ℝ → ℝ → ℝ) (f0' f1' : ℝ → ℝ), (∀ ε ∈ Ioo 0 ε₀, ∀ x, HasDerivAt (F ε) (F' ε x) x) ∧
    (∀ x, HasDerivAt f0 (f0' x) x) ∧ (∀ x, HasDerivAt f1 (f1' x) x) ∧ E2 ε₀ F f0 f1 ∧
      E2 ε₀ F' f0' f1'

variable {ε₀ : ℝ} {F G : ℝ → ℝ → ℝ} {f0 f1 f2 g0 g1 g2 : ℝ → ℝ}

/-! ## Rules for `E3` -/

theorem E3.congr (h : E3 ε₀ F f0 f1 f2) (h0 : ∀ x, f0 x = g0 x) (h1 : ∀ x, f1 x = g1 x)
    (h2 : ∀ x, f2 x = g2 x) : E3 ε₀ F g0 g1 g2 := by
  rwa [← funext h0, ← funext h1, ← funext h2]

theorem E3.add (hF : E3 ε₀ F f0 f1 f2) (hG : E3 ε₀ G g0 g1 g2) :
    E3 ε₀ (fun ε x => F ε x + G ε x) (fun x => f0 x + g0 x) (fun x => f1 x + g1 x)
      (fun x => f2 x + g2 x) := by
  obtain ⟨C, hC, b, h⟩ := hF
  obtain ⟨D, hD, b', h'⟩ := hG
  refine ⟨C + D, by positivity, fun x => ⟨?_, ?_, ?_⟩, fun ε hε x => ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (b x).1 (b' x).1)
  · exact (abs_add_le _ _).trans (add_le_add (b x).2.1 (b' x).2.1)
  · exact (abs_add_le _ _).trans (add_le_add (b x).2.2 (b' x).2.2)
  · have e : F ε x + G ε x - (f0 x + g0 x + ε * (f1 x + g1 x) + ε^2 * (f2 x + g2 x)) =
        (F ε x - (f0 x + ε * f1 x + ε^2 * f2 x)) + (G ε x - (g0 x + ε * g1 x + ε^2 * g2 x)) := by
      ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h ε hε x) (h' ε hε x))

theorem abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem E3.mul (h1 : ε₀ ≤ 1) (hF : E3 ε₀ F f0 f1 f2) (hG : E3 ε₀ G g0 g1 g2) :
    E3 ε₀ (fun ε x => F ε x * G ε x) (fun x => f0 x * g0 x) (fun x => f0 x * g1 x + f1 x * g0 x)
      (fun x => f0 x * g2 x + f1 x * g1 x + f2 x * g0 x) := by
  obtain ⟨C, hC, b, h⟩ := hF
  obtain ⟨D, hD, b', h'⟩ := hG
  have hCD : 0 ≤ C * D := by positivity
  refine ⟨10 * (C * D), by positivity, fun x => ⟨?_, ?_, ?_⟩, fun ε hε x => ?_⟩
  · linarith [abs_mul_le' (b x).1 (b' x).1]
  · have := abs_add_le (f0 x * g1 x) (f1 x * g0 x)
    linarith [abs_mul_le' (b x).1 (b' x).2.1, abs_mul_le' (b x).2.1 (b' x).1]
  · have := abs_add_three (f0 x * g2 x) (f1 x * g1 x) (f2 x * g0 x)
    linarith [abs_mul_le' (b x).1 (b' x).2.2, abs_mul_le' (b x).2.1 (b' x).2.1,
      abs_mul_le' (b x).2.2 (b' x).1]
  · have hε0 : 0 ≤ ε := hε.1.le
    have hε1 : ε ≤ 1 := (hε.2.trans_le h1).le
    have aε : |ε| ≤ 1 := by rwa [abs_of_nonneg hε0]
    have aε2 : |ε^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hε0 hε1
    have hε3 : ε^3 ≤ 1 := pow_le_one₀ hε0 hε1
    set R := F ε x - (f0 x + ε * f1 x + ε^2 * f2 x) with hR
    set S := G ε x - (g0 x + ε * g1 x + ε^2 * g2 x) with hS
    set p := f0 x + ε * f1 x + ε^2 * f2 x with hp
    set q := g0 x + ε * g1 x + ε^2 * g2 x with hq
    have p1 : |p| ≤ 3 * C := by
      refine (abs_add_three _ _ _).trans ?_
      have a1 := abs_mul_le' aε (b x).2.1
      have a2 := abs_mul_le' aε2 (b x).2.2
      linarith [(b x).1]
    have q1 : |q| ≤ 3 * D := by
      refine (abs_add_three _ _ _).trans ?_
      have a1 := abs_mul_le' aε (b' x).2.1
      have a2 := abs_mul_le' aε2 (b' x).2.2
      linarith [(b' x).1]
    have r1 := h ε hε x
    have s1 := h' ε hε x
    rw [← hR] at r1
    rw [← hS] at s1
    have e : F ε x * G ε x - (f0 x * g0 x + ε * (f0 x * g1 x + f1 x * g0 x) +
        ε^2 * (f0 x * g2 x + f1 x * g1 x + f2 x * g0 x)) =
        ε^3 * (f1 x * g2 x + f2 x * g1 x + ε * (f2 x * g2 x)) + p * S + R * q + R * S := by
      have eF : F ε x = p + R := by rw [hR]; ring
      have eG : G ε x = q + S := by rw [hS]; ring
      rw [eF, eG, hp, hq]; ring
    rw [e]
    have t0 : |f1 x * g2 x + f2 x * g1 x + ε * (f2 x * g2 x)| ≤ 3 * (C * D) := by
      refine (abs_add_three _ _ _).trans ?_
      have a1 := abs_mul_le' (b x).2.1 (b' x).2.2
      have a2 := abs_mul_le' (b x).2.2 (b' x).2.1
      have a3 := abs_mul_le' aε (abs_mul_le' (b x).2.2 (b' x).2.2)
      linarith
    have t1 : |ε^3 * (f1 x * g2 x + f2 x * g1 x + ε * (f2 x * g2 x))| ≤ ε^3 * (3 * (C * D)) :=
      abs_mul_le' (by rw [abs_of_nonneg (by positivity)]) t0
    have t2 := abs_mul_le' p1 s1
    have t3 := abs_mul_le' r1 q1
    have t4 := abs_mul_le' r1 s1
    have t5 : C * ε^3 * (D * ε^3) ≤ C * D * ε^3 := by
      calc _ = C * D * ε^3 * ε^3 := by ring
        _ ≤ C * D * ε^3 * 1 := by gcongr
        _ = _ := mul_one _
    have t6 := abs_add_le (ε^3 * (f1 x * g2 x + f2 x * g1 x + ε * (f2 x * g2 x)) + p * S + R * q)
      (R * S)
    have t7 := abs_add_three (ε^3 * (f1 x * g2 x + f2 x * g1 x + ε * (f2 x * g2 x))) (p * S) (R * q)
    linarith

/-- A function that does not depend on `ε`. -/
theorem E3.of_bounded (hf : ∃ C, ∀ x, |f0 x| ≤ C) : E3 ε₀ (fun _ => f0) f0 (fun _ => 0)
    (fun _ => 0) := by
  obtain ⟨C, h⟩ := hf
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  refine ⟨C, hC, fun x => ⟨h x, by simpa, by simpa⟩, fun ε hε x => ?_⟩
  have := hε.1.le
  simp only [mul_zero, add_zero, sub_self, abs_zero]; positivity

theorem E3.const (c : ℝ) : E3 ε₀ (fun _ _ => c) (fun _ => c) (fun _ => 0) (fun _ => 0) :=
  .of_bounded ⟨|c|, fun _ => le_rfl⟩

/-- The function `ε`. -/
theorem E3.eps : E3 ε₀ (fun ε _ => ε) (fun _ => 0) (fun _ => 1) (fun _ => 0) :=
  ⟨1, zero_le_one, fun x => ⟨by simp, by simp, by simp⟩, fun ε hε x => by
    have := hε.1.le
    simp only [zero_add, mul_one, mul_zero, add_zero, sub_self, abs_zero]; positivity⟩

/-- `W + εU`. -/
theorem E3.line (hf : ∃ C, ∀ x, |f0 x| ≤ C) (hg : ∃ C, ∀ x, |f1 x| ≤ C) :
    E3 ε₀ (fun ε x => f0 x + ε * f1 x) f0 f1 (fun _ => 0) := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨D, h'⟩ := hg
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (h' 0)
  refine ⟨C + D, by positivity, fun x => ⟨by linarith [h x], by linarith [h' x], by
    rw [abs_zero]; positivity⟩, fun ε hε x => ?_⟩
  have := hε.1.le
  simp only [mul_zero, add_zero, sub_self, abs_zero]; positivity

/-! ## Rules for `E2` and `E2D` -/

theorem E3.toE2 (h1 : ε₀ ≤ 1) (h : E3 ε₀ F f0 f1 f2) : E2 ε₀ F f0 f1 := by
  obtain ⟨C, hC, b, h⟩ := h
  refine ⟨2 * C, by positivity, fun x => ⟨by linarith [(b x).1], by linarith [(b x).2.1]⟩,
    fun ε hε x => ?_⟩
  have hε0 : 0 ≤ ε := hε.1.le
  have hε1 : ε ≤ 1 := (hε.2.trans_le h1).le
  have e : F ε x - (f0 x + ε * f1 x) = (F ε x - (f0 x + ε * f1 x + ε^2 * f2 x)) + ε^2 * f2 x := by
    ring
  rw [e]
  have a1 : |ε^2 * f2 x| ≤ ε^2 * C :=
    abs_mul_le' (by rw [abs_of_nonneg (sq_nonneg _)]) (b x).2.2
  have a2 : C * ε^3 ≤ C * ε^2 := by
    calc _ = C * ε^2 * ε := by ring
      _ ≤ C * ε^2 * 1 := by gcongr
      _ = _ := mul_one _
  linarith [abs_add_le (F ε x - (f0 x + ε * f1 x + ε^2 * f2 x)) (ε^2 * f2 x), h ε hε x]

theorem E2.add (hF : E2 ε₀ F f0 f1) (hG : E2 ε₀ G g0 g1) :
    E2 ε₀ (fun ε x => F ε x + G ε x) (fun x => f0 x + g0 x) (fun x => f1 x + g1 x) := by
  obtain ⟨C, hC, b, h⟩ := hF
  obtain ⟨D, hD, b', h'⟩ := hG
  refine ⟨C + D, by positivity, fun x => ⟨?_, ?_⟩, fun ε hε x => ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (b x).1 (b' x).1)
  · exact (abs_add_le _ _).trans (add_le_add (b x).2 (b' x).2)
  · have e : F ε x + G ε x - (f0 x + g0 x + ε * (f1 x + g1 x)) =
        (F ε x - (f0 x + ε * f1 x)) + (G ε x - (g0 x + ε * g1 x)) := by ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h ε hε x) (h' ε hε x))

theorem E2.mul (h1 : ε₀ ≤ 1) (hF : E2 ε₀ F f0 f1) (hG : E2 ε₀ G g0 g1) :
    E2 ε₀ (fun ε x => F ε x * G ε x) (fun x => f0 x * g0 x)
      (fun x => f0 x * g1 x + f1 x * g0 x) := by
  obtain ⟨C, hC, b, h⟩ := hF
  obtain ⟨D, hD, b', h'⟩ := hG
  have hCD : 0 ≤ C * D := by positivity
  refine ⟨6 * (C * D), by positivity, fun x => ⟨?_, ?_⟩, fun ε hε x => ?_⟩
  · linarith [abs_mul_le' (b x).1 (b' x).1]
  · have := abs_add_le (f0 x * g1 x) (f1 x * g0 x)
    linarith [abs_mul_le' (b x).1 (b' x).2, abs_mul_le' (b x).2 (b' x).1]
  · have hε0 : 0 ≤ ε := hε.1.le
    have hε1 : ε ≤ 1 := (hε.2.trans_le h1).le
    have aε : |ε| ≤ 1 := by rwa [abs_of_nonneg hε0]
    have hε2 : ε^2 ≤ 1 := pow_le_one₀ hε0 hε1
    set R := F ε x - (f0 x + ε * f1 x) with hR
    set S := G ε x - (g0 x + ε * g1 x) with hS
    set p := f0 x + ε * f1 x with hp
    set q := g0 x + ε * g1 x with hq
    have p1 : |p| ≤ 2 * C := by
      refine (abs_add_le _ _).trans ?_
      linarith [(b x).1, abs_mul_le' aε (b x).2]
    have q1 : |q| ≤ 2 * D := by
      refine (abs_add_le _ _).trans ?_
      linarith [(b' x).1, abs_mul_le' aε (b' x).2]
    have r1 := h ε hε x
    have s1 := h' ε hε x
    rw [← hR] at r1
    rw [← hS] at s1
    have e : F ε x * G ε x - (f0 x * g0 x + ε * (f0 x * g1 x + f1 x * g0 x)) =
        ε^2 * (f1 x * g1 x) + p * S + R * q + R * S := by
      have eF : F ε x = p + R := by rw [hR]; ring
      have eG : G ε x = q + S := by rw [hS]; ring
      rw [eF, eG, hp, hq]; ring
    rw [e]
    have t1 : |ε^2 * (f1 x * g1 x)| ≤ ε^2 * (C * D) :=
      abs_mul_le' (by rw [abs_of_nonneg (by positivity)]) (abs_mul_le' (b x).2 (b' x).2)
    have t2 := abs_mul_le' p1 s1
    have t3 := abs_mul_le' r1 q1
    have t4 := abs_mul_le' r1 s1
    have t5 : C * ε^2 * (D * ε^2) ≤ C * D * ε^2 := by
      calc _ = C * D * ε^2 * ε^2 := by ring
        _ ≤ C * D * ε^2 * 1 := by gcongr
        _ = _ := mul_one _
    have t6 := abs_add_le (ε^2 * (f1 x * g1 x) + p * S + R * q) (R * S)
    have t7 := abs_add_three (ε^2 * (f1 x * g1 x)) (p * S) (R * q)
    linarith

theorem E2D.congr (h : E2D ε₀ F f0 f1) (h0 : ∀ x, f0 x = g0 x) (h1 : ∀ x, f1 x = g1 x) :
    E2D ε₀ F g0 g1 := by
  rwa [← funext h0, ← funext h1]

theorem E2D.add (hF : E2D ε₀ F f0 f1) (hG : E2D ε₀ G g0 g1) :
    E2D ε₀ (fun ε x => F ε x + G ε x) (fun x => f0 x + g0 x) (fun x => f1 x + g1 x) := by
  obtain ⟨F', f0', f1', a1, a2, a3, a4, a5⟩ := hF
  obtain ⟨G', g0', g1', b1, b2, b3, b4, b5⟩ := hG
  exact ⟨_, _, _, fun ε hε x => (a1 ε hε x).add (b1 ε hε x), fun x => (a2 x).add (b2 x),
    fun x => (a3 x).add (b3 x), a4.add b4, a5.add b5⟩

theorem E2D.mul (h1 : ε₀ ≤ 1) (hF : E2D ε₀ F f0 f1) (hG : E2D ε₀ G g0 g1) :
    E2D ε₀ (fun ε x => F ε x * G ε x) (fun x => f0 x * g0 x)
      (fun x => f0 x * g1 x + f1 x * g0 x) := by
  obtain ⟨F', f0', f1', a1, a2, a3, a4, a5⟩ := hF
  obtain ⟨G', g0', g1', b1, b2, b3, b4, b5⟩ := hG
  refine ⟨_, _, _, fun ε hε x => (a1 ε hε x).mul (b1 ε hε x), fun x => (a2 x).mul (b2 x),
    fun x => ((a2 x).mul (b3 x)).add ((a3 x).mul (b2 x)), a4.mul h1 b4, ?_⟩
  have h := (a5.mul h1 b4).add (a4.mul h1 b5)
  have e : (fun x => f0' x * g1 x + f0 x * g1' x + (f1' x * g0 x + f1 x * g0' x)) =
      fun x => f0' x * g1 x + f1' x * g0 x + (f0 x * g1' x + f1 x * g0' x) := by
    funext x; ring
  rw [e]
  exact h

theorem E2D.of_bounded {f0' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f0 (f0' x) x)
    (hf : ∃ C, ∀ x, |f0 x| ≤ C) (hf' : ∃ C, ∀ x, |f0' x| ≤ C) (h1 : ε₀ ≤ 1) :
    E2D ε₀ (fun _ => f0) f0 (fun _ => 0) :=
  ⟨fun _ => f0', f0', fun _ => 0, fun _ _ x => hd x, hd, fun x => hasDerivAt_const x 0,
    (E3.of_bounded hf).toE2 h1, (E3.of_bounded hf').toE2 h1⟩

theorem E2D.const (c : ℝ) (h1 : ε₀ ≤ 1) : E2D ε₀ (fun _ _ => c) (fun _ => c) (fun _ => 0) :=
  .of_bounded (fun x => hasDerivAt_const x c) ⟨|c|, fun _ => le_rfl⟩ ⟨0, fun _ => by simp⟩ h1

theorem E2D.eps (h1 : ε₀ ≤ 1) : E2D ε₀ (fun ε _ => ε) (fun _ => 0) (fun _ => 1) :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, fun ε _ x => hasDerivAt_const x ε,
    fun x => hasDerivAt_const x 0, fun x => hasDerivAt_const x 1, E3.eps.toE2 h1,
    (E3.const 0).toE2 h1⟩

theorem E2D.line {f0' f1' : ℝ → ℝ} (h1 : ε₀ ≤ 1) (hd0 : ∀ x, HasDerivAt f0 (f0' x) x)
    (hd1 : ∀ x, HasDerivAt f1 (f1' x) x) (b0 : ∃ C, ∀ x, |f0 x| ≤ C) (b1 : ∃ C, ∀ x, |f1 x| ≤ C)
    (b0' : ∃ C, ∀ x, |f0' x| ≤ C) (b1' : ∃ C, ∀ x, |f1' x| ≤ C) :
    E2D ε₀ (fun ε x => f0 x + ε * f1 x) f0 f1 :=
  ⟨fun ε x => f0' x + ε * f1' x, f0', f1', fun ε _ x => (hd0 x).add ((hd1 x).const_mul ε), hd0,
    hd1, (E3.line b0 b1).toE2 h1, (E3.line b0' b1').toE2 h1⟩

/-- **The error is Lipschitz**, if the coefficient of `ε` is zero. -/
theorem E2D.lipschitz (h : E2D ε₀ F f0 f1) (h0 : ∀ x, f1 x = 0) : ∃ C, 0 ≤ C ∧
    ∀ ε ∈ Ioo 0 ε₀, (∀ x, |F ε x - f0 x| ≤ C * ε^2) ∧
      ∀ x y, |(F ε x - f0 x) - (F ε y - f0 y)| ≤ C * ε^2 * |x - y| := by
  obtain ⟨F', f0', f1', a1, a2, a3, ⟨C, hC, -, a4⟩, ⟨D, hD, -, a5⟩⟩ := h
  have h0' : ∀ x, f1' x = 0 := fun x => by
    have h2 := a3 x
    rw [funext h0] at h2
    exact h2.unique (hasDerivAt_const x 0)
  refine ⟨C + D, by positivity, fun ε hε => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · have := a4 ε hε x
    rw [h0, mul_zero, add_zero] at this
    refine this.trans ?_
    gcongr; linarith
  · have h3 := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => F ε x - f0 x) (f' := fun x => F' ε x - f0' x) (C := (C + D) * ε^2)
      (fun x _ => ((a1 ε hε x).sub (a2 x)).hasDerivWithinAt) (fun x _ => by
        have := a5 ε hε x
        rw [h0', mul_zero, add_zero] at this
        rw [Real.norm_eq_abs]
        refine this.trans ?_
        gcongr; linarith) (mem_univ y) (mem_univ x)
    exact h3

/-! ## Powers -/

/-- The `k`-th derivative of `v ↦ c v^b`. -/
def mN (c b : ℝ) (k : ℕ) (v : ℝ) : ℝ := c * (∏ i ∈ Finset.range k, (b - i)) * v ^ (b - k : ℝ)

theorem mN_succ_coeff (c b : ℝ) (k : ℕ) :
    c * (∏ i ∈ Finset.range (k+1), (b - i)) = c * (∏ i ∈ Finset.range k, (b - i)) * (b - k) := by
  rw [Finset.prod_range_succ]; ring

theorem hasDerivAt_mN (c b : ℝ) (k : ℕ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h0 : f x ≠ 0) : HasDerivAt (fun x => mN c b k (f x)) (mN c b (k+1) (f x) * f') x := by
  have h1 := (hf.rpow_const (p := (b - k : ℝ)) (.inl h0)).const_mul
    (c * ∏ i ∈ Finset.range k, (b - i))
  refine h1.congr_deriv ?_
  have e : (b - (k+1 : ℕ) : ℝ) = b - k - 1 := by push_cast; ring
  rw [mN, mN_succ_coeff, e]; ring

theorem exists_bound_mN (c b : ℝ) (k : ℕ) {a₀ : ℝ} (ha : 0 < a₀) (b₀ : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ v ∈ Icc a₀ b₀, |mN c b k v| ≤ K := by
  obtain ⟨K, hK, h⟩ := Asm.exists_bound_rpow (b - k) ha b₀
  refine ⟨|c * ∏ i ∈ Finset.range k, (b - i)| * K, by positivity, fun v hv => ?_⟩
  rw [mN, abs_mul, abs_of_nonneg (Real.rpow_nonneg (ha.le.trans hv.1) _)]
  gcongr
  exact h v hv

section Powers
variable {W U : ℝ → ℝ} {a₀ b₀ : ℝ}

/-- The expansion of a power of `W + εU`. -/
theorem E3.mN (ha : 0 < a₀) (hV : ∀ ε ∈ Icc 0 ε₀, ∀ x, W x + ε * U x ∈ Icc a₀ b₀) (he : 0 ≤ ε₀)
    (hU : ∃ C, ∀ x, |U x| ≤ C) (c b : ℝ) (k : ℕ) :
    E3 ε₀ (fun ε x => mN c b k (W x + ε * U x)) (fun x => mN c b k (W x))
      (fun x => mN c b (k+1) (W x) * U x) (fun x => mN c b (k+2) (W x) * U x^2 / 2) := by
  obtain ⟨B, hB⟩ := hU
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨K0, hK0, h0⟩ := exists_bound_mN c b k ha b₀
  obtain ⟨K1, hK1, h1⟩ := exists_bound_mN c b (k+1) ha b₀
  obtain ⟨K2, hK2, h2⟩ := exists_bound_mN c b (k+2) ha b₀
  obtain ⟨K3, hK3, h3⟩ := exists_bound_mN c b (k+3) ha b₀
  have hW (x) : W x ∈ Icc a₀ b₀ := by have := hV 0 ⟨le_rfl, he⟩ x; simpa using this
  have hU2 (x) : |U x^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have hU3 (x) : |U x^3| ≤ B^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 3
  refine ⟨K0 + K1*B + K2*B^2 + K3*B^3, by positivity, fun x => ⟨?_, ?_, ?_⟩, fun ε hε x => ?_⟩
  · have := h0 _ (hW x)
    have : 0 ≤ K1*B + K2*B^2 + K3*B^3 := by positivity
    linarith
  · have := abs_mul_le' (h1 _ (hW x)) (hB x)
    have : 0 ≤ K0 + K2*B^2 + K3*B^3 := by positivity
    linarith
  · have h4 := abs_mul_le' (h2 _ (hW x)) (hU2 x)
    have : 0 ≤ K0 + K1*B + K3*B^3 := by positivity
    have : 0 ≤ K2*B^2 := by positivity
    rw [abs_div, abs_two]
    linarith
  · have hl (t : ℝ) : HasDerivAt (fun t : ℝ => W x + t * U x) (U x) t := by
      simpa using ((hasDerivAt_id t).mul_const (U x)).const_add (W x)
    have hpos : ∀ t ∈ Icc 0 ε, W x + t * U x ∈ Icc a₀ b₀ := fun t ht =>
      hV t ⟨ht.1, ht.2.trans hε.2.le⟩ x
    have hne : ∀ t ∈ Icc 0 ε, W x + t * U x ≠ 0 := fun t ht => (ha.trans_le (hpos t ht).1).ne'
    have key := Asm.abs_taylor_two_le (h := ε) (K := K3*B^3) hε.1.le
      (g := fun t => OV.mN c b k (W x + t * U x))
      (g₁ := fun t => OV.mN c b (k+1) (W x + t * U x) * U x)
      (g₂ := fun t => OV.mN c b (k+2) (W x + t * U x) * U x * U x)
      (g₃ := fun t => OV.mN c b (k+3) (W x + t * U x) * U x * U x * U x)
      (fun t ht => hasDerivAt_mN c b k (hl t) (hne t ht))
      (fun t ht => (hasDerivAt_mN c b (k+1) (hl t) (hne t ht)).mul_const (U x))
      (fun t ht => ((hasDerivAt_mN c b (k+2) (hl t) (hne t ht)).mul_const (U x)).mul_const (U x))
      fun t ht => by
        have e : OV.mN c b (k+3) (W x + t * U x) * U x * U x * U x =
          OV.mN c b (k+3) (W x + t * U x) * U x^3 := by ring
        rw [e]; exact abs_mul_le' (h3 _ (hpos t ht)) (hU3 x)
    simp only [zero_mul, add_zero] at key
    have e : OV.mN c b k (W x + ε * U x) - (OV.mN c b k (W x) + ε * (OV.mN c b (k+1) (W x) * U x) +
        ε^2 * (OV.mN c b (k+2) (W x) * U x^2 / 2)) =
        OV.mN c b k (W x + ε * U x) - OV.mN c b k (W x) - ε * (OV.mN c b (k+1) (W x) * U x) -
          ε^2/2 * (OV.mN c b (k+2) (W x) * U x * U x) := by ring
    rw [e]
    refine key.trans ?_
    have := hε.1.le
    gcongr
    have : 0 ≤ K0 + K1*B + K2*B^2 := by positivity
    linarith

/-- The same with the derivatives in `x`. -/
theorem E2D.mN (h1 : ε₀ ≤ 1) (ha : 0 < a₀) (hV : ∀ ε ∈ Icc 0 ε₀, ∀ x, W x + ε * U x ∈ Icc a₀ b₀)
    (he : 0 ≤ ε₀) {W' U' : ℝ → ℝ} (hW : ∀ x, HasDerivAt W (W' x) x)
    (hU : ∀ x, HasDerivAt U (U' x) x) (bU : ∃ C, ∀ x, |U x| ≤ C) (bW' : ∃ C, ∀ x, |W' x| ≤ C)
    (bU' : ∃ C, ∀ x, |U' x| ≤ C) (c b : ℝ) (k : ℕ) :
    E2D ε₀ (fun ε x => mN c b k (W x + ε * U x)) (fun x => mN c b k (W x))
      (fun x => mN c b (k+1) (W x) * U x) := by
  have hW0 (x) : W x ≠ 0 := by
    have := (hV 0 ⟨le_rfl, he⟩ x).1
    rw [zero_mul, add_zero] at this
    exact (ha.trans_le this).ne'
  refine ⟨_, _, _, fun ε hε x => hasDerivAt_mN c b k ((hW x).add ((hU x).const_mul ε))
    (ha.trans_le (hV ε ⟨hε.1.le, hε.2.le⟩ x).1).ne', fun x => hasDerivAt_mN c b k (hW x) (hW0 x),
    fun x => (hasDerivAt_mN c b (k+1) (hW x) (hW0 x)).mul (hU x),
    (E3.mN ha hV he bU c b k).toE2 h1, ?_⟩
  have h2 := ((E3.mN ha hV he bU c b (k+1)).toE2 h1).mul h1 ((E3.line bW' bU').toE2 h1)
  have e : (fun x => OV.mN c b (k+1+1) (W x) * W' x * U x + OV.mN c b (k+1) (W x) * U' x) =
      fun x => OV.mN c b (k+1) (W x) * U' x + OV.mN c b (k+1+1) (W x) * U x * W' x := by
    funext x; ring
  rw [e]
  exact h2

end Powers

end NextOrder.Fourth.OV
