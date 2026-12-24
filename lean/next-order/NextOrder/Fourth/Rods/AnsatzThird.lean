module

public import NextOrder.Fourth.Rods.FreeFour
public import NextOrder.Fourth.Rods.ThirdTerm

/-!
# The ansatz for short times with the third term

`ψ(s) = E_s f(s)(hD)δ_x` with `f = χ + h v₁ + h² v₂ + h³ v₃` and `E_s = e^{is(m(hD)-U(x))}` solves
`ψ' = iHψ + r` with a remainder `r` of the relative order `h⁴`.  This is
`ansatz_third_hasDerivAt`; the terms `v₁`, `v₂` are those of `Short/Defs`, the term `v₃` is
`R2.v3` (`ThirdTerm`), and the remainder is estimated by Taylor's formula of the orders 1 to 4
along the free evolution (`Short/FreePosition`, `FreeFour`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap

namespace NextOrder.Fourth.Rods

variable {d : ℕ}

namespace R2

open NextOrder.Op NextOrder.Op.Free

variable (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (s : ℝ)

/-- The third term for the potential `U` at the point `x`. -/
def v3At : 𝓢(Pos d, ℂ) :=
  v3 m (fun j => pd j U x) (fun j l => pd j (pd l U) x) (fun j l k => pd j (pd l (pd k U)) x) χ s

/-- The derivative of `v3At`. -/
def v3At' : 𝓢(Pos d, ℂ) :=
  bracket m (fun j => pd j U x) (fun j l => pd j (pd l U) x)
    (fun j l k => pd j (pd l (pd k U)) x) χ s

/-- The approximate solution of the third order. -/
def psi3 : L2 d :=
  prop (ham h m fun _ => U x) s (pt h x (wAns m χ U h x s + (h ^ 3 : ℂ) • v3At m χ U x s))

/-- The remainder `r = ψ' - iHψ`. -/
def r3 : L2 d :=
  I • opX (fun y => U y - U x) (psi3 m χ U h x s) +
    prop (ham h m fun _ => U x) s (pt h x (wAns' m χ U h x s + (h ^ 3 : ℂ) • v3At' m χ U x s))

variable {m U} {B : ℕ → ℝ}

theorem hasDerivAt_psi3 (hU : CbB 1 B U) : HasDerivAt (psi3 m χ U h x)
    (I • ham h m U (psi3 m χ U h x s) + r3 m χ U h x s) s := by
  have h0 : HasDerivAt (fun s => ptLin h x (wAns m χ U h x s + (h ^ 3 : ℂ) • v3At m χ U x s))
      (ptLin h x (wAns' m χ U h x s + (h ^ 3 : ℂ) • v3At' m χ U x s)) s := by
    simp only [map_add, map_smul _ (h ^ 3 : ℂ)]
    exact (hasDerivAt_wAns (ptLin h x) m χ U h x s).add
      ((hasDerivAt_v3 m _ _ _ χ (ptLin h x) s).const_smul (h ^ 3 : ℂ))
  have h1 := Kinetic.hasDerivAt_clm_apply (hasDerivAt_prop (ham h m fun _ => U x) s) h0
  refine h1.congr_deriv ?_
  have h2 : ham h m (fun _ => U x) (psi3 m χ U h x s) =
      ham h m U (psi3 m χ U h x s) + opX (fun y => U y - U x) (psi3 m χ U h x s) := by
    rw [opX_sub_const hU, ham, ham, opX_const, ← add_apply]
    congr 1
    abel
  rw [r3, ← add_assoc, ← smul_add, ← h2]
  rfl

theorem algebra_r3 {S : Type*} [AddCommGroup S] [Module ℂ S]
    (a b c e s₁ s₂ s₃ s₄ s₅ s₆ : S) (h : ℂ) :
    I • (a + h • b + h ^ 2 • c + h ^ 3 • e) +
      (h • (-I) • s₁ + h ^ 2 • (-I) • (s₂ + (1 / 2 : ℂ) • s₃) +
        h ^ 3 • (-I) • (s₄ + (1 / 2 : ℂ) • s₅ + (1 / 6 : ℂ) • s₆)) =
      I • ((a - h • s₁ - (h ^ 2 / 2) • s₃ - (h ^ 3 / 6) • s₆) +
        h • (b - h • s₂ - (h ^ 2 / 2) • s₅) + h ^ 2 • (c - h • s₄) + h ^ 3 • e) := by
  match_scalars <;> ring

/-- The remainder is small. -/
theorem norm_r3_le (hm : CbB 1 B m) (χ : 𝓢(Pos d, ℂ)) :
    ∃ A, 0 ≤ A ∧ ∀ U : Pos d → ℝ, CbB 1 B U → ∀ (x : Pos d) (h s : ℝ), 0 < h →
      ‖r3 m χ U h x s‖ ≤ A * h ^ 4 * (1 + |s|) ^ 7 * h ^ (-(d / 2 : ℝ)) := by
  let ι := {q : (Pos d → ℝ) × Pos d // CbB 1 B q.1}
  let g : ι → Fin d → ℝ := fun i j => pd j i.1.1 i.1.2
  let G : ι → Fin d → Fin d → ℝ := fun i j l => pd j (pd l i.1.1) i.1.2
  let T : ι → Fin d → Fin d → Fin d → ℝ := fun i j l k => pd j (pd l (pd k i.1.1)) i.1.2
  have hg : ∀ i j, |g i j| ≤ B 1 := fun i j => (i.2.pd_one j).abs_le _
  have hG : ∀ i j l, |G i j l| ≤ B 2 := fun i j l => (i.2.pd_pd j l).abs_le _
  have hT : ∀ i j l k, |T i j l k| ≤ B 3 := fun i j l k => ((i.2.pd_pd l k).pd_one j).abs_le _
  choose A₄ hA₄ h₄ using fun j l : Fin d =>
    ((((Grow.const (ι := ι) χ).yj (m := m) l).yj (m := m) l).yj (m := m) j).yj (m := m) j
      LinearMap.id
  choose A₃ hA₃ h₃ using fun j l : Fin d =>
    (((grow_v1 (m := m) χ hg).yj (m := m) l).yj (m := m) l).yj (m := m) j LinearMap.id
  choose A₂ hA₂ h₂ using fun j : Fin d =>
    ((grow_v2 (m := m) χ hg hG).yj (m := m) j).yj (m := m) j LinearMap.id
  choose A₁ hA₁ h₁ using fun j : Fin d => (grow_v3 (m := m) χ hg hG hT).yj (m := m) j LinearMap.id
  have hB := hm.nonneg zero_le_one
  have b₁ := hB 1
  have b₂ := hB 2
  have b₃ := hB 3
  have b₄ := hB 4
  have s₄ : 0 ≤ ∑ j, ∑ l, A₄ j l :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hA₄ j l
  have s₃ : 0 ≤ ∑ j, ∑ l, A₃ j l :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hA₃ j l
  have s₂ : 0 ≤ ∑ j, A₂ j := Finset.sum_nonneg fun j _ => hA₂ j
  have s₁ : 0 ≤ ∑ j, A₁ j := Finset.sum_nonneg fun j _ => hA₁ j
  refine ⟨B 4 * ∑ j, ∑ l, A₄ j l + B 3 * ∑ j, ∑ l, A₃ j l + B 2 * ∑ j, A₂ j + B 1 * ∑ j, A₁ j,
    by positivity, fun U hU x h s hh => ?_⟩
  set Γ : ℝ := h ^ (-(d / 2 : ℝ))
  have hΓ : 0 ≤ Γ := by positivity
  set q : ℝ := 1 + |s|
  have hq : 1 ≤ q := by simp [q]
  have hpt : ∀ (f : 𝓢(Pos d, ℂ)) (A : ℝ) (n : ℕ), 0 ≤ A → n ≤ 7 →
      ‖f.toLp 2 (volume : Measure (Pos d))‖ ≤ A * q ^ n → ‖pt h x f‖ ≤ Γ * (A * q ^ 7) := by
    intro f A n hA hn hf
    refine (norm_pt_le hh x f).trans (mul_le_mul_of_nonneg_left (hf.trans ?_) hΓ)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hn) hA
  set E := prop (ham h m fun _ => U x) s with hE
  let i : ι := ⟨(U, x), hU⟩
  -- the remainder as the sum of four terms
  have e : r3 m χ U h x s = I • ((opX (fun y => U y - U x) (E (pt h x χ)) -
      (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j χ)) -
      (h ^ 2 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) • E (pt h x (Yj m s j (Yj m s l χ))) -
      (h ^ 3 / 6 : ℂ) • ∑ j, ∑ l, ∑ k, (pd j (pd l (pd k U)) x : ℂ) •
        E (pt h x (Yj m s j (Yj m s l (Yj m s k χ))))) +
      (h : ℂ) • (opX (fun y => U y - U x) (E (pt h x (v1 m (g i) χ s))) -
        (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j (v1 m (g i) χ s))) -
        (h ^ 2 / 2 : ℂ) • ∑ j, ∑ l, (pd j (pd l U) x : ℂ) •
          E (pt h x (Yj m s j (Yj m s l (v1 m (g i) χ s))))) +
      (h ^ 2 : ℂ) • (opX (fun y => U y - U x) (E (pt h x (v2 m (g i) (G i) χ s))) -
        (h : ℂ) • ∑ j, (pd j U x : ℂ) • E (pt h x (Yj m s j (v2 m (g i) (G i) χ s)))) +
      (h ^ 3 : ℂ) • opX (fun y => U y - U x) (E (pt h x (v3 m (g i) (G i) (T i) χ s)))) := by
    rw [← algebra_r3]
    simp only [r3, psi3, wAns, wAns', v3At, v3At', bracket, ← ptLin_apply, map_add, map_smul,
      map_sum]
    rfl
  rw [e, norm_smul, norm_I, one_mul]
  have t₄ := free_four hh hm hU s x χ
  have t₃ := free_three hh hm hU s x (v1 m (g i) χ s)
  have t₂ := free_two hh hm hU s x (v2 m (g i) (G i) χ s)
  have t₁ := free_one hh hm hU s x (v3 m (g i) (G i) (T i) χ s)
  have u₄ : ∑ j, ∑ l, ‖pt h x (Yj m s j (Yj m s j (Yj m s l (Yj m s l χ))))‖ ≤
      Γ * ((∑ j, ∑ l, A₄ j l) * q ^ 7) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
      hpt _ _ 4 (hA₄ j l) (by norm_num) (h₄ j l i s)
  have u₃ : ∑ j, ∑ l, ‖pt h x (Yj m s j (Yj m s l (Yj m s l (v1 m (g i) χ s))))‖ ≤
      Γ * ((∑ j, ∑ l, A₃ j l) * q ^ 7) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
      hpt _ _ 5 (hA₃ j l) (by norm_num) (h₃ j l i s)
  have u₂ : ∑ j, ‖pt h x (Yj m s j (Yj m s j (v2 m (g i) (G i) χ s)))‖ ≤
      Γ * ((∑ j, A₂ j) * q ^ 7) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hpt _ _ 6 (hA₂ j) (by norm_num) (h₂ j i s)
  have u₁ : ∑ j, ‖pt h x (Yj m s j (v3 m (g i) (G i) (T i) χ s))‖ ≤
      Γ * ((∑ j, A₁ j) * q ^ 7) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hpt _ _ 7 (hA₁ j) le_rfl (h₁ j i s)
  have n₁ : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, norm_pow, norm_pow, n₁]
  calc _ ≤ B 4 * h ^ 4 * (Γ * ((∑ j, ∑ l, A₄ j l) * q ^ 7)) +
        h * (B 3 * h ^ 3 * (Γ * ((∑ j, ∑ l, A₃ j l) * q ^ 7))) +
        h ^ 2 * (B 2 * h ^ 2 * (Γ * ((∑ j, A₂ j) * q ^ 7))) +
        h ^ 3 * (B 1 * h * (Γ * ((∑ j, A₁ j) * q ^ 7))) := by
        gcongr
        · exact t₄.trans (by gcongr)
        · exact t₃.trans (by gcongr)
        · exact t₂.trans (by gcongr)
        · exact t₁.trans (by gcongr)
    _ = _ := by ring

end R2

/-- **The third term of the ansatz** (M1).  There is a term `v₃` of the order `h³`, odd in `p` if
`m` and `χ` are even, with `v₃ = 0` for `s = 0`, such that `ψ = E_s (χ + hv₁ + h²v₂ + h³v₃)(hD)δ_x`
solves `ψ' = iHψ + r` with `r = O(h⁴)`, uniformly in the class of the potentials.  The remainder is
estimated in the equation, because the energy needs it in this form. -/
theorem ansatz_third_hasDerivAt {B : ℕ → ℝ} {m : Pos d → ℝ} (hm : CbB 1 B m)
    (hme : ∀ p, m (-p) = m p) (χ : 𝓢(Pos d, ℂ)) (hχ : ∀ p, χ (-p) = χ p) :
    ∃ v₃ : (Pos d → ℝ) → Pos d → ℝ → 𝓢(Pos d, ℂ), (∀ U x s p, v₃ U x s (-p) = -v₃ U x s p) ∧
      (∀ U x, v₃ U x 0 = 0) ∧
      ∃ A, 0 ≤ A ∧ ∀ U : Pos d → ℝ, CbB 1 B U → ∀ (x : Pos d) (h : ℝ), 0 < h → h ≤ 1 →
        ∃ r : ℝ → L2 d, (∀ s, HasDerivAt
          (fun s => prop (ham h m fun _ => U x) s
            (pt h x (Op.wAns m χ U h x s + (h ^ 3 : ℂ) • v₃ U x s)))
          (I • ham h m U (prop (ham h m fun _ => U x) s
            (pt h x (Op.wAns m χ U h x s + (h ^ 3 : ℂ) • v₃ U x s))) + r s) s) ∧
          ∀ s, ‖r s‖ ≤ A * h ^ 4 * (1 + |s|) ^ 9 * h ^ (-(d / 2 : ℝ)) := by
  obtain ⟨A, hA, h1⟩ := R2.norm_r3_le hm χ
  refine ⟨R2.v3At m χ, fun U x s p => R2.v3_neg _ _ _ hm hme hχ s p,
    fun U x => R2.v3_zero m _ _ _ χ, A, hA, fun U hU x h hh _ => ⟨R2.r3 m χ U h x,
    fun s => R2.hasDerivAt_psi3 χ h x s hU, fun s => (h1 U hU x h s hh).trans ?_⟩⟩
  have h2 : 1 ≤ 1 + |s| := by simp
  gcongr
  norm_num

end NextOrder.Fourth.Rods
