module

public import NextOrder.Stub.O1

/-!
# The propagation bound

Let `(q_t,p_t)` be a trajectory of the classical Hamiltonian `m(p) - W(q)`, let `a = √(hT)`,
`b = √(h/T)` with `0 < h ≤ T ≤ 1`, and let `c_t` be the centre `(q_t,p_t,a,b)`.  The group
`G_t = e^{-itH/h}` of `H = m(hD) - W - hV` maps the ball `InW k C` at `c_0` into the ball
`InW k (AC)` at `c_t` for `|t| ≤ MT`.  The constant `A` depends on `d`, `k`, `M` and on the bounds
`B n` of the derivatives of `m`, `W`, `V` only: it does not depend on `h`, `T`, the trajectory and
the functions `m`, `W`, `V` themselves.

The proof is an induction on `k`.

1. *Commutators* (`rel_group`).  If `v = A_iu` at the centre `c_0`, then at the centre `c_t`
   `A_i G_tu = G_tv + ∫_0^t G_{t-r} Δ_i(r) G_ru dr`, where `Δ_i(r)` is `(1/a)[∂_jm(hD) - ∂_jm(p_r)]`
   or `(1/b)[∂_jW(x) - ∂_jW(q_r) + h∂_jV(x)]` (`comDelta`).
2. *Some bound* (`comDelta_bdd`): `Δ_i(r)` acts on `InW k`, with a constant that depends on `a` and
   `b`.
3. *The gain* (`comDelta_gain`): `Δ_i(r)` maps `InW (k+1) N` to `InW k (DN/T)`, `D = D(d,k,B)`.
   With the bound for `k` and a bootstrap argument this gives the bound for `k+1` for the times
   `|t| ≤ θT` (`propagation_short`).
4. *All times*: composition of at most `⌈M/θ⌉` steps.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace NextOrder

variable {d : ℕ}

/-- The time translation of a trajectory. -/
theorem Traj.shift {m W : Pos d → ℝ} {q p : ℝ → Pos d} (h : Traj m W q p) (s : ℝ) :
    Traj m W (fun t => q (s + t)) (fun t => p (s + t)) :=
  ⟨fun t => (h.hq (s + t)).comp_const_add s t, fun t => (h.hp (s + t)).comp_const_add s t⟩

namespace Op

/-! ## Two elementary facts about families of statements -/

/-- Bootstrap: replaces Gronwall's lemma, needs no measurability in `t`. -/
theorem bootstrap {P : ℝ → ℝ → Prop} (hmono : ∀ {t N N'}, N ≤ N' → P t N → P t N')
    (hclosed : ∀ {t N}, (∀ ε > 0, P t (N + ε)) → P t N) {τ A N₀ : ℝ} (hA : 0 ≤ A) (hN₀ : 0 ≤ N₀)
    (h0 : ∀ t, |t| ≤ τ → P t N₀)
    (step : ∀ N, 0 ≤ N → (∀ r, |r| ≤ τ → P r N) → ∀ t, |t| ≤ τ → P t (A + N / 2)) :
    ∀ t, |t| ≤ τ → P t (2 * A) := by
  have h : ∀ n : ℕ, ∀ t, |t| ≤ τ → P t (2 * A + N₀ / 2 ^ n) := by
    intro n
    induction n with
    | zero => exact fun t ht => hmono (by simp; linarith) (h0 t ht)
    | succ n ih =>
      intro t ht
      refine hmono (le_of_eq ?_) (step _ (by positivity) ih t ht)
      rw [pow_succ]; field_simp; ring
  intro t ht
  refine hclosed fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (N₀ / ε)
  refine hmono ?_ (h n t ht)
  have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : N₀ / 2 ^ n ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  linarith

/-- Composition of steps: from times `≤ θ` to times `≤ n θ`. -/
theorem compose_steps {S : ℝ → ℝ → ℝ → Prop} {θ A : ℝ} (hA : 1 ≤ A)
    (h1 : ∀ s t C, 0 ≤ C → |t| ≤ θ → S s 0 C → S s t (A * C))
    (hS : ∀ s t r C, S s (t + r) C ↔ S (s + t) r C) (n : ℕ) :
    ∀ s t C, 0 ≤ C → |t| ≤ n * θ → S s 0 C → S s t (A ^ n * C) := by
  induction n with
  | zero =>
    intro s t C hC ht h
    have : t = 0 := by simpa using ht
    simpa [this] using h
  | succ n ih =>
    intro s t C hC ht h
    obtain ⟨t', t'', rfl, h', h''⟩ : ∃ t' t'', t = t' + t'' ∧ |t'| ≤ n * θ ∧ |t''| ≤ θ := by
      refine ⟨n / (n + 1) * t, t / (n + 1), by field_simp, ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        push_cast at ht
        calc (n : ℝ) / (n + 1) * |t| ≤ n / (n + 1) * ((n + 1) * θ) := by gcongr
          _ = n * θ := by field_simp
      · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), div_le_iff₀ (by positivity)]
        push_cast at ht
        linarith
    have h2 := ih s t' C hC h' h
    rw [← add_zero t', hS] at h2
    have h3 := h1 (s + t') t'' _ (by positivity) h'' h2
    rw [hS, pow_succ, mul_comm (A ^ n), mul_assoc]
    exact h3

/-! ## The commutators with the group -/

section Abstract

variable {A X : L2 d →L[ℂ] L2 d} {i : Fin d ⊕ Fin d} {f : ℝ → ℂ} {Δ : ℝ → L2 d →L[ℂ] L2 d}

/-- The integrand in `rel_prop` is continuous. -/
theorem continuous_prop_delta (hf : Continuous f) (hΔ : ∀ r w, Δ r w = I • X w - f r • w) (t : ℝ)
    (u : L2 d) : Continuous fun r => prop A (t - r) (Δ r (prop A r u)) := by
  have h1 : Continuous fun r => I • prop A (t - r) (X (prop A r u)) :=
    (continuous_prop_comp A X t u).const_smul I
  have h2 : Continuous fun r => f r • prop A t u := hf.smul continuous_const
  refine (h1.fun_sub h2).congr fun r => ?_
  rw [hΔ, map_sub, map_smul, map_smul, ← prop_add_apply, sub_add_cancel]

/-- Commutators with the group and change of the centre: `X` is the commutator `[A_i,A]`, and the
new centre is described by `∫_0^t f`. -/
theorem rel_prop {c₀ c : Cen d} (h : ∀ u v, c₀.Rel i u v → c₀.Rel i (A u) (A v + X u))
    (hf : Continuous f) (hΔ : ∀ r w, Δ r w = I • X w - f r • w) {t : ℝ}
    (hc : ∀ u v, c₀.Rel i u v → c.Rel i u (v - (∫ r in (0 : ℝ)..t, f r) • u)) {u v : L2 d}
    (huv : c₀.Rel i u v) :
    c.Rel i (prop A t u) (prop A t v + ∫ r in (0 : ℝ)..t, prop A (t - r) (Δ r (prop A r u))) := by
  have h1 : c₀.Rel i (prop A t u)
      (prop A t v + I • ∫ r in (0 : ℝ)..t, prop A (t - r) (X (prop A r u))) :=
    duhamel_mem (R := relSub c₀ i) (isClosed_relSub c₀ i) h t huv
  have h2 := hc _ _ h1
  have h3 : Continuous fun r => I • prop A (t - r) (X (prop A r u)) :=
    (continuous_prop_comp A X t u).const_smul I
  have h4 : Continuous fun r => f r • prop A t u := hf.smul continuous_const
  have e : ∫ r in (0 : ℝ)..t, prop A (t - r) (Δ r (prop A r u)) =
      (I • ∫ r in (0 : ℝ)..t, prop A (t - r) (X (prop A r u))) -
        (∫ r in (0 : ℝ)..t, f r) • prop A t u := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_sub (h3.intervalIntegrable _ _) (h4.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [hΔ, map_sub, map_smul, map_smul, ← prop_add_apply, sub_add_cancel]
  rw [e, ← add_sub_assoc]
  exact h2

end Abstract

/-- The operators `Δ_i` at a centre `c = (q,ξ,a,b)`, `h = ab`: `(1/a)[∂_jm(hD) - ∂_jm(ξ)]` and
`(1/b)[∂_jW(x) - ∂_jW(q) + h∂_jV(x)]`. -/
def comDelta (c : Cen d) (m W V : Pos d → ℝ) : Fin d ⊕ Fin d → L2 d →L[ℂ] L2 d
  | .inl j => ((c.a⁻¹ : ℝ) : ℂ) • opP (c.a * c.b) fun p => pd j m p - pd j m c.ξ
  | .inr j => ((c.b⁻¹ : ℝ) : ℂ) • (opX (fun x => pd j W x - pd j W c.q) +
      ((c.a * c.b : ℝ) : ℂ) • opX (pd j V))

section Delta

variable {B : ℕ → ℝ}

/-- **The gain**: `Δ_i` maps `InW (k+1) N` to `InW k (DN/T)`, `1/T = b/a`. -/
theorem comDelta_gain (k : ℕ) (hB : ∀ n, 0 ≤ B n) : ∃ D, 0 ≤ D ∧ ∀ c : Cen d, 0 < c.a →
    c.a ≤ c.b → c.b ≤ 1 → ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W → CbB 1 B V →
    ∀ i (N : ℝ) (u : L2 d), 0 ≤ N → c.InW (k + 1) N u →
      c.InW k (D * (c.b / c.a) * N) (comDelta c m W V i u) := by
  obtain ⟨A₁, h₁, H₁⟩ := InW_delta_opP (d := d) k (fun n => B (n + 1)) fun n => hB _
  obtain ⟨A₂, h₂, H₂⟩ := InW_delta_opX (d := d) k (fun n => B (n + 1)) fun n => hB _
  obtain ⟨A₃, h₃, H₃⟩ := InW_opX (d := d) k (fun n => B (n + 1)) fun n => hB _
  refine ⟨A₁ + A₂ + A₃, by positivity, fun c ha hab hb1 m W V hm hW hV i N u hN hu => ?_⟩
  have hb : 0 < c.b := ha.trans_le hab
  have ha1 : c.a ≤ 1 := hab.trans hb1
  have hT : 1 ≤ c.b / c.a := (one_le_div ha).2 hab
  rcases i with j | j
  · have h := (H₁ c ha hb hb1 _ (hm.pd_one j) N u hN hu).smul ((c.a⁻¹ : ℝ) : ℂ)
    refine h.mono le_rfl ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc c.a⁻¹ * (A₁ * c.b * N) = A₁ * (c.b / c.a) * N := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have h := ((H₂ c ha ha1 _ (hW.pd_one j) N u hN hu).add
      ((H₃ c ha _ ((hV.pd_one j).scale ha.le ha1) N u hN
        (hu.mono (Nat.le_succ k) le_rfl)).smul ((c.a * c.b : ℝ) : ℂ))).smul ((c.b⁻¹ : ℝ) : ℂ)
    refine h.mono le_rfl ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have e1 : c.a / c.b ≤ c.b / c.a := ((div_le_one hb).2 hab).trans hT
    calc c.b⁻¹ * (A₂ * c.a * N + c.a * c.b * (A₃ * N))
        = A₂ * (c.a / c.b) * N + A₃ * c.a * N := by field_simp
      _ ≤ A₂ * (c.b / c.a) * N + A₃ * (c.b / c.a) * N := by
          gcongr; exact ha1.trans hT
      _ = (0 + A₂ + A₃) * (c.b / c.a) * N := by ring
      _ ≤ _ := by gcongr

/-- `Δ_i` acts on `InW k`, with a constant that does not depend on `q` and `ξ`. -/
theorem comDelta_bdd (k : ℕ) (hB : ∀ n, 0 ≤ B n) {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hb1 : b ≤ 1) : ∃ D, 0 ≤ D ∧ ∀ (q ξ : Pos d) (m W V : Pos d → ℝ), CbB 1 B m → CbB 1 B W →
    CbB 1 B V → ∀ i (C : ℝ) (u : L2 d), 0 ≤ C → (Cen.mk q ξ a b).InW k C u →
      (Cen.mk q ξ a b).InW k (D * C) (comDelta ⟨q, ξ, a, b⟩ m W V i u) := by
  have hB' : ∀ n, 0 ≤ B (n + 1) + if n = 0 then B 1 else 0 := fun n => by
    have h1 := hB 1
    have h2 := hB (n + 1)
    split_ifs <;> linarith
  obtain ⟨A₁, h₁, H₁⟩ := InW_opP (d := d) k _ hB'
  obtain ⟨A₂, h₂, H₂⟩ := InW_opX (d := d) k _ hB'
  obtain ⟨A₃, h₃, H₃⟩ := InW_opX (d := d) k (fun n => B (n + 1)) fun n => hB _
  have hcl : ∀ (F : Pos d → ℝ) (j : Fin d) (z : Pos d), CbB 1 B F →
      CbB 1 (fun n => B (n + 1) + if n = 0 then B 1 else 0) fun x => pd j F x - pd j F z :=
    fun F j z hF => ((hF.pd_one j).sub_const zero_le_one _).mono fun n => by
      gcongr
      split_ifs with hn
      · exact (hF.pd_one j).abs_le z
      · exact le_rfl
  refine ⟨a⁻¹ * A₁ + b⁻¹ * (A₂ + a * b * A₃), by positivity,
    fun q ξ m W V hm hW hV i C u hC hu => ?_⟩
  rcases i with j | j
  · have h := (H₁ ⟨q, ξ, a, b⟩ ha hb hb1 _ (hcl m j ξ hm) C u hC hu).smul ((a⁻¹ : ℝ) : ℂ)
    refine h.mono le_rfl ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · have h := ((H₂ ⟨q, ξ, a, b⟩ ha _ ((hcl W j q hW).scale ha.le ha1) C u hC hu).add
      ((H₃ ⟨q, ξ, a, b⟩ ha _ ((hV.pd_one j).scale ha.le ha1) C u hC hu).smul
        ((a * b : ℝ) : ℂ))).smul ((b⁻¹ : ℝ) : ℂ)
    refine h.mono le_rfl ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc b⁻¹ * (A₂ * C + a * b * (A₃ * C)) = 0 + b⁻¹ * (A₂ + a * b * A₃) * C := by ring
      _ ≤ a⁻¹ * A₁ * C + b⁻¹ * (A₂ + a * b * A₃) * C := by gcongr; positivity
      _ = _ := by ring

end Delta

/-! ## Commutators with the group along a trajectory -/

/-- The group `G_t = e^{-itH/h}`, `H = m(hD) - W - hV`, `h = ab`. -/
def grp (a b : ℝ) (m W V : Pos d → ℝ) (t : ℝ) : L2 d →L[ℂ] L2 d :=
  Ug (a * b) m (fun x => W x + a * b * V x) (-t)

theorem grp_add_apply (a b : ℝ) (m W V : Pos d → ℝ) (s t : ℝ) (u : L2 d) :
    grp a b m W V (s + t) u = grp a b m W V s (grp a b m W V t u) := by
  rw [grp, neg_add, Ug_add_apply]; rfl

theorem norm_grp_apply (a b : ℝ) (m W V : Pos d → ℝ) (t : ℝ) (u : L2 d) :
    ‖grp a b m W V t u‖ = ‖u‖ := norm_Ug_apply _ _ _ _ u

section Along

variable {B : ℕ → ℝ} {m W V : Pos d → ℝ} {q p : ℝ → Pos d} {a b : ℝ}

theorem pd_add_mul (hW : CbB 1 B W) (hV : CbB 1 B V) (h : ℝ) (j : Fin d) :
    pd j (fun x => W x + h * V x) = fun x => pd j W x + h * pd j V x := by
  funext x
  have h1 := (hW.differentiable x).hasFDerivAt.fun_add
    ((hV.differentiable x).hasFDerivAt.const_mul h)
  simp [pd, h1.fderiv]

/-- `(q_t-q_0)_j = ∫_0^t ∂_jm(p_r) dr`, with a factor. -/
theorem integral_pd {F : Pos d → ℝ} {x y : ℝ → Pos d} (hF : CbB 1 B F) (hy : Continuous y)
    (h : ∀ t, HasDerivAt x (gradient F (y t)) t) (j : Fin d) (z t : ℝ) :
    ∫ r in (0 : ℝ)..t, ((z⁻¹ * pd j F (y r) : ℝ) : ℂ) = (((x t j - x 0 j) / z : ℝ) : ℂ) := by
  have hc : Continuous fun r => pd j F (y r) := (hF.pd_one j).smooth.continuous.comp hy
  have h1 : ∀ r, HasDerivAt (fun r => x r j) (pd j F (y r)) r := fun r => by
    rw [← gradient_coord]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt r (h r)
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r) (hc.intervalIntegrable _ _),
    div_eq_inv_mul]

/-- From the commutator with `H` to the one with `-H/h`. -/
theorem rel_neg_hamh {c : Cen d} {i : Fin d ⊕ Fin d} {h : ℝ} {U : Pos d → ℝ}
    {X : L2 d →L[ℂ] L2 d} {y z : ℂ} (hyz : ((h⁻¹ : ℝ) : ℂ) * y = z) {u v : L2 d}
    (H : c.Rel i (ham h m U u) (ham h m U v + y • X u)) :
    c.Rel i ((-hamh h m U) u) ((-hamh h m U) v + (-z • X) u) := by
  have e : ∀ w, (-hamh h m U) w = -(((h⁻¹ : ℝ) : ℂ) • ham h m U w) := fun w => by
    rw [hamh, neg_apply, smul_apply]
  have h1 := (H.smul ((h⁻¹ : ℝ) : ℂ)).neg
  rw [e, e, smul_apply, neg_smul, ← hyz, mul_smul, ← neg_add, ← smul_add]
  exact h1

/-- **Commutators with the group.**  Let `c_t = (q_t,p_t,a,b)` along a trajectory of `m - W`, and
`G_t = e^{-itH/h}` for `H = m(hD) - W - hV`, `h = ab`.  If `v = A_iu` at the centre `c_0`, then
`A_i G_tu = G_tv + ∫_0^t G_{t-r} Δ_i(r) G_ru dr` at the centre `c_t`. -/
theorem rel_group (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hm : CbB 1 B m) (hW : CbB 1 B W)
    (hV : CbB 1 B V) (ht : Traj m W q p) (i : Fin d ⊕ Fin d) (t : ℝ) (u : L2 d) :
    (Continuous fun r => grp a b m W V (t - r)
      (comDelta ⟨q r, p r, a, b⟩ m W V i (grp a b m W V r u))) ∧
    ∀ v, (Cen.mk (q 0) (p 0) a b).Rel i u v → (Cen.mk (q t) (p t) a b).Rel i
      (grp a b m W V t u) (grp a b m W V t v + ∫ r in (0 : ℝ)..t, grp a b m W V (t - r)
        (comDelta ⟨q r, p r, a, b⟩ m W V i (grp a b m W V r u))) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hq : Continuous q := continuous_iff_continuousAt.2 fun t => (ht.hq t).continuousAt
  have hp : Continuous p := continuous_iff_continuousAt.2 fun t => (ht.hp t).continuousAt
  have hU : CbB a (fun n => B n + |a * b| * B n) fun x => W x + a * b * V x :=
    (hW.scale ha.le ha1).add ha.le ((hV.scale ha.le ha1).const_mul (a * b))
  simp only [grp, Ug, ← prop_neg]
  rcases i with j | j
  · have hf : Continuous fun r => ((a⁻¹ * pd j m (p r) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.mul ((hm.pd_one j).smooth.continuous.comp hp))
    have hΔ : ∀ r w, comDelta ⟨q r, p r, a, b⟩ m W V (.inl j) w =
        I • ((-(I * (a : ℂ)⁻¹)) • opP (a * b) (pd j m)) w -
          ((a⁻¹ * pd j m (p r) : ℝ) : ℂ) • w := fun r w => by
      rw [comDelta, opP_sub_const (hm.pd_one j), smul_apply, smul_apply, sub_apply, smul_apply,
        smul_sub, smul_smul, smul_smul]
      congr 2
      · push_cast; ring_nf; rw [I_sq]; ring
      · push_cast; ring
    refine ⟨continuous_prop_delta hf hΔ t u, fun v huv => ?_⟩
    refine rel_prop (fun u v h => ?_) hf hΔ (fun u v h => ?_) huv
    · refine rel_neg_hamh ?_ (rel_ham_inl (c := ⟨q 0, p 0, a, b⟩) ha hb hm hU h)
      push_cast; field_simp
    · rw [integral_pd hm hp ht.hq]
      exact Cen.Rel.recenter_inl (c := ⟨q 0, p 0, a, b⟩) (c' := ⟨q t, p t, a, b⟩) rfl h
  · have hf : Continuous fun r => ((b⁻¹ * pd j W (q r) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.mul ((hW.pd_one j).smooth.continuous.comp hq))
    have hΔ : ∀ r w, comDelta ⟨q r, p r, a, b⟩ m W V (.inr j) w =
        I • ((-(I * (b : ℂ)⁻¹)) • opX (pd j fun x => W x + a * b * V x)) w -
          ((b⁻¹ * pd j W (q r) : ℝ) : ℂ) • w := fun r w => by
      rw [comDelta, opX_sub_const (hW.pd_one j), pd_add_mul hW hV,
        opX_add_mul (hW.pd_one j) (hV.pd_one j), smul_apply, smul_apply, add_apply, sub_apply,
        smul_apply, sub_add_eq_add_sub, ← add_apply, smul_sub, smul_smul, smul_smul]
      congr 2
      · push_cast; ring_nf; rw [I_sq]; ring
      · push_cast; ring
    refine ⟨continuous_prop_delta hf hΔ t u, fun v huv => ?_⟩
    refine rel_prop (fun u v h => ?_) hf hΔ (fun u v h => ?_) huv
    · refine rel_neg_hamh ?_ (rel_ham_inr (c := ⟨q 0, p 0, a, b⟩) ha hb hm hU h)
      push_cast; field_simp
    · rw [integral_pd hW hq ht.hp]
      exact Cen.Rel.recenter_inr (c := ⟨q 0, p 0, a, b⟩) (c' := ⟨q t, p t, a, b⟩) rfl rfl h

/-- One step of the induction on `k`, for the times `|t| ≤ θT`, `T = a/b`: from the bound for `k`
(with the constant `A`, for `|t| ≤ MT`) and the gain (with the constant `D`) to the bound for
`k+1`. -/
theorem propagation_short (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) (hB : ∀ n, 0 ≤ B n)
    (hm : CbB 1 B m) (hW : CbB 1 B W) (hV : CbB 1 B V) {k : ℕ} {M A D θ : ℝ} (hA : 0 ≤ A)
    (ih : ∀ q p : ℝ → Pos d, Traj m W q p → ∀ t, |t| ≤ M * (a / b) → ∀ (C : ℝ) (u : L2 d), 0 ≤ C →
      (Cen.mk (q 0) (p 0) a b).InW k C u →
      (Cen.mk (q t) (p t) a b).InW k (A * C) (grp a b m W V t u))
    (hD : 0 ≤ D) (gain : ∀ (q ξ : Pos d) i (N : ℝ) (u : L2 d), 0 ≤ N →
      (Cen.mk q ξ a b).InW (k + 1) N u →
      (Cen.mk q ξ a b).InW k (D * (b / a) * N) (comDelta ⟨q, ξ, a, b⟩ m W V i u))
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ M) (hθ' : 2 * (A * D * θ) ≤ 1) (ht : Traj m W q p) {C : ℝ} {u : L2 d}
    (hC : 0 ≤ C) (hu : (Cen.mk (q 0) (p 0) a b).InW (k + 1) C u) {t : ℝ} (htθ : |t| ≤ θ * (a / b)) :
    (Cen.mk (q t) (p t) a b).InW (k + 1) (2 * (1 + A) * C) (grp a b m W V t u) := by
  have hb : 0 < b := ha.trans_le hab
  have ha1 : a ≤ 1 := hab.trans hb1
  have hT : 0 < a / b := by positivity
  -- the formula of `rel_group`, with a bound for the integrand
  have core : ∀ E, 0 ≤ E → ∀ t, |t| ≤ θ * (a / b) → (∀ r, |r| ≤ θ * (a / b) → ∀ i,
      (Cen.mk (q r) (p r) a b).InW k E
        (comDelta ⟨q r, p r, a, b⟩ m W V i (grp a b m W V r u))) →
      (Cen.mk (q t) (p t) a b).InW (k + 1) ((1 + A) * C + θ * (a / b) * (A * E))
        (grp a b m W V t u) := by
    intro E hE t htθ h
    have htM : |t| ≤ M * (a / b) := htθ.trans (by gcongr)
    refine InW_succ_iff.2 ⟨InW_zero_of_norm_le ?_, fun i => ?_⟩
    · rw [norm_grp_apply]
      refine (hu.norm_le hC).trans ?_
      have : 0 ≤ A * C + θ * (a / b) * (A * E) := by positivity
      linarith
    · obtain ⟨v, hv, hvk⟩ := hu.exists_rel i
      obtain ⟨hc, hr⟩ := rel_group ha ha1 hb hm hW hV ht i t u
      refine ⟨_, hr v hv, ?_⟩
      have h1 := InW_integral (c := ⟨q t, p t, a, b⟩) (k := k) (C := A * E) hc fun r hr => by
        have h2 : |t - r| ≤ |t| := by simpa using abs_sub_right_of_mem_uIcc hr
        have h3 : |r| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hr
        have h4 := ih _ _ (ht.shift r) (t - r) (h2.trans htM) E _ hE
          (by simpa using h r (h3.trans htθ) i)
        simpa using h4
      refine ((ih q p ht t htM C v hC hvk).add h1).mono le_rfl ?_
      have h5 : |t| * (A * E) ≤ θ * (a / b) * (A * E) := by gcongr
      linarith
  obtain ⟨K, hK, bdd⟩ := comDelta_bdd (d := d) k hB ha ha1 hb hb1
  -- some bound
  have h0 := fun t ht' => core (K * (A * C)) (by positivity) t ht' fun r hr i =>
    bdd _ _ _ _ _ hm hW hV i _ _ (by positivity)
      (ih q p ht r (hr.trans (by gcongr)) C u hC (hu.mono (Nat.le_succ k) le_rfl))
  -- the good bound
  have h := bootstrap (P := fun t N => (Cen.mk (q t) (p t) a b).InW (k + 1) N (grp a b m W V t u))
    (fun h h' => h'.mono le_rfl h) (fun h => .of_forall_gt h) (A := (1 + A) * C) (by positivity)
    (by positivity) h0 (fun N hN hr t ht => by
      refine (core (D * (b / a) * N) (by positivity) t ht fun r hr' i =>
        gain _ _ i N _ hN (hr r hr')).mono le_rfl ?_
      have e : θ * (a / b) * (A * (D * (b / a) * N)) = A * D * θ * N := by field_simp
      rw [e]
      nlinarith) t htθ
  exact h.mono le_rfl (by linarith)

end Along

/-! ## The theorem -/

/-- The propagation bound in the variables `a = √(hT)`, `b = √(h/T)`. -/
theorem propagation_ab (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (k : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 → ∀ m W V : Pos d → ℝ,
    CbB 1 B m → CbB 1 B W → CbB 1 B V → ∀ q p : ℝ → Pos d, Traj m W q p →
    ∀ t, |t| ≤ M * (a / b) → ∀ (C : ℝ) (u : L2 d), 0 ≤ C →
      (Cen.mk (q 0) (p 0) a b).InW k C u →
      (Cen.mk (q t) (p t) a b).InW k (A * C) (grp a b m W V t u) := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun a b _ _ _ m W V _ _ _ q p _ t _ C u hC hu => ?_⟩
    refine InW_zero_of_norm_le ?_
    rw [norm_grp_apply, one_mul]
    exact hu.norm_le hC
  | succ k ih =>
    obtain ⟨A, hA, ih⟩ := ih
    obtain ⟨D, hD, gain⟩ := comDelta_gain (d := d) k hB
    set θ : ℝ := (2 * (A * D) + 1)⁻¹ with hθdef
    have hAD : 0 ≤ A * D := by positivity
    have hθ : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hθ2 : 2 * (A * D * θ) ≤ 1 := by
      rw [hθdef, ← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    obtain ⟨n, hn⟩ := exists_nat_ge (M / θ)
    rw [div_le_iff₀ hθ] at hn
    refine ⟨(2 * (1 + A)) ^ n, by positivity, fun a b ha hab hb1 m W V hm hW hV q p ht t htM C u hC
      hu => ?_⟩
    have hb : 0 < b := ha.trans_le hab
    have hT : 0 < a / b := by positivity
    have h := compose_steps (θ := θ * (a / b)) (A := 2 * (1 + A))
      (S := fun s t C => (Cen.mk (q (s + t)) (p (s + t)) a b).InW (k + 1) C
        (grp a b m W V (s + t) u)) (by linarith)
      (fun s t C hC ht' h => by
        have h1 := propagation_short ha hab hb1 hB hm hW hV hA (ih a b ha hab hb1 m W V hm hW hV) hD
          (fun q ξ i N u hN hu => gain ⟨q, ξ, a, b⟩ ha hab hb1 m W V hm hW hV i N u hN hu) hθ.le
          (hθ1.trans hM) hθ2 (ht.shift s) hC h ht'
        rw [← grp_add_apply, add_zero, add_comm t s] at h1
        exact h1)
      (fun s t r C => by rw [add_assoc]) n 0 t C hC
      (htM.trans (by rw [← mul_assoc]; gcongr)) (by simpa [grp] using hu)
    simpa using h

/-- **The propagation bound** (node P05), along trajectories of `m - W` for the Hamiltonian
`H = m(hD) - W - hV`.  Let `0 < h ≤ T ≤ 1`, let `m`, `W`, `V` be in the bounded set `B` of
`C_b^∞`, and let `c_t` be the centre `(q_t,p_t)` with the scales `√(hT)` in position and `√(h/T)`
in momentum.  Then `e^{-itH/h}` maps the ball `InW k C` at `c_0` to the ball `InW k (AC)` at `c_t`
for `|t| ≤ MT`, and `A` depends on `d`, `k`, `M`, `B` only. -/
theorem propagation (B : ℕ → ℝ) (k : ℕ) (M : ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ h T : ℝ, 0 < h → h ≤ T → T ≤ 1 → ∀ m W V : Pos d → ℝ, CbB 1 B m → CbB 1 B W → CbB 1 B V →
    ∀ q p : ℝ → Pos d, Traj m W q p → ∀ t, |t| ≤ M * T → ∀ (C : ℝ) (u : L2 d), 0 ≤ C →
      (Cen.mk (q 0) (p 0) √(h * T) √(h / T)).InW k C u →
      (Cen.mk (q t) (p t) √(h * T) √(h / T)).InW k (A * C)
        (Ug h m (fun x => W x + h * V x) (-t) u) := by
  obtain ⟨A, hA, H⟩ := propagation_ab (d := d) (fun n => |B n|) (fun n => abs_nonneg _) k (max 1 M)
    (le_max_left _ _)
  refine ⟨A, hA, fun h T hh hhT hT m W V hm hW hV q p ht t htM C u hC hu => ?_⟩
  have hT0 : 0 < T := hh.trans_le hhT
  have ha : 0 < √(h * T) := by positivity
  have hb : 0 < √(h / T) := by positivity
  have e1 : √(h * T) * √(h / T) = h := by
    rw [← Real.sqrt_mul (by positivity), show h * T * (h / T) = h * h by field_simp,
      Real.sqrt_mul_self hh.le]
  have e2 : √(h * T) / √(h / T) = T := by
    rw [← Real.sqrt_div (by positivity), show h * T / (h / T) = T * T by field_simp,
      Real.sqrt_mul_self hT0.le]
  have h1 := H _ _ ha ((div_le_one hb).1 (e2.trans_le hT))
    (Real.sqrt_le_one.2 ((div_le_one hT0).2 hhT)) m W V hm.abs hW.abs hV.abs q p ht t
    (by rw [e2]; exact htM.trans (by gcongr; exact le_max_right _ _)) C u hC hu
  simpa only [grp, e1] using h1

end Op

end NextOrder
