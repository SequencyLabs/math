/-
D69N formalization, node S4a (`S4a_Reading`): the potential of a state at a point away from the
sites of an array.  Proved from the nodes A4, A9, K3, K6, which are proved; nothing is assumed.
-/
module

public import D69N.Route.Deviation
public import D69N.Route.LatticeSums
public import D69N.Route.Localisation
public import D69N.Route.ShellArrayAux

/-!
# S4a: reading the potential from a wavefunction

Let `|z - y_i| ≥ d/2` for all sites.  By A4 the mean of `Θ(z)` in `Ψ` is the sum of its means in the
branches `J = Ψ_lab`.  On the support of `J` the electrons of the group `S_i` of site `i` are in the
ball `B(y_i, b)`, so `Θ(z) = ∑_i X_i - ∑_{j exterior} 1/|z - x_j|` with the potentials
`X_i = pot w (chg (Y i) S_i x) z` of the sites (`S4a.theta_split`).  The last sum gives `X(z)`.

* **Neutral site** (`S4a.site_neutral`).  By K3, `|X_i| ≤ 2 C Z₀ b/|z - y_i|²`, and A9 with
  `θ = b/d²` bounds `|⟨X_i⟩_J - refPot_i(z) ‖J‖²|` by the excited mass times `b/d²` plus a constant
  times `b d² |z - y_i|⁻⁴ ‖J‖²`.
* **Charged site** (`S4a.site_charged`).  `w ≤ 4 c₀/d` gives the bound
  `4 c₀ (4 Z₀ + 1)/d · |k_i - Z_i| ‖J‖²`.
* **Lattice sum** (`S4a.lattice_four`).  `∑_i |z - y_i|⁻⁴ ≤ C/d⁴` by K6.

The sum over `i` and `lab` is the claim.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace S4a

variable {n k : ℕ} {A : Arr} {q : Quality} {b η d row c₀ s C : ℝ} {w : E3 → ℝ}

/-! ## Means -/

/-- The mean depends only on the values where the state does not vanish. -/
theorem mean_congr {J : Wavefn n} {F G : Pos n → ℝ} (h : ∀ s x, J s x ≠ 0 → F x = G x) :
    mean J F = mean J G := by
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h0 : J s x = 0
  · simp [h0]
  · simp only [h s x h0]

/-- The repulsion at `z` by the electrons of a group is integrable against `|J|²`. -/
theorem mInt_rep {J : Wavefn n} (hJ : Smooth J) (T : Finset (Fin n)) (z : E3) :
    M5.MInt J fun x => ∑ j ∈ T, 1 / ‖z - x j‖ :=
  M5.MInt.sum T fun j _ => (M5.mInt_inv_sub hJ j z).congr fun x => by rw [norm_sub_rev]

/-- The potential at `z` is integrable against `|J|²`. -/
theorem mInt_theta {J : Wavefn n} (hJ : Smooth J) (Y : Finset E3) (z : E3) :
    M5.MInt J (theta Y z) :=
  (M5.mInt_const hJ (∑ a ∈ Y, 1 / ‖z - a‖)).sub (mInt_rep hJ Finset.univ z)

/-! ## One site in one branch -/

/-- The potential of a group and its protons is a bounded measurable function. -/
theorem bm_pot (hw : IsKernel c₀ s w) (Y : Finset E3) (S : Finset (Fin n)) (z : E3) :
    M5.BM fun x : Pos n => pot w (chg Y S x) z :=
  ⟨S1.pot_meas hw Y S z, _, fun x => S1.pot_bdd hw Y S x z⟩

/-- The potential depends on the electrons of the group only, and symmetrically. -/
theorem pot_perm (w : E3 → ℝ) (Y : Finset E3) (S : Finset (Fin n)) (z : E3)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ j ∉ S, π j = j) (x : Pos n) :
    pot w (chg Y S (x ∘ π)) z = pot w (chg Y S x) z := by
  rw [K10.pot_chg, K10.pot_chg]
  congr 1
  refine Finset.sum_equiv π (fun j => ⟨fun hj => ?_, fun hj => ?_⟩) fun j _ => rfl
  · by_contra h
    rw [π.injective (hπ _ h)] at h
    exact h hj
  · by_contra h
    rw [hπ j h] at hj
    exact h hj

/-- The mean of `F(X_i)` over the group is the mean over the reference state. -/
theorem meanOver_pot (F : ℝ → ℝ) {v : Wavefn k} (Y : Finset E3) (S : Finset (Fin n))
    (h : S.card = k) (z : E3) (x : Pos n) : meanOver v S h (fun x => F (pot w (chg Y S x) z)) x
      = mean v fun y => F (pot w (chg Y Finset.univ y) z) := by
  refine congrArg (mean v) (funext fun y => ?_)
  beta_reduce
  rw [K10.pot_chg, K10.pot_chg, sum_glue S h fun p => w (z - p)]

/-- **Neutral site.**  A9 with `θ = b/d²` for the potential of the group. -/
theorem site_neutral (hA : A.Ok q b η d row) (hb : 0 < b) (hd : 0 < d) (hw : IsKernel c₀ s w)
    (hC : ∀ (y z : E3) (ρ : Charge), NeutralIn y b ρ → d / 2 ≤ ‖z - y‖ →
      |pot w ρ z| ≤ C * absCharge ρ * b / ‖z - y‖ ^ 2) (hC0 : 0 ≤ C)
    {J : Wavefn n} (hJ : L2 J) (i : Fin A.m) {S : Finset (Fin n)} (h : S.card = A.Z i)
    (hin : ∀ s x, J s x ≠ 0 → ∀ j ∈ S, ‖x j - A.y i‖ ≤ b) {z : E3} (hz : d / 2 ≤ ‖z - A.y i‖) :
    |mean J (fun x => pot w (chg (A.Y i) S x) z) - A.refPot w i z * nSq J|
      ≤ b / d ^ 2 * excOn (A.u i) S h J
        + 16 * C ^ 2 * q.Z₀ ^ 2 * (b * d ^ 2) * (1 / ‖z - A.y i‖ ^ 4) * nSq J := by
  have hc := hA.cell i
  have hD : 0 < ‖z - A.y i‖ := by linarith
  have hJ2 := fun s => M5.integrable_sq (hJ s)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = C * (2 * q.Z₀) * b / ‖z - A.y i‖ ^ 2 := ⟨_, rfl⟩
  have hsq : ∀ {m : ℕ} {T : Finset (Fin m)} {x : Pos m}, T.card = A.Z i →
      (∀ j ∈ T, ‖x j - A.y i‖ ≤ b) → |pot w (chg (A.Y i) T x) z ^ 2| ≤ κ ^ 2 := by
    intro m T x hT hx
    obtain ⟨h1, h2⟩ := K10.chg_cell hc hb hT hx
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((hC _ z _ h1 hz).trans ?_) 2
    rw [hκ]
    gcongr
  have href : meanOver (A.u i 0) S h (fun x => pot w (chg (A.Y i) S x) z)
      = fun _ => A.refPot w i z := funext fun x =>
    (meanOver_pot (fun t => t) _ S h z x).trans (K10.refPot_eq hA hw i z).symm
  have m1 : mean J (fun x => pot w (chg (A.Y i) S x) z ^ 2) ≤ κ ^ 2 * nSq J :=
    (le_abs_self _).trans (S1.abs_mean_le hJ2 fun s x hx => hsq h (hin s x hx))
  have m2 : mean J (meanOver (A.u i 0) S h fun x => pot w (chg (A.Y i) S x) z ^ 2)
      ≤ κ ^ 2 * nSq J := by
    refine (le_abs_self _).trans (S1.abs_mean_le hJ2 fun s x _ => ?_)
    rw [meanOver_pot (fun t => t ^ 2) _ S h z x]
    exact K10.abs_mean_le (hc.frame.1 0) (K10.nSq_eq_one hc.frame 0) (K10.mem_ball_of_ne hc hb)
      fun y hy => hsq (Finset.card_fin _) fun j _ => hy j
  obtain ⟨e1, e2⟩ := bm_pot hw (A.Y i) S z
  have key := A9_Deviation_holds n (A.Z i) (A.r i) S h (A.u i) hc.frame hc.scalar _ e1 e2
    (fun π hπ x => pot_perm w _ S z hπ x) J hJ (b / d ^ 2) (by positivity)
  rw [href, M5.mean_const] at key
  refine key.trans (add_le_add_right ?_ _)
  calc _ ≤ 2 / (b / d ^ 2) * (κ ^ 2 * nSq J + κ ^ 2 * nSq J) := by gcongr
    _ = _ := by rw [hκ]; field_simp; ring

/-- **Charged site.**  The kernel is at most `4 c₀/d`. -/
theorem site_charged (hA : A.Ok q b η d row) (hd : 0 < d) (hw : IsKernel q.c₀ (d / 4) w)
    {J : Wavefn n} (hJ : L2 J) (i : Fin A.m) {S : Finset (Fin n)} (h : S.card ≠ A.Z i) (z : E3) :
    |mean J (fun x => pot w (chg (A.Y i) S x) z) - A.refPot w i z * nSq J|
      ≤ 4 * q.c₀ * (4 * q.Z₀ + 1) / d * (|(S.card : ℝ) - A.Z i| * nSq J) := by
  have hn0 := M5.nSq_nonneg J
  have hr := K10.ratio_nonneg hw
  have hZ : (A.Z i : ℝ) ≤ q.Z₀ := by exact_mod_cast (hA.cell i).card_le
  have h1 : (1 : ℝ) ≤ |(S.card : ℝ) - A.Z i| := by
    have : (1 : ℤ) ≤ |(S.card : ℤ) - A.Z i| := Int.one_le_abs (by omega)
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, m = |(S.card : ℝ) - A.Z i| := ⟨_, rfl⟩
  have h2 : (S.card : ℝ) ≤ A.Z i + m := by
    rw [hm]; linarith [le_abs_self ((S.card : ℝ) - A.Z i)]
  rw [← hm] at h1 ⊢
  have a1 : |mean J fun x => pot w (chg (A.Y i) S x) z|
      ≤ q.c₀ / (d / 4) * (A.Z i + S.card) * nSq J := by
    refine S1.abs_mean_le (fun s => M5.integrable_sq (hJ s)) fun s x _ => ?_
    rw [← (hA.cell i).card_eq, mul_comm]
    exact S1.pot_bdd hw _ S x z
  have a2 : |A.refPot w i z * nSq J| ≤ q.c₀ / (d / 4) * (2 * q.Z₀) * nSq J := by
    rw [abs_mul, abs_of_nonneg hn0]
    exact mul_le_mul_of_nonneg_right (K10.abs_refPot_le hA hw i z) hn0
  have a3 : (A.Z i + S.card : ℝ) + 2 * q.Z₀ ≤ (4 * q.Z₀ + 1) * m := by
    nlinarith [(Nat.cast_nonneg q.Z₀ : (0 : ℝ) ≤ q.Z₀)]
  calc _ ≤ q.c₀ / (d / 4) * (A.Z i + S.card) * nSq J + q.c₀ / (d / 4) * (2 * q.Z₀) * nSq J :=
        (abs_sub _ _).trans (add_le_add a1 a2)
    _ = q.c₀ / (d / 4) * ((A.Z i + S.card : ℝ) + 2 * q.Z₀) * nSq J := by ring
    _ ≤ q.c₀ / (d / 4) * ((4 * q.Z₀ + 1) * m) * nSq J := by gcongr
    _ = _ := by field_simp

/-! ## All sites -/

/-- `∑_i |z - y_i|⁻⁴ ≤ C/d⁴` for centres on the lattice and `|z - y_i| ≥ d/2`. -/
theorem lattice_four : ∃ C : ℝ, 0 < C ∧ ∀ (A : Arr) (d : ℝ) (z : E3), 0 < d →
    OnLattice d A → (∀ i, d / 2 ≤ ‖z - A.y i‖) → ∑ i, 1 / ‖z - A.y i‖ ^ 4 ≤ C / d ^ 4 := by
  obtain ⟨C, hC, H⟩ := K6_LatticeSums_holds
  refine ⟨C, hC, fun A d z hd ⟨nn, hinj, hy⟩ hz => ?_⟩
  -- a box that contains all sites
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ ∀ i, nn i ∈ box K := by
    refine ⟨1 + ∑ i, ∑ a, (nn i a).natAbs, by omega, fun i => ?_⟩
    refine Fintype.mem_piFinset.2 fun a => Finset.mem_Ico.2 ?_
    have h1 : (nn i a).natAbs ≤ ∑ i, ∑ a, (nn i a).natAbs :=
      (Finset.single_le_sum (f := fun a => (nn i a).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun i => ∑ a, (nn i a).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
    generalize ∑ i, ∑ a, (nn i a).natAbs = M at h1 ⊢
    push_cast
    omega
  have e : ∀ i, ‖z - A.y i‖ = d * ‖d⁻¹ • z - ctr (nn i)‖ := fun i => by
    have h1 : z - A.y i = d • (d⁻¹ • z - ctr (nn i)) := by
      rw [hy i, smul_sub, smul_inv_smul₀ hd.ne']
    rw [h1, norm_smul, Real.norm_of_nonneg hd.le]
  calc ∑ i, 1 / ‖z - A.y i‖ ^ 4
      = (d ^ 4)⁻¹ * ∑ n ∈ Finset.univ.image nn, 1 / ‖d⁻¹ • z - ctr n‖ ^ 4 := by
        rw [Finset.sum_image fun _ _ _ _ h => hinj h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [e, mul_pow, one_div, mul_inv, one_div]
    _ ≤ (d ^ 4)⁻¹ * C := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ ((H K hK1).2.1 (d⁻¹ • z))) (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn
        have := hz i
        rw [e] at this
        exact Finset.mem_filter.2 ⟨hK i, by nlinarith⟩
    _ = _ := by rw [mul_comm, div_eq_mul_inv]

/-- The potential at `z` is the sum of the potentials of the sites minus the repulsion by the
exterior electrons, if every electron with label `i` is in the ball `B(y_i, b)`. -/
theorem theta_split (hA : A.Ok q b η d row) (hb : 0 < b) (h16 : 16 * b ≤ d)
    (hw : IsKernel c₀ (d / 4) w) (lab : Fin n → Option (Fin A.m)) {x : Pos n}
    (hin : ∀ i, ∀ j ∈ grp lab (some i), ‖x j - A.y i‖ ≤ b) {z : E3}
    (hz : ∀ i, d / 2 ≤ ‖z - A.y i‖) : theta A.tot z x
      = ∑ i, pot w (chg (A.Y i) (grp lab (some i)) x) z - ∑ j ∈ grp lab none, 1 / ‖z - x j‖ := by
  have hfar : ∀ i v, ‖v - A.y i‖ ≤ b → w (z - v) = 1 / ‖z - v‖ := fun i v hv => by
    refine hw.eq_coulomb _ ?_
    have := norm_sub_le_norm_sub_add_norm_sub z v (A.y i)
    linarith [hz i]
  have hnear : ∀ i, ∀ a ∈ A.Y i, ‖a - A.y i‖ ≤ b := fun i a ha =>
    ((hA.cell i).near a ha).trans (by linarith)
  have h1 : ∑ a ∈ A.tot, 1 / ‖z - a‖ = ∑ i, ∑ a ∈ A.Y i, w (z - a) := by
    rw [Arr.tot, Finset.sum_biUnion fun i _ l _ hil => Finset.disjoint_left.2 fun a ha ha' => ?_]
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha =>
        (hfar i a (hnear i a ha)).symm
    · have h2 := hA.sep i l hil
      have h3 := norm_sub_le_norm_sub_add_norm_sub (A.y i) a (A.y l)
      rw [norm_sub_rev (A.y i) a] at h3
      linarith [hnear i a ha, hnear l a ha']
  have h2 : ∑ i, ∑ j ∈ grp lab (some i), 1 / ‖z - x j‖
      = ∑ i, ∑ j ∈ grp lab (some i), w (z - x j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => (hfar i _ (hin i j hj)).symm
  rw [theta, h1, M5.sum_univ_eq lab, h2]
  simp only [K10.pot_chg, Finset.sum_sub_distrib]
  ring

/-- An electron with label `i` is in the ball `B(y_i, b)` where the branch does not vanish. -/
theorem mem_of_branch_ne {m : ℕ} {A₀ : ℝ} {y : Fin m → E3} {χ : Option (Fin m) → E3 → ℝ}
    (hχ : IsPartition A₀ b y χ) {lab : Fin n → Option (Fin m)} {Ψ : Wavefn n} {s : Spin n}
    {x : Pos n} (hx : branch χ lab Ψ s x ≠ 0) (i : Fin m) :
    ∀ j ∈ grp lab (some i), ‖x j - y i‖ ≤ b := by
  intro j hj
  by_contra h
  have h1 : ∏ j, χ (lab j) (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [(Finset.mem_filter.1 hj).2]
    exact hχ.supp i _ (not_le.1 h).le)
  exact hx (by simp [branch, h1])

/-- The mean of the potential in one branch. -/
theorem mean_theta_branch {χ : Option (Fin A.m) → E3 → ℝ} (hA : A.Ok q b η d row) (hb : 0 < b)
    (h16 : 16 * b ≤ d) (hw : IsKernel c₀ (d / 4) w) (hχ : IsPartition q.A₀ b A.y χ) {Ψ : Wavefn n}
    (hΨ : Smooth Ψ) {z : E3} (hz : ∀ i, d / 2 ≤ ‖z - A.y i‖) (lab : Fin n → Option (Fin A.m)) :
    mean (branch χ lab Ψ) (theta A.tot z)
      = ∑ i, mean (branch χ lab Ψ) (fun x => pot w (chg (A.Y i) (grp lab (some i)) x) z)
        - mean (branch χ lab Ψ) fun x => ∑ j ∈ grp lab none, 1 / ‖z - x j‖ := by
  have hJ := smooth_branch hχ hΨ lab
  have hp : ∀ i ∈ Finset.univ, M5.MInt (branch χ lab Ψ) fun x =>
      pot w (chg (A.Y i) (grp lab (some i)) x) z := fun i _ => (bm_pot hw _ _ z).mInt hJ
  rw [← M5.mean_sum _ hp, ← M5.mean_sub (M5.MInt.sum _ hp) (mInt_rep hJ _ z)]
  exact mean_congr fun s x hx => theta_split hA hb h16 hw lab (mem_of_branch_ne hχ hx) hz

end S4a

open S4a in
/-- **S4a, reading the potential at a point.**  For every quality `q` there is `C` such that for
every array of cells of quality `q` and radius `b` on the lattice `d (ℤ³ + (½,½,½))`, `16 b ≤ d`,
every kernel `w` of length `d/4`, every partition of unity, every antisymmetric `Ψ ∈ C_c^∞` with
`‖Ψ‖ = 1` and every `z` with `|z - y_i| ≥ d/2` for all sites:
`|⟨Θ(z)⟩_Ψ + X(z) - B_w(z)| ≤ C [ (b/d²) (1 + 𝒩(Ψ)) + 𝓜(Ψ)/d ]`, `Θ` the potential of the protons
and electrons, `X(z)` the repulsion by the exterior electrons, `B_w` the mean potential of the
array. -/
theorem S4a_Reading_holds : S4a_Reading := by
  intro q hq
  obtain ⟨C₆, hC₆, hlat⟩ := lattice_four
  obtain ⟨C₃, hC₃, hK3⟩ := K3_ChargeBounds_holds
  have hc₀ := hq.c₀
  obtain ⟨u, hu⟩ : ∃ u, u = 16 * C₃ ^ 2 * (q.Z₀ : ℝ) ^ 2 * C₆ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 4 * q.c₀ * (4 * (q.Z₀ : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  refine ⟨1 + u + v, by positivity, ?_⟩
  intro A b η d row w χ hA hL hb h16 hw hχ n Ψ hΨ _ hn z hz
  have hd : 0 < d := by linarith
  have hJ := smooth_branch hχ hΨ
  have hnorm := nSq_eq_sum_branch hχ fun s => M5.integrable_sq (hΨ s).memLp_two
  rw [hn] at hnorm
  -- the difference is a sum over the branches and the sites
  have e1 : mean Ψ (theta A.tot z) + A.extPot χ Ψ z - A.B w z
      = ∑ lab, ∑ i, (mean (branch χ lab Ψ) (fun x => pot w (chg (A.Y i) (grp lab (some i)) x) z)
          - A.refPot w i z * nSq (branch χ lab Ψ)) := by
    have e2 : A.B w z = ∑ lab : Fin n → Option (Fin A.m),
        ∑ i, A.refPot w i z * nSq (branch χ lab Ψ) := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← hnorm, mul_one, Arr.B]
    rw [mean_eq_sum_branch hχ (mInt_theta hΨ A.tot z), e2, Arr.extPot]
    simp only [mean_theta_branch hA hb h16 hw hχ hΨ hz, Finset.sum_sub_distrib]
    ring
  -- one branch
  have hlab : ∀ lab : Fin n → Option (Fin A.m),
      |∑ i, (mean (branch χ lab Ψ) (fun x => pot w (chg (A.Y i) (grp lab (some i)) x) z)
          - A.refPot w i z * nSq (branch χ lab Ψ))|
      ≤ b / d ^ 2 * (∑ i, if h : (grp lab (some i)).card = A.Z i
            then excOn (A.u i) (grp lab (some i)) h (branch χ lab Ψ) else 0)
        + u * (b / d ^ 2) * nSq (branch χ lab Ψ)
        + v / d * (A.misplaced lab * nSq (branch χ lab Ψ)) := by
    intro lab
    have hn0 := M5.nSq_nonneg (branch χ lab Ψ)
    have hL2 : L2 (branch χ lab Ψ) := fun s => (hJ lab s).memLp_two
    have hsite : ∀ i, |mean (branch χ lab Ψ)
          (fun x => pot w (chg (A.Y i) (grp lab (some i)) x) z)
          - A.refPot w i z * nSq (branch χ lab Ψ)|
        ≤ b / d ^ 2 * (if h : (grp lab (some i)).card = A.Z i
            then excOn (A.u i) (grp lab (some i)) h (branch χ lab Ψ) else 0)
          + 16 * C₃ ^ 2 * q.Z₀ ^ 2 * (b * d ^ 2) * (1 / ‖z - A.y i‖ ^ 4) * nSq (branch χ lab Ψ)
          + v / d * (|((grp lab (some i)).card : ℝ) - A.Z i| * nSq (branch χ lab Ψ)) := fun i => by
      split_ifs with h
      · refine (site_neutral hA hb hd hw (fun y z ρ h1 h2 => ((hK3 _ _ _ w hw (by positivity)
          hb).1 y z ρ h1 (by linarith) (by linarith)).1) hC₃.le hL2 i h
          (fun s x hx => mem_of_branch_ne hχ hx i) (hz i)).trans (le_add_of_nonneg_right ?_)
        positivity
      · refine (site_charged hA hd hw hL2 i h z).trans (hv ▸ le_add_of_nonneg_left ?_)
        positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hsite i).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    have k1 : 16 * C₃ ^ 2 * (q.Z₀ : ℝ) ^ 2 * (b * d ^ 2) * ∑ i, 1 / ‖z - A.y i‖ ^ 4
        ≤ u * (b / d ^ 2) := by
      calc _ ≤ 16 * C₃ ^ 2 * (q.Z₀ : ℝ) ^ 2 * (b * d ^ 2) * (C₆ / d ^ 4) :=
            mul_le_mul_of_nonneg_left (hlat A d z hd hL hz) (by positivity)
        _ = _ := by rw [hu]; field_simp
    have k2 : ∑ i, |((grp lab (some i)).card : ℝ) - A.Z i| ≤ A.misplaced lab :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    gcongr
  -- the sum over the branches
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun lab _ => hlab lab).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hnorm, mul_one]
  change b / d ^ 2 * A.exc χ Ψ + _ + v / d * A.mis χ Ψ ≤ _
  have x1 := mul_nonneg (by positivity : 0 ≤ b / d ^ 2) (S1.exc_nonneg hA hJ)
  have x2 := div_nonneg (S1.mis_nonneg A χ Ψ) hd.le
  have x3 : v / d * A.mis χ Ψ = v * (A.mis χ Ψ / d) := by ring
  have x4 : 0 ≤ (1 + v) * (b / d ^ 2) := by positivity
  rw [x3]
  linarith [mul_nonneg (add_nonneg hu0 hv0) x1, mul_nonneg (add_nonneg zero_le_one hu0) x2]

end D69N
