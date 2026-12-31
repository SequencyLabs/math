/-
D69N formalization, node K4 (`K4_PointwiseElectro`): the pointwise electrostatic inequality for
point charges in separated balls and exterior electrons.  Proved here; the bilinear form `dForm`
comes from the file of node K2.
-/
module

public import D69N.Route.FieldLemma

/-!
# K4: the pointwise electrostatic inequality

Let `q(z) = 1/|z|` with `q(0) = 0`.  Twice the Coulomb energy of protons `Y` and electrons `S` is
`D_q(σ, σ)` for their charge `σ` (`K4.two_mul_coulOn`): the diagonal vanishes because `1/0 = 0`.
The charge of the whole system is `∑_i σ_i - ε`, where `σ_i` is the charge of site `i` and `ε`
counts the exterior electrons, so that
`2 coul = ∑_i 2 coul_i + ∑_{i≠l} D_q(σ_i,σ_l) - 2 ∑_i D_q(σ_i,ε) + D_q(ε,ε)`.
In the three last sums `q` is replaced by the smeared kernel `w`:

* `D_q(σ_i,σ_l) = D_w(σ_i,σ_l)` for `i ≠ l` (`K4.dForm_congr`);
* `∑_i D_q(σ_i,ε) ≤ ∑_i D_w(σ_i,ε) + (3 Z₀/b) t` (`K4.attraction_le`, `K4.near_le`);
* `D_w(ε,ε) ≤ D_q(ε,ε) + (4c₀/d) t` (`K4.repulsion_le`).

The rest is the expansion of `D_w(ρ,ρ)` for `ρ = ∑_{charged} σ_i - ε` (`K4.gram_identity`).
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

namespace K4

variable {n m : ℕ}

/-- The Coulomb kernel `1/|z|`, equal to `0` at `z = 0`. -/
noncomputable def coulK (z : E3) : ℝ := 1 / ‖z‖

/-- The charge of the electrons in `S`, counted positively. -/
noncomputable def elec (S : Finset (Fin n)) (x : Pos n) : Charge :=
  ∑ j ∈ S, Finsupp.single (x j) 1

theorem coulK_zero : coulK 0 = 0 := by simp [coulK]

theorem coulK_neg (z : E3) : coulK (-z) = coulK z := by simp [coulK]

theorem dForm_single (w : E3 → ℝ) (a c : E3) :
    dForm w (Finsupp.single a 1) (Finsupp.single c 1) = w (a - c) := by
  simp [dForm, Finsupp.linearCombination_single]

theorem dForm_symm {w : E3 → ℝ} (hw : ∀ z, w (-z) = w z) (σ ρ : Charge) :
    dForm w σ ρ = dForm w ρ σ := by
  rw [dForm_apply, dForm_apply, Dw_comm hw]

theorem dForm_elec_elec (w : E3 → ℝ) (S T : Finset (Fin n)) (x : Pos n) :
    dForm w (elec S x) (elec T x) = ∑ j ∈ S, ∑ l ∈ T, w (x j - x l) := by
  simp only [elec, map_sum, LinearMap.sum_apply, dForm_single]
  exact Finset.sum_comm

theorem dForm_chg_elec (w : E3 → ℝ) (Y : Finset E3) (S T : Finset (Fin n)) (x : Pos n) :
    dForm w (chg Y S x) (elec T x)
      = ∑ j ∈ T, ∑ a ∈ Y, w (a - x j) - ∑ j ∈ T, ∑ l ∈ S, w (x l - x j) := by
  simp only [chg, elec, map_sum, map_sub, LinearMap.sum_apply, LinearMap.sub_apply, dForm_single,
    Finset.sum_sub_distrib]

theorem dForm_chg_chg (w : E3 → ℝ) (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) :
    dForm w (chg Y S x) (chg Y S x)
      = ∑ a ∈ Y, ∑ c ∈ Y, w (a - c) + ∑ j ∈ S, ∑ l ∈ S, w (x j - x l)
        - ∑ a ∈ Y, ∑ j ∈ S, w (a - x j) - ∑ j ∈ S, ∑ a ∈ Y, w (x j - a) := by
  simp only [chg, map_sum, map_sub, LinearMap.sum_apply, LinearMap.sub_apply, dForm_single,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Y) (t := Y), Finset.sum_comm (s := S) (t := S),
    Finset.sum_comm (s := Y) (t := S) (f := fun a j => w (x j - a)),
    Finset.sum_comm (s := S) (t := Y) (f := fun j a => w (a - x j))]
  ring

/-- A symmetric double sum is twice the sum over the pairs `j < l` plus the diagonal. -/
theorem sum_sum_eq {ι : Type*} [LinearOrder ι] (S : Finset ι) (f : ι → ι → ℝ)
    (hf : ∀ j l, f j l = f l j) :
    ∑ j ∈ S, ∑ l ∈ S, f j l = 2 * ∑ j ∈ S, ∑ l ∈ S with j < l, f j l + ∑ j ∈ S, f j j := by
  have h1 : ∀ j ∈ S, ∀ l ∈ S, f j l
      = (if j < l then f j l else 0) + (if l < j then f l j else 0)
        + if j = l then f j l else 0 := by
    intro j _ l _
    rcases lt_trichotomy j l with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne', hf j l]
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl (h1 j hj)]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j l => if l < j then f l j else 0)]
  simp only [Finset.sum_filter, Finset.sum_ite_eq, two_mul]
  congr 1
  exact Finset.sum_congr rfl fun j hj => ite_eq_left hj

/-- `2 coul_Y(S; x) = D_q(σ, σ)` for the charge `σ` of the protons `Y` and the electrons `S`. -/
theorem two_mul_coulOn (Y : Finset E3) (S : Finset (Fin n)) (x : Pos n) :
    2 * coulOn Y S x = dForm coulK (chg Y S x) (chg Y S x) := by
  have h1 : nucRep Y = (∑ a ∈ Y, ∑ c ∈ Y, coulK (a - c)) / 2 := by
    rw [nucRep]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rfl
    · rw [not_not.mp h, sub_self, coulK_zero]
  have h2 : ∑ j ∈ S, ∑ l ∈ S, coulK (x j - x l)
      = 2 * ∑ j ∈ S, ∑ l ∈ S with j < l, 1 / ‖x j - x l‖ := by
    rw [sum_sum_eq S (fun j l => coulK (x j - x l)) fun j l => by
      rw [← coulK_neg (x j - x l), neg_sub]]
    simp only [sub_self, coulK_zero, Finset.sum_const_zero, add_zero]
    rfl
  have h3 : ∑ a ∈ Y, ∑ j ∈ S, coulK (a - x j) = ∑ j ∈ S, ∑ a ∈ Y, 1 / ‖x j - a‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [coulK, norm_sub_rev]
  rw [dForm_chg_chg, h2, h3, coulOn, h1]
  simp only [coulK]
  ring

/-- Two kernels that agree on the differences of the charges give the same interaction. -/
theorem dForm_congr {w w' : E3 → ℝ} {σ ρ : Charge}
    (h : ∀ a ∈ σ.support, ∀ c ∈ ρ.support, w (a - c) = w' (a - c)) :
    dForm w σ ρ = dForm w' σ ρ := by
  rw [dForm_apply, dForm_apply, Dw_eq_sum_sum, Dw_eq_sum_sum]
  exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => by rw [h a ha c hc]

/-- The support of the charge of `Y` and `S`. -/
theorem mem_support_chg {Y : Finset E3} {S : Finset (Fin n)} {x : Pos n} {a : E3}
    (ha : a ∈ (chg Y S x).support) : a ∈ Y ∨ ∃ j ∈ S, x j = a := by
  classical
  by_contra h
  push Not at h
  refine Finsupp.mem_support_iff.mp ha ?_
  rw [chg, sub_apply, sum_apply, sum_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · exact fun j hj => Finsupp.single_eq_of_ne (h.2 j hj).symm
  · exact fun c hc => Finsupp.single_eq_of_ne fun e => h.1 (e ▸ hc)

/-- The energy of a site: `D_w(σ_i, σ_i) ≤ (4c₀/d) (|Y| + |S|)²`. -/
theorem self_le {c₀ d : ℝ} {w : E3 → ℝ} (hw : IsKernel c₀ (d / 4) w) (Y : Finset E3)
    (S : Finset (Fin n)) (x : Pos n) :
    dForm w (chg Y S x) (chg Y S x) ≤ 4 * c₀ / d * ((Y.card : ℝ) + S.card) ^ 2 := by
  have h2 : 4 * c₀ / d = c₀ / (d / 4) := by field_simp
  have hc : 0 ≤ c₀ / (d / 4) := (hw.nonneg 0).trans (hw.le_const 0)
  rw [dForm_chg_chg, h2]
  have h3 : ∑ a ∈ Y, ∑ c ∈ Y, w (a - c) ≤ Y.card * (Y.card * (c₀ / (d / 4))) := by
    simpa using Finset.sum_le_sum fun a (_ : a ∈ Y) => Finset.sum_le_sum fun c (_ : c ∈ Y) =>
      hw.le_const (a - c)
  have h4 : ∑ j ∈ S, ∑ l ∈ S, w (x j - x l) ≤ S.card * (S.card * (c₀ / (d / 4))) := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ S) => Finset.sum_le_sum fun l (_ : l ∈ S) =>
      hw.le_const (x j - x l)
  have h5 : 0 ≤ ∑ a ∈ Y, ∑ j ∈ S, w (a - x j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw.nonneg _
  have h6 : 0 ≤ ∑ j ∈ S, ∑ a ∈ Y, w (x j - a) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw.nonneg _
  have h7 : 0 ≤ c₀ / (d / 4) * ((Y.card : ℝ) * S.card) := by positivity
  nlinarith

/-- Repulsion of the exterior electrons: `D_w(ε,ε) ≤ D_q(ε,ε) + (4c₀/d) t`. -/
theorem repulsion_le {c₀ d : ℝ} {w : E3 → ℝ} (hw : IsKernel c₀ (d / 4) w) (T : Finset (Fin n))
    {x : Pos n} (hx : Function.Injective x) :
    dForm w (elec T x) (elec T x) ≤ dForm coulK (elec T x) (elec T x) + 4 * c₀ / d * T.card := by
  have h2 : 4 * c₀ / d = c₀ / (d / 4) := by field_simp
  rw [dForm_elec_elec, dForm_elec_elec, h2, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ (fun l => coulK (x j - x l)) hj,
    sub_self, coulK_zero, zero_add, add_comm]
  refine add_le_add (Finset.sum_le_sum fun l hl => ?_) (hw.le_const 0)
  exact hw.le_coulomb _ (sub_ne_zero.mpr fun e => (Finset.mem_erase.mp hl).1 (hx e).symm)

/-- Attraction of an exterior electron by a site: replacing `1/|·|` by `w` costs at most `3/b` for
every proton at distance less than `d/4`. -/
theorem attraction_le {c₀ b d : ℝ} {w : E3 → ℝ} (hb : 0 < b) (hw : IsKernel c₀ (d / 4) w)
    (Y : Finset E3) (S T : Finset (Fin n)) {x : Pos n}
    (hY : ∀ j ∈ T, ∀ a ∈ Y, 3 * b / 8 ≤ ‖a - x j‖) (hS : ∀ j ∈ T, ∀ l ∈ S, x l ≠ x j) :
    dForm coulK (chg Y S x) (elec T x) ≤ dForm w (chg Y S x) (elec T x)
      + 3 / b * ∑ j ∈ T, ((Y.filter fun a => ‖a - x j‖ < d / 4).card : ℝ) := by
  rw [dForm_chg_elec, dForm_chg_elec]
  have h1 : ∑ j ∈ T, ∑ l ∈ S, w (x l - x j) ≤ ∑ j ∈ T, ∑ l ∈ S, coulK (x l - x j) :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl =>
      hw.le_coulomb _ (sub_ne_zero.mpr (hS j hj l hl))
  have h2 : ∑ j ∈ T, ∑ a ∈ Y, coulK (a - x j) ≤ ∑ j ∈ T, ∑ a ∈ Y, w (a - x j)
      + 3 / b * ∑ j ∈ T, ((Y.filter fun a => ‖a - x j‖ < d / 4).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    split_ifs with h
    · have h3 : coulK (a - x j) ≤ 3 / b := by
        have h4 := hY j hj a ha
        rw [coulK, div_le_div_iff₀ (by linarith) hb]
        linarith
      have := hw.nonneg (a - x j)
      push_cast
      linarith
    · rw [hw.eq_coulomb _ (not_lt.mp h), coulK]
      simp
  linarith

/-- The protons at distance less than `d/4` from a point `z` belong to one site, so there are at
most `Z₀` of them. -/
theorem near_le {Z₀ : ℕ} {b d : ℝ} (hb : 0 < b) (hd : 16 * b ≤ d) {y : Fin m → E3}
    {Y : Fin m → Finset E3} (hy : ∀ i l, i ≠ l → d ≤ ‖y i - y l‖) (hc : ∀ i, (Y i).card ≤ Z₀)
    (hY : ∀ i, ∀ a ∈ Y i, ‖a - y i‖ ≤ b / 8) (z : E3) :
    ∑ i, (((Y i).filter fun a => ‖a - z‖ < d / 4).card : ℝ) ≤ Z₀ := by
  by_cases h : ∃ i, ∃ a ∈ Y i, ‖a - z‖ < d / 4
  · obtain ⟨i, a, ha, h1⟩ := h
    rw [Finset.sum_eq_single i]
    · exact_mod_cast (Finset.card_filter_le _ _).trans (hc i)
    · intro l _ hl
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc' h2
      have h3 := hy i l hl.symm
      have h4 := hY i a ha
      have h5 := hY l c hc'
      have h6 : ‖y i - y l‖ ≤ ‖a - y i‖ + ‖a - z‖ + ‖c - z‖ + ‖c - y l‖ := by
        have e : y i - y l = -(a - y i) + (a - z) + -(c - z) + (c - y l) := by abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
        rw [norm_neg (c - z)]
        refine add_le_add_left ((norm_add_le _ _).trans ?_) _
        rw [norm_neg]
      linarith
    · exact fun h => absurd (Finset.mem_univ i) h
  · push Not at h
    rw [Finset.sum_eq_zero]
    · positivity
    · intro i _
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun a ha => not_lt.mpr (h i a ha)

/-- The charge of the whole system is the sum of the charges of the sites minus the exterior
electrons. -/
theorem chg_total {Y : Fin m → Finset E3}
    (hY : ∀ i l, i ≠ l → Disjoint (Y i) (Y l)) (lab : Fin n → Option (Fin m)) (x : Pos n) :
    chg (Finset.univ.biUnion Y) Finset.univ x
      = ∑ i, chg (Y i) (grp lab (some i)) x - elec (grp lab none) x := by
  classical
  have h1 : ∑ a ∈ Finset.univ.biUnion Y, Finsupp.single a (1 : ℝ)
      = ∑ i, ∑ a ∈ Y i, Finsupp.single a (1 : ℝ) := by
    convert Finset.sum_biUnion fun i _ l _ h => hY i l h
  have h2 : ∑ j, Finsupp.single (x j) (1 : ℝ)
      = elec (grp lab none) x + ∑ i, ∑ j ∈ grp lab (some i), Finsupp.single (x j) (1 : ℝ) := by
    rw [← Finset.sum_fiberwise Finset.univ lab, Fintype.sum_option]
    rfl
  simp only [chg]
  rw [h1, h2, Finset.sum_sub_distrib]
  abel

/-- The algebra of the proof: a symmetric double sum over all pairs of different sites, split into
neutral sites (`P`) and the others. -/
theorem gram_identity (g : Fin m → Fin m → ℝ) (hg : ∀ i l, g i l = g l i) (P : Fin m → Prop)
    [DecidablePred P] :
    ∑ i, ∑ l, g i l = 2 * ∑ i with P i, ∑ l with P l ∧ i < l, g i l + ∑ i with P i, g i i
      + 2 * ∑ i with P i, ∑ l with ¬ P l, g i l + ∑ i with ¬ P i, ∑ l with ¬ P l, g i l := by
  have h1 := sum_sum_eq (Finset.univ.filter P) g hg
  simp only [Finset.filter_filter] at h1
  have h2 : ∑ i with ¬ P i, ∑ l with P l, g i l = ∑ i with P i, ∑ l with ¬ P l, g i l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hg _ _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  simp only [fun i => (Finset.sum_filter_add_sum_filter_not Finset.univ P (g i)).symm]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2]
  ring

end K4

open K4 in
/-- **K4, pointwise electrostatic inequality.** Sites `y_i` at mutual distance `≥ d ≥ 16b`, protons
`Y_i` within `b/8` of `y_i`; a configuration `x` of distinct electrons, labelled so that electrons
of site `i` are within `b` of `y_i` and exterior electrons are at distance `≥ b/2` from all sites.
With `σ_i` the charge of site `i`, `ρ` the sum of the charges of the sites with a wrong electron
number minus the `t` exterior electrons, and `s = d/4`: `coul(x) ≥ ∑_i coul_i +
∑_{i<l neutral} D_w(σ_i,σ_l) + ∑_{i neutral} D_w(σ_i,ρ) + ½ D_w(ρ,ρ)
- (2c₀/d) [∑_{i charged} (Z_i + k_i)² + t] - (3Z₀/b) t`. -/
theorem K4_PointwiseElectro_holds : K4_PointwiseElectro := by
  intro m n Z₀ c₀ b d w y Y Z lab x hb hd hw hy hY hin hout hx
  have hc : ∀ i, ((Y i).card : ℝ) = Z i := fun i => by rw [(hY i).1]
  have mem : ∀ {j o}, j ∈ grp lab o → lab j = o := fun h => (Finset.mem_filter.mp h).2
  -- the charges
  set σ : Fin m → Charge := fun i => chg (Y i) (grp lab (some i)) x with hσ
  set ε : Charge := elec (grp lab none) x with hε
  set P : Fin m → Prop := fun i => (grp lab (some i)).card = Z i with hP
  have hρ : defects Y Z lab x = ∑ i with ¬ P i, σ i - ε := rfl
  have near : ∀ i, ∀ a ∈ (σ i).support, ‖a - y i‖ ≤ b := fun i a ha => by
    rcases mem_support_chg ha with h | ⟨j, hj, rfl⟩
    · linarith [(hY i).2.2 a h]
    · exact hin j i (mem hj)
  have tri : ∀ (i l : Fin m) (a c : E3), ‖y i - y l‖ ≤ ‖a - c‖ + ‖a - y i‖ + ‖c - y l‖ := by
    intro i l a c
    have e : y i - y l = (a - c) + -(a - y i) + (c - y l) := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
    rw [norm_neg]
  have hdisj : ∀ i l, i ≠ l → Disjoint (Y i) (Y l) := fun i l h => by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have h3 := tri i l a a
    rw [sub_self, norm_zero] at h3
    linarith [hy i l h, (hY i).2.2 a h1, (hY l).2.2 a h2]
  -- different sites
  have h1 : ∀ i l, i ≠ l → dForm coulK (σ i) (σ l) = dForm w (σ i) (σ l) := fun i l h =>
    dForm_congr fun a ha c hc => by
      refine (hw.eq_coulomb _ ?_).symm
      linarith [tri i l a c, hy i l h, near i a ha, near l c hc]
  -- exterior electrons and sites
  have h2 : ∑ i, dForm coulK (σ i) ε ≤ ∑ i, dForm w (σ i) ε + 3 * Z₀ / b * (grp lab none).card := by
    have h3 : ∀ i, dForm coulK (σ i) ε ≤ dForm w (σ i) ε + 3 / b * ∑ j ∈ grp lab none,
        (((Y i).filter fun a => ‖a - x j‖ < d / 4).card : ℝ) := fun i => by
      refine attraction_le hb hw _ _ _ (fun j hj a ha => ?_) fun j hj l hl e => ?_
      · have h4 := hout j i (mem hj)
        have h5 : ‖x j - y i‖ ≤ ‖a - x j‖ + ‖a - y i‖ := by
          rw [norm_sub_rev a (x j)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [(hY i).2.2 a ha]
      · have h4 := mem hl
        rw [hx e, mem hj] at h4
        cases h4
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h4 : ∑ j ∈ grp lab none, ∑ i, (((Y i).filter fun a => ‖a - x j‖ < d / 4).card : ℝ)
        ≤ ∑ j ∈ grp lab none, (Z₀ : ℝ) := Finset.sum_le_sum fun j _ =>
      near_le hb hd hy (fun i => (hY i).1 ▸ (hY i).2.1) (fun i => (hY i).2.2) (x j)
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 / b by positivity)
    have h6 : 3 / b * ((grp lab none).card * (Z₀ : ℝ)) = 3 * Z₀ / b * (grp lab none).card := by ring
    linarith
  have h3 := repulsion_le hw (grp lab none) hx
  -- self-energies of the charged sites
  have h4 : ∑ i with ¬ P i, dForm w (σ i) (σ i)
      ≤ 4 * c₀ / d * ∑ i with ¬ P i, ((Z i : ℝ) + (grp lab (some i)).card) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hc]
    exact self_le hw _ _ _
  -- expansions
  have hs : ∀ α β, dForm coulK α β = dForm coulK β α := dForm_symm coulK_neg
  have hsw : ∀ α β, dForm w α β = dForm w β α := dForm_symm hw.even
  have e1 : 2 * coulOn (Finset.univ.biUnion Y) Finset.univ x
      = ∑ i, ∑ l, dForm coulK (σ i) (σ l) - 2 * ∑ i, dForm coulK (σ i) ε + dForm coulK ε ε := by
    rw [two_mul_coulOn, chg_total hdisj]
    change dForm coulK (∑ i, σ i - ε) (∑ i, σ i - ε) = _
    simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, hs ε,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    ring
  have e2 : ∑ i, ∑ l, dForm coulK (σ i) (σ l) = ∑ i, ∑ l, dForm w (σ i) (σ l)
      + 2 * ∑ i, coulOn (Y i) (grp lab (some i)) x - ∑ i, dForm w (σ i) (σ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [two_mul_coulOn, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l => dForm w (σ i) (σ l)) (Finset.mem_univ i),
      Finset.sum_congr rfl fun l hl => h1 i l (Finset.mem_erase.mp hl).1.symm]
    ring
  have e3 := gram_identity (fun i l => dForm w (σ i) (σ l)) (fun i l => hsw _ _) P
  have e4 : dForm w (∑ i with ¬ P i, σ i - ε) (∑ i with ¬ P i, σ i - ε)
      = ∑ i with ¬ P i, ∑ l with ¬ P l, dForm w (σ i) (σ l)
        - 2 * ∑ i with ¬ P i, dForm w (σ i) ε + dForm w ε ε := by
    simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, hsw ε,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    ring
  have e5 : ∑ i with P i, dForm w (σ i) (∑ i with ¬ P i, σ i - ε)
      = ∑ i with P i, ∑ l with ¬ P l, dForm w (σ i) (σ l) - ∑ i with P i, dForm w (σ i) ε := by
    simp only [map_sub, map_sum, Finset.sum_sub_distrib]
  have e6 := Finset.sum_filter_add_sum_filter_not Finset.univ P fun i => dForm w (σ i) ε
  have e7 := Finset.sum_filter_add_sum_filter_not Finset.univ P fun i => dForm w (σ i) (σ i)
  rw [hρ]
  simp only [← dForm_apply]
  change ∑ i, coulOn (Y i) (grp lab (some i)) x
    + ∑ i with P i, ∑ l with P l ∧ i < l, dForm w (σ i) (σ l)
    + ∑ i with P i, dForm w (σ i) (∑ i with ¬ P i, σ i - ε)
    + 1 / 2 * dForm w (∑ i with ¬ P i, σ i - ε) (∑ i with ¬ P i, σ i - ε)
    - 2 * c₀ / d * (∑ i with ¬ P i, ((Z i : ℝ) + (grp lab (some i)).card) ^ 2
      + (grp lab none).card) - 3 * Z₀ / b * (grp lab none).card ≤ _
  rw [e4, e5]
  have e8 : 4 * c₀ / d * ∑ i with ¬ P i, ((Z i : ℝ) + (grp lab (some i)).card) ^ 2
      + 4 * c₀ / d * (grp lab none).card
      = 2 * (2 * c₀ / d * (∑ i with ¬ P i, ((Z i : ℝ) + (grp lab (some i)).card) ^ 2
      + (grp lab none).card)) := by ring
  linarith

end D69N
