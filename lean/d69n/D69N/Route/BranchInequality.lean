/-
D69N formalization, the route to `WitnessHartree`: node M5, the branch inequality.
The inputs M3 and M4 are visible hypotheses; everything else (A3, K4, K10 included) is proved.
-/
module

public import D69N.Route.BranchInequalityAuxCharge
public import D69N.Route.BranchInequalityAuxSites
public import D69N.Route.MeanField
public import D69N.Route.PointwiseElectro
public import D69N.Route.SliceTransfer

/-!
# Node M5: the branch inequality

An array of neutral cells, electrons labelled by the sites or by `none` (exterior), and a function
`J ∈ C_c^∞` whose electrons are where their labels say.  Then (`M5_BranchInequality_of`)
`form_{tot}(J) - ⟨∑_j debit⟩ + μ (n - Z) ‖J‖²
  ≥ (W - C m (b⁴ row² + η)) ‖J‖² + c₁ (∑ exc_i + M_lab ‖J‖²)`.

## The bookkeeping

`U = ⟨D_w(ρ, ρ)⟩_J ≥ 0` is the field energy of the misplaced charges `ρ = defects`.

* `mean_electro`: the pointwise inequality K4, integrated against `|J|²`.  It leaves `½ U`.
* `mean_field`: K10, third part, integrated.  It costs `⅛ U`; M4 costs another `⅛ U`.
* `site_lower`: what one site has after its own losses.  Neutral site: A3 with `IsCell.neutral`.
  Charged site: A3 with `IsCell.charged` at the tilt `μ - B_w(y_i)`; its reserve pays the
  self-energy, the variation of `B_w`, the debit and the missing `v_{il}` (`M5.ledger`).
* `M5.of_inputs`: the sum.  Excited mass: `g - g/4 - g/4 = g/2`.  Field energy: `½ - ⅛ - ⅛ = ¼ ≥ 0`.
  Exterior electron: `lo - lo/2 = lo/2`.  So `c₁ = min (g/2) (min c (lo/2))`.
* `M5_BranchInequality_of`: the same with the theorems A3, K4, K10 inserted; M3 and M4 are left.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace D69N

namespace M5

variable {n : ℕ} {q : Quality} {A : Arr} {b η d row μ : ℝ} {w : E3 → ℝ}
  {χ : Option (Fin A.m) → E3 → ℝ} {lab : Fin n → Option (Fin A.m)} {J : Wavefn n}

/-- The hypotheses `ArrayHyp` for a constant `C` contain those for every smaller constant. -/
theorem arrayHyp_mono {C C' : ℝ} (hC : 1 ≤ C) (h : ArrayHyp q C A b η d row μ w χ) (hC' : C' ≤ C) :
    ArrayHyp q C' A b η d row μ w χ :=
  have hb : 0 ≤ b := by linarith [h.b_ge]
  { h with
    b_ge := hC'.trans h.b_ge
    d_ge := (mul_le_mul_of_nonneg_right hC' hb).trans h.d_ge
    row_small := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (sq_nonneg b)) h.ok.row_nonneg) h.row_small }

/-- On the support of a branch function the electrons are where their labels say. -/
theorem branch_supp (hJ : IsBranch A b lab J) {s : Spin n} {x : Pos n} (h : J s x ≠ 0) :
    (∀ j i, lab j = some i → ‖x j - A.y i‖ ≤ b) ∧
      ∀ j i, lab j = none → b / 2 ≤ ‖x j - A.y i‖ :=
  ⟨fun j i hj => mem_closedBall_iff_norm.1
      (hJ.inside i s x h j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)),
    fun j i hj => hJ.outside s x h j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) i⟩

/-- **K4, integrated against `|J|²`.** -/
theorem mean_electro (h4 : K4_PointwiseElectro) (hA : A.Ok q b η d row) (hb : 0 < b)
    (hd : 16 * b ≤ d) (hw : IsKernel q.c₀ (d / 4) w) (hJ : IsBranch A b lab J) :
    ∑ i, mean J (coulOn (A.Y i) (grp lab (some i)))
      + ∑ i with (grp lab (some i)).card = A.Z i, ∑ l with (grp lab (some l)).card = A.Z l ∧ i < l,
        mean J (fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (chg (A.Y l) (grp lab (some l)) x))
      + ∑ i with (grp lab (some i)).card = A.Z i,
        mean J (fun x => Dw w (chg (A.Y i) (grp lab (some i)) x) (defects A.Y A.Z lab x))
      + 1 / 2 * mean J (fun x => Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x))
      - (2 * q.c₀ / d * (∑ i with (grp lab (some i)).card ≠ A.Z i,
          ((A.Z i : ℝ) + (grp lab (some i)).card) ^ 2 + (grp lab none).card)
        + 3 * q.Z₀ / b * (grp lab none).card) * nSq J
    ≤ mean J (coulOn A.tot Finset.univ) := by
  have hs := hJ.smooth
  have hwb := IsKernel_bm hw
  have hD := pc_defects A.Y A.Z lab
  have i1 := fun i (_ : i ∈ (Finset.univ : Finset (Fin A.m))) =>
    mInt_coulOn hs (A.Y i) (grp lab (some i))
  have i2 := fun i l => BM.mInt hs
    ((pc_chg (A.Y i) (grp lab (some i))).bm_Dw (pc_chg (A.Y l) (grp lab (some l))) hwb)
  have i3 := fun i => BM.mInt hs ((pc_chg (A.Y i) (grp lab (some i))).bm_Dw hD hwb)
  have i4 := BM.mInt hs (hD.bm_Dw hD hwb)
  have j1 := MInt.sum Finset.univ i1
  have j2 := MInt.sum (Finset.univ.filter fun i => (grp lab (some i)).card = A.Z i) fun i _ =>
    MInt.sum (Finset.univ.filter fun l => (grp lab (some l)).card = A.Z l ∧ i < l)
      fun l _ => i2 i l
  have j3 := MInt.sum (Finset.univ.filter fun i => (grp lab (some i)).card = A.Z i) fun i _ => i3 i
  have j4 := i4.const_mul (1 / 2)
  have j5 := mInt_const hs (2 * q.c₀ / d * (∑ i with (grp lab (some i)).card ≠ A.Z i,
          ((A.Z i : ℝ) + (grp lab (some i)).card) ^ 2 + (grp lab none).card)
        + 3 * q.Z₀ / b * (grp lab none).card)
  have e2 := mean_sum (Finset.univ.filter fun i => (grp lab (some i)).card = A.Z i) fun i _ =>
    MInt.sum (Finset.univ.filter fun l => (grp lab (some l)).card = A.Z l ∧ i < l)
      fun l _ => i2 i l
  rw [Finset.sum_congr rfl fun i _ => mean_sum _ fun l _ => i2 i l] at e2
  rw [← mean_sum _ i1, ← e2, ← mean_sum _ fun i _ => i3 i, ← mean_const_mul, ← mean_const,
    ← mean_add j1 j2, ← mean_add (j1.add j2) j3, ← mean_add ((j1.add j2).add j3) j4,
    ← mean_sub (((j1.add j2).add j3).add j4) j5]
  refine mean_mono ((((j1.add j2).add j3).add j4).sub j5) (mInt_coulOn hs _ _) ?_
  filter_upwards [ae_injective n] with x hx s hsx
  obtain ⟨hin, hout⟩ := branch_supp hJ hsx
  have h := h4 A.m n q.Z₀ q.c₀ b d w A.y A.Y A.Z lab x hb hd hw hA.sep
    (fun i => ⟨(hA.cell i).card_eq, (hA.cell i).card_le, (hA.cell i).near⟩) hin hout hx
  rw [Arr.tot]
  linarith

/-- **K10, third part, integrated against `|J|²`**, with `B_w(x_j) ≤ μ - lo` for the exterior
electrons. -/
theorem mean_field {K : ℝ} (hA : A.Ok q b η d row) (hw : IsKernel q.c₀ (d / 4) w)
    (hwin : ∀ z, μ - A.B w z ∈ Set.Icc q.lo q.hi) (hJ : IsBranch A b lab J)
    (h10 : ∀ x : Pos n, (∀ j i, lab j = some i → ‖x j - A.y i‖ ≤ b) →
      ∑ i with (grp lab (some i)).card ≠ A.Z i,
          ((A.Z i : ℝ) - (grp lab (some i)).card) * A.B w (A.y i)
        - ∑ j ∈ grp lab none, A.B w (x j)
        - Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x) / 8
        - K * ∑ i with (grp lab (some i)).card ≠ A.Z i, (1 + ((grp lab (some i)).card : ℝ))
      ≤ ∑ i with (grp lab (some i)).card = A.Z i,
          (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a) :
    (∑ i with (grp lab (some i)).card ≠ A.Z i,
          ((A.Z i : ℝ) - (grp lab (some i)).card) * A.B w (A.y i)
        + (grp lab none).card * (q.lo - μ)
        - K * ∑ i with (grp lab (some i)).card ≠ A.Z i, (1 + ((grp lab (some i)).card : ℝ))) * nSq J
      - 1 / 8 * mean J (fun x => Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x))
    ≤ mean J fun x => ∑ i with (grp lab (some i)).card = A.Z i,
        (defects A.Y A.Z lab x).sum fun a t => t * A.refPot w i a := by
  have hs := hJ.smooth
  have hwb := IsKernel_bm hw
  have hD := pc_defects A.Y A.Z lab
  have i1 := (BM.mInt hs (hD.bm_Dw hD hwb)).const_mul (1 / 8)
  rw [← mean_const_mul, ← mean_const, ← mean_sub (mInt_const hs _) i1]
  refine mean_mono ((mInt_const hs _).sub i1) (BM.mInt hs (BM.sum _ fun i _ =>
    hD.bm_sum (bm_refPot A hwb i ((hA.cell i).frame.1 0)))) ?_
  refine Filter.Eventually.of_forall fun x s hsx => le_trans ?_ (h10 x (branch_supp hJ hsx).1)
  have h1 : ∑ j ∈ grp lab none, A.B w (x j) ≤ (grp lab none).card * (μ - q.lo) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => by linarith [(hwin (x j)).1]
  linarith

/-- **One site after its own losses.**  For a neutral site the second line is `0`; for a charged
site it contains the losses that its reserve pays, and the tilt `μ - B_w(y_i)`. -/
theorem site_lower (h3 : A3_SliceTransfer) {K κ L : ℝ} (hA : A.Ok q b η d row) (hη : 0 ≤ η)
    (hχ : IsPartition q.A₀ b A.y χ) (hwin : ∀ z, μ - A.B w z ∈ Set.Icc q.lo q.hi)
    (hL : ∀ Z k : ℕ, Z ≤ q.Z₀ → 2 * q.c₀ / d * ((Z : ℝ) + k) ^ 2 + K * κ * (1 + k)
      + k * (q.A₀ / (2 * b ^ 2)) + L ≤ q.τ * ((1 + k) ^ 2 / b + (1 + k)))
    (hJ : IsBranch A b lab J) (i : Fin A.m) :
    (A.e i - η + q.c * |((grp lab (some i)).card : ℝ) - A.Z i|
        - μ * (((grp lab (some i)).card : ℝ) - A.Z i)
        + if (grp lab (some i)).card ≠ A.Z i then
            2 * q.c₀ / d * ((A.Z i : ℝ) + (grp lab (some i)).card) ^ 2
              + K * κ * (1 + ((grp lab (some i)).card : ℝ)) + L
              - ((A.Z i : ℝ) - (grp lab (some i)).card) * A.B w (A.y i)
          else 0) * nSq J
      + q.g * (if h : (grp lab (some i)).card = A.Z i then
          excOn (A.u i) (grp lab (some i)) h J else 0)
    ≤ formOn (A.Y i) (grp lab (some i)) J
      - mean J fun x => ∑ j ∈ grp lab (some i), debit χ (x j) := by
  by_cases h : (grp lab (some i)).card = A.Z i
  · have h1 := neutral_in_branch h3 (hA.cell i) (debit_measurable hχ)
      (fun x => ⟨debit_nonneg χ x, debit_le' hχ x⟩) (debit_zero hχ i) _ h hJ.smooth (hJ.anti i)
      (hJ.inside i)
    rw [ite_eq_right (not_not.2 h), dite_eq_left h, h, sub_self, abs_zero]
    linarith
  · have h1 := charged_in_branch h3 (hA.cell i) _ h (hwin (A.y i)) hJ.smooth (hJ.anti i)
      (hJ.inside i)
    have h2 := mean_debit_le hχ hJ.smooth (grp lab (some i))
    have h4 := mul_le_mul_of_nonneg_right (hL (A.Z i) (grp lab (some i)).card (hA.cell i).card_le)
      (nSq_nonneg J)
    have h5 := mul_nonneg hη (nSq_nonneg J)
    rw [ite_eq_left h, dite_eq_right h]
    linarith

/-- **M5, the branch inequality**, from A3, K4, K10, M3, M4.  Let `A` be an array of `m` cells of
radius `b` at mutual distance `≥ d`, `W = ∑ e_i + ∑_{i<l} v_{il}`, and let `ArrayHyp` hold with the
constant `C`.  Then for every electron number `n`, every labelling `lab` and every branch function
`J`
`form_{tot}(J) - ⟨∑_j debit(x_j)⟩_J + μ (n - Z) ‖J‖²
  ≥ (W - C m (b⁴ row² + η)) ‖J‖² + c₁ (∑_i exc_i + M_lab ‖J‖²)`,
where `M_lab` is the number of exterior electrons plus `∑_i |k_i - Z_i|`.  The constants `C` and
`c₁ = min (g/2) (min c (lo/2))` depend on the `Quality` only. -/
theorem of_inputs (h3 : A3_SliceTransfer) (h4 : K4_PointwiseElectro) (h10 : K10_MeanField)
    (hM3 : M3_NeutralPairs) (hM4 : M4_FieldTerms) : M5_BranchInequality := by
  intro q hq
  obtain ⟨K, hK, h10⟩ := h10 q hq
  obtain ⟨C₃, hC₃, hM3⟩ := hM3 q hq
  obtain ⟨C₄, hC₄, hM4⟩ := hM4 q hq
  obtain ⟨C₅, hC₅, hL⟩ := ledger q.Z₀ q.c₀ q.A₀ q.τ q.lo K hq.c₀ hq.A₀ hq.τ hq.lo hK
  have hC : 1 ≤ max C₃ (max C₄ C₅) := hC₃.trans (le_max_left _ _)
  refine ⟨max C₃ (max C₄ C₅), min (q.g / 2) (min q.c (q.lo / 2)), hC,
    lt_min (half_pos hq.g) (lt_min hq.c (half_pos hq.lo)), ?_⟩
  intro A b η d row μ w χ h n lab J hJ
  have h' := arrayHyp_mono hC h ((le_max_right C₄ C₅).trans (le_max_right _ _))
  have hb1 : 1 ≤ b := hC₅.trans h'.b_ge
  have hb : 0 < b := by linarith
  have hr := h.ok.row_nonneg
  obtain ⟨hL1, hL2, hd⟩ := hL b d row h'.b_ge h'.d_ge hr h'.row_small
  obtain ⟨hv, h10⟩ := h10 A b η d row w h.ok hb hd h.kernel
  -- the inputs, integrated against `|J|²`
  have a1 := mean_electro h4 h.ok hb hd h.kernel hJ
  have a2 := hM3 A b η d row μ w χ (arrayHyp_mono hC h (le_max_left _ _)) n lab J hJ
  have a3 := hM4 A b η d row μ w χ
    (arrayHyp_mono hC h ((le_max_left C₄ C₅).trans (le_max_right _ _))) n lab J hJ
  have a4 := mean_field h.ok h.kernel h.window hJ fun x hx => (h10 n lab x hx).2.2
  have a5 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin A.m))) =>
    site_lower h3 h.ok h.η_nonneg h.part h.window hL1 hJ i
  have a6 := mean_debit h.part hJ.smooth lab
  have a7 := mean_debit_le h.part hJ.smooth (grp lab none)
  have a8 := kinOn_univ lab J
  have a9 := kinOn_nonneg (grp lab none) J
  -- the pairs that are not both neutral
  have b1 := sum_pairs_le (A.v w) (fun i l => K * b ^ 2 * (1 / ‖A.y i - A.y l‖ ^ 3))
    (fun i => (grp lab (some i)).card = A.Z i) (K * (b ^ 2 * row))
    (fun i l hil => by rw [mul_one_div]; exact (hv i l hil).1)
    (fun i l => by rw [norm_sub_rev]) (fun i => by
      rw [← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.ok.row_le i) (by positivity))
  -- the sum over the sites
  have b2 : A.excBr lab J = ∑ i, if h : (grp lab (some i)).card = A.Z i then
      excOn (A.u i) (grp lab (some i)) h J else 0 := rfl
  have b3 : 0 ≤ A.excBr lab J := Finset.sum_nonneg fun i _ => by
    split_ifs with hi
    · exact excOn_nonneg (h.ok.cell i).frame hi hJ.smooth
    · exact le_rfl
  have b4 : (n : ℝ) - A.Ztot = (grp lab none).card
      + ∑ i, (((grp lab (some i)).card : ℝ) - A.Z i) := by
    rw [card_eq lab, Arr.Ztot, Nat.cast_sum, Finset.sum_sub_distrib, add_sub_assoc]
  have c1 : ∑ i, ((A.e i - η + q.c * |((grp lab (some i)).card : ℝ) - A.Z i|
        - μ * (((grp lab (some i)).card : ℝ) - A.Z i)
        + if (grp lab (some i)).card ≠ A.Z i then
            2 * q.c₀ / d * ((A.Z i : ℝ) + (grp lab (some i)).card) ^ 2
              + K * (1 / d + b ^ 2 * row) * (1 + ((grp lab (some i)).card : ℝ))
              + K * (b ^ 2 * row) - ((A.Z i : ℝ) - (grp lab (some i)).card) * A.B w (A.y i)
          else 0) * nSq J
      + q.g * (if h : (grp lab (some i)).card = A.Z i then
          excOn (A.u i) (grp lab (some i)) h J else 0))
      = (∑ i, A.e i - A.m * η + q.c * ∑ i, |((grp lab (some i)).card : ℝ) - A.Z i|
        - μ * ∑ i, (((grp lab (some i)).card : ℝ) - A.Z i)
        + (2 * q.c₀ / d * ∑ i with (grp lab (some i)).card ≠ A.Z i,
              ((A.Z i : ℝ) + (grp lab (some i)).card) ^ 2
            + K * (1 / d + b ^ 2 * row) * ∑ i with (grp lab (some i)).card ≠ A.Z i,
              (1 + ((grp lab (some i)).card : ℝ))
            + ∑ i with (grp lab (some i)).card ≠ A.Z i, K * (b ^ 2 * row)
            - ∑ i with (grp lab (some i)).card ≠ A.Z i,
              ((A.Z i : ℝ) - (grp lab (some i)).card) * A.B w (A.y i))) * nSq J
        + q.g * A.excBr lab J := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← b2, Finset.sum_add_distrib,
      ← Finset.sum_filter]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have c2 : ∑ i, (formOn (A.Y i) (grp lab (some i)) J
        - mean J fun x => ∑ j ∈ grp lab (some i), debit χ (x j))
      = 1 / 2 * ∑ i, kinOn (grp lab (some i)) J + ∑ i, mean J (coulOn (A.Y i) (grp lab (some i)))
        - ∑ i, mean J fun x => ∑ j ∈ grp lab (some i), debit χ (x j) := by
    simp only [formOn, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [c1, c2] at a5
  -- the constants
  have hN := nSq_nonneg J
  have hU : 0 ≤ mean J fun x => Dw w (defects A.Y A.Z lab x) (defects A.Y A.Z lab x) :=
    mean_nonneg fun x => (pc_defects A.Y A.Z lab).Dw_self_nonneg h.kernel x
  have hT : (0 : ℝ) ≤ (grp lab none).card * nSq J := by positivity
  have hM : 0 ≤ (∑ i, |((grp lab (some i)).card : ℝ) - A.Z i|) * nSq J := by positivity
  have d1 := mul_le_mul_of_nonneg_right (min_le_left (q.g / 2) (min q.c (q.lo / 2))) b3
  have d2 := mul_le_mul_of_nonneg_right
    ((min_le_right (q.g / 2) (min q.c (q.lo / 2))).trans (min_le_left _ _)) hM
  have d3 := mul_le_mul_of_nonneg_right
    ((min_le_right (q.g / 2) (min q.c (q.lo / 2))).trans (min_le_right _ _)) hT
  have d4 := mul_le_mul_of_nonneg_left hL2 hT
  have d5 : C₃ * (A.m * (b ^ 4 * row ^ 2) * nSq J)
      ≤ max C₃ (max C₄ C₅) * (A.m * (b ^ 4 * row ^ 2) * nSq J) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have d6 : 1 * (A.m * η * nSq J) ≤ max C₃ (max C₄ C₅) * (A.m * η * nSq J) :=
    mul_le_mul_of_nonneg_right hC
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.η_nonneg) hN)
  have d7 := mul_le_mul_of_nonneg_right b1 hN
  rw [b4, a6, Arr.W, Arr.misplaced, formOn, a8]
  generalize min (q.g / 2) (min q.c (q.lo / 2)) = c₁ at *
  generalize max C₃ (max C₄ C₅) = C at *
  linarith

end M5

/-- **M5, the branch inequality**, from the two open inputs M3 (neutral pairs) and M4 (field of the
misplaced charges on the neutral sites).  Under `ArrayHyp`, for every electron number `n`, every
labelling and every branch function `J`
`form_{tot}(J) - ⟨∑_j debit(x_j)⟩_J + μ (n - Z) ‖J‖²
  ≥ (W - C m (b⁴ row² + η)) ‖J‖² + c₁ (∑_i exc_i + M_lab ‖J‖²)`. -/
theorem M5_BranchInequality_of (hM3 : M3_NeutralPairs) (hM4 : M4_FieldTerms) :
    M5_BranchInequality :=
  M5.of_inputs A3_SliceTransfer_holds K4_PointwiseElectro_holds K10_MeanField_holds hM3 hM4

end D69N
