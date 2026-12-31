/-
D69N formalization, the route to `WitnessHartree`: node C4, auxiliary file: the interaction of two
neutral clusters.  The nodes K1 and K3 are used.  Everything here is proved.
-/
module

public import D69N.Route.ChargeBounds
public import D69N.Route.Kernel
public import D69N.Route.MeanFieldAux
public import D69N.Route.StatementsStage2

/-!
# Node C4: the interaction of two neutral clusters

* `C4.Dw_eq_inter`: the Coulomb interaction of the two clusters is the interaction `D_w` of two
  finite charges, for a kernel `w` that is `1/|x|` at the distances that occur.
* `C4.abs_cutInt_le`: `|𝒱(x)| ≤ C (1 + S(x))² R⁻³`, `R = b⁸`, `S(x)` the sum of the distances of the
  electrons to the centres of their clusters.  This is K3 (interaction of two neutral charges) with
  the radius `D₀ + S(x)`.
* `C4.coulOn_split`: where every electron is within `b` of the centre of its cluster, the potential
  of the two clusters is `V₁ + V₂ + 𝒱`.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N.C4

variable {n : ℕ}

theorem norm_shift_sub (R : ℝ) (a : E3) : ‖ax R + a - ax R‖ = ‖a‖ := by rw [add_sub_cancel_left]

/-- A point near `0` and a point near `R e₃` are far apart. -/
theorem le_norm_sub {R r : ℝ} (hR : 0 ≤ R) {p q : E3} (hp : ‖p‖ ≤ r) (hq : ‖q - ax R‖ ≤ r) :
    R - 2 * r ≤ ‖p - q‖ := by
  have h1 : ‖ax R‖ = R := by rw [norm_ax, abs_of_nonneg hR]
  have h2 : ax R = p - (p - q) - (q - ax R) := by abel
  have h3 : ‖ax R‖ ≤ ‖p‖ + ‖p - q‖ + ‖q - ax R‖ := by
    conv_lhs => rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  linarith

/-- The Coulomb interaction of two clusters as the interaction of two finite charges. -/
theorem Dw_eq_inter {c₀ s : ℝ} {w : E3 → ℝ} (hw : IsKernel c₀ s w) {Y₁ Y₂ : Finset E3}
    {S₁ S₂ : Finset (Fin n)} {x : Pos n} (h1 : ∀ a ∈ Y₁, ∀ c ∈ Y₂, s ≤ ‖a - c‖)
    (h2 : ∀ a ∈ Y₁, ∀ l ∈ S₂, s ≤ ‖a - x l‖) (h3 : ∀ j ∈ S₁, ∀ c ∈ Y₂, s ≤ ‖x j - c‖)
    (h4 : ∀ j ∈ S₁, ∀ l ∈ S₂, s ≤ ‖x j - x l‖) :
    Dw w (chg Y₁ S₁ x) (chg Y₂ S₂ x) = inter Y₁ Y₂ S₁ S₂ x := by
  have e1 : ∑ a ∈ Y₁, ∑ c ∈ Y₂, w (a - c) = ∑ a ∈ Y₁, ∑ c ∈ Y₂, 1 / ‖a - c‖ :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => hw.eq_coulomb _ (h1 a ha c hc)
  have e2 : ∑ a ∈ Y₁, ∑ l ∈ S₂, w (a - x l) = ∑ j ∈ S₂, ∑ a ∈ Y₁, 1 / ‖x j - a‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun a ha => ?_
    rw [hw.eq_coulomb _ (h2 a ha l hl), norm_sub_rev]
  have e3 : ∑ j ∈ S₁, ∑ c ∈ Y₂, w (x j - c) = ∑ j ∈ S₁, ∑ c ∈ Y₂, 1 / ‖x j - c‖ :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => hw.eq_coulomb _ (h3 a ha c hc)
  have e4 : ∑ j ∈ S₁, ∑ l ∈ S₂, w (x j - x l) = ∑ j ∈ S₁, ∑ l ∈ S₂, 1 / ‖x j - x l‖ :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => hw.eq_coulomb _ (h4 a ha c hc)
  rw [K10.Dw_chg]
  simp only [K10.pot_chg, Finset.sum_sub_distrib, e1, e2, e3, e4, inter]
  ring

/-- **Interaction of two neutral clusters**, from K1 and K3: at distance `R ≥ 8r`, for clusters of
radius `r` with `Z₁`, `Z₂` protons and as many electrons, it is at most `C Z₁ Z₂ r² R⁻³`. -/
theorem abs_inter_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Y₁ Y₂ : Finset E3)
    (S₁ S₂ : Finset (Fin n)) (x : Pos n) (R r : ℝ), 0 < r → 8 * r ≤ R → S₁.card = Y₁.card →
    S₂.card = Y₂.card → (∀ a ∈ Y₁, ‖a‖ ≤ r) → (∀ a ∈ Y₂, ‖a - ax R‖ ≤ r) → (∀ j ∈ S₁, ‖x j‖ ≤ r) →
    (∀ j ∈ S₂, ‖x j - ax R‖ ≤ r) →
    |inter Y₁ Y₂ S₁ S₂ x| ≤ C * (Y₁.card * Y₂.card) * r ^ 2 / R ^ 3 := by
  obtain ⟨c₀, -, hK⟩ := K1_KernelExists_holds
  obtain ⟨C, hC, H⟩ := K3_ChargeBounds_holds
  refine ⟨4 * C, by positivity, fun n Y₁ Y₂ S₁ S₂ x R r hr hR e₁ e₂ h1 h2 h3 h4 => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨w, hw⟩ := hK (R / 4) (by positivity)
  have hd : ∀ {p q : E3}, ‖p‖ ≤ r → ‖q - ax R‖ ≤ r → R / 4 ≤ ‖p - q‖ := fun hp hq =>
    le_trans (by linarith) (le_norm_sub hR0.le hp hq)
  rw [← Dw_eq_inter hw (fun a ha c hc => hd (h1 a ha) (h2 c hc))
    (fun a ha l hl => hd (h1 a ha) (h4 l hl)) (fun j hj c hc => hd (h3 j hj) (h2 c hc))
    fun j hj l hl => hd (h3 j hj) (h4 l hl)]
  have hdist : ‖(0 : E3) - ax R‖ = R := by rw [zero_sub, norm_neg, norm_ax, abs_of_pos hR0]
  have h := (H c₀ (R / 4) r w hw (by positivity) hr).2.1 0 (ax R) (chg Y₁ S₁ x) (chg Y₂ S₂ x)
    (K10.neutralIn_chg e₁ (by simpa using h1) (by simpa using h3)) (K10.neutralIn_chg e₂ h2 h4)
    (by rw [hdist]; linarith) (by rw [hdist]; exact hR)
  rw [hdist] at h
  refine h.trans ?_
  have a1 := K10.absCharge_chg_le Y₁ S₁ x
  have a2 := K10.absCharge_chg_le Y₂ S₂ x
  rw [e₁] at a1
  rw [e₂] at a2
  have a3 : absCharge (chg Y₁ S₁ x) * absCharge (chg Y₂ S₂ x)
      ≤ 4 * ((Y₁.card : ℝ) * Y₂.card) := by
    refine (mul_le_mul a1 a2 (K10.absCharge_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
  linarith [mul_le_mul_of_nonneg_left a3 hC.le]

theorem card_shiftY (R : ℝ) (Y : Finset E3) : (shiftY R Y).card = Y.card :=
  Finset.card_image_of_injective _ (add_right_injective (ax R))

/-- **The bound for the cut-off interaction** (first clause of C4), from K1 and K3.  For two finite
sets of protons there is `C` such that for all natural `b ≥ C`, `R = b⁸`, every neutral labelling
and every configuration, `|𝒱(x)| ≤ C (1 + S(x))² R⁻³`. -/
theorem abs_cutInt_le (Y₁ Y₂ : Finset E3) {Z₁ Z₂ : ℕ} (e₁ : Y₁.card = Z₁) (e₂ : Y₂.card = Z₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, C ≤ b →
      ∀ lab : Fin (Z₁ + Z₂) → Option (Fin 2), NeutralLab Z₁ Z₂ lab → ∀ x,
        |cutInt Y₁ Y₂ b ((b : ℝ) ^ 8) lab x| ≤ C * (1 + ∑ j ∈ grp lab (some 0), ‖x j‖
          + ∑ j ∈ grp lab (some 1), ‖x j - ax ((b : ℝ) ^ 8)‖) ^ 2 / ((b : ℝ) ^ 8) ^ 3 := by
  obtain ⟨C, hC, H⟩ := abs_inter_le
  set D := 1 + ∑ a ∈ Y₁, ‖a‖ + ∑ a ∈ Y₂, ‖a‖ with hD
  have hs1 : 0 ≤ ∑ a ∈ Y₁, ‖a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs2 : 0 ≤ ∑ a ∈ Y₂, ‖a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  set K := max (C * ((Z₁ : ℝ) * Z₂) * D ^ 2) (8 * (D + (Z₁ + Z₂))) with hKdef
  have hK8 : 8 ≤ K := by
    refine le_trans ?_ (le_max_right _ _)
    have : (0 : ℝ) ≤ Z₁ + Z₂ := by positivity
    linarith
  refine ⟨K, by linarith, fun b hb lab hlab x => ?_⟩
  set S₀ := ∑ j ∈ grp lab (some 0), ‖x j‖ with hS₀
  set S₁ := ∑ j ∈ grp lab (some 1), ‖x j - ax ((b : ℝ) ^ 8)‖ with hS₁
  have h0 : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb8 : (8 : ℝ) ≤ b := hK8.trans hb
  have hb0 : (0 : ℝ) < b := by linarith
  rw [cutInt]
  split_ifs with hx
  swap
  · rw [abs_zero]
    positivity
  have hb2 : 8 * (D + (Z₁ + Z₂)) ≤ (b : ℝ) := (le_max_right _ _).trans hb
  have b1 : S₀ ≤ Z₁ * b := by
    refine (Finset.sum_le_card_nsmul _ _ (b : ℝ) hx.1).trans (le_of_eq ?_)
    rw [hlab.1, nsmul_eq_mul]
  have b2 : S₁ ≤ Z₂ * b := by
    refine (Finset.sum_le_card_nsmul _ _ (b : ℝ) hx.2).trans (le_of_eq ?_)
    rw [hlab.2, nsmul_eq_mul]
  have hr : 8 * (D + S₀ + S₁) ≤ (b : ℝ) ^ 8 := by
    have c1 : D ≤ D * b := le_mul_of_one_le_right hD0.le (by linarith)
    calc 8 * (D + S₀ + S₁) ≤ 8 * (D + (Z₁ + Z₂)) * b := by linarith
      _ ≤ b * b := mul_le_mul_of_nonneg_right hb2 hb0.le
      _ = (b : ℝ) ^ 2 := by ring
      _ ≤ (b : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h := H _ Y₁ (shiftY ((b : ℝ) ^ 8) Y₂) (grp lab (some 0)) (grp lab (some 1)) x ((b : ℝ) ^ 8)
    (D + S₀ + S₁) (by linarith) hr (by rw [hlab.1, e₁]) (by rw [hlab.2, card_shiftY, e₂])
    (fun a ha => by
      have := Finset.single_le_sum (f := fun a : E3 => ‖a‖) (fun _ _ => norm_nonneg _) ha
      linarith)
    (fun a ha => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      rw [norm_shift_sub]
      have := Finset.single_le_sum (f := fun a : E3 => ‖a‖) (fun _ _ => norm_nonneg _) hc
      linarith)
    (fun j hj => by
      have := Finset.single_le_sum (f := fun j => ‖x j‖) (fun _ _ => norm_nonneg _) hj
      linarith)
    (fun j hj => by
      have := Finset.single_le_sum (f := fun j => ‖x j - ax ((b : ℝ) ^ 8)‖)
        (fun _ _ => norm_nonneg _) hj
      linarith)
  rw [card_shiftY, e₁, e₂] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have c1 : D + S₀ + S₁ ≤ D * (1 + S₀ + S₁) := by
    have c2 := mul_le_mul_of_nonneg_right hD1 (add_nonneg h0 h1)
    linarith
  calc C * ((Z₁ : ℝ) * Z₂) * (D + S₀ + S₁) ^ 2
      ≤ C * ((Z₁ : ℝ) * Z₂) * (D * (1 + S₀ + S₁)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) c1 2) (by positivity)
    _ = C * ((Z₁ : ℝ) * Z₂) * D ^ 2 * (1 + S₀ + S₁) ^ 2 := by ring
    _ ≤ K * (1 + S₀ + S₁) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- The protons of two distant clusters are disjoint sets. -/
theorem disjoint_pair {Y₁ Y₂ : Finset E3} {R r : ℝ} (hR : 2 * r < R) (hr : 0 ≤ r)
    (h₁ : ∀ a ∈ Y₁, ‖a‖ ≤ r) (h₂ : ∀ a ∈ Y₂, ‖a‖ ≤ r) : Disjoint Y₁ (shiftY R Y₂) := by
  refine Finset.disjoint_left.2 fun a ha ha2 => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha2
  have h := le_norm_sub (R := R) (by linarith) (h₁ _ ha) ((norm_shift_sub R c).le.trans (h₂ c hc))
  rw [sub_self, norm_zero] at h
  linarith

/-- For a neutral labelling and a configuration in which every electron is within `b` of the centre
of its cluster, the potential of the two clusters is `V₁ + V₂ + 𝒱`. -/
theorem coulOn_split {Y₁ Y₂ : Finset E3} {Z₁ Z₂ : ℕ} {R b : ℝ} (hY : Disjoint Y₁ (shiftY R Y₂))
    {lab : Fin (Z₁ + Z₂) → Option (Fin 2)} (hlab : NeutralLab Z₁ Z₂ lab) {x : Pos (Z₁ + Z₂)}
    (hx : ∀ j i, lab j = some i → ‖x j - sites2 R i‖ ≤ b) :
    coulOn (pairY Y₁ Y₂ R) Finset.univ x = coulOn Y₁ (grp lab (some 0)) x
      + coulOn (shiftY R Y₂) (grp lab (some 1)) x + cutInt Y₁ Y₂ b R lab x := by
  have hmem : ∀ j o, j ∈ grp lab o ↔ lab j = o := fun j o => by simp [grp]
  have hS : Disjoint (grp lab (some 0)) (grp lab (some 1)) := by
    refine Finset.disjoint_left.2 fun j h1 h2 => ?_
    rw [hmem] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hU : (Finset.univ : Finset (Fin (Z₁ + Z₂))) = grp lab (some 0) ∪ grp lab (some 1) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, hmem, true_iff]
    have h0 : j ∉ grp lab none := by rw [hlab.grp_none]; exact Finset.notMem_empty j
    rw [hmem] at h0
    match h : lab j with
    | none => exact absurd h h0
    | some 0 => exact Or.inl rfl
    | some 1 => exact Or.inr rfl
  have hc : cutInt Y₁ Y₂ b R lab x
      = inter Y₁ (shiftY R Y₂) (grp lab (some 0)) (grp lab (some 1)) x := by
    refine ite_eq_left ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have h := hx j 0 ((hmem _ _).1 hj)
      simpa [sites2] using h
    · have h := hx j 1 ((hmem _ _).1 hj)
      simpa [sites2] using h
  rw [hc, hU, pairY, coulOn_union hY hS]

end D69N.C4
