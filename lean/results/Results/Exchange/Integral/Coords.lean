import D69N.Route.Newton
import Results.Exchange.Imports

/-! Changes of variables for package B22: two electrons split off, then coordinates
`(s, w, ν₁, ν₂)` around the segment between the two nuclei. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory D69N

namespace Results.Exchange.Integral

/-- The transverse plane. -/
abbrev V2 : Type := EuclideanSpace ℝ (Fin 2)

/-- `(s, w), (ν₁, ν₂)`. -/
abbrev Uc : Type := (ℝ × ℝ) × (V2 × V2)

/-- Two electrons are integrated together, the others one by one. -/
theorem split_two {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (F : E3 → E3 → ℝ) (g : Fin n → E3 → ℝ)
    {κ : ℝ} (hg : ∀ i, ∫ y, g i y = κ) :
    ∫ x : Pos n, F (x p) (x q) * ∏ i ∈ (Finset.univ.erase p).erase q, g i (x i)
      = (∫ z : E3 × E3, F z.1 z.2) * κ ^ (n - 2) := by
  classical
  set P : Fin n → Prop := fun i => i = p ∨ i = q with hP
  have h1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => E3) P)
  have hp : P p := Or.inl rfl
  have hq : P q := Or.inr rfl
  set G : ({i // P i} → E3) → ℝ := fun y => F (y ⟨p, hp⟩) (y ⟨q, hq⟩) with hG
  set K : ({i // ¬ P i} → E3) → ℝ := fun z => ∏ j : {i // ¬ P i}, g j.1 (z j) with hK
  have hmem : ∀ i : Fin n, i ∈ (Finset.univ.erase p).erase q ↔ ¬ P i := by
    intro i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, hP, not_or]
    exact and_comm
  have e1 : ∀ x : Pos n, F (x p) (x q) * ∏ i ∈ (Finset.univ.erase p).erase q, g i (x i)
      = (fun w => G w.1 * K w.2)
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => E3) P x) := by
    intro x
    change _ = F (x p) (x q) * ∏ j : {i // ¬ P i}, g j.1 (x j.1)
    rw [Finset.prod_subtype ((Finset.univ.erase p).erase q) hmem (fun i => g i (x i))]
  have e2 : ∫ z, K z = κ ^ (n - 2) := by
    rw [hK, integral_fintype_prod_volume_eq_prod (fun j : {i // ¬ P i} => g j.1),
      Finset.prod_congr rfl (fun j _ => hg j.1), Finset.prod_const]
    congr 1
    rw [Finset.card_univ, Fintype.card_of_subtype _ hmem,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have e3 : ∫ y, G y = ∫ z : E3 × E3, F z.1 z.2 := by
    have hb : Function.Bijective (fun k : Fin 2 =>
        (if k = 0 then ⟨p, hp⟩ else ⟨q, hq⟩ : {i // P i})) := by
      constructor
      · intro k l h
        fin_cases k <;> fin_cases l <;> simp [hpq, hpq.symm] at h ⊢
      · rintro ⟨i, rfl | rfl⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    set e := Equiv.ofBijective _ hb with he
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : {i // P i} => E3) e
    have h3 := volume_preserving_piFinTwo (fun _ : Fin 2 => E3)
    rw [← h2.integral_comp' G, ← h3.integral_comp' (fun z : E3 × E3 => F z.1 z.2)]
    congr 1
    funext y
    have h4 : ∀ k, (MeasurableEquiv.piCongrLeft (fun _ : {i // P i} => E3) e) y (e k) = y k :=
      fun k => MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => E3) y k
    have h5 : e 0 = ⟨p, hp⟩ := by simp [he]
    have h6 : e 1 = ⟨q, hq⟩ := by simp [he]
    rw [hG]
    dsimp only
    rw [← h5, ← h6, h4, h4]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall e1), h1.integral_comp'
    (fun w => G w.1 * K w.2), Measure.volume_eq_prod, integral_prod_mul, e2, e3]

/-- A point of `ℝ³` from its axial and transverse coordinates. -/
def emb (l : ℝ) (ρ : V2) : E3 := K8.split.symm (l, ρ)

/-- The first coordinate of `emb`. -/
theorem emb_fst (l : ℝ) (ρ : V2) : emb l ρ 0 = l := by
  rw [← K8.split_fst, emb, MeasurableEquiv.apply_symm_apply]

/-- The norm of `emb`. -/
theorem norm_emb (l : ℝ) (ρ : V2) : ‖emb l ρ‖ = √(l ^ 2 + ‖ρ‖ ^ 2) := by
  have h := K8.norm_sq_eq_split (emb l ρ)
  rw [emb, MeasurableEquiv.apply_symm_apply] at h
  rw [emb, ← h, Real.sqrt_sq (norm_nonneg _)]

/-- `emb` is affine in the usual sense: differences. -/
theorem emb_sub (l l' : ℝ) (ρ ρ' : V2) : emb l ρ - emb l' ρ' = emb (l - l') (ρ - ρ') := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- `emb` of a multiple of the first axis. -/
theorem smul_axis (a : ℝ) : a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = emb a 0 := by
  apply PiLp.ext
  intro i
  have h0 : emb a 0 0 = a := emb_fst a 0
  have h1 : emb a 0 1 = 0 := rfl
  have h2 : emb a 0 2 = 0 := rfl
  fin_cases i <;> simp [h0, h1, h2]

/-- `emb` is continuous. -/
theorem continuous_emb : Continuous fun z : ℝ × V2 => emb z.1 z.2 := by
  have : ∀ i : Fin 3, Continuous fun z : ℝ × V2 => emb z.1 z.2 i := by
    intro i
    fin_cases i
    · have : (fun z : ℝ × V2 => emb z.1 z.2 0) = fun z => z.1 := funext fun z => emb_fst _ _
      exact this ▸ continuous_fst
    · exact (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_snd
    · exact (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_snd
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi this)

/-- The two positions, relative to the first nucleus and with the axis as first coordinate. -/
def y1 (a : ℝ) (u : Uc) : E3 := emb (a * u.1.2 - u.1.1 / 2) (√a • u.2.1)
/-- See `y1`. -/
def y2 (a : ℝ) (u : Uc) : E3 := emb (a * u.1.2 + u.1.1 / 2) (√a • u.2.2)

/-- The shear `(s, z) ↦ (z - s/2, z + s/2)` preserves the area. -/
theorem measurePreserving_shear :
    MeasurePreserving (fun z : ℝ × ℝ => (z.2 - z.1 / 2, z.2 + z.1 / 2)) volume volume := by
  have h1 : MeasurePreserving (fun z : ℝ × ℝ => (z.1, -(z.1 / 2) + z.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun s z => -(s / 2) + z) (by fun_prop)
      (Filter.Eventually.of_forall fun s => (measurePreserving_add_left volume _).map_eq)
  have h2 : MeasurePreserving Prod.swap (volume.prod volume : Measure (ℝ × ℝ))
      (volume.prod volume) := Measure.measurePreserving_swap
  have h3 : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.1 + z.2))
      (volume.prod volume) (volume.prod volume) := measurePreserving_prod_add volume volume
  have h := h3.comp (h2.comp h1)
  have e : (fun z : ℝ × ℝ => (z.2 - z.1 / 2, z.2 + z.1 / 2))
      = (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) ∘ Prod.swap ∘ fun z => (z.1, -(z.1 / 2) + z.2) := by
    funext z
    simp only [Function.comp, Prod.swap, Prod.mk.injEq]
    constructor <;> ring
  rw [e, Measure.volume_eq_prod]
  exact h

/-- `((a, b), (c, d)) ↦ ((a, c), (b, d))` preserves volume. -/
theorem measurePreserving_interchange {α β γ δ : Type*} [MeasureSpace α] [MeasureSpace β]
    [MeasureSpace γ] [MeasureSpace δ] [SigmaFinite (volume : Measure α)]
    [SigmaFinite (volume : Measure β)] [SigmaFinite (volume : Measure γ)]
    [SigmaFinite (volume : Measure δ)] :
    MeasurePreserving (fun z : (α × β) × (γ × δ) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      volume volume := by
  have a1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × (γ × δ) ≃ᵐ α × β × γ × δ)
      volume volume := volume_preserving_prodAssoc
  have a2 : MeasurePreserving (Prod.map (id : α → α)
      (MeasurableEquiv.prodAssoc.symm : β × γ × δ ≃ᵐ (β × γ) × δ)) volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_prodAssoc.symm _)
  have a3 : MeasurePreserving (Prod.map (id : α → α)
      (Prod.map (Prod.swap : β × γ → γ × β) (id : δ → δ))) volume volume :=
    (MeasurePreserving.id volume).prod
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))
  have a4 : MeasurePreserving (Prod.map (id : α → α)
      (MeasurableEquiv.prodAssoc : (γ × β) × δ ≃ᵐ γ × β × δ)) volume volume :=
    (MeasurePreserving.id volume).prod volume_preserving_prodAssoc
  have a5 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : α × γ × β × δ ≃ᵐ (α × γ) × β × δ) volume volume :=
    volume_preserving_prodAssoc.symm _
  exact a5.comp (a4.comp (a3.comp (a2.comp a1)))

/-- The change of variables `z = c + R (y₁, y₂)` with `y = (l, ρ)`, `l = a w ∓ s/2`,
`ρ = √a ν`. -/
theorem change (F : E3 × E3 → ℝ) (c : E3) (R : E3 ≃ₗᵢ[ℝ] E3) {a : ℝ} (ha : 0 < a) :
    ∫ z, F z = a ^ 3 * ∫ u : Uc, F (c + R (y1 a u), c + R (y2 a u)) := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  -- scaling
  let S : Uc ≃ᵐ Uc := MeasurableEquiv.prodCongr
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv)
    (MeasurableEquiv.prodCongr (Homeomorph.smulOfNeZero (√a) hsa.ne').toMeasurableEquiv
      (Homeomorph.smulOfNeZero (√a) hsa.ne').toMeasurableEquiv)
  let L : Uc →ₗ[ℝ] Uc := (LinearMap.id.prodMap (a • LinearMap.id)).prodMap
    ((√a • LinearMap.id).prodMap (√a • LinearMap.id))
  have hdet : LinearMap.det L = a ^ 3 := by
    simp only [L, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
      Module.finrank_self, finrank_euclideanSpace_fin, pow_one, mul_one, one_mul,
      Real.sq_sqrt ha.le]
    ring
  have i1 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have i2 : (volume : Measure (V2 × V2)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure Uc).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact @Measure.prod.instIsAddHaarMeasure _ _ _ _ _ _ _ _ volume volume i1 i2 _ _ _
  have hS : Measure.map S volume = ENNReal.ofReal |(a ^ 3)⁻¹| • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Uc) (f := L)
      (by rw [hdet]; positivity)
    rw [hdet] at h
    exact h
  have hscale : ∀ G : Uc → ℝ, ∫ u, G u = a ^ 3 * ∫ u, G (S u) := by
    intro G
    have h1 := integral_map_equiv (μ := volume) S G
    rw [hS, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (by positivity), smul_eq_mul] at h1
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  -- the measure preserving part
  have hA : MeasurePreserving (fun z : E3 × E3 => (c + R z.1, c + R z.2)) volume volume :=
    ((measurePreserving_add_left volume c).comp R.measurePreserving).prod
      ((measurePreserving_add_left volume c).comp R.measurePreserving)
  have hB : MeasurePreserving (Prod.map K8.split.symm K8.split.symm) volume volume :=
    (K8.measurePreserving_split.symm K8.split).prod (K8.measurePreserving_split.symm K8.split)
  have hC := measurePreserving_interchange (α := ℝ) (β := ℝ) (γ := V2) (δ := V2)
  have hD : MeasurePreserving (Prod.map (fun z : ℝ × ℝ => (z.2 - z.1 / 2, z.2 + z.1 / 2))
      (id : V2 × V2 → V2 × V2)) volume volume :=
    measurePreserving_shear.prod (MeasurePreserving.id volume)
  have hT := hA.comp (hB.comp (hC.comp hD))
  have hemb : MeasurableEmbedding ((fun z : E3 × E3 => (c + R z.1, c + R z.2)) ∘
      Prod.map K8.split.symm K8.split.symm ∘
      (fun z : (ℝ × ℝ) × (V2 × V2) => ((z.1.1, z.2.1), (z.1.2, z.2.2))) ∘
      Prod.map (fun z : ℝ × ℝ => (z.2 - z.1 / 2, z.2 + z.1 / 2)) (id : V2 × V2 → V2 × V2)) := by
    refine Measurable.measurableEmbedding hT.measurable ?_
    have hR : Function.Injective fun w : E3 => c + R w :=
      fun w w' h => R.injective (add_left_cancel h)
    refine (hR.prodMap hR).comp ((K8.split.symm.injective.prodMap K8.split.symm.injective).comp
      (Function.Injective.comp ?_ (Function.Injective.prodMap ?_ Function.injective_id)))
    · intro z w h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)
    · intro z w h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact Prod.ext (by linarith) (by linarith)
  rw [← hT.integral_comp hemb F, hscale]
  rfl

end Results.Exchange.Integral
