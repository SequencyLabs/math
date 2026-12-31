import Results.Wall.Dense.Smooth

/-! Package A49: countably many tests are dense. -/

set_option autoImplicit false

open MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ComplexConjugate ENNReal
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin)

noncomputable section

namespace Results.Wall.DenseAux

/-- Sixteen orthonormal orbitals in the window. -/
theorem exists_sixteen {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F G : Fin 8 → Orbital, Orthonormal ℂ (Sum.elim F G) ∧ (∀ i, SuppIn (win ρ 0) (F i)) ∧
      ∀ i, SuppIn (win ρ 0) (G i) := by
  set d : E3 := EuclideanSpace.single 0 (1 : ℝ) with hd
  have hdn : ‖d‖ = 1 := by rw [hd, PiLp.norm_single, norm_one]
  set c : Fin 8 ⊕ Fin 8 → E3 := fun a => (((finSumFinEquiv a).val : ℝ) * (ρ / 5)) • d with hc
  set B : Fin 8 ⊕ Fin 8 → Set E3 := fun a => Metric.ball (c a) (ρ / 10) with hB
  have hfin : ∀ a, volume (B a) ≠ (⊤ : ℝ≥0∞) := fun a => measure_ball_lt_top.ne
  set v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ) with hv
  set ψ : Fin 8 ⊕ Fin 8 → Orbital :=
    fun a => indicatorConstLp 2 (measurableSet_ball (x := c a) (ε := ρ / 10)) (hfin a) v with hψ
  have hψ0 : ∀ a, ψ a ≠ 0 := by
    intro a h
    have h1 : ‖ψ a‖ = ‖v‖ * volume.real (B a) ^ (1 / (2 : ℝ≥0∞).toReal) :=
      norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top
    rw [h, norm_zero, hv, PiLp.norm_single, norm_one, one_mul] at h1
    have h2 : 0 < volume.real (B a) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by positivity)).ne' (hfin a)
    exact (Real.rpow_pos_of_pos h2 _).ne h1
  set e : Fin 8 ⊕ Fin 8 → Orbital := fun a => ((‖ψ a‖ : ℂ)⁻¹) • ψ a with he
  have hsupp : ∀ a, SuppIn (B a) (e a) := by
    intro a
    have h1 := indicatorConstLp_coeFn (p := 2) (hs := measurableSet_ball (x := c a) (ε := ρ / 10))
      (hμs := hfin a) (c := v)
    filter_upwards [h1, Lp.coeFn_smul ((‖ψ a‖ : ℂ)⁻¹) (ψ a)] with x e1 e2 hx
    change ((((‖ψ a‖ : ℂ)⁻¹) • ψ a : Orbital) : E3 → EuclideanSpace ℂ (Fin 2)) x = 0
    rw [e2, Pi.smul_apply]
    change ((‖ψ a‖ : ℂ)⁻¹) • (ψ a : E3 → EuclideanSpace ℂ (Fin 2)) x = 0
    rw [hψ]
    dsimp only
    rw [e1, Set.indicator_of_notMem hx, smul_zero]
  have hdisj : ∀ a b, a ≠ b → B b ⊆ (B a)ᶜ := by
    intro a b hab y hy hy'
    have h1 : ρ / 5 ≤ dist (c a) (c b) := by
      have hne : (finSumFinEquiv a).val ≠ (finSumFinEquiv b).val :=
        fun h => hab (finSumFinEquiv.injective (Fin.ext h))
      have h2 : (1 : ℝ) ≤ |((finSumFinEquiv a).val : ℝ) - ((finSumFinEquiv b).val : ℝ)| := by
        have h3 : (1 : ℤ) ≤ |((finSumFinEquiv a).val : ℤ) - ((finSumFinEquiv b).val : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
        exact_mod_cast h3
      rw [dist_eq_norm, hc]
      dsimp only
      rw [← sub_smul, norm_smul, hdn, mul_one, ← sub_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (show 0 < ρ / 5 by positivity)]
      exact le_mul_of_one_le_left (by positivity) h2
    rw [hB] at hy hy'
    simp only [Metric.mem_ball] at hy hy'
    have h4 := dist_triangle_left (c a) (c b) y
    linarith
  have horth : Orthonormal ℂ e := by
    refine ⟨fun a => norm_smul_inv_norm (hψ0 a), fun a b hab => ?_⟩
    refine FiltersAux.inner_of_suppIn (U := B b) (f := e a) (u := e b) ?_ (hsupp b)
    filter_upwards [hsupp a] with x hx hxb
    refine hx fun hxa => ?_
    exact hxb fun h => hdisj a b hab h hxa
  have hwin : ∀ a, SuppIn (win ρ 0) (e a) := by
    intro a
    have h1 : B a ⊆ win ρ 0 := by
      intro y hy
      rw [hB] at hy
      simp only [Metric.mem_ball] at hy
      have h2 : ‖c a‖ ≤ 3 * ρ := by
        have h3 : ((finSumFinEquiv a).val : ℝ) ≤ 15 := by
          exact_mod_cast Nat.le_of_lt_succ (finSumFinEquiv a).isLt
        rw [hc]
        dsimp only
        rw [norm_smul, hdn, mul_one, Real.norm_of_nonneg (by positivity)]
        have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ρ / 5 by positivity)
        linarith
      rw [win, Metric.mem_ball]
      have h5 := dist_triangle y (c a) 0
      rw [dist_zero_right (c a)] at h5
      linarith
    filter_upwards [hsupp a] with x hx hxw
    exact hx fun h => hxw (h1 h)
  refine ⟨fun i => e (.inl i), fun i => e (.inr i), ?_, fun i => hwin _, fun i => hwin _⟩
  have h : Sum.elim (fun i => e (.inl i)) (fun i => e (.inr i)) = e := by
    funext a
    rcases a with a | a <;> rfl
  rw [h]
  exact horth

/-- An orthonormal system of smooth orbitals close to a given system. -/
theorem exists_near {ρ : ℝ} (F G : Fin 8 → Orbital) (hFG : Orthonormal ℂ (Sum.elim F G))
    (hF : ∀ i, SuppIn (win ρ 0) (F i)) (hG : ∀ i, SuppIn (win ρ 0) (G i)) {m : ℕ}
    (v : Fin m → Orbital) (hv : ∀ i, SuppIn (win ρ 0) (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m' : ℕ) (u : (Fin 8 ⊕ Fin 8) ⊕ Fin m' → Orbital), Orthonormal ℂ u ∧
      (∀ s, SmoothIn (win ρ 0) (u s)) ∧ (∀ i, ‖u (.inl (.inl i)) - F i‖ ≤ ε) ∧
      (∀ i, ‖u (.inl (.inr i)) - G i‖ ≤ ε) ∧
      ∀ i, ∃ v' ∈ Submodule.span ℂ (Set.range u), ‖v i - v'‖ ≤ ε := by
  set S := smoothSub (win ρ 0) with hS
  have happ : ∀ φ : Orbital, SuppIn (win ρ 0) φ →
      ∃ x : ℕ → Orbital, (∀ k, x k ∈ S) ∧ Tendsto x atTop (𝓝 φ) := by
    intro φ hφ
    have h : φ ∈ closure (S : Set Orbital) := by
      rw [← Submodule.topologicalClosure_coe]
      exact mem_closure_smooth Metric.isOpen_ball hφ
    exact mem_closure_iff_seq_limit.1 h
  have hFGs : ∀ a, SuppIn (win ρ 0) (Sum.elim F G a) := by
    rintro (a | a)
    exacts [hF a, hG a]
  choose x hxS hx using fun a => happ _ (hFGs a)
  choose y hyS hy using fun i => happ _ (hv i)
  set w : ℕ → Fin (8 + 8) → Orbital := fun k i => x (finSumFinEquiv.symm i) k with hwdef
  set u₀ : Fin (8 + 8) → Orbital := fun i => Sum.elim F G (finSumFinEquiv.symm i) with hu₀def
  have hu₀ : Orthonormal ℂ u₀ := hFG.comp _ finSumFinEquiv.symm.injective
  have hgs := tendsto_gramSchmidtNormed hu₀ (w := w) (fun i => hx _)
  have hne : ∀ᶠ k in atTop, ∀ i, gramSchmidtNormed ℂ (w k) i ≠ 0 := by
    refine eventually_all.2 fun i => ?_
    have h := (hgs i).norm
    rw [hu₀.1 i] at h
    filter_upwards [h.eventually_ne one_ne_zero] with k hk h0
    exact hk (by rw [h0, norm_zero])
  have hnear : ∀ᶠ k in atTop, ∀ i, ‖gramSchmidtNormed ℂ (w k) i - u₀ i‖ ≤ ε := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(Metric.tendsto_nhds.1 (hgs i)) ε hε] with k hk
    rw [dist_eq_norm] at hk
    exact hk.le
  have hvnear : ∀ᶠ k in atTop, ∀ i, ‖v i - y i k‖ ≤ ε := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(Metric.tendsto_nhds.1 (hy i)) ε hε] with k hk
    rw [dist_eq_norm, norm_sub_rev] at hk
    exact hk.le
  obtain ⟨k, hk1, hk2, hk3⟩ := (hne.and (hnear.and hvnear)).exists
  set fg : Fin 8 ⊕ Fin 8 → Orbital :=
    fun a => gramSchmidtNormed ℂ (w k) (finSumFinEquiv a) with hfgdef
  have hfg : Orthonormal ℂ fg := by
    have h := gramSchmidtNormed_orthonormal' (𝕜 := ℂ) (w k)
    exact h.comp (fun a => ⟨finSumFinEquiv a, hk1 _⟩) fun a b hab =>
      finSumFinEquiv.injective (congrArg Subtype.val hab)
  have hfgS : ∀ a, fg a ∈ S := by
    intro a
    have h1 : Submodule.span ℂ (w k '' Set.Iic (finSumFinEquiv a)) ≤ S := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, -, rfl⟩
      exact hxS _ k
    exact S.smul_mem _ (h1 (gramSchmidt_mem_span ℂ (w k) le_rfl))
  set A : Submodule ℂ Orbital := Submodule.span ℂ (Set.range fg) with hA
  set V : Submodule ℂ Orbital :=
    Submodule.span ℂ (Set.range fg ∪ Set.range fun i => y i k) with hV
  have hAV : A ≤ V := Submodule.span_mono Set.subset_union_left
  have hVS : V ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    exacts [hfgS a, hyS i k]
  have : FiniteDimensional ℂ A := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
  set W : Submodule ℂ Orbital := Aᗮ ⊓ V with hW
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_inf_right _ _
  set b := stdOrthonormalBasis ℂ W with hb
  set h : Fin (Module.finrank ℂ W) → Orbital := fun j => (b j : Orbital) with hh
  have hhW : ∀ j, h j ∈ W := fun j => (b j).2
  have hho : Orthonormal ℂ h := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hfgA : ∀ a, fg a ∈ A := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hspanh : Submodule.span ℂ (Set.range h) = W := by
    have h1 : Set.range h = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    have h2 : Submodule.span ℂ (Set.range b) = ⊤ := by
      rw [← b.coe_toBasis]
      exact b.toBasis.span_eq
    rw [h1, Submodule.span_image, h2, Submodule.map_subtype_top]
  have hspan : Submodule.span ℂ (Set.range (Sum.elim fg h)) = V := by
    rw [Set.Sum.elim_range, Submodule.span_union, hspanh]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hAV
  refine ⟨Module.finrank ℂ W, Sum.elim fg h, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · constructor
    · rintro (a | a)
      exacts [hfg.1 a, hho.1 a]
    · rintro (a | a) (c | c) hac
      · exact hfg.2 fun e => hac (congrArg _ e)
      · exact Submodule.inner_right_of_mem_orthogonal (hfgA a) (hhW c).1
      · exact Submodule.inner_left_of_mem_orthogonal (hfgA c) (hhW a).1
      · exact hho.2 fun e => hac (congrArg _ e)
  · rintro (a | a)
    exacts [hfgS a, hVS (hhW a).2]
  · have h1 := hk2 (finSumFinEquiv (.inl i))
    simp only [hu₀def, Equiv.symm_apply_apply, Sum.elim_inl] at h1
    exact h1
  · have h1 := hk2 (finSumFinEquiv (.inr i))
    simp only [hu₀def, Equiv.symm_apply_apply, Sum.elim_inr] at h1
    exact h1
  · refine ⟨y i k, ?_, hk3 i⟩
    rw [hspan]
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

/-- The systems of modes of a test with `m` further modes. -/
def modeSet (ρ : ℝ) (m : ℕ) : Set ((Fin 8 ⊕ Fin 8) ⊕ Fin m → Orbital) :=
  {u | Orthonormal ℂ u ∧ ∀ s, SmoothIn (win ρ 0) (u s)}

/-- The test with the given modes. -/
def mkTest {ρ : ℝ} {m : ℕ} (u : modeSet ρ m) : Test ρ where
  f i := u.1 (.inl (.inl i))
  g i := u.1 (.inl (.inr i))
  m := m
  h i := u.1 (.inr i)
  orth := by
    have h : Sum.elim (Sum.elim (fun i => u.1 (.inl (.inl i))) fun i => u.1 (.inl (.inr i)))
        (fun i => u.1 (.inr i)) = u.1 := by
      funext a
      rcases a with (a | a) | a <;> rfl
    rw [h]
    exact u.2.1
  smooth := by
    rintro ((a | a) | a)
    exacts [u.2.2 _, u.2.2 _, u.2.2 _]

/-- The modes of `mkTest`. -/
theorem elim_mkTest {ρ : ℝ} {m : ℕ} (u : modeSet ρ m) :
    Sum.elim (Sum.elim (mkTest u).f (mkTest u).g) (mkTest u).h = u.1 := by
  funext a
  rcases a with (a | a) | a <;> rfl

/-- There is a dense sequence of tests. -/
theorem exists_dense {ρ : ℝ} (hρ : 0 < ρ) : ∃ T : ℕ → Test ρ, DenseTests T := by
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  have hsep : ∀ m, ∃ s : Set (modeSet ρ m), s.Countable ∧ Dense s :=
    fun m => TopologicalSpace.exists_countable_dense _
  choose s hsc hsd using hsep
  have : ∀ m, Countable (s m) := fun m => (hsc m).to_subtype
  have : Nonempty (Σ m, s m) := by
    obtain ⟨F, G, hFG, hF, hG⟩ := exists_sixteen hρ
    obtain ⟨m, u, hu, hus, -⟩ := exists_near F G hFG hF hG (m := 0) (fun i => i.elim0)
      (fun i => i.elim0) one_pos
    have : Nonempty (modeSet ρ m) := ⟨⟨u, hu, hus⟩⟩
    obtain ⟨d, hd⟩ := (hsd m).nonempty
    exact ⟨⟨m, d, hd⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ m, s m)
  refine ⟨fun n => mkTest (e n).2.1, fun F G hFG hF hG m v hv ε hε => ?_⟩
  obtain ⟨m', u, hu, hus, huF, huG, huv⟩ := exists_near F G hFG hF hG v hv (half_pos hε)
  choose v' hv' hvv' using huv
  have hc : ∀ i, ∃ c : (Fin 8 ⊕ Fin 8) ⊕ Fin m' → ℂ, ∑ a, c a • u a = v' i :=
    fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hv' i)
  choose c hc using hc
  set u₀ : modeSet ρ m' := ⟨u, hu, hus⟩ with hu₀
  set O : Set (modeSet ρ m') := (⋂ a, {z | ‖z.1 a - u a‖ < ε / 2})
    ∩ ⋂ i, {z | ‖(∑ a, c i a • z.1 a) - v' i‖ < ε / 2} with hO
  have hcont : ∀ a, Continuous fun z : modeSet ρ m' => z.1 a :=
    fun a => (continuous_apply a).comp continuous_subtypeVal
  have hOo : IsOpen O := by
    refine (isOpen_iInter_of_finite fun a => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
    · exact isOpen_lt ((hcont a).sub continuous_const).norm continuous_const
    · exact isOpen_lt ((continuous_finsetSum _ fun a _ => (hcont a).const_smul (c i a)).sub
        continuous_const).norm continuous_const
  have hu₀O : u₀ ∈ O := by
    refine ⟨Set.mem_iInter.2 fun a => ?_, Set.mem_iInter.2 fun i => ?_⟩
    · change ‖u a - u a‖ < ε / 2
      rw [sub_self, norm_zero]
      exact half_pos hε
    · change ‖(∑ a, c i a • u a) - v' i‖ < ε / 2
      rw [hc i, sub_self, norm_zero]
      exact half_pos hε
  obtain ⟨d, hds, hdO⟩ := (hsd m').exists_mem_open hOo ⟨u₀, hu₀O⟩
  obtain ⟨n, hn⟩ := he ⟨m', d, hds⟩
  have hd1 : ∀ a, ‖d.1 a - u a‖ < ε / 2 := Set.mem_iInter.1 hdO.1
  have hd2 : ∀ i, ‖(∑ a, c i a • d.1 a) - v' i‖ < ε / 2 := Set.mem_iInter.1 hdO.2
  refine ⟨n, ?_⟩
  change (∀ i, ‖(mkTest (e n).2.1).f i - F i‖ ≤ ε) ∧ (∀ i, ‖(mkTest (e n).2.1).g i - G i‖ ≤ ε)
    ∧ ∀ i, ∃ v'' ∈ Submodule.span ℂ (Set.range (Sum.elim (Sum.elim (mkTest (e n).2.1).f
      (mkTest (e n).2.1).g) (mkTest (e n).2.1).h)), ‖v i - v''‖ ≤ ε
  rw [hn]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (d.1 (.inl (.inl i))) (u (.inl (.inl i))) (F i)
    change ‖d.1 (.inl (.inl i)) - F i‖ ≤ ε
    linarith [hd1 (.inl (.inl i)), huF i]
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (d.1 (.inl (.inr i))) (u (.inl (.inr i))) (G i)
    change ‖d.1 (.inl (.inr i)) - G i‖ ≤ ε
    linarith [hd1 (.inl (.inr i)), huG i]
  · refine ⟨∑ a, c i a • d.1 a, ?_, ?_⟩
    · rw [elim_mkTest]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (v i) (v' i) (∑ a, c i a • d.1 a)
      rw [norm_sub_rev (v' i)] at h1
      linarith [hd2 i, hvv' i]

end Results.Wall.DenseAux
