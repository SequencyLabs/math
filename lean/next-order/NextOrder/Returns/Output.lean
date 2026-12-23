module

public import NextOrder.Returns.Main
public import NextOrder.Returns.OrbitSum
public import NextOrder.Stub.A1
public import NextOrder.Stub.C1
public import NextOrder.Stub.K1
public import NextOrder.Stub.O1
public import NextOrder.Stub.O3
public import NextOrder.Stub.R3

/-!
# The density theorem in the form that the assembly uses (node OUT of RETURNS)

`Ret.density_input`: for a periodic potential `W`, periodic smooth `V` and a band limited `f`, the
density `h^{d-1} dens f` is bounded, it converges to `f^(0) n₀ + D⁰_h` in `L²` of the cell, and
`h^d ∇ dens f` converges to `0` in `L²` of the cell (the structure `DensityInput`).

**Proof.**  Let `w = f^`.  Then `h^{d-1} dens f = Re Dh[χ,χ]` (`Ret.dens_eq`), and
`Re Dlim[χ,χ] = f^(0) n₀ + D⁰_h` (`Ret.Dlim_re`), because `χ = 1` on the energy surface.  By
`Ret.density_main` the difference is bounded and converges to `0` almost everywhere, hence in `L²`
of a set of finite measure (`Ret.tendsto_eLpNorm_zero`).  For the gradient,
`h ∂_j Dh[χ,χ] = i (Dh[χ_j,χ] - Dh[χ,χ_j])` with `χ_j(p) = p_j χ(p)` (`Ret.fderiv_Dh`), and the
limits `Dlim[χ_j,χ]`, `Dlim[χ,χ_j]` are equal.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ} {W V : Pos d → ℝ}

namespace Ret

/-! ### The cut-off function -/

theorem χS_apply {B : ℝ} (C : Cut d B) (p : Pos d) : C.χS p = (C.χ p : ℂ) :=
  Kinetic.toTest_apply C.χ_smooth C.χ_compact p

theorem hasCompactSupport_χS {B : ℝ} (C : Cut d B) :
    HasCompactSupport (C.χS : Pos d → ℂ) := by
  have : (C.χS : Pos d → ℂ) = fun p => (C.χ p : ℂ) := funext (χS_apply C)
  rw [this]; exact C.χ_compact.comp_left Complex.ofReal_zero

theorem hasCompactSupport_mulp (j : Fin d) {f : 𝓢(Pos d, ℂ)}
    (hf : HasCompactSupport (f : Pos d → ℂ)) : HasCompactSupport (mulp j f : Pos d → ℂ) := by
  have : (mulp j f : Pos d → ℂ) = fun p => (p j : ℂ) * f p := funext (Op.Point.mulp_apply j f)
  rw [this]; exact hf.mul_left

/-! ### Real parts -/

/-- The density is the real part of `Dh`. -/
theorem dens_eq {B : ℝ} (C : Cut d B) {f : ℝ → ℝ} (hf : Band f) (h : ℝ) (x : Pos d) :
    h ^ (d - 1) * dens h C.m (fun x => W x + h * V x) C.χS f x =
      (Dh C.m W V C.χS C.χS (hatR f) h x).re := by
  rw [dens, Op.inner_fcal_band hf (Op.isSelfAdjoint_hamh _ _ _), Dh, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  rfl

/-- The real part of the limit is `f^(0) n₀ + D⁰`. -/
theorem Dlim_re {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {f : ℝ → ℝ} (hf : Band f) {h : ℝ}
    (hh : 0 < h) {x : Pos d} (hms : AEStronglyMeasurable
      (fun ζ : Sph d => orbSum W V (hatR f) h (shellPoint W (x, ζ))) (sphMeas d)) :
    (Dlim W V C.χS C.χS (hatR f) h x).re =
      (hatR f 0).re * levelDensity W x + D0 W f h V x := by
  have hK : ∀ ζ : Sph d, C.χ (√(W x) • (ζ : Pos d)) = 1 := fun ζ => C.χ_eq _ (by
    have hζ : ‖(ζ : Pos d)‖ = 1 := by simp
    rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨C.K_pos.le, ?_⟩
    linarith [hW.upper x, C.gap])
  obtain ⟨A, hA⟩ := orbSum_bdd hW hf.contDiff_hatR hf.compact
  have hi : Integrable (fun ζ : Sph d => orbSum W V (hatR f) h (shellPoint W (x, ζ)))
      (sphMeas d) := (integrable_const A).mono' hms (.of_forall fun ζ => hA _ _)
  have hre : ∀ z, (orbSum W V (hatR f) h z).re =
      (hatR f 0).re + (closedPts W).indicator (ksum W f h V) z := fun z => by
    by_cases hz : z ∈ closedPts W
    · rw [indicator_of_mem hz, orbSum_re hW.isPotential f hh hz]
    · rw [indicator_of_notMem hz, orbSum]; simp [hz]
  have hi2 : Integrable (fun ζ : Sph d => (closedPts W).indicator (ksum W f h V)
      (shellPoint W (x, ζ))) (sphMeas d) := by
    refine (hi.re.sub (integrable_const (hatR f 0).re)).congr (.of_forall fun ζ => ?_)
    have := hre (shellPoint W (x, ζ))
    simp only [Pi.sub_apply, RCLike.re_to_complex]
    linarith
  have e1 : ∀ ζ : Sph d, conj (C.χS (√(W x) • (ζ : Pos d))) * C.χS (√(W x) • (ζ : Pos d)) *
      orbSum W V (hatR f) h (shellPoint W (x, ζ)) =
        orbSum W V (hatR f) h (shellPoint W (x, ζ)) := fun ζ => by
    rw [χS_apply, hK]; simp
  rw [Dlim]
  simp_rw [e1]
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have e2 : (∫ ζ, orbSum W V (hatR f) h (shellPoint W (x, ζ)) ∂sphMeas d).re =
      ∫ ζ, ((hatR f 0).re + (closedPts W).indicator (ksum W f h V) (shellPoint W (x, ζ)))
        ∂sphMeas d := by
    have := integral_re hi
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    exact integral_congr_ae (.of_forall fun ζ => hre _)
  rw [e2, integral_add (integrable_const _) hi2, integral_const, D0, fibre, levelDensity, L0, cPi]
  have e3 : (sphMeas d).real univ = d * volume.real (Metric.ball (0 : Pos d) 1) := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin]
  rw [smul_eq_mul, e3]
  ring

/-! ### Two general facts -/

/-- Bounded functions that converge to `0` almost everywhere converge to `0` in `L²` of a set of
finite measure. -/
theorem tendsto_eLpNorm_zero {E : Type*} [NormedAddCommGroup E] {Q : Set (Pos d)}
    (hQ : volume Q ≠ ⊤) {g : ℝ → Pos d → E} {C : ℝ}
    (hm : ∀ h : ℝ, 0 < h → AEStronglyMeasurable (g h) volume)
    (hb : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x, ‖g h x‖ ≤ C)
    (hlim : ∀ᵐ x : Pos d, Tendsto (fun h => g h x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => eLpNorm (g h) 2 (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
  have key : Tendsto (fun h : ℝ => ∫⁻ x in Q, ‖g h x‖ₑ ^ (2 : ℝ)) (𝓝[>] 0)
      (𝓝 (∫⁻ x in Q, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun _ => ENNReal.ofReal C ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ((hm h hh).restrict.eNorm).pow_const _
    · filter_upwards [self_mem_nhdsWithin, eventually_le_one] with h hh h1
      refine .of_forall fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb h hh h1 x)
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        ENNReal.ofReal_ne_top) hQ
    · refine ae_restrict_of_ae ?_
      filter_upwards [hlim] with x hx
      have := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hx)
      simpa [Function.comp_def] using this
  simp only [lintegral_zero] at key
  have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp key
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hm h hh).restrict]
  simp

/-- The norm of a linear form is at most the sum of its coefficients. -/
theorem norm_le_sum_abs (L : Pos d →L[ℝ] ℝ) : ‖L‖ ≤ ∑ j, |L (eb j)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  have hx : x = ∑ j, x j • eb j := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, smul_eq_mul, norm_mul, mul_comm, Real.norm_eq_abs]
  gcongr
  exact PiLp.norm_apply_le x j

/-! ### The gradient -/

/-- The gradient of the density at the order `h^d`, in terms of `Dh`. -/
theorem norm_fderiv_dens_le (hd : 1 ≤ d) {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) {f : ℝ → ℝ}
    (hf : Band f) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 1 (dens h C.m (fun x => W x + h * V x) C.χS f) ∧ ∀ x,
      ‖h ^ d • fderiv ℝ (dens h C.m (fun x => W x + h * V x) C.χS f) x‖ ≤
        ∑ j, ‖Dh C.m W V (mulp j C.χS) C.χS (hatR f) h x -
          Dh C.m W V C.χS (mulp j C.χS) (hatR f) h x‖ := by
  obtain ⟨hG1, hG2⟩ := fderiv_Dh C hW C.χS hf.contDiff_hatR hf.compact hh
  have hdens : dens h C.m (fun x => W x + h * V x) C.χS f =
      fun x => (h ^ (d - 1))⁻¹ * (Dh C.m W V C.χS C.χS (hatR f) h x).re := funext fun x => by
    rw [← dens_eq C hf, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨by rw [hdens]; exact contDiff_const.mul (Complex.reCLM.contDiff.comp hG1), fun x => ?_⟩
  have hfd : HasFDerivAt (dens h C.m (fun x => W x + h * V x) C.χS f)
      ((h ^ (d - 1))⁻¹ •
        Complex.reCLM.comp (fderiv ℝ (Dh C.m W V C.χS C.χS (hatR f) h) x)) x := by
    rw [hdens]
    exact (Complex.reCLM.hasFDerivAt.comp x
      (hG1.differentiable one_ne_zero x).hasFDerivAt).const_mul _
  rw [hfd.fderiv]
  refine (norm_le_sum_abs _).trans (Finset.sum_le_sum fun j _ => ?_)
  have e : h ^ d * (h ^ (d - 1))⁻¹ = h := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul]
  rw [← mul_assoc, e, hG2 x j, ← Complex.re_ofReal_mul, ← mul_assoc]
  have e2 : (h : ℂ) * (I / h) = I := by
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  rw [e2]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]

/-- The limits for `χ_j, χ` and for `χ, χ_j` are equal. -/
theorem Dlim_mulp {B : ℝ} (C : Cut d B) (j : Fin d) (w : ℝ → ℂ) (h : ℝ) (x : Pos d) :
    Dlim W V (mulp j C.χS) C.χS w h x = Dlim W V C.χS (mulp j C.χS) w h x := by
  simp only [Dlim]
  congr 2; funext ζ
  rw [Op.Point.mulp_apply, map_mul, Complex.conj_ofReal]; ring

theorem tendsto_fderiv_dens (hd : 2 ≤ d) {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B)
    {Q : Set (Pos d)} (hQ : volume Q ≠ ⊤) {f : ℝ → ℝ} (hf : Band f) :
    Tendsto (fun h : ℝ => eLpNorm (fun x =>
      h ^ d • fderiv ℝ (dens h C.m (fun x => W x + h * V x) C.χS f) x) 2
        (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
  have hs := hf.contDiff_hatR
  have hc := hasCompactSupport_χS C
  have h1 := fun j => density_main hd C hW (mulp j C.χS) C.χS hc hs hf.compact
  have h2 := fun j => density_main hd C hW C.χS (mulp j C.χS) (hasCompactSupport_mulp j hc) hs
    hf.compact
  choose A₁ hA₁ using fun j => (h1 j).1
  choose A₂ hA₂ using fun j => (h2 j).1
  have hpt := fun h (hh : 0 < h) => norm_fderiv_dens_le (by omega) C hW hf hh
  refine tendsto_eLpNorm_zero hQ (C := ∑ j, (A₁ j + A₂ j)) (fun h hh => ?_)
    (fun h hh h1 x => ?_) ?_
  · exact (((hpt h hh).1.continuous_fderiv one_ne_zero).const_smul (h ^ d : ℝ)).aestronglyMeasurable
  · exact ((hpt h hh).2 x).trans (Finset.sum_le_sum fun j _ =>
      (norm_sub_le _ _).trans (add_le_add (hA₁ j h hh h1 x) (hA₂ j h hh h1 x)))
  · filter_upwards [ae_all_iff.2 fun j => (h1 j).2.2.2, ae_all_iff.2 fun j => (h2 j).2.2.2]
      with x hx1 hx2
    have h3 : Tendsto (fun h => ∑ j, ‖Dh C.m W V (mulp j C.χS) C.χS (hatR f) h x -
        Dh C.m W V C.χS (mulp j C.χS) (hatR f) h x‖) (𝓝[>] 0) (𝓝 (∑ _j : Fin d, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have h4 := ((hx1 j).sub (hx2 j)).norm
      rw [sub_zero, norm_zero] at h4
      refine h4.congr fun h => ?_
      rw [Dlim_mulp]; congr 1; ring
    rw [Finset.sum_const_zero] at h3
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh using (hpt h hh).2 x

/-! ### The density -/

/-- OUT, for every cell of finite measure and all potentials with bounded derivatives. -/
theorem density_input_of_pots (hd : 2 ≤ d) {v₀ B : ℝ} (C : Cut d B) (hW : Pots W V v₀ B) (g : Geom)
    (hQ : volume (g.cell d) ≠ ⊤) {f : ℝ → ℝ} (hf : Band f) : DensityInput g W C V f := by
  have hs := hf.contDiff_hatR
  obtain ⟨⟨A, hA⟩, ⟨A', hA'⟩, hD0m, hlim⟩ :=
    density_main hd C hW C.χS C.χS (hasCompactSupport_χS C) hs hf.compact
  have hDhm := fun h (hh : 0 < h) => (fderiv_Dh C hW C.χS hs hf.compact
    hh).1.continuous.aestronglyMeasurable (μ := volume)
  have hsec : ∀ᵐ x : Pos d, ∀ h : ℝ, 0 < h → (Dlim W V C.χS C.χS (hatR f) h x).re =
      (hatR f 0).re * levelDensity W x + D0 W f h V x := by
    filter_upwards [aestronglyMeasurable_section hd hW] with x hx h hh
    exact Dlim_re C hW hf hh (hx _ hs.continuous hf.compact h)
  have hn0 : Continuous (levelDensity W) := continuous_const.mul
    (hW.W_smooth.continuous.rpow_const fun x => .inl (hW.v₀_pos.trans_le (hW.lower x)).ne')
  refine ⟨⟨A, 1, one_pos, fun h hh h1 x => ?_⟩, fun h hh => ?_, ?_,
    tendsto_fderiv_dens hd C hW hQ hf⟩
  · rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ (d - 1)), ← abs_mul, dens_eq C hf]
    exact (Complex.abs_re_le_norm _).trans (hA h hh h1 x)
  · refine (((Complex.continuous_re.comp_aestronglyMeasurable (hD0m h hh)).sub
      (hn0.const_mul (hatR f 0).re).aestronglyMeasurable).congr ?_).restrict
    filter_upwards [hsec] with x hx
    rw [Pi.sub_apply, hx h hh]; ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_eLpNorm_zero hQ (C := A + A') (fun h hh => (hDhm h hh).sub (hD0m h hh))
        (fun h hh h1 x => (norm_sub_le _ _).trans (add_le_add (hA h hh h1 x) (hA' h hh x))) hlim)
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hae : ∀ᵐ x : Pos d, h ^ (d - 1) * dens h C.m (fun x => W x + h * V x) C.χS f x -
        (hatR f 0).re * levelDensity W x - D0 W f h V x =
          (Dh C.m W V C.χS C.χS (hatR f) h x - Dlim W V C.χS C.χS (hatR f) h x).re := by
      filter_upwards [hsec] with x hx
      rw [Complex.sub_re, hx h hh, dens_eq C hf]; ring
    refine eLpNorm_mono_ae (((Complex.continuous_re.comp_aestronglyMeasurable
      ((hDhm h hh).sub (hD0m h hh))).congr (hae.mono fun x hx => hx.symm)).restrict)
        (ae_restrict_of_ae ?_)
    filter_upwards [hae] with x hx
    rw [hx]; exact Complex.abs_re_le_norm _

/-- OUT.  The hand-over to ASSEMBLY: for periodic potentials `W`, `V` and band limited `f`, the
density at the order `h^{1-d}` is `f^(0) n₀ + D⁰_h` in `L²` of the cell, and its gradient is
small. -/
theorem density_input (hd : 2 ≤ d) {Λ : ℝ} (hW : Adm (.periodic Λ) W) {B : ℝ}
    (hB : ∀ x, W x ≤ B) (C : Cut d B) (hV : SmoothPer (latt Λ) V) {f : ℝ → ℝ} (hf : Band f) :
    DensityInput (.periodic Λ) W C V f := by
  obtain ⟨v₀, hp⟩ := exists_pots hW hB hV
  exact density_input_of_pots hd C hp _ (volume_cell_ne_top d Λ) hf

end Ret

end NextOrder
