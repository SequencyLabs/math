module

public import NextOrder.Fourth.Gauss.SphereIntegral

/-!
# An orthonormal basis of harmonic polynomials on the unit sphere (A3b)

On the sphere every homogeneous polynomial of degree `n` is a sum of homogeneous harmonic
polynomials of degrees at most `n`.  Induction on `n`: the map `q ↦ Δ(|x|² q)` on the homogeneous
polynomials of degree `n` is injective, because `|x|² q` equals `q` on the sphere, so that it is a
sum of harmonics of lower degree, and it is orthogonal to these if it is harmonic itself.  Hence the
map is onto, and `p - |x|² q` is harmonic for some `q`.  Polynomials are dense in `L²` of the sphere
by the theorem of Stone and Weierstrass.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology MvPolynomial
open Kinetic (Pos)

namespace NextOrder.Fourth.Gauss

namespace G11

variable {d : ℕ}

/-! ### Restriction to the sphere -/

/-- The restriction of a continuous function to the sphere, as an element of `L²`. -/
noncomputable def res (f : C(Pos d, ℝ)) :
    Lp ℝ 2 (volume : Measure (Pos d)).toSphere :=
  ContinuousMap.toLp 2 _ ℝ (f.restrict (Metric.sphere (0 : Pos d) 1))

theorem inner_res (f g : C(Pos d, ℝ)) : inner ℝ (res f) (res g) = sph fun x => f x * g x := by
  rw [res, res, ContinuousMap.inner_toLp]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])

/-- The restriction of a polynomial to the sphere, as a continuous function. -/
noncomputable def toC : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(Metric.sphere (0 : Pos d) 1, ℝ) :=
  aeval fun i => ⟨fun e => (e : Pos d) i, by fun_prop⟩

theorem toC_apply (p : MvPolynomial (Fin d) ℝ) (e : Metric.sphere (0 : Pos d) 1) :
    toC p e = ev p e := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [toC, ev]
  | add p q hp hq => rw [map_add, add_apply, hp, hq, ev_add]
  | mul_X p i hp => rw [map_mul, mul_apply, hp, ev_mul, ev_X]; simp [toC]

/-- The restriction of a polynomial to the sphere, as an element of `L²`. -/
noncomputable def psi :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Pos d)).toSphere :=
  (ContinuousMap.toLp 2 (volume : Measure (Pos d)).toSphere ℝ).toLinearMap ∘ₗ toC.toLinearMap

theorem psi_eq_res (p : MvPolynomial (Fin d) ℝ) : psi p = res ⟨ev p, continuous_ev p⟩ :=
  congrArg (ContinuousMap.toLp 2 (volume : Measure (Pos d)).toSphere ℝ)
    (ContinuousMap.ext fun e => toC_apply p e)

theorem inner_psi (p q : MvPolynomial (Fin d) ℝ) :
    inner ℝ (psi p) (psi q) = sph fun x => ev p x * ev q x := by
  rw [psi_eq_res, psi_eq_res, inner_res]; rfl

theorem dense_psi : (LinearMap.range (psi (d := d))).topologicalClosure = ⊤ := by
  have h1 : (toC (d := d)).range.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro x y hxy
    have h2 : ∃ i, (x : Pos d) i ≠ (y : Pos d) i := by
      by_contra! h
      exact hxy (Subtype.ext (PiLp.ext h))
    obtain ⟨i, hi⟩ := h2
    exact ⟨_, ⟨toC (X i), ⟨X i, rfl⟩, rfl⟩, by simpa only [toC_apply, ev_X] using hi⟩
  have h2 : (LinearMap.range (toC (d := d)).toLinearMap).topologicalClosure = ⊤ := by
    have h3 := SetLike.ext'_iff.1 h1
    rw [Subalgebra.topologicalClosure_coe] at h3
    refine SetLike.ext' ?_
    rw [Submodule.topologicalClosure_coe]
    exact h3
  have h3 := (ContinuousMap.toLp_denseRange ℝ (volume : Measure (Pos d)).toSphere ℝ
    (p := 2) (by simp)).topologicalClosure_map_submodule h2
  rw [psi, LinearMap.range_comp]
  exact h3

/-! ### Harmonic polynomials -/

/-- The Laplace operator on polynomials. -/
noncomputable def lap : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  ∑ j, (pderiv j).toLinearMap ∘ₗ (pderiv j).toLinearMap

theorem lap_apply (p : MvPolynomial (Fin d) ℝ) : lap p = ∑ j, pderiv j (pderiv j p) := by
  simp [lap]

theorem lap_homogeneous {n : ℕ} {p : MvPolynomial (Fin d) ℝ} (h : p.IsHomogeneous (n + 2)) :
    (lap p).IsHomogeneous n := by
  rw [lap_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => (h.pderiv (i := i)).pderiv (i := i)

theorem lap_eq_zero {n : ℕ} (hn : n < 2) {p : MvPolynomial (Fin d) ℝ} (h : p.IsHomogeneous n) :
    lap p = 0 := by
  rw [lap_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := h.pderiv (i := i)
  rw [show n - 1 = 0 by omega, ← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C] at h1
  rw [h1, pderiv_C]

/-- `|x|²`. -/
noncomputable def r2 : MvPolynomial (Fin d) ℝ := ∑ i, X i ^ 2

theorem r2_homogeneous : (r2 : MvPolynomial (Fin d) ℝ).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2

theorem psi_r2_mul (q : MvPolynomial (Fin d) ℝ) : psi (r2 * q) = psi q := by
  refine congrArg (ContinuousMap.toLp 2 (volume : Measure (Pos d)).toSphere ℝ)
    (ContinuousMap.ext fun e => ?_)
  have h : ‖(e : Pos d)‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq] at h
  change toC (r2 * q) e = toC q e
  rw [toC_apply, toC_apply, ev_mul, r2, ev_sum]
  simp [ev, h]

/-- The homogeneous harmonic polynomials of degree `n`. -/
noncomputable def HM (d n : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  homogeneousSubmodule (Fin d) ℝ n ⊓ LinearMap.ker lap

/-- Their restrictions to the sphere. -/
noncomputable def VV (d n : ℕ) : Submodule ℝ (Lp ℝ 2 (volume : Measure (Pos d)).toSphere) :=
  (HM d n).map psi

instance (n : ℕ) : FiniteDimensional ℝ (homogeneousSubmodule (Fin d) ℝ n) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Fin d) ℝ n)

instance (n : ℕ) : FiniteDimensional ℝ (HM d n) :=
  Submodule.finiteDimensional_inf_left _ _

instance (n : ℕ) : FiniteDimensional ℝ (VV d n) :=
  inferInstanceAs (FiniteDimensional ℝ ((HM d n).map psi))

theorem inner_eq_zero (hd : 1 ≤ d) {k l : ℕ} (h : k ≠ l)
    {u v : Lp ℝ 2 (volume : Measure (Pos d)).toSphere} (hu : u ∈ VV d k) (hv : v ∈ VV d l) :
    inner ℝ u v = 0 := by
  obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := hu
  obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hv
  rw [inner_psi]
  exact sph_mul_eq_zero hd h hp hq (by rw [← lap_apply]; exact hp') (by rw [← lap_apply]; exact hq')

/-- On the sphere a homogeneous polynomial is a sum of harmonic ones. -/
theorem psi_mem (hd : 1 ≤ d) : ∀ (n : ℕ) {p : MvPolynomial (Fin d) ℝ}, p.IsHomogeneous n →
    psi p ∈ ⨆ k ∈ Finset.range (n + 1), VV d k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp
  have top (m : ℕ) {q : MvPolynomial (Fin d) ℝ} (hq : q.IsHomogeneous m) (h : lap q = 0) :
      psi q ∈ ⨆ k ∈ Finset.range (m + 1), VV d k :=
    (le_biSup (VV d) (Finset.self_mem_range_succ m)) ⟨q, ⟨hq, h⟩, rfl⟩
  match n with
  | 0 => exact top 0 hp (lap_eq_zero (by norm_num) hp)
  | 1 => exact top 1 hp (lap_eq_zero (by norm_num) hp)
  | n + 2 =>
    let T : homogeneousSubmodule (Fin d) ℝ n →ₗ[ℝ] homogeneousSubmodule (Fin d) ℝ n :=
      (lap ∘ₗ LinearMap.mulLeft ℝ r2).restrict fun q hq =>
        lap_homogeneous (by rw [add_comm]; exact r2_homogeneous.mul hq)
    have hT : Function.Injective T := by
      refine (injective_iff_map_eq_zero T).2 fun q h => ?_
      have hq : (q : MvPolynomial (Fin d) ℝ).IsHomogeneous n := q.2
      have h1 : lap (r2 * (q : MvPolynomial (Fin d) ℝ)) = 0 := congrArg Subtype.val h
      have h2 : psi (r2 * (q : MvPolynomial (Fin d) ℝ)) ∈ VV d (2 + n) :=
        ⟨_, ⟨r2_homogeneous.mul hq, h1⟩, rfl⟩
      have h3 : (⨆ k ∈ Finset.range (n + 1), VV d k) ≤ (VV d (2 + n))ᗮ := by
        refine iSup₂_le fun k hk v hv => (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
        exact inner_eq_zero hd (by have := Finset.mem_range.1 hk; omega) hu hv
      have h4 := (Submodule.mem_orthogonal _ _).1 (h3 (ih n (by omega) hq)) _ h2
      rw [psi_r2_mul, inner_psi] at h4
      exact Subtype.ext (eq_zero_of_sph hd hq h4)
    obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective.1 hT) ⟨lap p, lap_homogeneous hp⟩
    have hq1 : lap (r2 * (q : MvPolynomial (Fin d) ℝ)) = lap p := congrArg Subtype.val hq
    have hq2 : (q : MvPolynomial (Fin d) ℝ).IsHomogeneous n := q.2
    have hq3 : (r2 * (q : MvPolynomial (Fin d) ℝ)).IsHomogeneous (n + 2) := by
      rw [add_comm]; exact r2_homogeneous.mul hq2
    have h1 := top (n + 2) (hp.sub hq3) (by rw [map_sub, hq1, sub_self])
    have h2 : psi (q : MvPolynomial (Fin d) ℝ) ∈ ⨆ k ∈ Finset.range (n + 2 + 1), VV d k :=
      (biSup_mono (f := VV d) fun k (hk : k ∈ Finset.range (n + 1)) =>
        (Finset.mem_range.2 ((Finset.mem_range.1 hk).trans (by omega)) :
          k ∈ Finset.range (n + 2 + 1))) (ih n (by omega) hq2)
    have h3 := add_mem h1 h2
    rwa [map_sub, psi_r2_mul, sub_add_cancel] at h3

theorem range_psi_le (hd : 1 ≤ d) : LinearMap.range (psi (d := d)) ≤ ⨆ k, VV d k := by
  rintro _ ⟨p, rfl⟩
  rw [← p.sum_homogeneousComponent, map_sum]
  exact sum_mem fun n _ => (iSup₂_le fun k _ => le_iSup (VV d) k)
    (psi_mem hd n (homogeneousComponent_isHomogeneous n p))

end G11

open G11 in
/-- **An orthonormal basis of harmonic polynomials on the unit sphere of `ℝ^d`**, `d ≥ 2`. -/
theorem exists_harmonics {d : ℕ} (hd : 2 ≤ d) : Nonempty (Harmonics d) := by
  have hd1 : 1 ≤ d := by omega
  let D (l : ℕ) : ℕ := Module.finrank ℝ (VV d l)
  let b (l : ℕ) : OrthonormalBasis (Fin (D l)) ℝ (VV d l) := stdOrthonormalBasis ℝ _
  have h (l : ℕ) (i : Fin (D l)) : ∃ p : MvPolynomial (Fin d) ℝ,
      p.IsHomogeneous l ∧ lap p = 0 ∧ psi p = b l i := by
    obtain ⟨p, ⟨hp, hp'⟩, e⟩ := (b l i).2
    exact ⟨p, hp, hp', e⟩
  choose P hP hP' hPb using h
  let v (a : Σ l, Fin (D l)) : Lp ℝ 2 (volume : Measure (Pos d)).toSphere := psi (P a.1 a.2)
  have hv : Orthonormal ℝ v := by
    have h1 : OrthogonalFamily ℝ (fun l => VV d l) fun l => (VV d l).subtypeₗᵢ :=
      fun k l hkl u w => inner_eq_zero hd1 hkl u.2 w.2
    convert h1.orthonormal_sigma_orthonormal fun l => (b l).orthonormal using 1
    exact funext fun a => hPb a.1 a.2
  have hs : ⊤ ≤ (Submodule.span ℝ (range v)).topologicalClosure := by
    rw [← dense_psi]
    refine Submodule.topologicalClosure_mono ((range_psi_le hd1).trans (iSup_le fun l => ?_))
    intro u hu
    have h1 := congrArg Subtype.val ((b l).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [← h1]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, i⟩, hPb l i⟩)
  refine ⟨⟨D, P, hP, fun l i => by rw [← lap_apply]; exact hP' l i, fun a c => ?_,
    fun f hf => ?_⟩⟩
  · rw [← inner_psi]
    exact orthonormal_iff_ite.1 hv a c
  · have h1 := (HilbertBasis.mk hv hs).hasSum_inner_mul_inner (res ⟨f, hf⟩) (res ⟨f, hf⟩)
    rw [HilbertBasis.coe_mk, inner_res] at h1
    convert h1 using 1
    · funext a
      rw [real_inner_comm (v a), sq, show v a = psi (P a.1 a.2) from rfl, psi_eq_res, inner_res]
      rfl
    · exact congrArg sph (funext fun x => sq (f x))

end NextOrder.Fourth.Gauss
