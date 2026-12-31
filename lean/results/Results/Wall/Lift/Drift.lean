import Results.Wall.Lift.Skew

/-! Package A38: `𝔇` commutes with `2 X · ∇ + div X` for a near field `X`. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate
open D69N (E3 Pos Spin partialDeriv HasWeakPartial)

noncomputable section

namespace Results.Wall.LiftAux

variable {r n : ℕ} {ρ : ℝ} {v : E3 → E3}

/-- A real multiplier that is bounded with bounded derivative and does not see the far
spectators. -/
structure Mult (ρ : ℝ) (f : Pos (n + 2) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bdd : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C
  dbdd : ∃ C : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ C
  blind : Blind ρ f

/-- `f` as a bounded function. -/
theorem Mult.memLp {f : Pos (n + 2) → ℝ} (h : Mult ρ f) :
    MemLp (fun z => (f z : ℂ)) (⊤ : ℝ≥0∞) volume := by
  obtain ⟨C, hC⟩ := h.bdd
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp h.smooth.continuous).aestronglyMeasurable C
    (Eventually.of_forall fun z => ?_)
  rw [Complex.norm_real]
  exact hC z

/-- The derivatives of `f` are bounded. -/
theorem Mult.memLp_pd {f : Pos (n + 2) → ℝ} (h : Mult ρ f) (j : Fin (n + 2)) (c : Fin 3) :
    MemLp (fun z => (pd f j c z : ℂ)) (⊤ : ℝ≥0∞) volume := by
  obtain ⟨C, hC⟩ := h.dbdd
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
      ((h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
    (C * ‖(Pi.single j (EuclideanSpace.single c 1) : Pos (n + 2))‖)
    (Eventually.of_forall fun z => ?_)
  rw [Complex.norm_real]
  exact ((fderiv ℝ f z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

/-- The product of `f` and an `H¹` function. -/
def Mult.h1 {f : Pos (n + 2) → ℝ} (h : Mult ρ f) (u : H1Fun (n + 2)) : H1Fun (n + 2) where
  u z := (f z : ℂ) * u.u z
  d j c z := (f z : ℂ) * u.d j c z + (pd f j c z : ℂ) * u.u z
  u_memLp := h.memLp.mul u.u_memLp
  d_memLp j c := (h.memLp.mul (u.d_memLp j c)).add ((h.memLp_pd j c).mul u.u_memLp)
  weak j c := by
    have hs : ContDiff ℝ ∞ fun z => (f z : ℂ) := Complex.ofRealCLM.contDiff.comp h.smooth
    have e : ∀ z, partialDeriv (fun z => (f z : ℂ)) j c z = (pd f j c z : ℂ) := fun z => by
      have h1 : HasFDerivAt (fun z => (f z : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ f z) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z
          (h.smooth.differentiable (by simp) z).hasFDerivAt
      rw [partialDeriv, h1.fderiv]
      rfl
    have := D69N.HasWeakPartial.smooth_mul (fun z => (f z : ℂ)) hs
      (u.u_memLp.locallyIntegrable one_le_two) ((u.d_memLp j c).locallyIntegrable one_le_two)
      (u.weak j c)
    simpa only [e] using this

/-- The product keeps the antisymmetry. -/
theorem Mult.anti {f : Pos (n + 2) → ℝ} (h : Mult ρ f) (u : Lab r n → H1Fun (n + 2))
    (hu : TailAnti fun l => (u l).u) : TailAnti fun l => (h.h1 (u l)).u := by
  intro π i s
  filter_upwards [hu π i s] with z hz
  change (f (z ∘ liftP π) : ℂ) * (u (i, s ∘ liftP π)).u (z ∘ liftP π)
    = ((Equiv.Perm.sign π : ℤ) : ℂ) * ((f z : ℂ) * (u (i, s)).u z)
  rw [h.blind.1 π z, hz]
  ring

/-- A family of `L²` functions as a vector. -/
def vec (g : Lab r n → Pos (n + 2) → ℂ) (hg : ∀ l, MemLp (g l) 2 volume) : ZL r n :=
  WithLp.toLp 2 fun l => (hg l).toLp _

/-- The values of `vec`. -/
theorem coe_vec (g : Lab r n → Pos (n + 2) → ℂ) (hg : ∀ l, MemLp (g l) 2 volume) (l : Lab r n) :
    (vec g hg l : Pos (n + 2) → ℂ) =ᵐ[volume] g l := (hg l).coeFn_toLp

/-- A real multiplier moves from one side of the inner product to the other. -/
theorem inner_real (f : Pos (n + 2) → ℝ) (x y fx fy : ZL r n)
    (hx : ∀ l, (fx l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => (f z : ℂ) * x l z)
    (hy : ∀ l, (fy l : Pos (n + 2) → ℂ) =ᵐ[volume] fun z => (f z : ℂ) * y l z) :
    (inner ℂ x fy : ℂ) = inner ℂ fx y := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx l, hy l] with z h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **One term.**  `⟨𝔇 a, f G a + G (f a)⟩` is purely imaginary. -/
theorem drift_term (hρ : 0 < ρ) (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M)
    {f : Pos (n + 2) → ℝ} (hf : Mult ρ f) (w : E3 × E3) (h : Field3 (6 * ρ) v)
    (u : Lab r n → H1Fun (n + 2)) (hu : TailAnti fun l => (u l).u) (a fGa Gfa : ZL r n)
    (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (u l).u)
    (h1 : ∀ l, (fGa l : Pos (n + 2) → ℂ) =ᵐ[volume]
      fun z => (f z : ℂ) * gen w v (u l).d (u l).u z)
    (h2 : ∀ l, (Gfa l : Pos (n + 2) → ℂ) =ᵐ[volume]
      gen w v (hf.h1 (u l)).d (hf.h1 (u l)).u) :
    (inner ℂ (amp (fibT γ M) a) (fGa + Gfa) : ℂ).re = 0 := by
  have m1 : ∀ l, MemLp (gen w v (u l).d (u l).u) 2 volume := fun l =>
    memLp_gen h (u l).d_memLp (u l).u_memLp
  have m2 : ∀ l, MemLp (hf.h1 (u l)).u 2 volume := fun l => (hf.h1 (u l)).u_memLp
  set Ga := vec _ m1 with hGa
  set fa := vec _ m2 with hfa
  have hsk := skew hρ γ hM h u (fun l => hf.h1 (u l)) hu (hf.anti u hu) a fa Ga Gfa ha
    (coe_vec _ m2) (coe_vec _ m1) h2
  have haa : TailAnti (fun l => (a l : Pos (n + 2) → ℂ)) := by
    intro π i s
    have hp := (D69N.measurePreserving_comp_perm (liftE π)).quasiMeasurePreserving
    filter_upwards [hp.ae (ha (i, s ∘ liftP π)), ha (i, s), hu π i s] with z x1 x2 x3
    rw [x2, ← x3]
    exact x1
  have hmul : ∀ l, (amp (fibT γ M) fa l : Pos (n + 2) → ℂ) =ᵐ[volume]
      fun z => (f z : ℂ) * amp (fibT γ M) a l z := by
    obtain ⟨C, hC⟩ := hf.bdd
    refine comm_mul_blind γ hM (fun z => (f z : ℂ))
      (Complex.continuous_ofReal.comp hf.smooth.continuous).measurable
      ⟨C, fun z => by rw [Complex.norm_real]; exact hC z⟩
      ⟨fun π z => congrArg _ (hf.blind.1 π z), fun z z' hz => congrArg _ (hf.blind.2 z z' hz)⟩
      a fa haa fun l => ?_
    filter_upwards [coe_vec _ m2 l, ha l] with z x1 x2
    rw [x1, x2]
    rfl
  have e1 : (inner ℂ (amp (fibT γ M) a) fGa : ℂ) = inner ℂ (amp (fibT γ M) fa) Ga := by
    refine inner_real f _ _ _ _ hmul fun l => ?_
    filter_upwards [h1 l, coe_vec _ m1 l] with z x1 x2
    rw [x1, x2]
  have e2 : (inner ℂ (amp (fibT γ M) fa) Ga : ℂ) = inner ℂ fa (amp (fibT γ M) Ga) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_amp _ (isSelfAdjoint_fibT γ hM.sa))) fa Ga
  have e3 : (inner ℂ (amp (fibT γ M) a) Gfa : ℂ) = -inner ℂ (amp (fibT γ M) Ga) fa :=
    eq_neg_of_add_eq_zero_right hsk
  rw [inner_add_right, e1, e2, e3, ← inner_conj_symm (𝕜 := ℂ) fa (amp (fibT γ M) Ga),
    Complex.add_re, Complex.neg_re, Complex.conj_re, add_neg_cancel]

/-! ### The decomposition of a near field -/

/-- The trace of a linear map of `ℝ³` through its diagonal. -/
theorem tr3_eq (A : E3 →L[ℝ] E3) : tr3 A = ∑ c, A (EuclideanSpace.single c (1 : ℝ)) c := by
  rw [tr3, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [LinearMap.toMatrix_apply]

/-- A component of a map into `ℝ^{3m}`. -/
def comp3 {m : ℕ} (j : Fin m) (c : Fin 3) : Pos m →L[ℝ] ℝ :=
  EuclideanSpace.proj c ∘L ContinuousLinearMap.proj j

/-- The derivative of a component. -/
theorem fderiv_comp3 {m : ℕ} {X : Pos m → Pos m} {z : Pos m} (hX : DifferentiableAt ℝ X z)
    (j : Fin m) (c : Fin 3) (e : Pos m) :
    (fderiv ℝ X z e j) c = fderiv ℝ (fun z => (X z j) c) z e := by
  have h : HasFDerivAt (fun z => (X z j) c) (comp3 j c ∘L fderiv ℝ X z) z :=
    (comp3 j c).hasFDerivAt.comp z hX.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The components of `x` and of `c` of a near field are multipliers. -/
theorem mult_comp {X : Pos (n + 2) → Pos (n + 2)} (hX : NearField ρ X) (j : Fin (n + 2))
    (hj : ∀ π : Equiv.Perm (Fin n), liftP π j = j) (c : Fin 3) :
    Mult ρ fun z => (X z j) c := by
  have hs : ContDiff ℝ ∞ X := hX.smooth.1
  refine ⟨(comp3 j c).contDiff.comp hs, ?_, ?_, fun π z => ?_, fun z z' hz => ?_⟩
  · obtain ⟨C, hC⟩ := hX.smooth.2 0 (by norm_num)
    refine ⟨C, fun z => (PiLp.norm_apply_le _ c).trans ((norm_le_pi_norm _ j).trans ?_)⟩
    simpa using hC z
  · obtain ⟨C, hC⟩ := hX.smooth.2 1 (by norm_num)
    refine ⟨‖comp3 j c‖ * C, fun z => ?_⟩
    have h : HasFDerivAt (fun z => (X z j) c) (comp3 j c ∘L fderiv ℝ X z) z :=
      (comp3 j c).hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt
    rw [h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← norm_iteratedFDeriv_one]
    exact hC z
  · change (X (z ∘ liftP π) j) c = (X z j) c
    rw [hX.equiv π z, Function.comp_apply, hj π]
  · change (X z j) c = (X z' j) c
    rw [hX.near z z' hz]

/-- The scalar factor of the spectator part is a multiplier. -/
theorem mult_of {F : Pos (n + 2) → ℝ} (hF : SmoothBdd F) (hB : Blind ρ F) : Mult ρ F := by
  refine ⟨hF.1, ?_, ?_, hB⟩
  · obtain ⟨C, hC⟩ := hF.2 0 (by norm_num)
    exact ⟨C, fun z => by simpa using hC z⟩
  · obtain ⟨C, hC⟩ := hF.2 1 (by norm_num)
    exact ⟨C, fun z => by rw [← norm_iteratedFDeriv_one]; exact hC z⟩

/-- A sum over all electrons: the two of the pair and the spectators. -/
theorem sum_pair {β : Type*} [AddCommMonoid β] (g : Fin (n + 2) → β) :
    ∑ j, g j = g 0 + g 1 + ∑ a : Fin n, g a.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_assoc _ _ _).symm

/-- The generator of a translation in `x` or `c`. -/
theorem gen_shift (w : E3 × E3) (d : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ)
    (u : Pos (n + 2) → ℂ) (z : Pos (n + 2)) :
    gen w (0 : E3 → E3) d u z
      = (∑ c, ((w.1 c : ℝ) : ℂ) * d 0 c z) + ∑ c, ((w.2 c : ℝ) : ℂ) * d 1 c z := by
  have h0 : hdiv (n := n) (0 : E3 → E3) z = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [fderiv_zero]
    simp [tr3]
  have e0 : vf w (0 : E3 → E3) z 0 = w.1 := by rw [vf_apply]; rfl
  have e1 : vf w (0 : E3 → E3) z 1 = w.2 := by rw [vf_apply]; rfl
  have es : ∀ a : Fin n, vf w (0 : E3 → E3) z a.succ.succ = 0 := fun a => by rw [vf_apply]; rfl
  rw [gen, h0, Complex.ofReal_zero, zero_mul, add_zero, sum_pair, e0, e1]
  simp only [es, PiLp.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- The generator of a field on the spectators. -/
theorem gen_spec (d : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ) (u : Pos (n + 2) → ℂ)
    (z : Pos (n + 2)) :
    gen (0 : E3 × E3) v d u z
      = (∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * d a.succ.succ c z)
        + (hdiv v z : ℂ) * u z := by
  have e0 : vf (0 : E3 × E3) v z 0 = 0 := by rw [vf_apply]; rfl
  have e1 : vf (0 : E3 × E3) v z 1 = 0 := by rw [vf_apply]; rfl
  have es : ∀ a : Fin n, vf (0 : E3 × E3) v z a.succ.succ = v (spec z a) := fun a => by
    rw [vf_apply]; rfl
  rw [gen, sum_pair, e0, e1]
  simp only [es, PiLp.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]

/-- The zero field. -/
theorem field_zero (R : ℝ) : Field3 R (0 : E3 → E3) := ⟨contDiff_const, fun _ _ => rfl⟩

/-- **The drift property.** -/
theorem comm_drift_amp (hρ : 0 < ρ) (γ : ℝ) {M : Sec n →L[ℂ] Sec n} (hM : Far ρ M)
    (X : Pos (n + 2) → Pos (n + 2)) (hX : NearField ρ X) (u : Lab r n → H1Fun (n + 2))
    (hu : TailAnti fun l => (u l).u) (a b : ZL r n)
    (ha : ∀ l, (a l : Pos (n + 2) → ℂ) =ᵐ[volume] (u l).u)
    (hb : ∀ l, (b l : Pos (n + 2) → ℂ) =ᵐ[volume]
      fun z => 2 * drift X (u l) z + (dvg X z : ℂ) * (u l).u z) :
    (inner ℂ (amp (fibT γ M) a) b : ℂ).re = 0 := by
  obtain ⟨F, v, hF, hFB, hv, hv0, hXF⟩ := hX.prod
  have h : Field3 (6 * ρ) v := ⟨hv, hv0⟩
  -- the seven multipliers and their generators
  let K := (Fin 3 ⊕ Fin 3) ⊕ Unit
  let f : K → Pos (n + 2) → ℝ := Sum.elim
    (Sum.elim (fun c z => (X z 0) c) fun c z => (X z 1) c) fun _ => F
  let w : K → E3 × E3 := Sum.elim
    (Sum.elim (fun c => (EuclideanSpace.single c 1, 0)) fun c => (0, EuclideanSpace.single c 1))
    fun _ => 0
  let V : K → E3 → E3 := Sum.elim (fun _ => 0) fun _ => v
  have hf : ∀ k, Mult ρ (f k) := by
    rintro ((c | c) | k)
    · exact mult_comp hX 0 (fun _ => rfl) c
    · exact mult_comp hX 1 (fun _ => rfl) c
    · exact mult_of hF hFB
  have hV : ∀ k, Field3 (6 * ρ) (V k) := by
    rintro (c | k)
    · exact field_zero _
    · exact h
  have m1 : ∀ k l, MemLp (fun z => (f k z : ℂ) * gen (w k) (V k) (u l).d (u l).u z) 2 volume :=
    fun k l => (hf k).memLp.mul (memLp_gen (hV k) (u l).d_memLp (u l).u_memLp)
  have m2 : ∀ k l, MemLp (gen (w k) (V k) ((hf k).h1 (u l)).d ((hf k).h1 (u l)).u) 2 volume :=
    fun k l => memLp_gen (hV k) ((hf k).h1 (u l)).d_memLp ((hf k).h1 (u l)).u_memLp
  have hsum : b = ∑ k, (vec _ (m1 k) + vec _ (m2 k)) := by
    refine PiLp.ext fun l => Lp.ext ?_
    have e : (∑ k, (vec _ (m1 k) + vec _ (m2 k))) l
        = ∑ k, (vec _ (m1 k) l + vec _ (m2 k) l) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    have hk : ∀ᵐ z, ∀ k : K, ((vec _ (m1 k) l + vec _ (m2 k) l :
          Lp ℂ 2 (volume : Measure (Pos (n + 2)))) : Pos (n + 2) → ℂ) z
        = (f k z : ℂ) * gen (w k) (V k) (u l).d (u l).u z
          + gen (w k) (V k) ((hf k).h1 (u l)).d ((hf k).h1 (u l)).u z := by
      rw [ae_all_iff]
      intro k
      filter_upwards [Lp.coeFn_add (vec _ (m1 k) l) (vec _ (m2 k) l), coe_vec _ (m1 k) l,
        coe_vec _ (m2 k) l] with z x1 x2 x3
      rw [x1, Pi.add_apply, x2, x3]
    rw [e]
    filter_upwards [hb l, hk, Lp.coeFn_finsetSum Finset.univ
      fun k => vec _ (m1 k) l + vec _ (m2 k) l] with z x1 x2 x3
    rw [x1, x3, Finset.sum_apply, Finset.sum_congr rfl fun k _ => x2 k]
    -- the pointwise identity
    have hXd : DifferentiableAt ℝ X z := hX.smooth.1.differentiable (by simp) z
    have hFd : DifferentiableAt ℝ F z := hF.1.differentiable (by simp) z
    have hspec : ∀ (a : Fin n) (c : Fin 3), (X z a.succ.succ) c = F z * v (spec z a) c :=
      fun a c => by
        have := congrArg (fun y : E3 => y c) (hXF z a)
        exact this
    have hdspec : ∀ (a : Fin n) (c : Fin 3),
        (fderiv ℝ X z (Pi.single a.succ.succ (EuclideanSpace.single c 1)) a.succ.succ) c
          = pd F a.succ.succ c z * v (spec z a) c
            + F z * fderiv ℝ v (spec z a) (EuclideanSpace.single c 1) c := by
      intro a c
      rw [fderiv_comp3 hXd]
      have e : (fun z => (X z a.succ.succ) c)
          = fun z => F z * (EuclideanSpace.proj (𝕜 := ℝ) c) (v (z a.succ.succ)) := by
        funext z'
        exact congrArg (fun y : E3 => y c) (hXF z' a)
      have h1 : HasFDerivAt (fun z : Pos (n + 2) => v (z a.succ.succ))
          (fderiv ℝ v (z a.succ.succ) ∘L ContinuousLinearMap.proj a.succ.succ) z :=
        (hv.differentiable (by simp) _).hasFDerivAt.comp z (hasFDerivAt_apply a.succ.succ z)
      have h2 := hFd.hasFDerivAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp z h1)
      have h3 : fderiv ℝ (fun z => F z * (EuclideanSpace.proj (𝕜 := ℝ) c) (v (z a.succ.succ))) z
          = _ := h2.fderiv
      rw [e, h3]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, pd, spec,
        Function.comp_apply, PiLp.proj_apply]
      ring
    have hd01 : ∀ (j : Fin (n + 2)) (c : Fin 3),
        (fderiv ℝ X z (Pi.single j (EuclideanSpace.single c 1)) j) c
          = pd (fun z => (X z j) c) j c z := fun j c => fderiv_comp3 hXd j c _
    have hdv : dvg X z = (∑ c, pd (f (.inl (.inl c))) 0 c z)
        + (∑ c, pd (f (.inl (.inr c))) 1 c z)
        + ∑ a : Fin n, ∑ c, (pd F a.succ.succ c z * v (spec z a) c
            + F z * fderiv ℝ v (spec z a) (EuclideanSpace.single c 1) c) := by
      rw [dvg, sum_pair]
      simp only [hdspec]
      simp only [hd01]
      rfl
    have hdr : drift X (u l) z = (∑ c, (((X z 0) c : ℝ) : ℂ) * (u l).d 0 c z)
        + (∑ c, (((X z 1) c : ℝ) : ℂ) * (u l).d 1 c z)
        + (F z : ℂ) * ∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * (u l).d a.succ.succ c z := by
      rw [drift, sum_pair]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hspec, Complex.ofReal_mul, mul_assoc]
    have single_sum : ∀ (c : Fin 3) (g : Fin 3 → ℂ),
        ∑ c', (((EuclideanSpace.single c (1 : ℝ) : E3) c' : ℝ) : ℂ) * g c' = g c := by
      intro c g
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'
        simp [hc']
      · simp
    have gx : ∀ (c : Fin 3) (d : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ)
        (g : Pos (n + 2) → ℂ), gen (w (.inl (.inl c))) (V (.inl (.inl c))) d g z = d 0 c z := by
      intro c d g
      change gen (EuclideanSpace.single c 1, 0) (0 : E3 → E3) d g z = _
      rw [gen_shift, single_sum c fun c' => d 0 c' z]
      simp
    have gc : ∀ (c : Fin 3) (d : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ)
        (g : Pos (n + 2) → ℂ), gen (w (.inl (.inr c))) (V (.inl (.inr c))) d g z = d 1 c z := by
      intro c d g
      change gen (0, EuclideanSpace.single c 1) (0 : E3 → E3) d g z = _
      rw [gen_shift, single_sum c fun c' => d 1 c' z]
      simp
    have gs : ∀ (k : Unit) (d : Fin (n + 2) → Fin 3 → Pos (n + 2) → ℂ)
        (g : Pos (n + 2) → ℂ), gen (w (.inr k)) (V (.inr k)) d g z
          = (∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * d a.succ.succ c z)
            + (hdiv v z : ℂ) * g z := fun _ d g => gen_spec d g z
    have htr : (hdiv v z : ℂ) * 2 = ∑ a : Fin n, ∑ c,
        ((fderiv ℝ v (spec z a) (EuclideanSpace.single c 1) c : ℝ) : ℂ) := by
      have e : hdiv v z * 2 = ∑ a : Fin n, ∑ c,
          fderiv ℝ v (spec z a) (EuclideanSpace.single c 1) c := by
        rw [LiftAux.hdiv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [div_mul_cancel₀ _ (two_ne_zero' ℝ), tr3_eq]
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) e
    -- the sum of the seven terms
    have expand : ∑ k : K, ((f k z : ℂ) * gen (w k) (V k) (u l).d (u l).u z
          + gen (w k) (V k) ((hf k).h1 (u l)).d ((hf k).h1 (u l)).u z)
        = (∑ c, (2 * (((X z 0) c : ℝ) : ℂ) * (u l).d 0 c z
              + (pd (f (.inl (.inl c))) 0 c z : ℂ) * (u l).u z))
          + (∑ c, (2 * (((X z 1) c : ℝ) : ℂ) * (u l).d 1 c z
              + (pd (f (.inl (.inr c))) 1 c z : ℂ) * (u l).u z))
          + (2 * (F z : ℂ) * (∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ)
                * (u l).d a.succ.succ c z)
            + ((∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * (pd F a.succ.succ c z : ℂ))
              + (F z : ℂ) * ((hdiv v z : ℂ) * 2)) * (u l).u z) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [gx, gx]
          change (((X z 0) c : ℝ) : ℂ) * (u l).d 0 c z
            + ((((X z 0) c : ℝ) : ℂ) * (u l).d 0 c z
              + (pd (f (.inl (.inl c))) 0 c z : ℂ) * (u l).u z) = _
          ring
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [gc, gc]
          change (((X z 1) c : ℝ) : ℂ) * (u l).d 1 c z
            + ((((X z 1) c : ℝ) : ℂ) * (u l).d 1 c z
              + (pd (f (.inl (.inr c))) 1 c z : ℂ) * (u l).u z) = _
          ring
      · rw [gs, gs]
        change (F z : ℂ) * ((∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * (u l).d a.succ.succ c z)
              + (hdiv v z : ℂ) * (u l).u z)
            + ((∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ)
                * ((F z : ℂ) * (u l).d a.succ.succ c z + (pd F a.succ.succ c z : ℂ) * (u l).u z))
              + (hdiv v z : ℂ) * ((F z : ℂ) * (u l).u z)) = _
        have e : (∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ)
              * ((F z : ℂ) * (u l).d a.succ.succ c z + (pd F a.succ.succ c z : ℂ) * (u l).u z))
            = (F z : ℂ) * (∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * (u l).d a.succ.succ c z)
              + (∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * (pd F a.succ.succ c z : ℂ))
                * (u l).u z := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [e]
        ring
    rw [expand, hdr, hdv, htr]
    have e3 : (∑ a : Fin n, ∑ c, (((pd F a.succ.succ c z * v (spec z a) c
          + F z * fderiv ℝ v (spec z a) (EuclideanSpace.single c 1) c : ℝ)) : ℂ))
        = (∑ a : Fin n, ∑ c, ((v (spec z a) c : ℝ) : ℂ) * (pd F a.succ.succ c z : ℂ))
          + (F z : ℂ) * ∑ a : Fin n, ∑ c,
            ((fderiv ℝ v (spec z a) (EuclideanSpace.single c 1) c : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      push_cast
      ring
    have cast : ∀ (x y : Fin 3 → ℝ) (t : Fin n → Fin 3 → ℝ),
        (((∑ c, x c) + (∑ c, y c) + ∑ a, ∑ c, t a c : ℝ) : ℂ)
          = (∑ c, (x c : ℂ)) + (∑ c, (y c : ℂ)) + ∑ a, ∑ c, (t a c : ℂ) := fun x y t => by
      push_cast
      rfl
    rw [cast, e3]
    simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hsum, inner_sum, Complex.re_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  exact drift_term hρ γ hM (hf k) (w k) (hV k) u hu a _ _ ha (coe_vec _ (m1 k))
    (coe_vec _ (m2 k))

end Results.Wall.LiftAux
