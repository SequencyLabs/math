import Results.Wall.ListBound.Site

/-! The estimate for one set of sites: `⟨x, ∏ T x⟩ ≤ K ℛ 2^{-q} ⟨x, ∏ S x⟩`. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn AntisymL2 L2Spin)
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Results.Wall.ListBoundAux

/-! ### Lists of operators -/

section Lists

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A product of factors that keep or kill `y` does so. -/
theorem eig_list {y : H} {l : List (H →L[ℂ] H)} (h : ∀ A ∈ l, Eig A y) : Eig l.prod y := by
  induction l with
  | nil => exact Eig.one
  | cons A l ih =>
    rw [List.prod_cons]
    exact Eig.mul (h A List.mem_cons_self) (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

omit [CompleteSpace H] in
/-- If every factor keeps or kills `y` and one kills it, the product kills it. -/
theorem list_kill {y : H} {l : List (H →L[ℂ] H)} (h : ∀ A ∈ l, Eig A y) {A₀ : H →L[ℂ] H}
    (h₀ : A₀ ∈ l) (h₁ : A₀ y = 0) : l.prod y = 0 := by
  induction l with
  | nil => exact absurd h₀ List.not_mem_nil
  | cons A l ih =>
    have htail : ∀ B ∈ l, Eig B y := fun B hB => h B (List.mem_cons_of_mem _ hB)
    rw [List.prod_cons, mul_apply_eq_comp]
    rcases List.mem_cons.1 h₀ with rfl | hmem
    · rcases eig_list htail with e | e
      · rw [e, map_zero]
      · rw [e, h₁]
    · rw [ih htail hmem, map_zero]

/-- A product of commuting projections is a projection. -/
theorem list_star {l : List (H →L[ℂ] H)} (hc : ∀ A ∈ l, ∀ B ∈ l, Commute A B)
    (h : ∀ A ∈ l, IsStarProjection A) : IsStarProjection l.prod := by
  induction l with
  | nil => exact IsStarProjection.one _
  | cons A l ih =>
    rw [List.prod_cons]
    refine (h A List.mem_cons_self).mul (ih
      (fun B hB C hC => hc B (List.mem_cons_of_mem _ hB) C (List.mem_cons_of_mem _ hC))
      (fun B hB => h B (List.mem_cons_of_mem _ hB))) ?_
    exact Commute.list_prod_right _ _ fun B hB =>
      hc A List.mem_cons_self B (List.mem_cons_of_mem _ hB)

/-- `⟨y, P y⟩ = ‖P y‖²` for a projection. -/
theorem re_inner_proj {P : H →L[ℂ] H} (hP : IsStarProjection P) (y : H) :
    (inner ℂ y (P y) : ℂ).re = ‖P y‖ ^ 2 := by
  have h : (inner ℂ (P y) (P y) : ℂ) = inner ℂ y (P y) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hP.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hP.isIdempotentElem.eq]
  rw [← h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (P y)

omit [CompleteSpace H] in
/-- Parseval. -/
theorem hasSum_sq {ι : Type} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖(inner ℂ (b i) x : ℂ)‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  have h1 : ∀ i, Complex.reCLM (inner ℂ x (b i) * inner ℂ (b i) x)
      = ‖(inner ℂ (b i) x : ℂ)‖ ^ 2 := fun i => by
    rw [← inner_conj_symm x (b i), RCLike.conj_mul]
    change ((‖(inner ℂ (b i) x : ℂ)‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : Complex.reCLM (inner ℂ x x) = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [h1, h2] using h

/-- `⟨y, D† G D y⟩ = ‖G D y‖²` for a projection `G`. -/
theorem re_inner_sandwich {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {G : H' →L[ℂ] H'} (hG : IsStarProjection G) (D : H →L[ℂ] H') (y : H) :
    (inner ℂ y ((adjoint D ∘L G ∘L D) y) : ℂ).re = ‖G (D y)‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, re_inner_proj hG]

end Lists

/-- Two orthonormal families that are orthogonal to each other. -/
theorem orthonormal_sum {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ι → H} {w : κ → H} (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (h : ∀ i j, (inner ℂ (v i) (w j) : ℂ) = 0) : Orthonormal ℂ (Sum.elim v w) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · cases a with
    | inl i => exact hv.1 i
    | inr j => exact hw.1 j
  · cases a with
    | inl i =>
      cases b with
      | inl i' => exact hv.2 fun e => hab (congrArg _ e)
      | inr j => exact h i j
    | inr j =>
      cases b with
      | inl i => exact inner_eq_zero_symm.1 (h i j)
      | inr j' => exact hw.2 fun e => hab (congrArg _ e)

/-! ### The projections of different sites commute -/

/-- A self-adjoint operator that passes `a(φ)` passes `a*(φ)`. -/
theorem pass_adj {φ : Orbital} {M : Op} (h : Pass φ M) (hsa : ∀ n, IsSelfAdjoint (M n)) (n : ℕ) :
    M (n + 1) ∘L (cre φ : Sec n →L[ℂ] Sec (n + 1)) = cre φ ∘L M n := by
  have h1 := congrArg adjoint (h n)
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    (hsa _).adjoint_eq, (hsa _).adjoint_eq] at h1

/-- It then commutes with `a*(φ) a(φ)`. -/
theorem commute_num {φ : Orbital} {M : Op} (h : Pass φ M) (hsa : ∀ n, IsSelfAdjoint (M n))
    (n : ℕ) : Commute (M n) (num φ n) := by
  cases n with
  | zero => exact Commute.zero_right _
  | succ n =>
    change M (n + 1) ∘L ((cre φ : Sec n →L[ℂ] Sec (n + 1)) ∘L ann φ)
      = ((cre φ : Sec n →L[ℂ] Sec (n + 1)) ∘L ann φ) ∘L M (n + 1)
    rw [← ContinuousLinearMap.comp_assoc, pass_adj h hsa, ContinuousLinearMap.comp_assoc,
      ← h n, ContinuousLinearMap.comp_assoc]

/-- It commutes with `empt` of a list of such modes. -/
theorem commute_empt {M : Op} {ws : List Orbital} (h : ∀ w ∈ ws, Pass w M)
    (hsa : ∀ n, IsSelfAdjoint (M n)) (n : ℕ) : Commute (M n) (empt ws n) := by
  refine Commute.list_prod_right _ _ fun A hA => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hA
  exact (Commute.one_right _).sub_right (commute_num (h w hw) hsa n)

/-! ### The estimate -/

variable {ρ : ℝ} {m : ℕ} {T : Fin m → Test ρ} {p : Fin m → E3}
  (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
include hp

/-- The projections `Γ` of any two sites commute. -/
theorem commute_Γ (i j : Fin m) (n : ℕ) :
    Commute (empt ((T i).modes (p i)) n) (empt ((T j).modes (p j)) n) := by
  by_cases h : i = j
  · rw [h]
  refine commute_empt (M := empt ((T i).modes (p i))) (fun w hw => ?_)
    (fun n => ((T i).empt_proj (p i) n).1) n
  obtain ⟨k, rfl⟩ := (mem_modes T p).1 hw
  exact pass_Γ hp (Ne.symm h) k

variable (T p) in
/-- The mode `f_i` of the site `j`. -/
def modeF (j : Fin m) (i : Fin 8) : Orbital := mode T p j (Sum.inl (Sum.inl i))

variable (T p) in
/-- The mode `g_i` of the site `j`. -/
def modeG (j : Fin m) (i : Fin 8) : Orbital := mode T p j (Sum.inl (Sum.inr i))

/-- The filters `S` at the sites `s 0, s 1, …`. -/
def filtOfS {q : ℕ} (s : Fin q → Fin m) (hs : Function.Injective s) : Filt q (Fin 8 × Fin 8) where
  X k := (T (s k)).S (p (s k))
  Γ k := empt ((T (s k)).modes (p (s k)))
  B k c _ := two (modeF T p (s k) c.1) (modeG T p (s k) c.2)
  zero _ := rfl
  one _ := rfl
  two' k M := by
    rw [Fintype.sum_prod_type]
    rfl
  passX k k' h c M := by
    have h' : s k' ≠ s k := fun e => h (hs e).symm
    exact Pass.two (pass_S hp h' _) (pass_S hp h' _) M
  passΓ k k' h c M := by
    have h' : s k ≠ s k' := fun e => h (hs e)
    exact Pass.two (pass_Γ hp h' _) (pass_Γ hp h' _) M
  sa k M := ((T (s k)).empt_proj (p (s k)) M).1

/-- The filters `8 T` at the sites `s 0, s 1, …`. -/
def filtOfT {q : ℕ} (s : Fin q → Fin m) (hs : Function.Injective s) : Filt q Unit where
  X k n := (8 : ℂ) • (T (s k)).T (p (s k)) n
  Γ k := empt ((T (s k)).modes (p (s k)))
  B k _ _ := ∑ i, two (modeF T p (s k) i) (modeG T p (s k) i)
  zero _ := smul_zero _
  one _ := smul_zero _
  two' k M := by
    rw [Fintype.sum_unique]
    change (8 : ℂ) • ((1 / 8 : ℂ) • _) = _
    rw [smul_smul, show (8 : ℂ) * (1 / 8) = 1 by norm_num, one_smul]
    rfl
  passX k k' h c M := by
    have h' : s k' ≠ s k := fun e => h (hs e).symm
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := Pass.two (M := (T (s k')).T (p (s k')))
      (pass_T hp h' (Sum.inl (Sum.inl i))) (pass_T hp h' (Sum.inl (Sum.inr i))) M
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    exact congrArg ((8 : ℂ) • ·) h2
  passΓ k k' h c M := by
    have h' : s k ≠ s k' := fun e => h (hs e)
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Pass.two (pass_Γ hp h' _) (pass_Γ hp h' _) M
  sa k M := ((T (s k)).empt_proj (p (s k)) M).1

omit hp in
/-- The labels of the modes `f_i`, `g_i` of the sites `s k` are all different. -/
theorem twoModes_injective {q : ℕ} (s : Fin q → Fin m) (hs : Function.Injective s) :
    Function.Injective (Sum.elim
      (fun c : Fin q × Fin 8 => (⟨s c.1, Sum.inl (Sum.inl c.2)⟩ : Σ j : Fin m, Idx T j))
      (fun c : Fin q × Fin 8 => ⟨s c.1, Sum.inl (Sum.inr c.2)⟩)) := by
  have key : ∀ (j j' : Fin m) (k : Idx T j) (k' : Idx T j'),
      (⟨j, k⟩ : Σ j : Fin m, Idx T j) = ⟨j', k'⟩ → j = j' ∧ HEq k k' :=
    fun _ _ _ _ h => Sigma.mk.inj_iff.1 h
  rintro (⟨k, i⟩ | ⟨k, i⟩) (⟨k', i'⟩ | ⟨k', i'⟩) h <;>
    obtain ⟨h1, h2⟩ := key _ _ _ _ h <;>
    obtain rfl := hs h1 <;>
    have h3 := eq_of_heq h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h3 <;>
    subst h3 <;> rfl

/-- The product of the filters `T` is bounded by that of the filters `S`, on the range of a
projection that lives on other sites. -/
theorem claim {N K r : ℕ} (u : Fin K → Fin N → Orbital) (hu : ∀ i, Orthonormal ℂ (u i))
    (rs : Fin K → ℕ) (hrs : ∀ i, rs i ≤ r) {x : ℝ} (hr : 1 ≤ r) (hx : (r : ℝ) ≤ x) {w : Sec N}
    (hw : w ∈ listSpace u rs) {q : ℕ} (s : Fin q → Fin m) (hs : Function.Injective s)
    (hq : (q : ℝ) ≤ x) (Ys : List Op)
    (hpass : ∀ Y ∈ Ys, ∀ (k : Fin q) (a : Idx T (s k)), Pass (mode T p (s k) a) Y)
    (hstar : ∀ n, IsStarProjection (Ys.map fun Y => Y n).prod)
    (heig : ∀ Y ∈ Ys, ∀ (n : ℕ) (φ : Fin n → Orbital), Adapted T p φ → Eig (Y n) (slater φ)) :
    (inner ℂ ((Ys.map fun Y => Y N).prod w)
        (prodOp (fun k => (T (s k)).T (p (s k))) N ((Ys.map fun Y => Y N).prod w)) : ℂ).re
      ≤ K * rk r x * (1 / 2) ^ q *
        (inner ℂ ((Ys.map fun Y => Y N).prod w)
          (prodOp (fun k => (T (s k)).S (p (s k))) N ((Ys.map fun Y => Y N).prod w)) : ℂ).re := by
  set Q : Op := fun n => (Ys.map fun Y => Y n).prod with hQ
  change (inner ℂ (Q N w) (prodOp (fun k => (T (s k)).T (p (s k))) N (Q N w)) : ℂ).re
    ≤ K * rk r x * (1 / 2) ^ q *
      (inner ℂ (Q N w) (prodOp (fun k => (T (s k)).S (p (s k))) N (Q N w)) : ℂ).re
  have hrk : 0 ≤ rk r x := le_trans zero_le_one (one_le_rk hr hx)
  have h8 : ∀ n, prodOp (filtOfT (T := T) hp s hs).X n
      = (8 : ℂ) ^ q • prodOp (fun k => (T (s k)).T (p (s k))) n := by
    intro n
    have : ∀ (q : ℕ) (Z : Fin q → Op), prodOp (fun k n => (8 : ℂ) • Z k n) n
        = (8 : ℂ) ^ q • prodOp Z n := by
      intro q
      induction q with
      | zero => intro Z; rw [prodOp_zero, prodOp_zero, pow_zero, one_smul]
      | succ q ih =>
        intro Z
        have h := ih (Fin.tail Z)
        rw [prodOp_succ, prodOp_succ Z]
        change ((8 : ℂ) • Z 0 n) ∘L prodOp (fun k n => (8 : ℂ) • Fin.tail Z k n) n = _
        rw [h, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
          pow_succ']
    exact this q _
  by_cases hN : N < 2 * q
  · have h0 : prodOp (fun k => (T (s k)).T (p (s k))) N = 0 := by
      have h := (filtOfT (T := T) hp s hs).prod_eq_zero hN
      rw [h8] at h
      refine (inv_smul_smul₀ (pow_ne_zero q (by norm_num : (8 : ℂ) ≠ 0)) _).symm.trans ?_
      rw [h, smul_zero]
    have hS : prodOp (fun k => (T (s k)).S (p (s k))) N = 0 :=
      (filtOfS (T := T) hp s hs).prod_eq_zero hN
    rw [h0, hS]
    simp
  obtain ⟨n, rfl⟩ : ∃ n, N = deg n q := ⟨N - 2 * q, by rw [deg_eq]; omega⟩
  -- the chains
  set a : (Fin q → Fin 8) → Fin q → Orbital := fun i k => modeF T p (s k) (i k) with ha
  set b : (Fin q → Fin 8) → Fin q → Orbital := fun i k => modeG T p (s k) (i k) with hb
  set D : (Fin q → Fin 8) → (Fin q → Fin 8) → (Sec (deg n q) →L[ℂ] Sec n) :=
    fun i l => lowerTwo n q (a i) (b l) with hD
  set G : Sec n →L[ℂ] Sec n := prodOp (fun k => empt ((T (s k)).modes (p (s k)))) n with hGdef
  have hG : IsStarProjection G := by
    refine list_star (fun A hA B hB => ?_) (fun A hA => ?_)
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hA
      obtain ⟨k', rfl⟩ := List.mem_ofFn.1 hB
      exact commute_Γ hp _ _ n
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hA
      have h := (T (s k)).empt_proj (p (s k)) n
      exact ⟨h.2.1, h.1⟩
  have hQs : ∀ n, IsStarProjection (Q n) := hstar
  set y : Sec (deg n q) := Q (deg n q) w with hy
  set χ : (Fin q → Fin 8) → (Fin q → Fin 8) → Sec n := fun i l => G (D i l y) with hχ
  -- the side with `S`
  have hS : (inner ℂ y (prodOp (fun k => (T (s k)).S (p (s k))) (deg n q) y) : ℂ).re
      = ∑ i, ∑ l, ‖χ i l‖ ^ 2 := by
    have h : prodOp (fun k => (T (s k)).S (p (s k))) (deg n q)
        = ∑ c : Fin q → Fin 8 × Fin 8,
          adjoint (D (fun k => (c k).1) (fun k => (c k).2)) ∘L G
            ∘L D (fun k => (c k).1) (fun k => (c k).2) :=
      (filtOfS (T := T) hp s hs).prod_eq n
    rw [h, sum_apply, inner_sum, Complex.re_sum, ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 8) (fun _ => Fin 8))]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact re_inner_sandwich hG _ _
  -- the side with `T`
  have hT : (8 : ℝ) ^ q * (inner ℂ y (prodOp (fun k => (T (s k)).T (p (s k))) (deg n q) y) : ℂ).re
      = ‖∑ i, χ i i‖ ^ 2 := by
    have h := (filtOfT (T := T) hp s hs).prod_eq n
    rw [h8, Fintype.sum_unique] at h
    have hl : (lower n q fun k => (filtOfT (T := T) hp s hs).B k
        ((default : Fin q → Unit) k)) = ∑ i : Fin q → Fin 8, D i i :=
      lower_sum n q fun k i _ => two (modeF T p (s k) i) (modeG T p (s k) i)
    rw [hl] at h
    have h' := congrArg (fun A => (inner ℂ y (A y) : ℂ).re) h
    rw [show ((8 : ℂ) ^ q) = (((8 : ℝ) ^ q : ℝ) : ℂ) by push_cast; rfl,
      smul_apply, inner_smul_right, Complex.re_ofReal_mul] at h'
    have h2 : ‖∑ i, χ i i‖ ^ 2 = ‖G ((∑ i : Fin q → Fin 8, D i i) y)‖ ^ 2 := by
      rw [sum_apply, map_sum]
    rw [h', h2]
    exact re_inner_sandwich hG _ _
  -- the basis
  set e : Fin (Fintype.card (Σ j : Fin m, Idx T j)) → Orbital :=
    fun c => mode T p ((Fintype.equivFin (Σ j : Fin m, Idx T j)).symm c).1
      ((Fintype.equivFin (Σ j : Fin m, Idx T j)).symm c).2 with he
  have heo : Orthonormal ℂ e :=
    (mode_orthonormal hp).comp _ (Fintype.equivFin (Σ j : Fin m, Idx T j)).symm.injective
  obtain ⟨ι, bs, hbs⟩ := exists_slater_basis heo n
  -- the bound for one element of the basis
  have hkey : ∀ ν, ‖(inner ℂ (bs ν) (∑ i, χ i i) : ℂ)‖ ^ 2
      ≤ K * rk r x * 4 ^ q * ∑ i, ∑ l, ‖(inner ℂ (bs ν) (χ i l) : ℂ)‖ ^ 2 := by
    intro ν
    obtain ⟨φ, hφ, hbν, hdich⟩ := hbs ν
    have had : Adapted T p φ := by
      refine ⟨hφ, fun j k i => ?_⟩
      have hec : e (Fintype.equivFin (Σ j : Fin m, Idx T j) ⟨j, k⟩) = mode T p j k := by
        have key : ∀ z : Σ j : Fin m, Idx T j, z = ⟨j, k⟩ → mode T p z.1 z.2 = mode T p j k := by
          rintro z rfl
          rfl
        exact key _ (Equiv.symm_apply_apply _ _)
      rcases hdich i with ⟨c, hc⟩ | h
      · by_cases h : c = Fintype.equivFin (Σ j : Fin m, Idx T j) ⟨j, k⟩
        · left; rw [← hc, h, hec]
        · right; rw [← hec, ← hc]; exact heo.2 (Ne.symm h)
      · right; rw [← hec]; exact h _
    set C : Matrix (Fin q → Fin 8) (Fin q → Fin 8) ℂ :=
      Matrix.of fun i l => (inner ℂ (bs ν) (χ i l) : ℂ) with hC
    have htr : (inner ℂ (bs ν) (∑ i, χ i i) : ℂ) = C.trace := by
      rw [inner_sum]
      rfl
    have hsum : 0 ≤ ∑ i, ∑ l, ‖C i l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrank : (C.rank : ℝ) ≤ K * rk r x * 4 ^ q := by
      have hmove : ∀ i l, C i l = inner ℂ (Q n (G (bs ν))) (D i l w) := by
        intro i l
        have hpassQ : ∀ (k : Fin q) (a' : Idx T (s k)), Pass (mode T p (s k) a') Q := by
          intro k a' M
          have key : ∀ (Zs : List Op), (∀ Y ∈ Zs, Pass (mode T p (s k) a') Y) →
              Pass (mode T p (s k) a') (fun n => (Zs.map fun Y => Y n).prod) := by
            intro Zs
            induction Zs with
            | nil =>
              intro _ M
              exact (ContinuousLinearMap.comp_id _).trans (ContinuousLinearMap.id_comp _).symm
            | cons Y Zs ih =>
              intro h M
              have h1 := h Y List.mem_cons_self M
              have h2 := ih (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)) M
              simp only [List.map_cons, List.prod_cons]
              change (ann (mode T p (s k) a') : Sec (M + 1) →L[ℂ] Sec M) ∘L
                (Y (M + 1) ∘L (Zs.map fun Y => Y (M + 1)).prod)
                = (Y M ∘L (Zs.map fun Y => Y M).prod) ∘L ann (mode T p (s k) a')
              rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc, h2,
                ContinuousLinearMap.comp_assoc]
          exact key Ys (fun Y hY => hpass Y hY k a') M
        have hDQ : D i l ∘L Q (deg n q) = Q n ∘L D i l :=
          lower_comp n q _ Q fun k M => Pass.two (hpassQ k _) (hpassQ k _) M
        have hDQ' : D i l y = Q n (D i l w) := congrArg (fun A => A w) hDQ
        change (inner ℂ (bs ν) (G (D i l y)) : ℂ) = _
        rw [hDQ', ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hG.isSelfAdjoint.star_eq,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          (hQs n).isSelfAdjoint.star_eq]
      by_cases h0 : Q n (G (bs ν)) = 0
      · have hC0 : C = 0 := by
          ext i l
          rw [hmove, h0, inner_zero_left, Matrix.zero_apply]
        rw [hC0, Matrix.rank_zero, Nat.cast_zero]
        positivity
      have hEigG : ∀ A ∈ List.ofFn (fun k => empt ((T (s k)).modes (p (s k))) n),
          Eig A (bs ν) := by
        intro A hA
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hA
        rw [hbν]
        exact had.eig_Γ (s k)
      have hGne : G (bs ν) ≠ 0 := fun h => h0 (by rw [h, map_zero])
      have hfree : ∀ (k : Fin q) (a' : Idx T (s k)) i, φ i ≠ mode T p (s k) a' := by
        intro k a' i hi
        apply hGne
        refine list_kill hEigG (A₀ := empt ((T (s k)).modes (p (s k))) n)
          (List.mem_ofFn.2 ⟨k, rfl⟩) ?_
        rw [hbν]
        exact had.Γ_eq_zero hi
      have hGbs : G (bs ν) = bs ν := by
        have h : Eig G (bs ν) := eig_list hEigG
        exact h.resolve_left hGne
      have hQbs : Q n (bs ν) = bs ν := by
        have h : Eig (Q n) (bs ν) := by
          refine eig_list fun A hA => ?_
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hA
          rw [hbν]
          exact heig Y hY n φ had
        refine h.resolve_left fun h => h0 ?_
        rw [hGbs, h]
      have ho : Orthonormal ℂ (Sum.elim (Sum.elim
          (fun c : Fin q × Fin 8 => modeF T p (s c.1) c.2)
          (fun c : Fin q × Fin 8 => modeG T p (s c.1) c.2)) φ) := by
        have h1 : Orthonormal ℂ (Sum.elim (fun c : Fin q × Fin 8 => modeF T p (s c.1) c.2)
            (fun c : Fin q × Fin 8 => modeG T p (s c.1) c.2)) := by
          have h := (mode_orthonormal (T := T) hp).comp _ (twoModes_injective (T := T) s hs)
          convert h using 1
          funext c
          rcases c with c | c <;> rfl
        refine orthonormal_sum h1 hφ fun c i => ?_
        rcases c with ⟨k, j⟩ | ⟨k, j⟩
        · exact (had.dich (s k) _ i).resolve_left (hfree k _ i)
        · exact (had.dich (s k) _ i).resolve_left (hfree k _ i)
      have hCo : C = Matrix.of fun i l : Fin q → Fin 8 =>
          (inner ℂ (slater (raise q (a i) (b l) φ)) w : ℂ) := by
        ext i l
        rw [Matrix.of_apply, hmove, hGbs, hQbs, hbν, ← adjoint_lowerTwo,
          ContinuousLinearMap.adjoint_inner_left]
      have h := rank_raise (A := fun k j => modeF T p (s k) j)
        (B := fun k j => modeG T p (s k) j) ho u hu rs hrs hw
      rw [hCo]
      calc _ ≤ ((K * (∑ l ∈ Finset.range (min r (2 * q) + 1),
            (16 * q).choose l * (2 * q + r).choose (2 * q - l)) * 4 ^ q : ℕ) : ℝ) :=
            Nat.cast_le.2 h
        _ ≤ K * rk r x * 4 ^ q := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            gcongr
            exact count_le hr hq hx
    rw [htr]
    exact (trace_sq_le C).trans (mul_le_mul_of_nonneg_right hrank hsum)
  have hmain : ‖∑ i, χ i i‖ ^ 2 ≤ K * rk r x * 4 ^ q * ∑ i, ∑ l, ‖χ i l‖ ^ 2 := by
    refine hasSum_le hkey (hasSum_sq bs _) (HasSum.mul_left _ ?_)
    exact hasSum_sum fun i _ => hasSum_sum fun l _ => hasSum_sq bs _
  rw [hS]
  rw [← hT] at hmain
  have h48 : (8 : ℝ) ^ q * (1 / 2) ^ q = 4 ^ q := by
    rw [← mul_pow]
    norm_num
  refine le_of_mul_le_mul_left (hmain.trans_eq ?_) (pow_pos (by norm_num : (0 : ℝ) < 8) q)
  rw [← h48]
  ring

end Results.Wall.ListBoundAux
