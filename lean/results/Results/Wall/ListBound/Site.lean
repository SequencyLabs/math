import Results.Wall.ListBound.Product

/-! The operators of one site: what passes the annihilators of the other sites, and how they act
on determinants of orbitals that are adapted to the modes. -/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn AntisymL2 L2Spin)
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Results.Wall.ListBoundAux

/-! ### Operators that keep or kill a vector -/

/-- `A y` is `0` or `y`. -/
def Eig {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (A : H →L[ℂ] H) (y : H) : Prop :=
  A y = 0 ∨ A y = y

section Eig

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {A B : H →L[ℂ] H} {y : H}

/-- The identity keeps `y`. -/
theorem Eig.one : Eig (1 : H →L[ℂ] H) y := Or.inr rfl

/-- Closed under products. -/
theorem Eig.mul (hA : Eig A y) (hB : Eig B y) : Eig (A * B) y := by
  unfold Eig at *
  rw [mul_apply_eq_comp]
  rcases hB with h | h <;> rw [h]
  · exact Or.inl (map_zero A)
  · exact hA

/-- Closed under complements. -/
theorem Eig.one_sub (hA : Eig A y) : Eig (1 - A) y := by
  unfold Eig at *
  rw [sub_apply, one_apply_eq_self]
  rcases hA with h | h <;> rw [h]
  · exact Or.inr (sub_zero y)
  · exact Or.inl (sub_self y)

/-- Passes to multiples of `y`. -/
theorem Eig.smul (hA : Eig A y) (c : ℂ) : Eig A (c • y) := by
  unfold Eig at *
  rcases hA with h | h <;> rw [map_smul, h]
  · exact Or.inl (smul_zero c)
  · exact Or.inr rfl

/-- An idempotent that maps `y` to a multiple of `y` keeps or kills `y`. -/
theorem eig_of_idem (hA : A * A = A) (c : ℂ) (h : A y = c • y) : Eig A y := by
  have h2 : A (A y) = A y := by rw [← mul_apply_eq_comp, hA]
  rw [h, map_smul, h, smul_smul] at h2
  have h3 : (c * c - c) • y = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have h5 : c * (c - 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 h5 with h6 | h6
    · left; rw [h, h6, zero_smul]
    · right; rw [h, sub_eq_zero.1 h6, one_smul]
  · left; rw [h4, map_zero]

end Eig

/-! ### Passing annihilators -/

/-- `a(φ) M = M a(φ)` in every degree. -/
def Pass (φ : Orbital) (M : Op) : Prop :=
  ∀ n, (ann φ : Sec (n + 1) →L[ℂ] Sec n) ∘L M (n + 1) = M n ∘L ann φ

/-- A pair of annihilators passes. -/
theorem Pass.two {φ ψ : Orbital} {M : Op} (h : Pass φ M) (h' : Pass ψ M) (n : ℕ) :
    (two φ ψ : Sec (n + 2) →L[ℂ] Sec n) ∘L M (n + 2) = M n ∘L Results.Wall.two φ ψ := by
  unfold Results.Wall.two
  rw [ContinuousLinearMap.comp_assoc, h (n + 1), ← ContinuousLinearMap.comp_assoc, h' n,
    ContinuousLinearMap.comp_assoc]

/-- `a(φ)` passes `a*(w) a(w)` if `w ⊥ φ`. -/
theorem pass_num {φ w : Orbital} (h : (inner ℂ φ w : ℂ) = 0) : Pass φ (num w) := by
  intro n
  cases n with
  | zero =>
    have h0 := car_zero φ w
    rw [h, zero_smul] at h0
    change (ann φ : Sec 1 →L[ℂ] Sec 0) ∘L ((cre w : Sec 0 →L[ℂ] Sec 1) ∘L ann w)
      = (0 : Sec 0 →L[ℂ] Sec 0) ∘L ann φ
    rw [← ContinuousLinearMap.comp_assoc, h0, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.zero_comp]
  | succ n =>
    have h0 := car φ w n
    rw [h, zero_smul] at h0
    have h1 : (ann φ : Sec (n + 2) →L[ℂ] Sec (n + 1)) ∘L (cre w : Sec (n + 1) →L[ℂ] Sec (n + 2))
        = -((cre w : Sec n →L[ℂ] Sec (n + 1)) ∘L ann φ) := eq_neg_of_add_eq_zero_left h0
    change (ann φ : Sec (n + 2) →L[ℂ] Sec (n + 1)) ∘L
        ((cre w : Sec (n + 1) →L[ℂ] Sec (n + 2)) ∘L ann w)
      = ((cre w : Sec n →L[ℂ] Sec (n + 1)) ∘L ann w) ∘L ann φ
    rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    have h2 : (ann φ : Sec (n + 1) →L[ℂ] Sec n) ∘L (ann w : Sec (n + 2) →L[ℂ] Sec (n + 1))
        = -((ann w : Sec (n + 1) →L[ℂ] Sec n) ∘L ann φ) := two_anti w φ n
    rw [h2, ContinuousLinearMap.comp_neg, neg_neg]

/-- The first factor of `empt`. -/
theorem empt_cons (w : Orbital) (ws : List Orbital) (n : ℕ) :
    empt (w :: ws) n = (1 - num w n) * empt ws n := by
  simp only [empt, List.map_cons, List.prod_cons]

/-- `empt` of no modes. -/
theorem empt_nil (n : ℕ) : empt [] n = 1 := rfl

/-- `a(φ)` passes `empt ws` if `φ` is orthogonal to `ws`. -/
theorem pass_empt {φ : Orbital} {ws : List Orbital} (h : ∀ w ∈ ws, (inner ℂ φ w : ℂ) = 0) :
    Pass φ (empt ws) := by
  induction ws with
  | nil =>
    intro n
    rw [empt_nil, empt_nil]
    exact (ContinuousLinearMap.comp_id _).trans (ContinuousLinearMap.id_comp _).symm
  | cons w ws ih =>
    intro n
    have h1 := pass_num (h w List.mem_cons_self) n
    have h2 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) n
    have h3 : (ann φ : Sec (n + 1) →L[ℂ] Sec n) ∘L (1 - num w (n + 1))
        = (1 - num w n) ∘L ann φ := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, h1]
      exact congrArg (· - _) ((ContinuousLinearMap.comp_id _).trans
        (ContinuousLinearMap.id_comp _).symm)
    rw [empt_cons, empt_cons]
    change (ann φ : Sec (n + 1) →L[ℂ] Sec n) ∘L ((1 - num w (n + 1)) ∘L empt ws (n + 1))
      = ((1 - num w n) ∘L empt ws n) ∘L ann φ
    rw [← ContinuousLinearMap.comp_assoc, h3, ContinuousLinearMap.comp_assoc, h2,
      ContinuousLinearMap.comp_assoc]

/-! ### The modes of the sites -/

variable {ρ : ℝ} {m : ℕ} (T : Fin m → Test ρ) (p : Fin m → E3)

/-- The labels of the modes of the site `j`. -/
abbrev Idx (j : Fin m) : Type := (Fin 8 ⊕ Fin 8) ⊕ Fin (T j).m

/-- The modes of the site `j`, moved to `p j`. -/
def mode (j : Fin m) (k : Idx T j) : Orbital :=
  shiftOrb (p j) (Sum.elim (Sum.elim (T j).f (T j).g) (T j).h k)

/-- The list `modes` consists of the modes. -/
theorem mem_modes {j : Fin m} {w : Orbital} :
    w ∈ (T j).modes (p j) ↔ ∃ k, w = mode T p j k := by
  simp only [Test.modes, List.mem_map, List.mem_append, List.mem_ofFn]
  constructor
  · rintro ⟨v, (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩, rfl⟩
    · exact ⟨Sum.inl (Sum.inl i), rfl⟩
    · exact ⟨Sum.inl (Sum.inr i), rfl⟩
    · exact ⟨Sum.inr i, rfl⟩
  · rintro ⟨(i | i) | i, rfl⟩
    · exact ⟨_, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · exact ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩

/-- Each mode is in the list. -/
theorem mode_mem (j : Fin m) (k : Idx T j) : mode T p j k ∈ (T j).modes (p j) :=
  (mem_modes T p).2 ⟨k, rfl⟩

/-- The modes of a site are supported in its window. -/
theorem mode_supp (j : Fin m) (k : Idx T j) : SuppIn (win ρ (p j)) (mode T p j k) := by
  obtain ⟨φ', _, _, hsupp, hae⟩ := (T j).smooth k
  have h0 : ∀ᵐ x : E3, x ∉ win ρ 0 → (Sum.elim (Sum.elim (T j).f (T j).g) (T j).h k) x = 0 := by
    filter_upwards [hae] with x hx hxU
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxU (hsupp h)
  filter_upwards [shiftOrb_ae (p j) (Sum.elim (Sum.elim (T j).f (T j).g) (T j).h k),
    (measurePreserving_sub_right volume (p j)).quasiMeasurePreserving.ae h0] with x h1 h2 hx
  change shiftOrb (p j) _ x = 0
  rw [h1]
  refine h2 fun h => hx ?_
  simpa [win, Metric.mem_ball, dist_eq_norm] using h

/-- Orbitals with disjoint supports are orthogonal. -/
theorem inner_of_disjoint {U V : Set E3} (h : Disjoint U V) {φ χ : Orbital} (hφ : SuppIn U φ)
    (hχ : SuppIn V χ) : (inner ℂ φ χ : ℂ) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hφ, hχ] with x h1 h2
  by_cases hx : x ∈ U
  · rw [h2 (Set.disjoint_left.1 h hx), inner_zero_right, Pi.zero_apply]
  · rw [h1 hx, inner_zero_left, Pi.zero_apply]

section Separated

variable {T p} (hp : ∀ i j, i ≠ j → 20 * ρ ≤ ‖p i - p j‖)
include T hp

/-- The windows of different sites are disjoint. -/
theorem win_disjoint {i j : Fin m} (h : i ≠ j) : Disjoint (win ρ (p i)) (win ρ (p j)) := by
  have h0 := (T i).rho_pos
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm]
  linarith [hp i j h]

/-- A mode of one site vanishes on the windows of the others. -/
theorem mode_supp_compl {i j : Fin m} (h : i ≠ j) (k : Idx T j) :
    SuppIn (win ρ (p i))ᶜ (mode T p j k) := by
  filter_upwards [mode_supp T p j k] with x hx hxi
  exact hx (Set.disjoint_left.1 (win_disjoint (T := T) hp h) (not_not.1 hxi))

/-- All modes of all sites together are orthonormal. -/
theorem mode_orthonormal :
    Orthonormal ℂ fun x : Σ j : Fin m, Idx T j => mode T p x.1 x.2 := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    have h1 := orthonormal_iff_ite.1 (T i).orth a b
    simp only [mode, inner_shiftOrb]
    rw [h1]
    simp
  · rw [ite_eq_right fun e => h (congrArg Sigma.fst e)]
    exact inner_of_disjoint (win_disjoint (T := T) hp h) (mode_supp T p i a) (mode_supp T p j b)

/-- Modes of different sites are orthogonal. -/
theorem mode_inner_ne {i j : Fin m} (h : i ≠ j) (a : Idx T i) (b : Idx T j) :
    (inner ℂ (mode T p i a) (mode T p j b) : ℂ) = 0 :=
  inner_of_disjoint (win_disjoint (T := T) hp h) (mode_supp T p i a) (mode_supp T p j b)

/-- `Γ` of a site passes the annihilators of the other sites. -/
theorem pass_Γ {i j : Fin m} (h : j ≠ i) (k : Idx T j) :
    Pass (mode T p j k) (empt ((T i).modes (p i))) := by
  refine pass_empt fun w hw => ?_
  obtain ⟨k', rfl⟩ := (mem_modes T p).1 hw
  exact mode_inner_ne (T := T) hp h k k'

/-- So does `S`. -/
theorem pass_S {i j : Fin m} (h : i ≠ j) (k : Idx T j) :
    Pass (mode T p j k) ((T i).S (p i)) := fun n =>
  (((T i).S_local (p i)) n _ (mode_supp_compl (T := T) hp h k)).1

/-- So does `T`. -/
theorem pass_T {i j : Fin m} (h : i ≠ j) (k : Idx T j) :
    Pass (mode T p j k) ((T i).T (p i)) := fun n =>
  (((T i).T_local (p i)) n _ (mode_supp_compl (T := T) hp h k)).1

end Separated

/-! ### Determinants of adapted orbitals -/

variable {T p}

variable (T p) in
/-- Orthonormal orbitals, each of which is a given mode or orthogonal to it. -/
structure Adapted {n : ℕ} (φ : Fin n → Orbital) : Prop where
  orth : Orthonormal ℂ φ
  dich : ∀ (j : Fin m) (k : Idx T j) (i : Fin n),
    φ i = mode T p j k ∨ (inner ℂ (mode T p j k) (φ i) : ℂ) = 0


/-- A sub-family of adapted orbitals is adapted. -/
theorem Adapted.comp {n n' : ℕ} {φ : Fin n → Orbital} (h : Adapted T p φ) {f : Fin n' → Fin n}
    (hf : Function.Injective f) : Adapted T p (φ ∘ f) :=
  ⟨h.orth.comp f hf, fun j k i => h.dich j k (f i)⟩

/-- A mode is one of the orbitals, or all of them are orthogonal to it. -/
theorem Adapted.cases {n : ℕ} {φ : Fin n → Orbital} (h : Adapted T p φ) (j : Fin m)
    (k : Idx T j) : (∃ i, φ i = mode T p j k) ∨
      ∀ i, (inner ℂ (mode T p j k) (φ i) : ℂ) = 0 := by
  by_cases h' : ∃ i, φ i = mode T p j k
  · exact Or.inl h'
  · exact Or.inr fun i => (h.dich j k i).resolve_left fun e => h' ⟨i, e⟩

/-- `a*(w) a(w)` keeps or kills an adapted determinant. -/
theorem Adapted.eig_num {n : ℕ} {φ : Fin n → Orbital} (h : Adapted T p φ) (j : Fin m)
    (k : Idx T j) : Eig (num (mode T p j k) n) (slater φ) := by
  rcases h.cases j k with h' | h'
  · exact Or.inr ((num_slater h.orth _).1 h')
  · exact Or.inl ((num_slater h.orth _).2 h')

/-- So does `empt ws`. -/
theorem eig_empt_list {n : ℕ} {y : Sec n} {ws : List Orbital} (h : ∀ w ∈ ws, Eig (num w n) y) :
    Eig (empt ws n) y := by
  induction ws with
  | nil => exact Eig.one
  | cons w ws ih =>
    rw [empt_cons]
    exact Eig.mul (h w List.mem_cons_self).one_sub
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- `empt ws` kills a vector that has one of the modes occupied. -/
theorem empt_list_eq_zero {n : ℕ} {y : Sec n} {ws : List Orbital}
    (h : ∀ w ∈ ws, Eig (num w n) y) {w₀ : Orbital} (h₀ : w₀ ∈ ws) (h₁ : num w₀ n y = y) :
    empt ws n y = 0 := by
  induction ws with
  | nil => exact absurd h₀ List.not_mem_nil
  | cons w ws ih =>
    have htail : ∀ w ∈ ws, Eig (num w n) y := fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [empt_cons, mul_apply_eq_comp]
    rcases List.mem_cons.1 h₀ with rfl | hmem
    · rcases eig_empt_list htail with e | e
      · rw [e, map_zero]
      · rw [e, sub_apply, one_apply_eq_self, h₁, sub_self]
    · rw [ih htail hmem, map_zero]

/-- `Γ` keeps or kills an adapted determinant. -/
theorem Adapted.eig_Γ {n : ℕ} {φ : Fin n → Orbital} (h : Adapted T p φ) (j : Fin m) :
    Eig (empt ((T j).modes (p j)) n) (slater φ) := by
  refine eig_empt_list fun w hw => ?_
  obtain ⟨k, rfl⟩ := (mem_modes T p).1 hw
  exact h.eig_num j k

/-- The projection `Γ` of a site kills a determinant that contains one of its modes. -/
theorem Adapted.Γ_eq_zero {n : ℕ} {φ : Fin n → Orbital} (h : Adapted T p φ) {j : Fin m}
    {k : Idx T j} {i : Fin n} (hi : φ i = mode T p j k) :
    empt ((T j).modes (p j)) n (slater φ) = 0 := by
  refine empt_list_eq_zero (fun w hw => ?_) (mode_mem T p j k)
    ((num_slater h.orth _).1 ⟨i, hi⟩)
  obtain ⟨k', rfl⟩ := (mem_modes T p).1 hw
  exact h.eig_num j k'

/-- One term of `S` keeps or kills an adapted determinant. -/
theorem Adapted.eig_term {M : ℕ} {φ : Fin (M + 2) → Orbital} (h : Adapted T p φ) (j : Fin m)
    (a b : Idx T j) :
    Eig (adjoint (two (mode T p j a) (mode T p j b) : Sec (M + 2) →L[ℂ] Sec M) ∘L
      empt ((T j).modes (p j)) M ∘L two (mode T p j a) (mode T p j b)) (slater φ) := by
  set f := mode T p j a with hf
  set g := mode T p j b with hg
  set F : Sec (M + 2) := slater φ with hF
  unfold Eig
  simp only [ContinuousLinearMap.comp_apply]
  have h2 : (two f g : Sec (M + 2) →L[ℂ] Sec M) F
      = (ann g : Sec (M + 1) →L[ℂ] Sec M) ((ann f : Sec (M + 2) →L[ℂ] Sec (M + 1)) F) := rfl
  rcases h.cases j a with ⟨k, hk⟩ | h0
  swap
  · have : (ann f : Sec (M + 2) →L[ℂ] Sec (M + 1)) F = 0 := ann_slater_orth f φ h0
    left
    rw [h2, this, map_zero, map_zero, map_zero]
  have h1 : (ann f : Sec (M + 2) →L[ℂ] Sec (M + 1)) F
      = ((-1 : ℂ) ^ (k : ℕ)) • slater (φ ∘ k.succAbove) := by
    rw [hf, ← hk]
    exact ann_slater_mem h.orth k
  have h' : Adapted T p (φ ∘ k.succAbove) := h.comp Fin.succAbove_right_injective
  rcases h'.cases j b with ⟨k', hk'⟩ | h0
  swap
  · have : (ann g : Sec (M + 1) →L[ℂ] Sec M) (slater (φ ∘ k.succAbove)) = 0 :=
      ann_slater_orth g _ h0
    left
    rw [h2, h1, map_smul, this, smul_zero, map_zero, map_zero]
  have h3 : (ann g : Sec (M + 1) →L[ℂ] Sec M) (slater (φ ∘ k.succAbove))
      = ((-1 : ℂ) ^ (k' : ℕ)) • slater ((φ ∘ k.succAbove) ∘ k'.succAbove) := by
    rw [hg, ← hk']
    exact ann_slater_mem h'.orth k'
  have h'' : Adapted T p ((φ ∘ k.succAbove) ∘ k'.succAbove) :=
    h'.comp Fin.succAbove_right_injective
  have h4 : Eig (empt ((T j).modes (p j)) M) ((two f g : Sec (M + 2) →L[ℂ] Sec M) F) := by
    rw [h2, h1, map_smul, h3]
    exact ((h''.eig_Γ j).smul _).smul _
  rcases h4 with h4 | h4
  · left
    rw [h4, map_zero]
  right
  rw [h4, h2]
  have hadj : adjoint (two f g : Sec (M + 2) →L[ℂ] Sec M)
      = (cre f : Sec (M + 1) →L[ℂ] Sec (M + 2)) ∘L (cre g : Sec M →L[ℂ] Sec (M + 1)) :=
    ContinuousLinearMap.adjoint_comp _ _
  rw [hadj, ContinuousLinearMap.comp_apply]
  have hg1 : (cre g : Sec M →L[ℂ] Sec (M + 1))
        ((ann g : Sec (M + 1) →L[ℂ] Sec M) ((ann f : Sec (M + 2) →L[ℂ] Sec (M + 1)) F))
      = (ann f : Sec (M + 2) →L[ℂ] Sec (M + 1)) F := by
    have hn : num g (M + 1) (slater (φ ∘ k.succAbove)) = slater (φ ∘ k.succAbove) :=
      (num_slater h'.orth g).1 ⟨k', hk'⟩
    change num g (M + 1) ((ann f : Sec (M + 2) →L[ℂ] Sec (M + 1)) F) = _
    rw [h1, map_smul, hn]
  rw [hg1]
  exact (num_slater h.orth f).1 ⟨k, hk⟩

/-- `S` keeps or kills an adapted determinant. -/
theorem Adapted.eig_S {n : ℕ} {φ : Fin n → Orbital} (h : Adapted T p φ) (j : Fin m) :
    Eig ((T j).S (p j) n) (slater φ) := by
  match n, φ, h with
  | 0, φ, _ => exact Or.inl rfl
  | 1, φ, _ => exact Or.inl rfl
  | M + 2, φ, h =>
    have hS : (T j).S (p j) (M + 2) = ∑ i : Fin 8, ∑ l : Fin 8,
        adjoint (two (mode T p j (Sum.inl (Sum.inl i))) (mode T p j (Sum.inl (Sum.inr l)))
          : Sec (M + 2) →L[ℂ] Sec M) ∘L empt ((T j).modes (p j)) M ∘L
          two (mode T p j (Sum.inl (Sum.inl i))) (mode T p j (Sum.inl (Sum.inr l))) := rfl
    have hspan : (T j).S (p j) (M + 2) (slater φ) ∈ Submodule.span ℂ {slater φ} := by
      rw [hS]
      simp only [sum_apply]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ => ?_
      rcases h.eig_term j (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr l)) with e | e
      · rw [e]; exact Submodule.zero_mem _
      · rw [e]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hspan
    exact eig_of_idem ((T j).S_proj (p j) (M + 2)).2 c hc.symm

end Results.Wall.ListBoundAux
