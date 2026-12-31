import Results.Wall.Extract.Shift
import Results.Wall.Fields

/-! Package A24: translation conjugates the operators of a test to those of the moved test. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin L2Spin)

noncomputable section

namespace Results.Wall.ExtractAux

variable {n : ℕ}

/-- `shiftOrb p φ` is `φ(· - p)` almost everywhere. -/
theorem shift_ae (p : E3) (φ : Orbital) :
    (shiftOrb p φ : E3 → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume] fun x => φ (x - p) :=
  Lp.coeFn_compMeasurePreserving φ (measurePreserving_sub_right volume p)

/-- Two translations of an orbital add up. -/
theorem shift_shift (v p : E3) (φ : Orbital) :
    shiftOrb (-v) (shiftOrb p φ) = shiftOrb (p - v) φ := by
  refine Lp.ext ?_
  filter_upwards [shift_ae (-v) (shiftOrb p φ), shift_ae (p - v) φ,
    (measurePreserving_sub_right volume (-v)).quasiMeasurePreserving.ae (shift_ae p φ)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  congr 1
  abel

/-- A translated Slater determinant is the determinant of the translated orbitals. -/
theorem tr_slater (v : E3) (φ : Fin n → Orbital) :
    tr v n (slater φ) = slater (fun i => shiftOrb (-v) (φ i)) := by
  refine sec_ext fun s => ?_
  have h1 : ∀ i j : Fin n, ∀ᵐ x : Pos n,
      (shiftOrb (-v) (φ i)) (x j) = φ i (x j + v) := fun i j => by
    have h := (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n => (volume : Measure E3))
      j).ae (shift_ae (-v) (φ i))
    refine h.mono fun x hx => ?_
    simpa only [Function.eval, sub_neg_eq_add] using hx
  have h2 : ∀ᵐ x : Pos n, ∀ i j : Fin n, (shiftOrb (-v) (φ i)) (x j) = φ i (x j + v) :=
    eventually_all.2 fun i => eventually_all.2 fun j => h1 i j
  filter_upwards [trS_ae v (slater φ) s,
    (mp n v).quasiMeasurePreserving.ae (memLp_slaterFun φ s).coeFn_toLp,
    (memLp_slaterFun (fun i => shiftOrb (-v) (φ i)) s).coeFn_toLp, h2] with x e1 e2 e3 e4
  change (((trS v (slater φ) : Sec n) : L2Spin n) s : Pos n → ℂ) x = _
  rw [e1]
  refine e2.trans (Eq.trans ?_ e3.symm)
  unfold slaterFun
  congr 2
  ext i j
  simp only [Matrix.of_apply, e4, av, Pi.add_apply]

/-- `A'` is the conjugate of `A` by the translation by `v`. -/
def Int (v : E3) {m n : ℕ} (A A' : Sec m →L[ℂ] Sec n) : Prop :=
  ∀ x, A' (tr v m x) = tr v n (A x)

/-- Conjugates compose. -/
theorem Int.comp {v : E3} {l m n : ℕ} {A A' : Sec m →L[ℂ] Sec n} {B B' : Sec l →L[ℂ] Sec m}
    (h : Int v A A') (g : Int v B B') : Int v (A ∘L B) (A' ∘L B') := fun x => by
  change A' (B' (tr v l x)) = tr v n (A (B x))
  rw [g x, h (B x)]

/-- Conjugates of adjoints. -/
theorem Int.adjoint {v : E3} {m n : ℕ} {A A' : Sec m →L[ℂ] Sec n} (h : Int v A A') :
    Int v (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint A') := fun y => by
  refine ext_inner_right ℂ fun z => ?_
  obtain ⟨x, rfl⟩ := (tr v m).surjective z
  rw [ContinuousLinearMap.adjoint_inner_left, h x, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left]

/-- Conjugates add. -/
theorem Int.add {v : E3} {m n : ℕ} {A A' B B' : Sec m →L[ℂ] Sec n} (h : Int v A A')
    (g : Int v B B') : Int v (A + B) (A' + B') := fun x => by
  rw [add_apply, add_apply, h x, g x, map_add]

/-- Conjugates subtract. -/
theorem Int.sub {v : E3} {m n : ℕ} {A A' B B' : Sec m →L[ℂ] Sec n} (h : Int v A A')
    (g : Int v B B') : Int v (A - B) (A' - B') := fun x => by
  rw [sub_apply, sub_apply, h x, g x, map_sub]

/-- Conjugates of multiples. -/
theorem Int.smul {v : E3} {m n : ℕ} {A A' : Sec m →L[ℂ] Sec n} (c : ℂ) (h : Int v A A') :
    Int v (c • A) (c • A') := fun x => by
  change c • A' (tr v m x) = tr v n (c • A x)
  rw [h x]
  exact ((tr v n).map_smul c (A x)).symm

/-- Zero is conjugated to zero. -/
theorem Int.zero (v : E3) (m n : ℕ) : Int v (0 : Sec m →L[ℂ] Sec n) 0 := fun x => by
  change (0 : Sec n) = tr v n 0
  rw [map_zero]

/-- The identity is conjugated to the identity. -/
theorem Int.one (v : E3) (n : ℕ) : Int v (1 : Sec n →L[ℂ] Sec n) 1 := fun _ => rfl

/-- Conjugates multiply. -/
theorem Int.mul {v : E3} {n : ℕ} {A A' B B' : Sec n →L[ℂ] Sec n} (h : Int v A A')
    (g : Int v B B') : Int v (A * B) (A' * B') := h.comp g

/-- Conjugates of sums. -/
theorem Int.sum {v : E3} {m n : ℕ} {ι : Type*} (s : Finset ι) {A A' : ι → Sec m →L[ℂ] Sec n}
    (h : ∀ i ∈ s, Int v (A i) (A' i)) : Int v (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Int.zero v m n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Annihilation operators under translation. -/
theorem int_ann (v : E3) (f : Orbital) (n : ℕ) :
    Int v (ann f : Sec (n + 1) →L[ℂ] Sec n) (ann (shiftOrb (-v) f)) := by
  intro x
  have key : ∀ y : Sec n, (inner ℂ (tr v n y) (ann (shiftOrb (-v) f) (tr v (n + 1) x)) : ℂ)
      = inner ℂ (tr v n y) (tr v n (ann f x)) := by
    have hd : Dense (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => slater φ)
        : Set (Sec n)) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      exact slater_dense n
    let L₁ : Sec n →L⋆[ℂ] ℂ := ((innerSL ℂ).flip (ann (shiftOrb (-v) f) (tr v (n + 1) x))).comp
      (tr v n).toContinuousLinearEquiv.toContinuousLinearMap
    let L₂ : Sec n →L⋆[ℂ] ℂ := ((innerSL ℂ).flip (tr v n (ann f x))).comp
      (tr v n).toContinuousLinearEquiv.toContinuousLinearMap
    have hL : ∀ y, L₁ y = L₂ y := by
      intro y
      have hs : Set.EqOn L₁ L₂ (Submodule.span ℂ (Set.range fun φ : Fin n → Orbital => slater φ)
          : Set (Sec n)) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨φ, rfl⟩ := hz
          change (inner ℂ (tr v n (slater φ)) (ann (shiftOrb (-v) f) (tr v (n + 1) x)) : ℂ)
            = inner ℂ (tr v n (slater φ)) (tr v n (ann f x))
          rw [LinearIsometryEquiv.inner_map_map, tr_slater,
            ← ContinuousLinearMap.adjoint_inner_left, isAnn_ann (shiftOrb (-v) f) n]
          have e : Fin.cons (shiftOrb (-v) f) (fun i => shiftOrb (-v) (φ i))
              = fun i => shiftOrb (-v) ((Fin.cons f φ : Fin (n + 1) → Orbital) i) := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          rw [e, ← tr_slater, LinearIsometryEquiv.inner_map_map, ← isAnn_ann f n φ,
            ContinuousLinearMap.adjoint_inner_left]
        | zero => simp
        | add a b _ _ ha hb => simp only [map_add, ha, hb]
        | smul c a _ ha => simp only [ContinuousLinearMap.map_smulₛₗ, ha]
      exact congrFun (Continuous.ext_on hd L₁.continuous L₂.continuous hs) y
    exact hL
  refine ext_inner_left ℂ fun z => ?_
  obtain ⟨y, rfl⟩ := (tr v n).surjective z
  exact key y

/-- Creation operators under translation. -/
theorem int_cre (v : E3) (f : Orbital) (n : ℕ) :
    Int v (cre f : Sec n →L[ℂ] Sec (n + 1)) (cre (shiftOrb (-v) f)) :=
  (int_ann v f n).adjoint

/-- `a*(w) a(w)` under translation. -/
theorem int_num (v : E3) (w : Orbital) (n : ℕ) :
    Int v (num w n) (num (shiftOrb (-v) w) n) := by
  cases n with
  | zero => exact Int.zero v 0 0
  | succ n => exact (int_cre v w n).comp (int_ann v w n)

/-- The product of the `1 - a*(w) a(w)` under translation. -/
theorem int_empt (v : E3) (ws : List Orbital) (n : ℕ) :
    Int v (empt ws n) (empt (ws.map (shiftOrb (-v))) n) := by
  induction ws with
  | nil => exact Int.one v n
  | cons w ws ih =>
    have e1 : empt (w :: ws) n = (1 - num w n) * empt ws n := by
      simp [empt]
    have e2 : empt ((w :: ws).map (shiftOrb (-v))) n
        = (1 - num (shiftOrb (-v) w) n) * empt (ws.map (shiftOrb (-v))) n := by
      simp [empt]
    rw [e1, e2]
    exact ((Int.one v n).sub (int_num v w n)).mul ih

/-- `a(g) a(f)` under translation. -/
theorem int_two (v : E3) (f g : Orbital) (n : ℕ) :
    Int v (two f g : Sec (n + 2) →L[ℂ] Sec n) (two (shiftOrb (-v) f) (shiftOrb (-v) g)) :=
  (int_ann v g n).comp (int_ann v f (n + 1))

/-- The filter `S` under translation. -/
theorem int_filtS (v : E3) (f g : Fin 8 → Orbital) (Γ Γ' : Op) (h : ∀ n, Int v (Γ n) (Γ' n))
    (n : ℕ) : Int v (filtS f g Γ n)
      (filtS (fun i => shiftOrb (-v) (f i)) (fun i => shiftOrb (-v) (g i)) Γ' n) := by
  match n with
  | 0 => exact Int.zero v 0 0
  | 1 => exact Int.zero v 1 1
  | n + 2 =>
    exact Int.sum _ fun i _ => Int.sum _ fun l _ =>
      (int_two v (f i) (g l) n).adjoint.comp ((h n).comp (int_two v (f i) (g l) n))

/-- The filter `T` under translation. -/
theorem int_filtT (v : E3) (f g : Fin 8 → Orbital) (Γ Γ' : Op) (h : ∀ n, Int v (Γ n) (Γ' n))
    (n : ℕ) : Int v (filtT f g Γ n)
      (filtT (fun i => shiftOrb (-v) (f i)) (fun i => shiftOrb (-v) (g i)) Γ' n) := by
  match n with
  | 0 => exact Int.zero v 0 0
  | 1 => exact Int.zero v 1 1
  | n + 2 =>
    have hs : Int v (∑ i, two (f i) (g i) : Sec (n + 2) →L[ℂ] Sec n)
        (∑ i, two (shiftOrb (-v) (f i)) (shiftOrb (-v) (g i))) :=
      Int.sum _ fun i _ => int_two v (f i) (g i) n
    exact Int.smul _ (hs.adjoint.comp ((h n).comp hs))

/-- The operator of a test at `p` is conjugated to the operator of the test at `p - v`. -/
theorem int_op {ρ : ℝ} (T : Test ρ) (v p : E3) (n : ℕ) : Int v (T.op p n) (T.op (p - v) n) := by
  have hf : (fun i => shiftOrb (p - v) (T.f i))
      = fun i => shiftOrb (-v) (shiftOrb p (T.f i)) := by
    funext i; rw [shift_shift]
  have hg : (fun i => shiftOrb (p - v) (T.g i))
      = fun i => shiftOrb (-v) (shiftOrb p (T.g i)) := by
    funext i; rw [shift_shift]
  have hm : T.modes (p - v) = (T.modes p).map (shiftOrb (-v)) := by
    unfold Test.modes
    rw [List.map_map]
    refine List.map_congr_left fun φ _ => ?_
    exact (shift_shift v p φ).symm
  have he : ∀ n, Int v (empt (T.modes p) n) (empt (T.modes (p - v)) n) := fun n => by
    rw [hm]; exact int_empt v _ n
  unfold Test.op
  rw [hf, hg]
  exact (Int.smul _ (int_filtT v _ _ _ _ he n)).sub (Int.smul _ (int_filtS v _ _ _ _ he n))

/-- The operator of all sites under translation. -/
theorem int_siteOp {ρ : ℝ} {k m : ℕ} (T : Fin k → Test ρ) (p : Fin m → E3)
    (w : Fin m → Fin k → ℝ) (v : E3) (n : ℕ) :
    Int v (siteOp T p w n) (siteOp T (fun j => p j - v) w n) :=
  Int.sum _ fun j _ => Int.sum _ fun α _ => Int.smul _ (int_op (T α) v (p j) n)

/-- The test at the origin in the translated state is the test at `v` in the state. -/
theorem sum_test {ρ : ℝ} {r : ℕ} (T : Test ρ) (v : E3) (ψ : Fin r → D69N.H1State n) :
    ∑ a, (inner ℂ (trH v (ψ a)).toL2 (T.op 0 n (trH v (ψ a)).toL2) : ℂ).re
      = ∑ a, (inner ℂ (ψ a).toL2 (T.op v n (ψ a).toL2) : ℂ).re := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h4 := int_op T v v n (ψ a).toL2
  rw [sub_self] at h4
  rw [toL2_trH, h4, LinearIsometryEquiv.inner_map_map]

end Results.Wall.ExtractAux
