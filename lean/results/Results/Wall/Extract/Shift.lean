import Results.Wall.Defs

/-! Package A24: translation of all electrons, on `L²_a`, on `H¹` states and on the Hamiltonian. -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
open D69N (E3 Pos Spin Wavefn Molecule H1State AntisymL2 L2Spin HasWeakPartial energy coulomb
  nuclearRepulsion partialDeriv IsTestFunction
  measurePreserving_comp_perm)

noncomputable section

namespace Results.Wall.ExtractAux

variable {n : ℕ}

/-- The vector that moves every electron by `v`. -/
def av (n : ℕ) (v : E3) : Pos n := fun _ => v

/-- Moving by `-v` and then by `v` changes nothing. -/
theorem av_neg_add (v : E3) (x : Pos n) : x + av n (-v) + av n v = x := by
  funext i; simp [av]

/-- Moving by `v` and then by `-v` changes nothing. -/
theorem av_add_neg (v : E3) (x : Pos n) : x + av n v + av n (-v) = x := by
  funext i; simp [av]

/-- Translation of all electrons preserves Lebesgue measure. -/
theorem mp (n : ℕ) (v : E3) :
    MeasurePreserving (fun x : Pos n => x + av n v) volume volume :=
  measurePreserving_add_right volume (av n v)

/-- A translation of one electron preserves Lebesgue measure. -/
theorem mp1 (v : E3) : MeasurePreserving (fun x : E3 => x + v) volume volume :=
  measurePreserving_add_right volume v

/-! ### `L²_a` -/

/-- Componentwise translation. -/
def trL (v : E3) (a : L2Spin n) : L2Spin n :=
  WithLp.toLp 2 fun s => Lp.compMeasurePreserving (fun x => x + av n v) (mp n v) (a s)

/-- The components of `trL` almost everywhere. -/
theorem trL_ae (v : E3) (a : L2Spin n) (s : Spin n) :
    (trL v a s : Pos n → ℂ) =ᵐ[volume] fun x => (a s : Pos n → ℂ) (x + av n v) :=
  Lp.coeFn_compMeasurePreserving (a s) (mp n v)

/-- Translation keeps antisymmetry. -/
theorem trL_mem (v : E3) (a : Sec n) : trL v (a : L2Spin n) ∈ AntisymL2 n := fun π s => by
  have h2 := (measurePreserving_comp_perm π).quasiMeasurePreserving.ae
    (trL_ae v (a : L2Spin n) (s ∘ π))
  filter_upwards [trL_ae v (a : L2Spin n) s, h2, (mp n v).quasiMeasurePreserving.ae (a.2 π s)]
    with x e1 e2 e3
  have e : (x ∘ π) + av n v = (x + av n v) ∘ π := rfl
  rw [e1, e2, e, e3]

/-- Translation of an antisymmetric function. -/
def trS (v : E3) (a : Sec n) : Sec n := ⟨trL v (a : L2Spin n), trL_mem v a⟩

/-- The components of a translated function almost everywhere. -/
theorem trS_ae (v : E3) (a : Sec n) (s : Spin n) :
    (((trS v a : Sec n) : L2Spin n) s : Pos n → ℂ)
      =ᵐ[volume] fun x => ((a : L2Spin n) s : Pos n → ℂ) (x + av n v) :=
  trL_ae v (a : L2Spin n) s

/-- Equality in `Sec n` is equality almost everywhere of all components. -/
theorem sec_ext {a b : Sec n} (h : ∀ s, ((a : L2Spin n) s : Pos n → ℂ)
    =ᵐ[volume] ((b : L2Spin n) s : Pos n → ℂ)) : a = b :=
  Subtype.ext (PiLp.ext fun s => Lp.ext (h s))

/-- Translation by `-v` is undone by translation by `v`. -/
theorem trS_neg (v : E3) (a : Sec n) : trS v (trS (-v) a) = a := by
  refine sec_ext fun s => ?_
  filter_upwards [trS_ae v (trS (-v) a) s,
    (mp n v).quasiMeasurePreserving.ae (trS_ae (-v) a s)] with x h1 h2
  rw [h1, h2, av_add_neg]

/-- Translation by `v` is undone by translation by `-v`. -/
theorem neg_trS (v : E3) (a : Sec n) : trS (-v) (trS v a) = a := by
  have h := trS_neg (-v) a
  rwa [neg_neg] at h

/-- Translation is additive. -/
theorem trS_add (v : E3) (a b : Sec n) : trS v (a + b) = trS v a + trS v b := by
  refine Subtype.ext (PiLp.ext fun s => ?_)
  change Lp.compMeasurePreservingₗᵢ ℂ _ (mp n v) (((a : L2Spin n) + (b : L2Spin n)) s) = _
  rw [PiLp.add_apply, map_add]
  rfl

/-- Translation commutes with scalars. -/
theorem trS_smul (v : E3) (c : ℂ) (a : Sec n) : trS v (c • a) = c • trS v a := by
  refine Subtype.ext (PiLp.ext fun s => ?_)
  change Lp.compMeasurePreservingₗᵢ ℂ _ (mp n v) ((c • (a : L2Spin n)) s) = _
  rw [PiLp.smul_apply, map_smul]
  rfl

/-- Translation preserves the norm. -/
theorem norm_trS (v : E3) (a : Sec n) : ‖trS v a‖ = ‖a‖ := by
  change ‖trL v (a : L2Spin n)‖ = ‖(a : L2Spin n)‖
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show trL v (a : L2Spin n) s
    = Lp.compMeasurePreserving (fun x => x + av n v) (mp n v) ((a : L2Spin n) s) from rfl,
    Lp.norm_compMeasurePreserving]

/-- Translation as a unitary operator. -/
def tr (v : E3) (n : ℕ) : Sec n ≃ₗᵢ[ℂ] Sec n where
  toFun := trS v
  invFun := trS (-v)
  map_add' := trS_add v
  map_smul' := trS_smul v
  left_inv := neg_trS v
  right_inv := trS_neg v
  norm_map' := norm_trS v

/-! ### `H¹` states -/

/-- Weak derivatives commute with translations. -/
theorem weak_tr (v : E3) {f g : Pos n → ℂ} {j : Fin n} {a : Fin 3} (h : HasWeakPartial f g j a) :
    HasWeakPartial (fun x => f (x + av n v)) (fun x => g (x + av n v)) j a := by
  intro φ hφ
  have hψ : IsTestFunction fun x => φ (x - av n v) :=
    ⟨hφ.1.comp (contDiff_id.sub contDiff_const), by
      have := hφ.2.comp_homeomorph (Homeomorph.addRight (-(av n v)))
      simpa [Function.comp_def, sub_eq_add_neg] using this⟩
  have hd : ∀ x, partialDeriv (fun y => φ (y - av n v)) j a (x + av n v)
      = partialDeriv φ j a x := by
    intro x
    unfold partialDeriv
    rw [fderiv_comp_sub, add_sub_cancel_right]
  have h1 := h _ hψ
  rw [← integral_add_right_eq_self (fun x => f x * partialDeriv (fun y => φ (y - av n v)) j a x)
      (av n v),
    ← integral_add_right_eq_self (fun x => g x * φ (x - av n v)) (av n v)] at h1
  simpa only [hd, add_sub_cancel_right] using h1

/-- Translation of an `H¹` state. -/
def trH (v : E3) (Φ : H1State n) : H1State n where
  ψ s x := Φ.ψ s (x + av n v)
  grad j a s x := Φ.grad j a s (x + av n v)
  ψ_memLp s := (Φ.ψ_memLp s).comp_measurePreserving (mp n v)
  grad_memLp j a s := (Φ.grad_memLp j a s).comp_measurePreserving (mp n v)
  weak j a s := weak_tr v (Φ.weak j a s)
  antisymm π s x := by
    have e : (x ∘ π) + av n v = (x + av n v) ∘ π := rfl
    rw [e, Φ.antisymm]
  coulomb_integrable s := by
    refine ⟨fun j y => ?_, fun j k hjk => ?_⟩
    · have h := ((Φ.coulomb_integrable s).1 j (y + v)).comp_add_right (av n v)
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp [av]
    · have h := ((Φ.coulomb_integrable s).2 j k hjk).comp_add_right (av n v)
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp [av]

/-- Translation of a state by `-v` is undone by translation by `v`. -/
theorem trH_neg (v : E3) (Φ : H1State n) : trH v (trH (-v) Φ) = Φ := by
  obtain ⟨ψ, grad, h1, h2, h3, h4, h5⟩ := Φ
  have e1 : (fun s x => ψ s (x + av n v + av n (-v))) = ψ := by
    funext s x; rw [av_add_neg]
  have e2 : (fun j a s x => grad j a s (x + av n v + av n (-v))) = grad := by
    funext j a s x; rw [av_add_neg]
  simp only [trH, H1State.mk.injEq]
  exact ⟨e1, e2⟩

/-- The class of a translated state is the translated class. -/
theorem toL2_trH (v : E3) (Φ : H1State n) : (trH v Φ).toL2 = tr v n Φ.toL2 := by
  refine sec_ext fun s => ?_
  filter_upwards [(trH v Φ).coeFn_toL2 s, trS_ae v Φ.toL2 s,
    (mp n v).quasiMeasurePreserving.ae (Φ.coeFn_toL2 s)] with x h1 h2 h3
  change _ = (((trS v Φ.toL2 : Sec n) : L2Spin n) s : Pos n → ℂ) x
  rw [h1, h2, h3]
  rfl

/-- Translation of states preserves the inner product. -/
theorem inner_trH (v : E3) (Φ Ψ : H1State n) :
    (inner ℂ (trH v Φ).toL2 (trH v Ψ).toL2 : ℂ) = inner ℂ Φ.toL2 Ψ.toL2 := by
  rw [toL2_trH, toL2_trH, LinearIsometryEquiv.inner_map_map]

/-- Translation of states preserves the norm. -/
theorem normSq_trH (v : E3) (Φ : H1State n) : (trH v Φ).normSq = Φ.normSq := by
  unfold H1State.normSq
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_add_right_eq_self (fun x => ‖Φ.ψ s x‖ ^ 2) (av n v)

/-- Expectations of functions move with the state. -/
theorem avg_trH (v : E3) (F : Pos n → ℝ) (Φ : H1State n) :
    avg (fun x => F (x + av n v)) (trH v Φ).ψ = avg F Φ.ψ := by
  unfold avg
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_add_right_eq_self (fun x => F x * ‖Φ.ψ s x‖ ^ 2) (av n v)

/-! ### The molecule and the Hamiltonian -/

/-- The molecule seen from the point `v`. -/
def trMol (mol : Molecule) (v : E3) : Molecule := ⟨mol.M, fun m => mol.pos m - v, mol.charge⟩

/-- The class of molecules is translation invariant. -/
theorem inClass_trMol {z : ℕ} {Q δ L : ℝ} {N : ℕ} {mol : Molecule} (v : E3)
    (h : InClass z Q δ L N mol) : InClass z Q δ L N (trMol mol v) where
  one_le_charge := h.one_le_charge
  charge_le := h.charge_le
  separated l m hlm := by
    simpa only [trMol, sub_sub_sub_cancel_right] using h.separated l m hlm
  net_charge := h.net_charge
  connected := by
    obtain ⟨G, hG, hL⟩ := h.connected
    refine ⟨G, hG, ?_⟩
    refine le_of_eq_of_le ?_ hL
    refine congrArg (· / 2) (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_)
    have e : (fun m => ‖(trMol mol v).pos l - (trMol mol v).pos m‖)
        = fun m => ‖mol.pos l - mol.pos m‖ := by
      funext m
      exact congrArg _ (sub_sub_sub_cancel_right _ _ _)
    rw [e]
    rfl

/-- The Coulomb potential of the translated molecule. -/
theorem coulomb_trMol (mol : Molecule) (v : E3) (x : Pos n) :
    coulomb (trMol mol v) n x = coulomb mol n (x + av n v) := by
  have h1 : ∀ (j : Fin n) (m : Fin mol.M),
      ‖x j - (mol.pos m - v)‖ = ‖(x + av n v) j - mol.pos m‖ := fun j m => by
    congr 1
    simp only [av, Pi.add_apply]
    abel
  have h2 : ∀ j k : Fin n, (x + av n v) j - (x + av n v) k = x j - x k := fun j k => by
    simp [av]
  have h3 : nuclearRepulsion (trMol mol v) = nuclearRepulsion mol := by
    unfold nuclearRepulsion
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    change _ / ‖(mol.pos l - v) - (mol.pos m - v)‖ = _
    rw [sub_sub_sub_cancel_right]
    rfl
  unfold coulomb
  rw [h3]
  simp only [trMol, h1, h2]
  rfl

/-- The form is carried by a translation. -/
theorem form_trH (mol : Molecule) (v : E3) {B B' : Sec n →L[ℂ] Sec n}
    (hB : ∀ x, B' (tr v n x) = tr v n (B x)) (Φ Ψ : H1State n) :
    (molHam (trMol mol v) n B').form (trH v Φ) (trH v Ψ) = (molHam mol n B).form Φ Ψ := by
  have e1 : ∀ (s : Spin n) (j : Fin n) (a : Fin 3),
      (∫ x, (((1 : ℝ) / 2 : ℝ) : ℂ) *
        (starRingEnd ℂ ((trH v Φ).grad j a s x) * (trH v Ψ).grad j a s x))
      = ∫ x, (((1 : ℝ) / 2 : ℝ) : ℂ) * (starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x) :=
    fun s j a => integral_add_right_eq_self (fun x => (((1 : ℝ) / 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (Φ.grad j a s x) * Ψ.grad j a s x)) (av n v)
  have e2 : ∀ s : Spin n,
      (∫ x, (coulomb (trMol mol v) n x : ℂ) *
        (starRingEnd ℂ ((trH v Φ).ψ s x) * (trH v Ψ).ψ s x))
      = ∫ x, (coulomb mol n x : ℂ) * (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x) := by
    intro s
    simp only [coulomb_trMol]
    exact integral_add_right_eq_self (fun x => (coulomb mol n x : ℂ) *
      (starRingEnd ℂ (Φ.ψ s x) * Ψ.ψ s x)) (av n v)
  have e3 : (inner ℂ (trH v Φ).toL2 (B' (trH v Ψ).toL2) : ℂ) = inner ℂ Φ.toL2 (B Ψ.toL2) := by
    rw [toL2_trH, toL2_trH, hB]
    exact (tr v n).inner_map_map _ _
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => e1 s j a)
    (Finset.sum_congr rfl fun s _ => e2 s)) e3

/-- The energy is carried by a translation. -/
theorem en_trH (mol : Molecule) (v : E3) {B B' : Sec n →L[ℂ] Sec n}
    (hB : ∀ x, B' (tr v n x) = tr v n (B x)) (Φ : H1State n) :
    (molHam (trMol mol v) n B').en (trH v Φ) = (molHam mol n B).en Φ := by
  unfold Ham.en
  rw [form_trH mol v hB]

/-- The infimum of the energy does not change under a translation. -/
theorem inf_tr (mol : Molecule) (v : E3) {B B' : Sec n →L[ℂ] Sec n}
    (hB : ∀ x, B' (tr v n x) = tr v n (B x)) :
    (molHam (trMol mol v) n B').inf = (molHam mol n B).inf := by
  refine congrArg sInf (Set.ext fun e => ?_)
  constructor
  · rintro ⟨Φ, h1, h2⟩
    have hΦ : trH v (trH (-v) Φ) = Φ := trH_neg v Φ
    rw [← hΦ] at h1 h2
    rw [normSq_trH] at h1
    rw [en_trH mol v hB] at h2
    exact ⟨_, h1, h2⟩
  · rintro ⟨Φ, h1, h2⟩
    exact ⟨trH v Φ, (normSq_trH v Φ).trans h1, (en_trH mol v hB Φ).trans h2⟩

/-- The almost-eigenvector equation is carried by a translation. -/
theorem eq_tr (mol : Molecule) (v : E3) {B B' : Sec n →L[ℂ] Sec n}
    (hB : ∀ x, B' (tr v n x) = tr v n (B x)) (ψ ζ : H1State n)
    (h : ∀ u : H1State n, (molHam mol n B).form u ψ
      - ((molHam mol n B).inf : ℂ) * inner ℂ u.toL2 ψ.toL2 = inner ℂ u.toL2 ζ.toL2)
    (u' : H1State n) :
    (molHam (trMol mol v) n B').form u' (trH v ψ)
      - ((molHam (trMol mol v) n B').inf : ℂ) * inner ℂ u'.toL2 (trH v ψ).toL2
      = inner ℂ u'.toL2 (trH v ζ).toL2 := by
  obtain ⟨u, rfl⟩ : ∃ u, u' = trH v u := ⟨_, (trH_neg v u').symm⟩
  have e1 := form_trH mol v hB u ψ
  have e2 := inf_tr mol v hB
  have e3 := inner_trH v u ψ
  have e4 := inner_trH v u ζ
  exact (congrArg₂ (· - ·) e1 (congrArg₂ (· * ·) (congrArg Complex.ofReal e2) e3)).trans
    ((h u).trans e4.symm)

/-- The energy excess of the error term is carried by a translation. -/
theorem excess_tr (mol : Molecule) (v : E3) {B B' : Sec n →L[ℂ] Sec n}
    (hB : ∀ x, B' (tr v n x) = tr v n (B x)) {r : ℕ} (ζ : Fin r → H1State n) :
    ∑ a, ((molHam (trMol mol v) n B').en (trH v (ζ a))
        - (molHam (trMol mol v) n B').inf * (trH v (ζ a)).normSq)
      = ∑ a, ((molHam mol n B).en (ζ a) - (molHam mol n B).inf * (ζ a).normSq) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 := en_trH mol v hB (ζ a)
  have e2 := inf_tr mol v hB
  have e3 := normSq_trH v (ζ a)
  exact congrArg₂ (· - ·) e1 (congrArg₂ (· * ·) e2 e3)

end Results.Wall.ExtractAux
