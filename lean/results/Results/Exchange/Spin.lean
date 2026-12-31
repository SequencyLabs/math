import Results.Exchange.Spin.Coulomb
import Results.Exchange.Spin.Product
import Results.Exchange.Spin.Doublet

/-! Package B1 of `notes/B/PLAN.md`: from spin to space.  The lowest energies in the spin sectors
are the lowest energies of the scalar operator on the functions of one permutation type. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology D69N
open scoped ContDiff

namespace Results.Exchange

/-- Two electrons, total spin `0`: the symmetric functions. -/
theorem spinEnergy_singlet {a : ℝ} (ha : 0 < a) :
    spinEnergy 0 2 (protonPair a) = level IsTriv (pot (pairC a) a) := by
  refine SpinSpace.spinEnergy_eq_level (coulomb_pair ha) IsTriv
    (fun c f hf π x => by simp only [hf π x]) (singlet_nonempty _)
    (fun Φ h s => SpinSpace.singlet_comp Φ h s) (fun f hP hf => ?_)
  -- the spin function of the singlet
  let χ : Spin 2 → ℤ := fun s => if s 0 = s 1 then 0 else if s 0 = 0 then 1 else -1
  have hχ : ∀ (π : Equiv.Perm (Fin 2)) (s : Spin 2),
      χ (s ∘ π) = (Equiv.Perm.sign π : ℤ) * χ s := by decide
  have hsw : ∀ s : Spin 2, χ (s ∘ Equiv.swap 0 1) = -χ s := by decide
  refine SpinSpace.product_le (coulomb_pair ha) (fun s => (χ s : ℂ)) ![0, 1]
    (by simp [χ]) (fun s => ?_) f (fun π s x => ?_) hf
  · simp [spinSq, Finset.sum_filter, Fin.sum_univ_two, hsw]
    norm_num
  · rw [hχ, hP π x]
    push_cast
    ring

/-- Two electrons, total spin `1`: the antisymmetric functions. -/
theorem spinEnergy_triplet {a : ℝ} (ha : 0 < a) :
    spinEnergy 1 2 (protonPair a) = level IsSgn (pot (pairC a) a) := by
  refine SpinSpace.spinEnergy_eq_level (coulomb_pair ha) IsSgn
    (fun c f hf π x => (congrArg (c * ·) (hf π x)).trans (by ring)) (triplet_nonempty _)
    (fun Φ h s => SpinSpace.triplet_comp Φ h s) (fun f hP hf => ?_)
  refine SpinSpace.sgn_le (coulomb_pair ha) ?_ f hP hf
  rw [Fin.sum_univ_two,
    show (Finset.univ.filter fun k : Fin 2 => 0 < k) = {1} by decide,
    show (Finset.univ.filter fun k : Fin 2 => 1 < k) = ∅ by decide]
  norm_num

/-- Three electrons, total spin `3/2`: the antisymmetric functions. -/
theorem spinEnergy_quartet {a : ℝ} (ha : 0 < a) :
    spinEnergy (3 / 2) 3 (protonTriangle a) = level IsSgn (pot (triC a) a) := by
  refine SpinSpace.spinEnergy_eq_level (coulomb_triangle ha) IsSgn
    (fun c f hf π x => (congrArg (c * ·) (hf π x)).trans (by ring)) (quartet_nonempty _)
    (fun Φ h s => SpinSpace.quartet_comp Φ h s) (fun f hP hf => ?_)
  refine SpinSpace.sgn_le (coulomb_triangle ha) ?_ f hP hf
  rw [Fin.sum_univ_three,
    show (Finset.univ.filter fun k : Fin 3 => 0 < k) = {1, 2} by decide,
    show (Finset.univ.filter fun k : Fin 3 => 1 < k) = {2} by decide,
    show (Finset.univ.filter fun k : Fin 3 => 2 < k) = ∅ by decide,
    Finset.sum_pair (by decide)]
  norm_num

/-- Three electrons, total spin `1/2`: the functions of standard type. -/
theorem spinEnergy_doublet {a : ℝ} (ha : 0 < a) :
    spinEnergy (1 / 2) 3 (protonTriangle a) = level IsStd (pot (triC a) a) := by
  refine SpinSpace.spinEnergy_eq_level (coulomb_triangle ha) IsStd
    (fun c f hf => ⟨fun x => ?_, fun x => ?_⟩) (doublet_nonempty _)
    (fun Φ h s => SpinSpace.doublet_comp Φ h s) (fun f hP hf => ?_)
  · rw [← Finset.mul_sum, hf.1 x, mul_zero]
  · simp only [mul_left_comm _ c]
    rw [← Finset.mul_sum, hf.2 x, mul_zero]
  · exact SpinSpace.std_le (coulomb_triangle ha)
      (fun g => integrable_labPot_sq _ _ _ id g) (SpinSpace.pot_perm _ _) f hP hf

end Results.Exchange
