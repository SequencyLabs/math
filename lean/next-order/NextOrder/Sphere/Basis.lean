module

public import NextOrder.Sphere.Moments

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal

namespace NextOrder.Sphere

variable {d : ℕ}

/-! harmonic basis -/

noncomputable def psi (hd : 1 ≤ d) : Poly d →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Pos d)) where
  toFun p := (memLp_om_br hd p).toLp
  map_add' p q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp [br_add, mul_add])
  map_smul' a p := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp [br, ev_smul]; ring)

theorem psi_ae (hd : 1 ≤ d) (p : Poly d) : psi hd p =ᵐ[volume] fun x => om x * br p x := (memLp_om_br hd p).coeFn_toLp

theorem inner_psi (hd : 1 ≤ d) (p q : Poly d) : inner ℝ (psi hd p) (psi hd q) = mom (p * q) := by
  rw [L2.inner_def, mom]
  refine integral_congr_ae ?_
  filter_upwards [psi_ae hd p, psi_ae hd q] with x h1 h2
  rw [h1, h2, ← br_mul_br]; simp; ring

theorem psi_eq_iff (hd : 1 ≤ d) {p q : Poly d} : psi hd p = psi hd q ↔ ∀ x : Pos d, ev p x = ev q x := by
  constructor
  · intro h x
    have h1 : mom ((p - q) * (p - q)) = 0 := by
      rw [← inner_psi hd, map_sub, h, sub_self, inner_zero_left]
    have := ev_eq_zero_of_mom hd h1 x
    rw [ev_sub] at this; linarith
  · intro h
    exact MemLp.toLp_congr (memLp_om_br hd p) (memLp_om_br hd q) (.of_forall fun x => by simp [br, h])

theorem lap_homogeneous {n : ℕ} {p : Poly d} (h : p.IsHomogeneous (n + 2)) : (lap p).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun i _ => (h.pderiv (i := i)).pderiv (i := i)

theorem lap_eq_zero {n : ℕ} (hn : n < 2) {p : Poly d} (h : p.IsHomogeneous n) : lap p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := h.pderiv (i := i)
  rw [show n - 1 = 0 by omega, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h1
  rw [h1, pderiv_C]

theorem r2_homogeneous : (∑ i, X i ^ 2 : Poly d).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2

theorem exists_raise {n : ℕ} {p : Poly d} (h : p.IsHomogeneous n) : ∃ q : Poly d, q.IsHomogeneous (n + 2) ∧ ∀ x : Pos d, ev q x = ev p x :=
  ⟨p * ∑ i, X i ^ 2, h.mul r2_homogeneous, fun x => by rw [ev_mul, sum_X_sq, mul_one]⟩

noncomputable def EE (hd : 1 ≤ d) (n : ℕ) : Submodule ℝ (Lp ℝ 2 (volume : Measure (Pos d))) :=
  (homogeneousSubmodule (Fin (d + 1)) ℝ n).map (psi hd)

noncomputable def low (hd : 1 ≤ d) : ℕ → Submodule ℝ (Lp ℝ 2 (volume : Measure (Pos d)))
  | 0 => ⊥
  | 1 => ⊥
  | n + 2 => EE hd n

instance (hd : 1 ≤ d) (n : ℕ) : FiniteDimensional ℝ (EE hd n) :=
  Module.Finite.iff_fg.2 ((homogeneousSubmodule_fg (Fin (d + 1)) ℝ n).map _)

instance (hd : 1 ≤ d) (n : ℕ) : FiniteDimensional ℝ (low hd n) := by
  match n with
  | 0 => exact inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ (Lp ℝ 2 (volume : Measure (Pos d)))))
  | 1 => exact inferInstanceAs (FiniteDimensional ℝ (⊥ : Submodule ℝ (Lp ℝ 2 (volume : Measure (Pos d)))))
  | n + 2 => exact inferInstanceAs (FiniteDimensional ℝ (EE hd n))

theorem low_le (hd : 1 ≤ d) (n : ℕ) : low hd n ≤ EE hd n := by
  match n with
  | 0 => exact bot_le
  | 1 => exact bot_le
  | n + 2 =>
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, h⟩ := exists_raise hp
    exact ⟨q, hq, (psi_eq_iff hd).2 h⟩

noncomputable def HH (hd : 1 ≤ d) (n : ℕ) : Submodule ℝ (Lp ℝ 2 (volume : Measure (Pos d))) := (low hd n)ᗮ ⊓ EE hd n

instance (hd : 1 ≤ d) (n : ℕ) : FiniteDimensional ℝ (HH hd n) := Submodule.finiteDimensional_inf_right _ _

/-- the new part of degree `n` consists of harmonic polynomials -/
theorem harm_of_mem (hd : 2 ≤ d) {n : ℕ} {p : Poly d} (hp : p.IsHomogeneous n) (h : psi (by omega) p ∈ (low (by omega) n)ᗮ) :
    Harm n p := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨hp, ?_⟩
  match n with
  | 0 => intro x; rw [lap_eq_zero (by norm_num) hp]; simp [ev]
  | 1 => intro x; rw [lap_eq_zero (by norm_num) hp]; simp [ev]
  | n + 2 =>
    have hq := lap_homogeneous hp
    refine ev_eq_zero_of_mom hd1 ?_
    have o (q : Poly d) (hq : q.IsHomogeneous n) : mom (p * q) = 0 := by
      rw [← inner_psi hd1, real_inner_comm]
      exact h _ ⟨q, hq, rfl⟩
    have h1 := mom_symm hd (euler_of_homogeneous hp) (euler_of_homogeneous hq)
    have h2 : mom (p * lap (lap p)) = 0 := by
      by_cases hn : n < 2
      · rw [lap_eq_zero hn hq]; simp [mom, ev]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨q, hq', e⟩ := exists_raise (lap_homogeneous hq)
        rw [← o q hq']
        exact mom_congr fun x => by rw [ev_mul, ev_mul, e]
    rw [sub_mul, mom_sub hd1, mul_sub, mom_sub hd1, h2, mul_assoc, mom_C_mul, mul_left_comm, mom_C_mul, o _ hq] at h1
    linarith

structure HBasis (d : ℕ) where
  D : ℕ → ℕ
  P : (k : ℕ) → Fin (D k) → Poly d
  harm : ∀ k a, Harm k (P k a)
  orth : ∀ k a b, mom (P k a * P k b) = if a = b then 1 else 0
  split : ∀ n (q : Poly d), q.IsHomogeneous n → ∃ q' : Poly d,
    (∀ x : Pos d, ev q x = ∑ b, mom (q * P n b) * ev (P n b) x + ev q' x) ∧ (n < 2 → q' = 0) ∧
      ∀ m, n = m + 2 → q'.IsHomogeneous m

theorem exists_hbasis (hd : 2 ≤ d) : Nonempty (HBasis d) := by
  have hd1 : 1 ≤ d := by omega
  let D (n : ℕ) : ℕ := Module.finrank ℝ (HH hd1 n)
  let b (n : ℕ) : OrthonormalBasis (Fin (D n)) ℝ (HH hd1 n) := stdOrthonormalBasis ℝ _
  have h (n : ℕ) (a : Fin (D n)) : ∃ p : Poly d, p.IsHomogeneous n ∧ psi hd1 p = b n a := by
    obtain ⟨p, hp, e⟩ := (b n a).2.2
    exact ⟨p, hp, e⟩
  choose P hP hPb using h
  refine ⟨⟨D, P, fun n a => harm_of_mem hd (hP n a) (by rw [hPb]; exact (b n a).2.1), fun n a c => ?_, fun n q hq => ?_⟩⟩
  · rw [← inner_psi hd1, hPb, hPb, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.1 (b n).orthonormal a c
  · have h1 : psi hd1 q ∈ low hd1 n ⊔ HH hd1 n := by
      rw [HH, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (low_le hd1 n)]
      exact ⟨q, hq, rfl⟩
    obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 h1
    have h2 : w = ∑ a, mom (q * P n a) • psi hd1 (P n a) := by
      have h3 := congrArg Subtype.val ((b n).sum_repr ⟨w, hw⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hPb, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, ← inner_psi hd1, hPb, ← e, inner_add_left,
        (b n a).2.1 u hu, zero_add, real_inner_comm]
    have h4 : ∃ q' : Poly d, psi hd1 q' = u ∧ (n < 2 → q' = 0) ∧ ∀ m, n = m + 2 → q'.IsHomogeneous m := by
      match n, hu with
      | 0, hu => exact ⟨0, by rw [map_zero]; exact ((Submodule.mem_bot ℝ).1 hu).symm, fun _ => rfl, fun m hm => by omega⟩
      | 1, hu => exact ⟨0, by rw [map_zero]; exact ((Submodule.mem_bot ℝ).1 hu).symm, fun _ => rfl, fun m hm => by omega⟩
      | n + 2, hu =>
        obtain ⟨q', hq', e⟩ := hu
        exact ⟨q', e, fun h => by omega, fun m hm => by obtain rfl : n = m := by omega
                                                        exact hq'⟩
    obtain ⟨q', e', h5, h6⟩ := h4
    refine ⟨q', fun x => ?_, h5, h6⟩
    have h7 : psi hd1 q = psi hd1 (∑ a, mom (q * P n a) • P n a + q') := by
      rw [map_add, map_sum, e', ← e, h2, add_comm]; simp
    rw [(psi_eq_iff hd1).1 h7 x, ev_add, ev_sum]
    simp [ev_smul]

end NextOrder.Sphere
