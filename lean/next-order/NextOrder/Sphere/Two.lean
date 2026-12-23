module

public import NextOrder.Sphere.Limit
public import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false

@[expose] public section

open MeasureTheory MvPolynomial Kinetic
open scoped ContDiff ENNReal
open Asymptotics Filter Topology

namespace NextOrder.Sphere

variable {d : ℕ}
/-! ## `d = 2` -/

namespace HBasis
variable (B : HBasis d)

/-- matrix elements of `X₀²` between degrees `k` and `k+2` -/
noncomputable def mm (k : ℕ) (a : Fin (B.D k)) (c : Fin (B.D (k + 2))) : ℝ := mom (X 0 * (X 0 * B.P k a) * B.P (k + 2) c)

noncomputable def RR (k : ℕ) : ℝ := ∑ a, ∑ c, B.mm k a c ^ 2

theorem harm_sum {k : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p : ι → Poly d) (h : ∀ i ∈ s, Harm k (p i)) : Harm k (∑ i ∈ s, c i • p i) := by
  refine ⟨IsHomogeneous.sum _ _ _ fun i hi => ?_, fun x => ?_⟩
  · exact (homogeneousSubmodule (Fin (d + 1)) ℝ k).smul_mem (c i) (h i hi).1
  · have : lap (∑ i ∈ s, c i • p i) = ∑ i ∈ s, c i • lap (p i) := by
      simp only [lap, map_sum, Derivation.map_smul]
      rw [Finset.sum_comm]; simp_rw [Finset.smul_sum]
    rw [this, ev_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [ev_smul, (h i hi).2 x, mul_zero]

theorem mom_sum_mul (hd : 1 ≤ d) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p : ι → Poly d) (q : Poly d) :
    mom ((∑ i ∈ s, c i • p i) * q) = ∑ i ∈ s, c i * mom (p i * q) := by
  rw [Finset.sum_mul, mom_sum hd]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, mom_smul]

theorem mom_sum_sq (hd : 1 ≤ d) {k : ℕ} (c : Fin (B.D k) → ℝ) :
    mom ((∑ b, c b • B.P k b) * (∑ b, c b • B.P k b)) = ∑ b, c b ^ 2 := by
  rw [mom_sum_mul hd]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm (B.P k b), mom_sum_mul hd]
  simp [B.orth]; ring

/-- lower bound for one vector -/
theorem mm_ge (hd : 2 ≤ d) (k : ℕ) (a : Fin (B.D k)) :
    B.lev 0 (B.P k a) (k + 1) + (2 * k + d - 1) * B.lev 0 (B.P k a) (k + 1) ^ 2 ≤ (2 * k + d + 3) * ∑ c, B.mm k a c ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  let q : Poly d := ∑ b, B.cf 0 (B.P k a) (k + 1) b • B.P (k + 1) b
  have hq : Harm (k + 1) q := harm_sum _ _ _ fun b _ => B.harm (k + 1) b
  have hN : mom (q * q) = B.lev 0 (B.P k a) (k + 1) := B.mom_sum_sq hd1 _
  have h := (B.ladder hd hq 0).1
  have e1 : B.lev 0 q (k + 1 + 1) = ∑ c, B.mm k a c ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    -- expand `X₀ P_a` in the basis
    have hs := X_mul_homog (B.harm k a).1 (0 : Fin (d + 1))
    have e : B.mm k a c = mom (X 0 * B.P k a * (X 0 * B.P (k + 2) c)) := by unfold mm; congr 1; ring
    rw [e, B.parseval hd hs, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · have : B.cf 0 q (k + 1 + 1) c = mom (q * (X 0 * B.P (k + 2) c)) := by unfold cf; congr 1; ring
      rw [this, mom_sum_mul hd1]; rfl
    · intro j hj
      have hj := Finset.mem_range.1 hj
      refine Finset.sum_eq_zero fun b _ => ?_
      have : mom (B.P j b * (X 0 * B.P (k + 2) c)) = 0 := by
        have e : B.P j b * (X 0 * B.P (k + 2) c) = X 0 * B.P j b * B.P (k + 2) c := by ring
        rw [e]; exact B.offd hd (B.harm _ c) _ _ (X_mul_homog (B.harm j b).1 0) (by omega)
      rw [this, mul_zero]
  have e2 : B.lev 0 (B.P k a) (k + 1) ^ 2 ≤ B.dn 0 q (k + 1) := by
    have h1 : B.cf 0 q k a = B.lev 0 (B.P k a) (k + 1) := by
      have : B.cf 0 q k a = mom (q * (X 0 * B.P k a)) := by unfold cf; congr 1; ring
      rw [this, mom_sum_mul hd1, lev]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm (B.P (k + 1) b)]; simp only [cf]; ring
    rw [← h1, dn, lev]
    exact Finset.single_le_sum (f := fun a => B.cf 0 q k a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [hN, e1] at h
  push_cast at h
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (0 : ℝ) ≤ 2 * k + d - 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
                                          linarith
  have := mul_le_mul_of_nonneg_left e2 h3
  linarith

/-- `R_k ≥ (U_k + (2k+d-1) U_k²/D_k)/(2k+d+3)` -/
theorem RR_ge (hd : 2 ≤ d) (k : ℕ) : dm d k * B.UU 0 k + (2 * k + d - 1) * B.UU 0 k ^ 2 ≤ (2 * k + d + 3) * dm d k * B.RR k := by
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => B.mm_ge hd k a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have h1 := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => B.lev 0 (B.P k a) (k + 1))
  rw [Finset.card_univ, Fintype.card_fin, B.D_eq hd] at h1
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (0 : ℝ) ≤ 2 * k + d - 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
                                          linarith
  have h0 : 0 ≤ dm d k := by rw [← B.D_eq hd]; positivity
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have h5 := mul_le_mul_of_nonneg_left h h0
  change dm d k * (B.UU 0 k + _) ≤ dm d k * ((2 * k + d + 3) * B.RR k) at h5
  unfold UU at h5 ⊢
  nlinarith

end HBasis

/-! the certificate that couples the degrees `k` and `k+2` -/

theorem br_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p : ι → Poly d) (x : Pos d) :
    br (∑ i ∈ s, c i • p i) x = ∑ i ∈ s, c i * br (p i) x := by
  rw [br_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [br, ev_smul]; ring

namespace HBasis
variable (B : HBasis d)

noncomputable def QQ (k : ℕ) (a : Fin (B.D k)) : Poly d := ∑ c, B.mm k a c • B.P (k + 2) c
noncomputable def PP (k : ℕ) (c : Fin (B.D (k + 2))) : Poly d := ∑ a, B.mm k a c • B.P k a

theorem pair_sum (hd : 1 ≤ d) {f : Pos d → ℝ} (hf : MemLp f 2 volume) {k : ℕ} (c : Fin (B.D k) → ℝ) :
    ∫ x, om x ^ 2 * br (∑ a, c a • B.P k a) x * f x = ∑ a, c a * B.cc f k a := by
  simp_rw [br_sum_smul, cc, ← integral_const_mul]
  have hi (a : Fin (B.D k)) : Integrable fun x => c a * (om x ^ 2 * br (B.P k a) x * f x) :=
    ((memLp_om2_br hd (B.P k a)).integrable_mul hf).const_mul _
  rw [← integral_finsetSum _ fun a _ => hi a]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

include B in
theorem mom_ww_le (hd : 2 ≤ d) {k : ℕ} {q : Poly d} (hq : Harm k q) : mom (ww d * (q * q)) ≤ 2 * mom (q * q) := by
  have hd1 : 1 ≤ d := by omega
  rw [B.mom_ww hd hq]
  have : mom (X 0 ^ 2 * (q * q)) ≤ mom (q * q) := by
    refine integral_mono (integrable_mom hd1 _) (integrable_mom hd1 _) fun x => ?_
    simp only [ev_mul, pow_two, ev_X]
    have h1 := abs_zeta_le x 0
    have h2 : zeta x 0 * zeta x 0 ≤ 1 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (zeta x 0)]
    have h3 : 0 ≤ om x ^ d * (ev q x * ev q x) := mul_nonneg (pow_nonneg (om_pos x).le _) (mul_self_nonneg _)
    nlinarith
  linarith

theorem mom_ww_cross (hd : 2 ≤ d) (k : ℕ) (a : Fin (B.D k)) : mom (ww d * (B.P k a * B.QQ k a)) = ∑ c, B.mm k a c ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have e : ww d * (B.P k a * B.QQ k a) = B.QQ k a * (ww d * B.P k a) := by ring
  rw [e, QQ, mom_sum_mul hd1]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e2 : B.P (k + 2) c * (ww d * B.P k a) = B.P k a * B.P (k + 2) c + C 2 * (X 0 * B.P k a * B.P (k + 2) c) + X 0 * (X 0 * B.P k a) * B.P (k + 2) c := by
    unfold ww; simp only [map_ofNat]; ring
  have h0 : mom (X 0 * B.P k a * B.P (k + 2) c) = 0 := B.cf_eq_zero hd (B.harm k a) 0 (by omega) (by omega) c
  rw [e2, mom_add hd1, mom_add hd1, mom_C_mul, h0, harm_orth hd (B.harm k a) (B.harm (k + 2) c) (by omega)]
  change _ * (0 + 2 * 0 + B.mm k a c) = _
  ring

end HBasis

theorem lower_two (hd : 2 ≤ d) (B : HBasis d) {ρ : Pos d → ℝ} (hρ : IsH1Density ρ) {γ : OneBody d 1 →L[ℂ] OneBody d 1} (hγ : Admissible γ ρ)
    (k : ℕ) {A b t : ℝ} (hA : A = 2 * k + d) (hb : b = 2 * k + d + 2) (ht : t = A * b / (2 * (A + b))) :
    0 ≤ (d + 2) / (d + 1) * SS d k (lam d (k + 1 : ℕ)) - t * B.RR k ∧
    ∫⁻ x, ENNReal.ofReal (lam d (k + 1 : ℕ) * om x ^ 2) * ENNReal.ofReal (ρ x) ≤
      kinetic γ + ENNReal.ofReal ((d + 2) / (d + 1) * SS d k (lam d (k + 1 : ℕ)) - t * B.RR k) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hA0 : 0 < A := by rw [hA]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  set L := lam d (k + 1 : ℕ) with hLdef
  have hL0 : 0 ≤ L := HBasis.lam_nonneg hd _
  have hLA : L - lam d k = A := by rw [hLdef, lam_sub, hA]; push_cast; ring
  have hLb : lam d (k + 2 : ℕ) - L = b := by rw [hLdef, lam_sub, hb]; push_cast; ring
  have hsA := Real.sq_sqrt hA0.le
  have hsb := Real.sq_sqrt hb0.le
  have hsA0 := (Real.sqrt_pos.2 hA0).ne'
  have hsb0 := (Real.sqrt_pos.2 hb0).ne'
  have hw (j : ℕ) (hj : j < k) : 0 ≤ L - lam d j := sub_nonneg.2 (lam_mono hd (by omega))
  let φ : ((Σ j : Fin k, Fin (B.D j)) ⊕ (Fin (B.D k) ⊕ Fin (B.D (k + 2)))) → Pos d → ℝ
    | .inl s => fun x => √(L - lam d (s.1 : ℕ)) * (om x ^ 2 * br (B.P s.1 s.2) x)
    | .inr (.inl a) => fun x => om x ^ 2 * br (√A • B.P k a - (t / √A) • B.QQ k a) x
    | .inr (.inr c) => fun x => t / √b * (om x ^ 2 * br (B.PP k c) x)
  have hφ : ∀ i, MemLp (φ i) 2 volume := by
    rintro (s | a | c)
    · exact (memLp_om2_br hd1 _).const_mul _
    · exact memLp_om2_br hd1 _
    · exact (memLp_om2_br hd1 _).const_mul _
  have hQ (a : Fin (B.D k)) : Harm (k + 2) (B.QQ k a) := HBasis.harm_sum _ _ _ fun c _ => B.harm _ c
  have hP (c : Fin (B.D (k + 2))) : Harm k (B.PP k c) := HBasis.harm_sum _ _ _ fun a _ => B.harm _ a
  -- the cost
  have cost : ∑ i, ∫ x, φ i x ^ 2 ≤ (d + 2) / (d + 1) * SS d k L - t * B.RR k := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have c1 : ∑ s : (Σ j : Fin k, Fin (B.D j)), ∫ x, φ (.inl s) x ^ 2 = (d + 2) / (d + 1) * ∑ j ∈ Finset.range k, (L - lam d j) * dm d j := by
      simp only [φ, integral_phi_sq]
      rw [Fintype.sum_sigma, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (d + 2 : ℝ) / (d + 1) * ((L - lam d j) * dm d j)) k]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only
      rw [← Finset.mul_sum, B.trace_ww hd, Real.sq_sqrt (hw j j.2)]; ring
    have c2 : ∑ a, ∫ x, φ (.inr (.inl a)) x ^ 2 ≤ A * ((d + 2) / (d + 1) * dm d k) - 2 * t * B.RR k + t ^ 2 / A * (2 * B.RR k) := by
      have h (a : Fin (B.D k)) : ∫ x, φ (.inr (.inl a)) x ^ 2 ≤
          A * mom (ww d * (B.P k a * B.P k a)) - 2 * t * ∑ c, B.mm k a c ^ 2 + t ^ 2 / A * (2 * ∑ c, B.mm k a c ^ 2) := by
        have e := integral_phi_sq (√A • B.P k a - (t / √A) • B.QQ k a) 1
        simp only [one_mul, one_pow] at e
        simp only [φ]
        rw [e]
        have e3 : ww d * ((√A • B.P k a - (t / √A) • B.QQ k a) * (√A • B.P k a - (t / √A) • B.QQ k a)) =
            C A * (ww d * (B.P k a * B.P k a)) - C (2 * t) * (ww d * (B.P k a * B.QQ k a)) + C (t ^ 2 / A) * (ww d * (B.QQ k a * B.QQ k a)) := by
          have g1 : (C A : Poly d) = C (√A) * C (√A) := by rw [← map_mul, ← pow_two, hsA]
          have g2 : (C (2 * t) : Poly d) = 2 * (C (√A) * C (t / √A)) := by
            rw [← map_mul, mul_div_cancel₀ _ hsA0, map_mul, map_ofNat]
          have g3 : (C (t ^ 2 / A) : Poly d) = C (t / √A) * C (t / √A) := by
            rw [← map_mul]; congr 1; rw [div_mul_div_comm, ← pow_two, ← pow_two, hsA]
          rw [g1, g2, g3, smul_eq_C_mul, smul_eq_C_mul]; ring
        rw [e3, mom_add hd1, mom_sub hd1, mom_C_mul, mom_C_mul, mom_C_mul, B.mom_ww_cross hd]
        have h5 := B.mom_ww_le hd (hQ a)
        have h6 : mom (B.QQ k a * B.QQ k a) = ∑ c, B.mm k a c ^ 2 := B.mom_sum_sq hd1 _
        rw [h6] at h5
        gcongr
      refine (Finset.sum_le_sum fun a _ => h a).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, B.trace_ww hd]
      rfl
    have c3 : ∑ c, ∫ x, φ (.inr (.inr c)) x ^ 2 ≤ t ^ 2 / b * (2 * B.RR k) := by
      have h (c : Fin (B.D (k + 2))) : ∫ x, φ (.inr (.inr c)) x ^ 2 ≤ t ^ 2 / b * (2 * ∑ a, B.mm k a c ^ 2) := by
        simp only [φ, integral_phi_sq]
        have h5 := B.mom_ww_le hd (hP c)
        have h6 : mom (B.PP k c * B.PP k c) = ∑ a, B.mm k a c ^ 2 := B.mom_sum_sq hd1 _
        rw [h6] at h5
        rw [div_pow, hsb]; gcongr
      refine (Finset.sum_le_sum fun c _ => h c).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; rfl
    have c4 : SS d k L = ∑ j ∈ Finset.range k, (L - lam d j) * dm d j + A * dm d k := by
      rw [SS, Finset.sum_range_succ, hLA]
    have c5 : -2 * t * B.RR k + t ^ 2 / A * (2 * B.RR k) + t ^ 2 / b * (2 * B.RR k) = -(t * B.RR k) := by
      rw [ht]; field_simp; ring
    rw [c1, c4, mul_add]
    linarith
  have h0 : 0 ≤ ∑ i, ∫ x, φ i x ^ 2 := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  refine ⟨h0.trans cost, ?_⟩
  refine (weak_duality hρ hγ (V := fun x => L * om x ^ 2) (by have := (continuous_om (d := d)).measurable; fun_prop)
    (fun x => by have := om_pos x; positivity) (C := L * 4)
    (fun x => by have := om_pos x; have := om_le_two x; gcongr; nlinarith) φ hφ ?_).trans (by gcongr)
  -- positivity
  intro f g hf
  have h := B.gap hd hf (Finset.range (k + 3)) (L := L) fun j hj => lam_mono hd (by have := Finset.mem_range.not.1 hj; omega)
  have e1 : ∫ x, L * om x ^ 2 * f x ^ 2 = L * ∫ x, om x ^ 2 * f x ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by simp only; ring)
  let z : Fin (B.D (k + 2)) → ℝ := B.cc f (k + 2)
  let w (c : Fin (B.D (k + 2))) : ℝ := ∑ a, B.mm k a c * B.cc f k a
  let y (a : Fin (B.D k)) : ℝ := ∑ c, B.mm k a c * z c
  have p1 : ∑ s : (Σ j : Fin k, Fin (B.D j)), (∫ x, φ (.inl s) x * f x) ^ 2 = -∑ j ∈ Finset.range k, (lam d j - L) * ∑ a, B.cc f j a ^ 2 := by
    rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun j => -((lam d j - L) * ∑ a, B.cc f j a ^ 2)) k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∫ x, φ (.inl ⟨j, a⟩) x * f x = √(L - lam d (j : ℕ)) * B.cc f j a := by
      rw [HBasis.cc, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by simp only [φ]; ring)
    rw [this, mul_pow, Real.sq_sqrt (hw j j.2)]; ring
  have p2 (a : Fin (B.D k)) : ∫ x, φ (.inr (.inl a)) x * f x = √A * B.cc f k a - t / √A * y a := by
    have h1 := B.pair_sum hd1 hf.memLp (k := k + 2) (B.mm k a)
    have i1 : Integrable fun x => √A * (om x ^ 2 * br (B.P k a) x * f x) := ((memLp_om2_br hd1 (B.P k a)).integrable_mul hf.memLp).const_mul _
    have i2 : Integrable fun x => t / √A * (om x ^ 2 * br (B.QQ k a) x * f x) := ((memLp_om2_br hd1 (B.QQ k a)).integrable_mul hf.memLp).const_mul _
    have h2 : y a = ∫ x, om x ^ 2 * br (B.QQ k a) x * f x := h1.symm
    rw [h2, HBasis.cc, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [φ, br, ev_sub, ev_smul]; ring
  have p3 (c : Fin (B.D (k + 2))) : ∫ x, φ (.inr (.inr c)) x * f x = t / √b * w c := by
    have h1 := B.pair_sum hd1 hf.memLp (k := k) (fun a => B.mm k a c)
    have h2 : w c = ∫ x, om x ^ 2 * br (B.PP k c) x * f x := h1.symm
    rw [h2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [φ]; ring
  have p4 : ∑ a, B.cc f k a * y a = ∑ c, z c * w c := by
    simp only [y, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  have p5 : ∑ a, (√A * B.cc f k a - t / √A * y a) ^ 2 = A * ∑ a, B.cc f k a ^ 2 - 2 * t * ∑ c, z c * w c + t ^ 2 / A * ∑ a, y a ^ 2 := by
    rw [← p4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have g3 : (t / √A) ^ 2 = t ^ 2 / A := by rw [div_pow, hsA]
    have g2 : √A * (t / √A) = t := mul_div_cancel₀ _ hsA0
    linear_combination (B.cc f k a ^ 2) * hsA + (y a ^ 2) * g3 - 2 * (B.cc f k a * y a) * g2
  have p6 : 0 ≤ ∑ c, (√b * z c - t / √b * w c) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have p7 : ∑ c, (√b * z c - t / √b * w c) ^ 2 = b * ∑ c, z c ^ 2 - 2 * t * ∑ c, z c * w c + t ^ 2 / b * ∑ c, w c ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have g3 : (t / √b) ^ 2 = t ^ 2 / b := by rw [div_pow, hsb]
    have g2 : √b * (t / √b) = t := mul_div_cancel₀ _ hsb0
    linear_combination (z a ^ 2) * hsb + (w a ^ 2) * g3 - 2 * (z a * w a) * g2
  have p8 : ∑ c, (t / √b * w c) ^ 2 = t ^ 2 / b * ∑ c, w c ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [mul_pow, div_pow, hsb]
  have p9 : 0 ≤ t ^ 2 / A * ∑ a, y a ^ 2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h
  have q1 : lam d ((k + 1 : ℕ) : ℝ) - L = 0 := sub_self _
  have q2 : lam d (k : ℝ) - L = -A := by linarith
  rw [q1, q2, hLb, zero_mul, add_zero] at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, p1]
  simp only [p2, p3, p5, p8]
  rw [e1]
  rw [p7] at p6
  simp only [z] at p6 ⊢
  linarith

/-- **Theorem 2.1, `d = 2`**, with an explicit bound for every `l ≥ 1`. -/
theorem ratio_two {l : ℕ} (hl : 1 ≤ l) :
    (l : ℝ) * (l + 3) / (6 * (2 * l + 3) * (2 * l + 1)) ≤ ratio fun x : Pos 2 => ((l : ℝ) * (l + 1)) * rhoInf 2 x := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  obtain ⟨B⟩ := exists_hbasis (d := 2) le_rfl
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let L : ℝ := lam 2 (k + 1 : ℕ)
  have hL : L = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1) := by simp only [L, lam, nu]; push_cast; ring
  have hLp : 0 < L := by rw [hL]; positivity
  let t : ℝ := (2 * k + (2 : ℕ)) * (2 * k + (2 : ℕ) + 2) / (2 * ((2 * k + (2 : ℕ)) + (2 * k + (2 : ℕ) + 2)))
  have hl2 {γ : OneBody 2 1 →L[ℂ] OneBody 2 1} (hγ : Admissible γ fun x => L * rhoInf 2 x) :=
    lower_two le_rfl B (isH1Density_mul le_rfl hLp.le) hγ k (t := t) rfl rfl rfl
  obtain ⟨γ0, hγ0⟩ : ∃ γ : OneBody 2 1 →L[ℂ] OneBody 2 1, Admissible γ fun x => L * rhoInf 2 x :=
    (exists_admissible (by norm_num) le_rfl (isH1Density_mul le_rfl hLp.le)).imp fun _ h => h.1
  have h := le_kineticInf (d := 2) le_rfl hLp hLp.le (hl2 hγ0).1 fun γ hγ => (hl2 hγ).2
  rw [← hL, ratio, bulk_mul le_rfl hLp, gradCost_mul le_rfl hLp, le_div_iff₀ (by positivity)]
  have hu : uu 2 k = k + 1 := by simp [uu]
  have hU : B.UU 0 k = (k + 1) / 3 := by have := B.UU_eq le_rfl k; rw [hu] at this; push_cast at this; linarith
  have hD : dm 2 k = 2 * k + 1 := by
    cases k with
    | zero => simp [dm]
    | succ k => simp [dm, uu]; ring
  have hR := B.RR_ge le_rfl k
  rw [hU, hD] at hR
  have hR' : ((k : ℝ) + 1) * (k + 4) / (9 * (2 * k + 5)) ≤ B.RR k := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at hR
    have hp : (0 : ℝ) < 2 * k + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    linarith
  have hS : SS 2 k L = L ^ 2 / 2 := by
    rw [SS_eq (by norm_num), hu, hL]; push_cast; ring
  have ht : t = L / (2 * k + 3) := by rw [hL]; simp only [t]; push_cast; field_simp; ring
  change L * L * _ - ((((2 : ℕ) : ℝ) + 2) / ((2 : ℕ) + 1) * SS 2 k L - t * B.RR k) ≤ _ at h
  rw [hS, ht] at h
  have hc : L ^ (1 + 2 / ((2 : ℕ) : ℝ)) = L ^ 2 := by rw [← Real.rpow_natCast]; norm_num
  rw [hc]
  have h3 := mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ L / (2 * (k : ℝ) + 3))
  norm_num [Nat.factorial] at h ⊢
  have g : ((k : ℝ) + 1) * (k + 1 + 3) / (6 * (2 * (k + 1) + 3) * (2 * (k + 1) + 1)) * (L * (2 / 3)) =
      L / (2 * k + 3) * (((k : ℝ) + 1) * (k + 4) / (9 * (2 * k + 5))) := by
    field_simp; ring
  rw [g]
  nlinarith

theorem ratio_two_ge {l : ℕ} (hl : 1 ≤ l) : 1 / 40 ≤ ratio fun x : Pos 2 => ((l : ℝ) * (l + 1)) * rhoInf 2 x := by
  refine le_trans ?_ (ratio_two hl)
  have : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

end NextOrder.Sphere
