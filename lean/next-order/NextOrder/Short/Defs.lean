module

public import NextOrder.Defs

/-!
# Definitions for the short-time expansion

* `rhoSm`, `eneSm`: the densities that are computed (PACKETS, P21 to P24);
* `Dj`, `Mj`, `Yj`, `v1`, `v2`: the terms of the ansatz (P17);
* `wAns`, `psiAns`: the approximate solution `ψ(s) = e^{isH₀} f(s)(hD) δ_x`, `f = χ + h v₁ + h² v₂`,
  `H₀ = m(hD) - U(x)` with the constant `U(x)`;
* `uAns`: the explicit integral `(2πh)^d ⟨χ(hD)δ_x, ψ(s)⟩` (P18);
* `volB`, `dos`, `dos'`: `|B₁|`, the density of states and its derivative (P20, P23).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory FourierTransform Complex Set Filter Topology
open Kinetic (Pos)
open scoped ENNReal NNReal ContDiff InnerProductSpace SchwartzMap ComplexConjugate

namespace NextOrder

variable {d : ℕ}

namespace Op

/-! ## The densities -/

/-- `(2πh)^d` times the density of `χ(hD) g_*(H/h) χ(hD)`. -/
def rhoSm (k : ℝ → ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) : ℝ :=
  (2 * Real.pi * h) ^ d * dens h m U χ (gSm k) x

/-- `(2πh)^d` times the density of `χ(hD) H g_*(H/h) χ(hD)`. -/
def eneSm (k : ℝ → ℝ) (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) : ℝ :=
  (2 * Real.pi * h) ^ d * (h * dens h m U χ (fun ε => ε * gSm k ε) x)

/-- `|B₁|`. -/
def volB (d : ℕ) : ℝ := volume.real (Metric.ball (0 : Pos d) 1)

/-- `n(w) = (d/2) |B₁| w^{d/2-1}`, the density of states. -/
def dos (d : ℕ) (w : ℝ) : ℝ := d / 2 * volB d * w ^ (d / 2 - 1 : ℝ)

/-- `n'(w)`. -/
def dos' (d : ℕ) (w : ℝ) : ℝ := d / 2 * volB d * (d / 2 - 1) * w ^ (d / 2 - 2 : ℝ)

/-! ## The ansatz -/

/-- `∂_j` on Schwartz functions. -/
def Dj (j : Fin d) : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(Pos d, ℂ) (eb j)

/-- Multiplication by `∂_j m`. -/
def Mj (m : Pos d → ℝ) (j : Fin d) : 𝓢(Pos d, ℂ) →L[ℂ] 𝓢(Pos d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ fun p => (pd j m p : ℂ)

/-- `Y_j(s) = i∂_j - s ∂_jm`: the position `(y_j - x_j)/h` in the moving frame. -/
def Yj (m : Pos d → ℝ) (s : ℝ) (j : Fin d) (f : 𝓢(Pos d, ℂ)) : 𝓢(Pos d, ℂ) :=
  I • Dj j f - (s : ℂ) • Mj m j f

/-- The term of order `h`; `g = ∇U(x)`. -/
def v1 (m : Pos d → ℝ) (g : Fin d → ℝ) (χ : 𝓢(Pos d, ℂ)) (s : ℝ) : 𝓢(Pos d, ℂ) :=
  ∑ j, (g j : ℂ) • ((s : ℂ) • Dj j χ + (I * s ^ 2 / 2 : ℂ) • Mj m j χ)

/-- The term of order `h²`; `g = ∇U(x)`, `G = D²U(x)`. -/
def v2 (m : Pos d → ℝ) (g : Fin d → ℝ) (G : Fin d → Fin d → ℝ) (χ : 𝓢(Pos d, ℂ)) (s : ℝ) :
    𝓢(Pos d, ℂ) :=
  ∑ j, ∑ l, ((g j * g l : ℝ) : ℂ) • ((s ^ 2 / 2 : ℂ) • Dj j (Dj l χ) +
      (I * s ^ 3 / 6 : ℂ) • Dj j (Mj m l χ) + (I * s ^ 3 / 3 : ℂ) • Mj m j (Dj l χ) -
      (s ^ 4 / 8 : ℂ) • Mj m j (Mj m l χ))
  + ∑ j, ∑ l, ((G j l / 2 : ℝ) : ℂ) • ((I * s : ℂ) • Dj j (Dj l χ) -
      (s ^ 2 / 2 : ℂ) • (Dj j (Mj m l χ) + Mj m j (Dj l χ)) -
      (I * s ^ 3 / 3 : ℂ) • Mj m j (Mj m l χ))

/-- `f(s) = χ + h v₁(s) + h² v₂(s)`. -/
def wAns (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (s : ℝ) :
    𝓢(Pos d, ℂ) :=
  χ + (h : ℂ) • v1 m (fun j => pd j U x) χ s +
    (h ^ 2 : ℂ) • v2 m (fun j => pd j U x) (fun j l => pd j (pd l U) x) χ s

/-- The approximate solution `ψ(s) = e^{isH₀} f(s)(hD) δ_x`, `H₀ = m(hD) - U(x)`, `x` fixed. -/
def psiAns (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (s : ℝ) : L2 d :=
  prop (ham h m fun _ => U x) s (pt h x (wAns m χ U h x s))

/-- `(2πh)^d ⟨χ(hD)δ_x, ψ(s)⟩` as an explicit integral. -/
def uAns (m : Pos d → ℝ) (χ : 𝓢(Pos d, ℂ)) (U : Pos d → ℝ) (h : ℝ) (x : Pos d) (s : ℝ) : ℂ :=
  ∫ p, χ p * wAns m χ U h x s p * cexp (I * ((s * (m p - U x) : ℝ) : ℂ))

end Op

end NextOrder
