import Results.DiluteGas.Regions
import Results.DiluteGas.Stability.Lower
import Results.DiluteGas.Limit.Filler
import Results.DiluteGas.Limit.Conclusion

/-! Package C17 of `notes/C/PLAN.md`: the energy per particle of the ground state at density one
has a limit as the number of particles grows (Theorem B, PROOF-2, Section 6). -/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ContDiff
open D69N (E3 Pos IsTestFunction partialDeriv)

noncomputable section

namespace Results.DiluteGas

/-- **Theorem B**: for every `h > 0` and every number of spin states the limit of `E_{N,q}(h)/N`
exists. -/
theorem exists_limit {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 < h) :
    ∃ l : ℝ, Tendsto (fun N : ℕ => gse q N h / N) atTop (𝓝 l) := by
  refine Limit.exists_limit_of ?_ Limit.filler (fun P => roomy_holes P) hq hh.le
  obtain ⟨C, H⟩ := Stab.jell_lower
  exact ⟨C, fun x hx => H Metric.isOpen_ball.measurableSet Metric.isBounded_ball x hx⟩

end Results.DiluteGas
