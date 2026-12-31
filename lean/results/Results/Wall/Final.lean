import Results.Wall.Consequences

/-! The four statements of `Results/Wall/HartreeFock.lean`, proved. -/

namespace Results.Wall

theorem correlationEnergy : CorrelationEnergy := fun zmax Q δ L hδ => Consequences.correlation_energy zmax Q δ L hδ

theorem spanOfDeterminants : SpanOfDeterminants := fun zmax Q δ L hδ => Consequences.span_of_determinants zmax Q δ L hδ

theorem groundStateOverlap : GroundStateOverlap := fun zmax Q δ L hδ => Consequences.ground_state_overlap zmax Q δ L hδ

theorem ciFixed : CiFixed := fun zmax Q δ L hδ => Consequences.ci_fixed zmax Q δ L hδ

end Results.Wall
