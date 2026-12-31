module

public import D69N.Route.CertPositive
public import D69N.Route.ResponseProps

/-!
# The leading coefficient of the quadrupole moment of two distant hydrogen atoms is positive

`Q3_of_Q1` (`CertPositive.lean`) and `Q1_Response_holds` (`ResponseProps.lean`) together give
`C_Q ≥ 300` without hypotheses. That `C_Q` is the limit of `L⁶` times the quadrupole moment of two
protons at distance `L` with two electrons is a later node (C6b) and is not proved here.
-/

set_option autoImplicit false

@[expose] public section

namespace D69N

/-- `C_Q ≥ 300`. -/
theorem Q3_CertPositive_holds : Q3_CertPositive := Q3_of_Q1 Q1_Response_holds

/-- In particular the coefficient is positive. -/
theorem C_Q_pos : 0 < C_Q := lt_of_lt_of_le (by norm_num) Q3_CertPositive_holds

end D69N
