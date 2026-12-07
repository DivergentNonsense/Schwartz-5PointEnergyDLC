import FivePointMonotone.Solutions.Foundation.F13Sum16
import FivePointMonotone.Solutions.Foundation.F13Orbits

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation GramAssembly GramChunk GramOrbitCheck GramWitness
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def q6Base : Poly := eval% toPoly (defect 6 q6Den q6Eps [])
private theorem q6Base_spec : Spec (defect 6 q6Den q6Eps []) q6Base := by
  intro g
  rw [eval_eq_toPoly_denote, poly_eq_of_k _ q6Base (by decide +kernel)]

private def q6Residual : Poly := eval% q6Base.combine q6Sum16

/-- The fixed sixth-moment bound follows from the 134 pointwise row identities. -/
theorem q6Bound_of_rows (h : RowChecks q6Sum16_rows) : SixthMomentBound := by
  apply moment_of_zero 6 q6Den q6Eps q6Rows (by decide) q6Eps_spec (by decide)
  have hs : Spec (defect 6 q6Den q6Eps q6Rows) q6Residual :=
    defectSpec q6Base_spec (q6Sum16_spec h) (by decide +kernel)
  exact orbitZero hs LowGram.q6OrbitCache_zero

end
end FivePointMonotone.Solutions.Foundation
