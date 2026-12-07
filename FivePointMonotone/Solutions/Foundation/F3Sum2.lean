import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation.LowGram
open FivePointMonotone.Foundation GramWitness GramOrbitCheck GramAssembly GramChunk
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows sum2 from [row2_0, row2_1, row2_2, row2_3, row2_4, row2_5, row2_6, row2_7, row2_8, row2_9, row2_10, row2_11, row2_12, row2_13, row2_14, row2_15, row2_16, row2_17, row2_18, row2_19, row2_20, row2_21, row2_22, row2_23, row2_24, row2_25, row2_26, row2_27]

private def base : Poly := eval% toPoly (defect 2 den2 (den2/256) [])
private theorem base_spec : Spec (defect 2 den2 (den2/256) []) base := by
  intro g
  rw [eval_eq_toPoly_denote, poly_eq_of_k _ base (by decide +kernel)]

def residual2 : Poly := eval% base.combine sum2

theorem residual2_spec (h : RowChecks sum2_rows) :
    Spec (defect 2 den2 (den2/256) rows2) residual2 :=
  defectSpec base_spec (sum2_spec h) (by decide +kernel)

end
end FivePointMonotone.Solutions.Foundation.LowGram
