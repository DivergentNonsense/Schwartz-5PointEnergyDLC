import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation.LowGram
open FivePointMonotone.Foundation GramWitness GramOrbitCheck GramAssembly GramChunk
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows sum3 from [row3_0, row3_1, row3_2, row3_3, row3_4, row3_5, row3_6, row3_7, row3_8, row3_9, row3_10, row3_11, row3_12, row3_13, row3_14, row3_15, row3_16, row3_17, row3_18, row3_19, row3_20, row3_21, row3_22, row3_23, row3_24, row3_25, row3_26, row3_27]

private def base : Poly := eval% toPoly (defect 3 den3 (den3/256) [])
private theorem base_spec : Spec (defect 3 den3 (den3/256) []) base := by
  intro g
  rw [eval_eq_toPoly_denote, poly_eq_of_k _ base (by decide +kernel)]

def residual3 : Poly := eval% base.combine sum3

theorem residual3_spec (h : RowChecks sum3_rows) :
    Spec (defect 3 den3 (den3/256) rows3) residual3 :=
  defectSpec base_spec (sum3_spec h) (by decide +kernel)

end
end FivePointMonotone.Solutions.Foundation.LowGram
