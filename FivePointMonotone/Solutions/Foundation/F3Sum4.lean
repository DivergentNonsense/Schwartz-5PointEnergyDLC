import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation.LowGram
open FivePointMonotone.Foundation GramWitness GramOrbitCheck GramAssembly GramChunk
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows sum4 from [row4_0, row4_1, row4_2, row4_3, row4_4, row4_5, row4_6, row4_7, row4_8, row4_9, row4_10, row4_11, row4_12, row4_13, row4_14, row4_15, row4_16, row4_17, row4_18, row4_19, row4_20, row4_21, row4_22, row4_23, row4_24, row4_25, row4_26, row4_27]

private def base : Poly := eval% toPoly (defect 4 den4 (den4/256) [])
private theorem base_spec : Spec (defect 4 den4 (den4/256) []) base := by
  intro g
  rw [eval_eq_toPoly_denote, poly_eq_of_k _ base (by decide +kernel)]

def residual4 : Poly := eval% base.combine sum4

theorem residual4_spec (h : RowChecks sum4_rows) :
    Spec (defect 4 den4 (den4/256) rows4) residual4 :=
  defectSpec base_spec (sum4_spec h) (by decide +kernel)

end
end FivePointMonotone.Solutions.Foundation.LowGram
