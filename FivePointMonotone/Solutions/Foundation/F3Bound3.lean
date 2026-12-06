import FivePointMonotone.Solutions.Foundation.F3Orbits
import FivePointMonotone.Solutions.Foundation.F3Sum3
import FivePointMonotone.Solutions.Foundation.F3Scalar3

namespace FivePointMonotone.Solutions.Foundation.LowGram
open FivePointMonotone.Foundation GramAssembly GramOrbitCheck GramWitness
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The cross-row normal forms needed by this certificate. -/
def CrossChecks3 : Prop :=
    Spec (rowPoly row3_3) (eval% toPoly (rowPoly row3_3)) ∧
    Spec (rowPoly row3_7) (eval% toPoly (rowPoly row3_7)) ∧
    Spec (rowPoly row3_8) (eval% toPoly (rowPoly row3_8)) ∧
    Spec (rowPoly row3_9) (eval% toPoly (rowPoly row3_9)) ∧
    Spec (rowPoly row3_11) (eval% toPoly (rowPoly row3_11)) ∧
    Spec (rowPoly row3_12) (eval% toPoly (rowPoly row3_12)) ∧
    Spec (rowPoly row3_15) (eval% toPoly (rowPoly row3_15)) ∧
    Spec (rowPoly row3_17) (eval% toPoly (rowPoly row3_17)) ∧
    Spec (rowPoly row3_20) (eval% toPoly (rowPoly row3_20)) ∧
    Spec (rowPoly row3_21) (eval% toPoly (rowPoly row3_21)) ∧
    Spec (rowPoly row3_22) (eval% toPoly (rowPoly row3_22)) ∧
    Spec (rowPoly row3_23) (eval% toPoly (rowPoly row3_23)) ∧
    Spec (rowPoly row3_24) (eval% toPoly (rowPoly row3_24)) ∧
    Spec (rowPoly row3_25) (eval% toPoly (rowPoly row3_25))

theorem bound3 (hc : CrossChecks3) : MomentBound 3 := by
  rcases hc with ⟨h3, h7, h8, h9, h11, h12, h15, h17, h20, h21, h22, h23, h24, h25⟩
  have hr : RowChecks sum3_rows :=
    ⟨nf3_0_spec,
     nf3_1_spec,
     nf3_2_spec,
     h3,
     nf3_4_spec,
     nf3_5_spec,
     nf3_6_spec,
     h7,
     h8,
     h9,
     nf3_10_spec,
     h11,
     h12,
     nf3_13_spec,
     nf3_14_spec,
     h15,
     nf3_16_spec,
     h17,
     nf3_18_spec,
     nf3_19_spec,
     h20,
     h21,
     h22,
     h23,
     h24,
     h25,
     nf3_26_spec,
     nf3_27_spec, trivial⟩
  apply moment_of_zero 3 den3 (den3/256) rows3 (by decide) (by decide) sign3
  apply orbitZero (residual3_spec hr)
  exact orbitCache3_zero

end
end FivePointMonotone.Solutions.Foundation.LowGram
