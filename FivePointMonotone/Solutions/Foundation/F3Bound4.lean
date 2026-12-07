import FivePointMonotone.Solutions.Foundation.F3Orbits
import FivePointMonotone.Solutions.Foundation.F3Sum4
import FivePointMonotone.Solutions.Foundation.F3Scalar4

namespace FivePointMonotone.Solutions.Foundation.LowGram
open FivePointMonotone.Foundation GramAssembly GramOrbitCheck GramWitness
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The cross-row normal forms needed by this certificate. -/
def CrossChecks4 : Prop :=
    Spec (rowPoly row4_13) (eval% toPoly (rowPoly row4_13)) ∧
    Spec (rowPoly row4_14) (eval% toPoly (rowPoly row4_14)) ∧
    Spec (rowPoly row4_15) (eval% toPoly (rowPoly row4_15)) ∧
    Spec (rowPoly row4_16) (eval% toPoly (rowPoly row4_16)) ∧
    Spec (rowPoly row4_17) (eval% toPoly (rowPoly row4_17)) ∧
    Spec (rowPoly row4_18) (eval% toPoly (rowPoly row4_18)) ∧
    Spec (rowPoly row4_19) (eval% toPoly (rowPoly row4_19)) ∧
    Spec (rowPoly row4_20) (eval% toPoly (rowPoly row4_20)) ∧
    Spec (rowPoly row4_21) (eval% toPoly (rowPoly row4_21)) ∧
    Spec (rowPoly row4_22) (eval% toPoly (rowPoly row4_22)) ∧
    Spec (rowPoly row4_23) (eval% toPoly (rowPoly row4_23)) ∧
    Spec (rowPoly row4_24) (eval% toPoly (rowPoly row4_24)) ∧
    Spec (rowPoly row4_25) (eval% toPoly (rowPoly row4_25))

theorem bound4 (hc : CrossChecks4) : MomentBound 4 := by
  rcases hc with ⟨h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  have hr : RowChecks sum4_rows :=
    ⟨nf4_0_spec,
     nf4_1_spec,
     nf4_2_spec,
     nf4_3_spec,
     nf4_4_spec,
     nf4_5_spec,
     nf4_6_spec,
     nf4_7_spec,
     nf4_8_spec,
     nf4_9_spec,
     nf4_10_spec,
     nf4_11_spec,
     nf4_12_spec,
     h13,
     h14,
     h15,
     h16,
     h17,
     h18,
     h19,
     h20,
     h21,
     h22,
     h23,
     h24,
     h25,
     nf4_26_spec,
     nf4_27_spec, trivial⟩
  apply moment_of_zero 4 den4 (den4/256) rows4 (by decide) (by decide) sign4
  apply orbitZero (residual4_spec hr)
  exact orbitCache4_zero

end
end FivePointMonotone.Solutions.Foundation.LowGram
