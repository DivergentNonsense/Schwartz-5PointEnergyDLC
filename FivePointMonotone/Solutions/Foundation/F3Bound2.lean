import FivePointMonotone.Solutions.Foundation.F3Orbits
import FivePointMonotone.Solutions.Foundation.F3Sum2
import FivePointMonotone.Solutions.Foundation.F3Scalar2

namespace FivePointMonotone.Solutions.Foundation.LowGram
open FivePointMonotone.Foundation GramAssembly GramOrbitCheck GramWitness
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The cross-row normal forms needed by this certificate. -/
def CrossChecks2 : Prop :=
    Spec (rowPoly row2_14) (eval% toPoly (rowPoly row2_14)) ∧
    Spec (rowPoly row2_15) (eval% toPoly (rowPoly row2_15)) ∧
    Spec (rowPoly row2_16) (eval% toPoly (rowPoly row2_16)) ∧
    Spec (rowPoly row2_17) (eval% toPoly (rowPoly row2_17)) ∧
    Spec (rowPoly row2_18) (eval% toPoly (rowPoly row2_18)) ∧
    Spec (rowPoly row2_19) (eval% toPoly (rowPoly row2_19)) ∧
    Spec (rowPoly row2_20) (eval% toPoly (rowPoly row2_20)) ∧
    Spec (rowPoly row2_21) (eval% toPoly (rowPoly row2_21)) ∧
    Spec (rowPoly row2_22) (eval% toPoly (rowPoly row2_22)) ∧
    Spec (rowPoly row2_23) (eval% toPoly (rowPoly row2_23)) ∧
    Spec (rowPoly row2_24) (eval% toPoly (rowPoly row2_24)) ∧
    Spec (rowPoly row2_25) (eval% toPoly (rowPoly row2_25))

theorem bound2 (hc : CrossChecks2) : MomentBound 2 := by
  rcases hc with ⟨h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  have hr : RowChecks sum2_rows :=
    ⟨nf2_0_spec,
     nf2_1_spec,
     nf2_2_spec,
     nf2_3_spec,
     nf2_4_spec,
     nf2_5_spec,
     nf2_6_spec,
     nf2_7_spec,
     nf2_8_spec,
     nf2_9_spec,
     nf2_10_spec,
     nf2_11_spec,
     nf2_12_spec,
     nf2_13_spec,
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
     nf2_26_spec,
     nf2_27_spec, trivial⟩
  apply moment_of_zero 2 den2 (den2/256) rows2 (by decide) (by decide) sign2
  apply orbitZero (residual2_spec hr)
  exact orbitCache2_zero

end
end FivePointMonotone.Solutions.Foundation.LowGram
