import FivePointMonotone.Solutions.Foundation.F3Bound2
import FivePointMonotone.Solutions.Foundation.F3Bound3
import FivePointMonotone.Solutions.Foundation.F3Bound4
import FivePointMonotone.Solutions.Foundation.F3Cross

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation LowGram

set_option maxRecDepth 100000 in
/-- The sharp second, third and fourth moment inequalities and their equality cases. -/
theorem f3 : LowMomentBounds where
  second := bound2
    ⟨nf2_14_spec,
     nf2_15_spec,
     nf2_16_spec,
     nf2_17_spec,
     nf2_18_spec,
     nf2_19_spec,
     nf2_20_spec,
     nf2_21_spec,
     nf2_22_spec,
     nf2_23_spec,
     nf2_24_spec,
     nf2_25_spec⟩
  third := bound3
    ⟨nf3_3_spec,
     nf3_7_spec,
     nf3_8_spec,
     nf3_9_spec,
     nf3_11_spec,
     nf3_12_spec,
     nf3_15_spec,
     nf3_17_spec,
     nf3_20_spec,
     nf3_21_spec,
     nf3_22_spec,
     nf3_23_spec,
     nf3_24_spec,
     nf3_25_spec⟩
  fourth := bound4
    ⟨nf4_13_spec,
     nf4_14_spec,
     nf4_15_spec,
     nf4_16_spec,
     nf4_17_spec,
     nf4_18_spec,
     nf4_19_spec,
     nf4_20_spec,
     nf4_21_spec,
     nf4_22_spec,
     nf4_23_spec,
     nf4_24_spec,
     nf4_25_spec⟩

end FivePointMonotone.Solutions.Foundation
