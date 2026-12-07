import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramChunk

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation GramWitness GramOrbitCheck GramChunk
noncomputable section
namespace LowGram
set_option maxRecDepth 1000000
gram_cross 3 20 row3_20
gram_cross 3 21 row3_21
gram_cross 3 22 row3_22
gram_cross 3 23 row3_23
end LowGram
end
end FivePointMonotone.Solutions.Foundation
