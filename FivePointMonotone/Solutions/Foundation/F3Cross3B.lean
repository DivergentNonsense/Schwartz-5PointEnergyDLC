import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramChunk

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation GramWitness GramOrbitCheck GramChunk
noncomputable section
namespace LowGram
set_option maxRecDepth 1000000
gram_cross 3 11 row3_11
gram_cross 3 12 row3_12
gram_cross 3 15 row3_15
gram_cross 3 17 row3_17
end LowGram
end
end FivePointMonotone.Solutions.Foundation
