import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramChunk

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation GramWitness GramOrbitCheck GramChunk
noncomputable section
namespace LowGram
set_option maxRecDepth 1000000
gram_cross 3 3 row3_3
gram_cross 3 7 row3_7
gram_cross 3 8 row3_8
gram_cross 3 9 row3_9
end LowGram
end
end FivePointMonotone.Solutions.Foundation
