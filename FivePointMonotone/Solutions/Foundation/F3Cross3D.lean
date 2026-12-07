import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramChunk

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation GramWitness GramOrbitCheck GramChunk
noncomputable section
namespace LowGram
set_option maxRecDepth 1000000
gram_cross 3 24 row3_24
gram_cross 3 25 row3_25
end LowGram
end
end FivePointMonotone.Solutions.Foundation
