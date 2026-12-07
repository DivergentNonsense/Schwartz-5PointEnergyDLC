import FivePointMonotone.Solutions.Foundation.F13Sum00
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum01 from [q6Row120, q6Row121, q6Row122, q6Row123, q6Row124, q6Row125, q6Row126, q6Row127] after q6Sum00

end
end FivePointMonotone.Solutions.Foundation
