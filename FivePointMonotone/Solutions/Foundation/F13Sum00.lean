import FivePointMonotone.Solutions.Foundation.F13Rows
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum00 from [q6Row128, q6Row129, q6Row130, q6Row131, q6Row132, q6Row133] after initialSum

end
end FivePointMonotone.Solutions.Foundation
