import FivePointMonotone.Solutions.Foundation.F13Sum14
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum15 from [q6Row8, q6Row9, q6Row10, q6Row11, q6Row12, q6Row13, q6Row14, q6Row15] after q6Sum14

end
end FivePointMonotone.Solutions.Foundation
