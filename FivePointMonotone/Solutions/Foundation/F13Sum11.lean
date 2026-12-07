import FivePointMonotone.Solutions.Foundation.F13Sum10
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum11 from [q6Row40, q6Row41, q6Row42, q6Row43, q6Row44, q6Row45, q6Row46, q6Row47] after q6Sum10

end
end FivePointMonotone.Solutions.Foundation
