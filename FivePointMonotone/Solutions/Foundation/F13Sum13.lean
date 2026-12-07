import FivePointMonotone.Solutions.Foundation.F13Sum12
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum13 from [q6Row24, q6Row25, q6Row26, q6Row27, q6Row28, q6Row29, q6Row30, q6Row31] after q6Sum12

end
end FivePointMonotone.Solutions.Foundation
