import FivePointMonotone.Solutions.Foundation.F13Sum07
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum08 from [q6Row64, q6Row65, q6Row66, q6Row67, q6Row68, q6Row69, q6Row70, q6Row71] after q6Sum07

end
end FivePointMonotone.Solutions.Foundation
