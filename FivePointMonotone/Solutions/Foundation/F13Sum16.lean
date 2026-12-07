import FivePointMonotone.Solutions.Foundation.F13Sum15
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum16 from [q6Row0, q6Row1, q6Row2, q6Row3, q6Row4, q6Row5, q6Row6, q6Row7] after q6Sum15

end
end FivePointMonotone.Solutions.Foundation
