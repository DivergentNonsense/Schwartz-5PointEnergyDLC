import FivePointMonotone.Solutions.Foundation.F13Sum09
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum10 from [q6Row48, q6Row49, q6Row50, q6Row51, q6Row52, q6Row53, q6Row54, q6Row55] after q6Sum09

end
end FivePointMonotone.Solutions.Foundation
