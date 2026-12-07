import FivePointMonotone.Solutions.Foundation.F13Sum01
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum02 from [q6Row112, q6Row113, q6Row114, q6Row115, q6Row116, q6Row117, q6Row118, q6Row119] after q6Sum01

end
end FivePointMonotone.Solutions.Foundation
