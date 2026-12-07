import FivePointMonotone.Solutions.Foundation.F13Sum03
import FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation
open GramWitness GramOrbitCheck GramAssembly
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_sum_rows q6Sum04 from [q6Row96, q6Row97, q6Row98, q6Row99, q6Row100, q6Row101, q6Row102, q6Row103] after q6Sum03

end
end FivePointMonotone.Solutions.Foundation
