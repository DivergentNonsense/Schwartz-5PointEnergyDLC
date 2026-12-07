import FivePointMonotone.Solutions.Foundation.GramCrossMatrix
import FivePointMonotone.Solutions.Foundation.F13Rows

namespace FivePointMonotone.Solutions.Foundation
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

gram_matrix_row q6Cross12 from q6Row12 bandWidth 4
gram_matrix_row q6Cross34 from q6Row34 bandWidth 4
gram_matrix_row q6Cross35 from q6Row35 bandWidth 4
gram_matrix_row q6Cross36 from q6Row36 bandWidth 4

end
end FivePointMonotone.Solutions.Foundation
