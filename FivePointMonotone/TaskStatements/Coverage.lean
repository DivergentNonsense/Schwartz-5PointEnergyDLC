import FivePointMonotone.TaskStatements.Batches.B02_01
import FivePointMonotone.TaskStatements.Batches.B02_02
import FivePointMonotone.TaskStatements.Batches.B02_03
import FivePointMonotone.TaskStatements.Batches.B02_04
import FivePointMonotone.TaskStatements.Batches.B02_05
import FivePointMonotone.TaskStatements.Batches.B02_06
import FivePointMonotone.TaskStatements.Batches.B02_07
import FivePointMonotone.TaskStatements.Batches.B02_08
import FivePointMonotone.TaskStatements.Batches.B02_09
import FivePointMonotone.TaskStatements.Batches.B02_10
import FivePointMonotone.TaskStatements.Batches.B02_11
import FivePointMonotone.TaskStatements.Batches.B02_12
import FivePointMonotone.TaskStatements.Batches.B02_13
import FivePointMonotone.TaskStatements.Batches.B02_14

namespace FivePointMonotone.OrderCertificate

/-- B02. Each fixed batch is accepted by the same integer checker. -/
structure AllBatchesAccepted : Prop where
  accepted01 : batch01
  accepted02 : batch02
  accepted03 : batch03
  accepted04 : batch04
  accepted05 : batch05
  accepted06 : batch06
  accepted07 : batch07
  accepted08 : batch08
  accepted09 : batch09
  accepted10 : batch10
  accepted11 : batch11
  accepted12 : batch12
  accepted13 : batch13
  accepted14 : batch14

def coveragePayloads : List String := [batch01Data, batch02Data, batch03Data, batch04Data, batch05Data, batch06Data, batch07Data, batch08Data, batch09Data, batch10Data, batch11Data, batch12Data, batch13Data, batch14Data]

def CoverageComplete : Prop := CoverageBy coveragePayloads

end FivePointMonotone.OrderCertificate
