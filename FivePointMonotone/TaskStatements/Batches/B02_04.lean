import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch04Data : String := include_str "../../../Tasks/B02-04.json"

def batch04 : Prop := BatchAcceptance batch04Data 124 376

end FivePointMonotone.OrderCertificate
