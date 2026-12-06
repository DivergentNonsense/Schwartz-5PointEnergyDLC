import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch06Data : String := include_str "../../../Tasks/B02-06.json"

def batch06 : Prop := BatchAcceptance batch06Data 124 453

end FivePointMonotone.OrderCertificate
