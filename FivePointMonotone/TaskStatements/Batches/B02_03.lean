import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch03Data : String := include_str "../../../Tasks/B02-03.json"

def batch03 : Prop := BatchAcceptance batch03Data 123 3158

end FivePointMonotone.OrderCertificate
