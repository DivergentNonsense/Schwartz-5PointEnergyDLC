import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch11Data : String := include_str "../../../Tasks/B02-11.json"

def batch11 : Prop := BatchAcceptance batch11Data 124 360

end FivePointMonotone.OrderCertificate
