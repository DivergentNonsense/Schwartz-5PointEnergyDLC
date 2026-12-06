import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch13Data : String := include_str "../../../Tasks/B02-13.json"

def batch13 : Prop := BatchAcceptance batch13Data 123 582

end FivePointMonotone.OrderCertificate
