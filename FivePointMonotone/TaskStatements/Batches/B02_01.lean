import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch01Data : String := include_str "../../../Tasks/B02-01.json"

def batch01 : Prop := BatchAcceptance batch01Data 123 1191

end FivePointMonotone.OrderCertificate
