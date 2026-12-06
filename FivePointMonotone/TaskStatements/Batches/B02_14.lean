import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch14Data : String := include_str "../../../Tasks/B02-14.json"

def batch14 : Prop := BatchAcceptance batch14Data 124 966

end FivePointMonotone.OrderCertificate
