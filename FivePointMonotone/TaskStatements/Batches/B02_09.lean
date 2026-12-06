import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch09Data : String := include_str "../../../Tasks/B02-09.json"

def batch09 : Prop := BatchAcceptance batch09Data 124 2164

end FivePointMonotone.OrderCertificate
