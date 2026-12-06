import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch10Data : String := include_str "../../../Tasks/B02-10.json"

def batch10 : Prop := BatchAcceptance batch10Data 124 1002

end FivePointMonotone.OrderCertificate
