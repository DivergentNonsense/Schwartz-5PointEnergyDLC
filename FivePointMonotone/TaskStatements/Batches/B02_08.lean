import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch08Data : String := include_str "../../../Tasks/B02-08.json"

def batch08 : Prop := BatchAcceptance batch08Data 124 1187

end FivePointMonotone.OrderCertificate
