import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch07Data : String := include_str "../../../Tasks/B02-07.json"

def batch07 : Prop := BatchAcceptance batch07Data 123 2387

end FivePointMonotone.OrderCertificate
