import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch12Data : String := include_str "../../../Tasks/B02-12.json"

def batch12 : Prop := BatchAcceptance batch12Data 124 781

end FivePointMonotone.OrderCertificate
