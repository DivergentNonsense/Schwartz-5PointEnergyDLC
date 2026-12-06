import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch02Data : String := include_str "../../../Tasks/B02-02.json"

def batch02 : Prop := BatchAcceptance batch02Data 123 518

end FivePointMonotone.OrderCertificate
