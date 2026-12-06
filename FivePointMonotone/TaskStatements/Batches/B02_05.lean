import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def batch05Data : String := include_str "../../../Tasks/B02-05.json"

def batch05 : Prop := BatchAcceptance batch05Data 124 725

end FivePointMonotone.OrderCertificate
