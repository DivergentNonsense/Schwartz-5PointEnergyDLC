import FivePointMonotone.Solutions.Foundation.F5.Reduce

namespace FivePointMonotone.Solutions.Foundation.ContactSOS

/- Work in bounded kernel reductions, including the final remainder.
A wrong split length can affect cost, but never skips any term. -/
local syntax "check_rows " num " from " num " to " num : tactic
macro_rules
  | `(tactic| check_rows $n:num from $i:num to $j:num) => do
    if i.getNat ≥ j.getNat then
      `(tactic| exact finish (by decide +kernel))
    else
      let k := Lean.Syntax.mkNumLit (toString (i.getNat + 1))
      `(tactic| (refine step chunkSize (partial_sum% $n $k) (by decide +kernel) ?_
                 check_rows $n from $k to $j))

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536

theorem checked2 : Positive (residual 2 cert2) := by
  change Positive ([] ++ (residual 2 cert2).drop 0)
  check_rows 2 from 0 to 6

theorem checked3 : Positive (residual 3 cert3) := by
  change Positive ([] ++ (residual 3 cert3).drop 0)
  check_rows 3 from 0 to 6

theorem checked4 : Positive (residual 4 cert4) := by
  change Positive ([] ++ (residual 4 cert4).drop 0)
  check_rows 4 from 0 to 8

theorem checked5 : Positive (residual 5 cert5) := by
  change Positive ([] ++ (residual 5 cert5).drop 0)
  check_rows 5 from 0 to 8

theorem checked6 : Positive (residual 6 cert6) := by
  change Positive ([] ++ (residual 6 cert6).drop 0)
  check_rows 6 from 0 to 8

end FivePointMonotone.Solutions.Foundation.ContactSOS
