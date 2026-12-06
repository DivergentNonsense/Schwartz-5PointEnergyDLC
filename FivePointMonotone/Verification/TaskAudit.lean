import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace FivePointMonotone.Verification
open Lean Elab Command

/-- Verify a monomorphic project delivery against its elaborated task type. -/
syntax "#audit_task" ident ":" ident : command

elab_rules : command
  | `(#audit_task $delivery:ident : $expected:ident) => do
    let actualName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo delivery)
    let expectedName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo expected)
    let env ← getEnv
    let actual ← getConstInfo actualName
    let goal ← getConstInfo expectedName
    unless actual.levelParams.isEmpty && goal.levelParams.isEmpty do
      throwErrorAt delivery "Task declarations must have a monomorphic target."
    unless Kernel.isDefEqGuarded env {} actual.type (.const expectedName []) do
      throwErrorAt delivery m!"wrong task type for {actualName}\nactual: {actual.type}\nexpected: {expectedName}"
    let permitted := [``propext, ``Classical.choice, ``Quot.sound]
    let axioms ← collectAxioms actualName
    let bad := axioms.filter fun a => a ∉ permitted
    unless bad.isEmpty do
      throwErrorAt delivery m!"unexpected transitive axioms for {actualName}: {bad.toList}"
    logInfo m!"Verified task type and transitive axioms for {actualName}."

end FivePointMonotone.Verification

