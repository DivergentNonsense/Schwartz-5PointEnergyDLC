import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace FivePointMonotone.Verification
open Lean Elab Command

private def audit (delivery : Syntax) (actualName expectedName : Name)
    (conditional : Bool := false) : CommandElabM Unit := do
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
  if conditional then
    logInfo m!"Verified conditional task type and transitive axioms for {actualName}."
  else
    logInfo m!"Verified task type and transitive axioms for {actualName}."

/-- Verify a monomorphic project delivery against its elaborated task type. -/
syntax "#audit_task" ident ":" ident : command

elab_rules : command
  | `(#audit_task $delivery:ident : $expected:ident) => do
    let actualName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo delivery)
    let expectedName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo expected)
    audit delivery actualName expectedName

/-- Verify every declared registered form, requiring at least one of them. -/
syntax "#audit_task_delivery" ident ":" ident " or " ident ":" ident : command

elab_rules : command
  | `(#audit_task_delivery $closed:ident : $target:ident or $conditional:ident : $conditionalTarget:ident) => do
    let env ← getEnv
    let hasClosed := env.contains closed.getId
    let hasConditional := env.contains conditional.getId
    unless hasClosed || hasConditional do
      throwErrorAt closed m!"expected a registered declaration {closed.getId} or {conditional.getId}"
    if hasClosed then
      audit closed closed.getId target.getId
    if hasConditional then
      audit conditional conditional.getId conditionalTarget.getId true

/-- Require and audit the conditional declaration explicitly. -/
syntax "#audit_conditional_task" ident ":" ident : command

elab_rules : command
  | `(#audit_conditional_task $delivery:ident : $expected:ident) =>
    audit delivery delivery.getId expected.getId true

end FivePointMonotone.Verification
