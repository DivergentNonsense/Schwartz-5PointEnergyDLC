import Lean
import FivePointMonotone.Rows

namespace FivePointMonotone
open Lean

deriving instance FromJson for Model

structure Claim where
  ranks : Array Nat
  reversed : Bool
  deriving FromJson, Inhabited

structure Witness where
  name : String
  model : Model
  multipliers : Array Entry
  claims : Array Claim
  deriving FromJson, Inhabited

def chain (ranks : Array Nat) : Array Mask := Id.run do
  let m := ranks.foldl max 0
  let mut chain := #[0]
  let mut c := 0
  for level in [0:m+1] do
    for e in [0:10] do
      if ranks[e]! == level then c := c ||| (1 <<< e)
    chain := chain.push c
  return chain

def oriented (p : Claim) : Array Nat :=
  if p.reversed then edges.toArray.map (fun (i,j) => p.ranks[edge (4-i) (4-j)]!)
  else p.ranks

def sortedMasks (a : Array Mask) : Bool :=
  ((List.range (a.size - 1)).all fun i => a[i]! < a[i+1]!) &&
    a[0]? == some 0 && a.back? == some full

def validModel (m : Model) : Bool :=
  sortedMasks m.allowed && m.contactDenominator > m.contactNumerator &&
    (if m.three then m.contactNumerator == 1 && m.contactDenominator == 5 && !m.gramOnly
     else m.fixed.isNone && m.strong.isNone) &&
    (match m.fixed with
     | some r => r.size == 10 && r.all (· < 10) && (m.strong.isNone || chain r == m.allowed)
     | none => m.strong.isNone) &&
    (match m.strong with | some q => q <= 2 && m.geometry | none => true)

def replayResidual (width : Nat) (eqs ineqs : Array Row)
    (weights : Array Entry) : Option (Array Int) := Id.run do
  let mut residual := Array.replicate width 0
  let mut seen := Array.replicate (eqs.size+ineqs.size) false
  for (i,w) in weights do
    if i >= seen.size || seen[i]! || w == 0 then return none
    seen := seen.set! i true
    let (row,k) ←
      if i < eqs.size then pure (eqs[i]!,w)
      else if w > 0 then pure (ineqs[i-eqs.size]!,-w)
      else return none
    for (j,c) in row do
      if j >= width then return none
      residual := residual.modify j (·+c*k)
  return some residual

def checkClaim (m : Model) (positive : Array Axis) (p : Claim) : Bool := Id.run do
  if p.ranks.size != 10 || !p.ranks.all (· < 10) then return false
  let ranks := oriented p
  if let some expected := m.fixed then
    if ranks != expected then return false
  let s := chain ranks
  if !sortedMasks s || !s.all m.allowed.contains then return false
  return positive.any fun a => s.contains a.c &&
    (match a.d with | none => true | some d => s.contains d)

def checkWitness (w : Witness) : Bool := Id.run do
  if !validModel w.model || w.claims.isEmpty then return false
  let s := buildSystem w.model
  let some r := replayResidual s.axes.size s.eqs s.ineqs w.multipliers | return false
  if !r.all (· >= 0) then return false
  let positive := (Array.range s.axes.size).filterMap fun i =>
    if r[i]! > (0 : Int) then some s.axes[i]! else none
  return w.claims.all (checkClaim w.model positive)

def replayPayload (payload : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let json ← IO.ofExcept (Json.parse payload)
  let ws : Array Witness ← IO.ofExcept (fromJson? json)
  let t1 ← IO.monoMsNow
  if ws.isEmpty then throw (IO.userError "empty batch")
  let mut claims := 0
  for w in ws do
    unless checkWitness w do
      throw (IO.userError s!"integer replay rejected {w.name}")
    claims := claims + w.claims.size
  let t2 ← IO.monoMsNow
  IO.println s!"PASS witnesses={ws.size} claims={claims} decode_ms={t1-t0} replay_ms={t2-t1}"

theorem residualKernelExample :
    replayResidual 2 #[#[(0, 2), (1, 1)]] #[#[(0, 1)]] #[(0, 2), (1, 1)] =
      some #[3, 2] := by decide

end FivePointMonotone


