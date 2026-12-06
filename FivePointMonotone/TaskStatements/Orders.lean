import FivePointMonotone.Problem
import FivePointMonotone.Replay

namespace FivePointMonotone.OrderCertificate

abbrev RankOrder := Array Nat

def edgeInner (x : Config) (e : Edge) : ℝ :=
  ip x ⟨edges[e]!.1 % 5, by omega⟩ ⟨edges[e]!.2 % 5, by omega⟩

def Realizes (x : Config) (q : RankOrder) : Prop :=
  ∀ e < 10, ∀ f < 10, edgeInner x e < edgeInner x f ↔ q[e]! < q[f]!

def validRank (q : RankOrder) : Bool :=
  q.size == 10 && q.all (· < 10) && sortedMasks (chain q)

def opposite (q : RankOrder) : RankOrder := oriented ⟨q, true⟩

def lexSmaller (q r : RankOrder) : Bool :=
  ((List.range 10).find? fun i => q[i]! != r[i]!).any fun i => q[i]! < r[i]!

def orderedComparisons (q : RankOrder) : Bool :=
  edges.all fun (j,i) =>
    let rest := vertices.filter fun k => k != i && k != j
    let low := rest[0]!
    let high := rest[2]!
    q[edge j low]! < q[edge i low]! && q[edge i high]! < q[edge j high]!

def evenNeighborPairs (q : RankOrder) : Bool :=
  vertices.any fun c =>
    let neighbors := vertices.filter (· != c)
    neighbors.all fun a =>
      (neighbors.countP (fun b => q[edge c a]! == q[edge c b]!)) % 2 == 0

def impossibleNeighborPair (q : RankOrder) : Bool :=
  vertices.any fun c => edges.any fun (a,b) =>
    if a == c || b == c || q[edge c a]! != q[edge c b]! then false else
    let rest := exteriors a b c
    let i := rest[0]!
    let j := rest[1]!
    let ai := q[edge a i]!
    let bi := q[edge b i]!
    let aj := q[edge a j]!
    let bj := q[edge b j]!
    let ic := q[edge i c]!
    let jc := q[edge j c]!
    let iInsideJ := min aj bj <= min ai bi && max ai bi <= max aj bj
    let jInsideI := min ai bi <= min aj bj && max aj bj <= max ai bi
    let oppositeSigns := (ai < bi && bj < aj) || (bi < ai && aj < bj)
    !oppositeSigns || (ic < jc && iInsideJ) || (jc < ic && jInsideI) ||
      (ic == jc && iInsideJ != jInsideI)

def eligible (q : RankOrder) : Bool :=
  validRank q && orderedComparisons q && !evenNeighborPairs q && !impossibleNeighborPair q &&
    lexSmaller q (opposite q)

def decodeRanks (s : String) : RankOrder :=
  s.toList.toArray.map fun c => c.toNat - '0'.toNat

def decodeIndex (payload : String) : Except String (List RankOrder) :=
  return (← Lean.fromJson? (← Lean.Json.parse payload) : List String).map decodeRanks

def candidateText : String := include_str "../../Tasks/Data/order_keys.json"

def EnumerationComplete : Prop :=
  ∃ candidates : List RankOrder, decodeIndex candidateText = .ok candidates ∧
    candidates.Nodup ∧ candidates.length = 15850 ∧
    ∀ q : RankOrder, eligible q = true ↔ q ∈ candidates

def approvedModel (m : Model) : Bool :=
  validModel m && (m.contactNumerator == 1 && m.contactDenominator == 5 ||
    (!m.three && m.contactNumerator == 3 && m.contactDenominator == 10))

def supportedClaim (m : Model) (q : RankOrder) : Bool :=
  validRank q && (chain q).all m.allowed.contains &&
    match m.fixed with
    | none => true
    | some fixed => q == fixed

def axisActive (q : RankOrder) (a : Axis) : Bool :=
  (chain q).contains a.c && (match a.d with
  | none => true
  | some d => (chain q).contains d)

noncomputable def rowValue (r : Row) (y : ℕ → ℝ) : ℝ :=
  (r.toList.map fun (j,w) => (w : ℝ) * y j).sum

def Feasible (s : System) (q : RankOrder) (y : ℕ → ℝ) : Prop :=
  (∀ j, ∀ hj : j < s.axes.size, 0 ≤ y j ∧
    (axisActive q s.axes[j] = true → 0 < y j) ∧
    (axisActive q s.axes[j] = false → y j = 0)) ∧
  (∀ r ∈ s.eqs.toList, rowValue r y = 0) ∧
  (∀ r ∈ s.ineqs.toList, 0 ≤ rowValue r y)

def ReplaySound : Prop :=
  ∀ w : Witness, approvedModel w.model = true → checkWitness w = true →
    ∀ claim ∈ w.claims.toList,
      supportedClaim w.model (oriented claim) = true ∧
      ∀ y : ℕ → ℝ, ¬ Feasible (buildSystem w.model) (oriented claim) y

def decodeBatch (payload : String) : Except String (Array Witness) :=
  Lean.Json.parse payload >>= Lean.fromJson?

def BatchAcceptance (payload : String) (n k : ℕ) : Prop :=
  ∃ ws, decodeBatch payload = .ok ws ∧ ws.size = n ∧
    (ws.toList.map fun w => w.claims.size).sum = k ∧
    ∀ w ∈ ws.toList, approvedModel w.model = true ∧ checkWitness w = true

def CoverageBy (payloads : List String) : Prop :=
  ∃ parts : List (Array Witness),
    payloads.map decodeBatch = parts.map Except.ok ∧
    ∀ q, eligible q = true →
      ∃ ws ∈ parts, ∃ w ∈ ws.toList, approvedModel w.model = true ∧
        checkWitness w = true ∧ ∃ c ∈ w.claims.toList, c.ranks = q

end FivePointMonotone.OrderCertificate


