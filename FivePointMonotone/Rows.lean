import Std

namespace FivePointMonotone

abbrev Mask := Nat
abbrev Edge := Nat
abbrev Entry := Nat × Int
abbrev Row := Array Entry

def vertices : List Nat := List.range 5
def edges : List (Nat × Nat) := vertices.flatMap fun i =>
  (vertices.filter (i < ·)).map fun j => (i, j)
def triples : List (Nat × Nat × Nat) := edges.flatMap fun (i, j) =>
  (vertices.filter (j < ·)).map fun k => (i, j, k)
def edge (i j : Nat) : Edge := edges.idxOf (min i j, max i j)
def full : Mask := 1023
def hasEdge (c : Mask) (e : Edge) : Bool := c.testBit e
def subset (c d : Mask) : Bool := c &&& d == c
def sign (i j : Nat) : Int := if i < j then 1 else -1
def parity (n : Nat) : Int := if n % 2 == 0 then 1 else -1

def normalized (terms : Row) : Row := Id.run do
  let mut coords : Std.HashMap Nat Int := {}
  for (i, c) in terms do
    coords := coords.insert i (coords.getD i 0 + c)
  return (coords.toArray).filter (·.2 != 0)

structure Model where
  allowed : Array Mask
  three : Bool
  geometry : Bool
  gramOnly : Bool
  contactNumerator : Nat
  contactDenominator : Nat
  fixed : Option (Array Nat)
  strong : Option Nat
  deriving Inhabited

structure Axis where
  c : Mask
  d : Option Mask
  deriving Inhabited

structure System where
  axes : Array Axis
  eqs : Array Row
  ineqs : Array Row

def exteriors (i j k : Nat) : List Nat :=
  vertices.filter fun s => s != i && s != j && s != k

def variants (i j k : Nat) : List (Nat × Edge × Int) :=
  [(i, edge j k, 1), (j, edge i k, -1), (k, edge i j, 1)]

abbrev DistanceRow := Array (Mask × Edge × Int)

def distanceRows (ms : Array Mask) (num den : Nat) : Array DistanceRow := Id.run do
  let mut rows := #[]
  for e in [0:10] do
    rows := rows.push (#[ (0, e, 2) ] ++ (ms.filter (· != 0)).map (fun c => (c,e,-1)))
    rows := rows.push #[(full,e,Int.ofNat den),(0,e,-Int.ofNat (den-num))]
    rows := rows.push #[(0,e,1),(full,e,-1)]
  for i in [0:4] do
    let a := (vertices.filter (· != i)).toArray.map fun j => (0,edge i j,sign i j)
    let b := (vertices.filter (· != i+1)).toArray.map fun j => (0,edge (i+1) j,-sign (i+1) j)
    rows := rows.push (a ++ b)
  for (i,j,k) in triples do
    let mut row := #[]
    for s in exteriors i j k do
      for (a,b,c,coeff) in [(j,k,s,1),(i,k,s,-1),(i,j,s,1)] do
        let outside := exteriors a b c
        let inversions := (if a>b then 1 else 0) + (if a>c then 1 else 0) + (if b>c then 1 else 0)
        let t := parity (a+b+c+inversions) * (-parity (i+j+k)) * coeff
        row := row.push (0,edge outside[0]! outside[1]!,t)
    rows := rows.push row
  return rows

def maskIndex (ms : Array Mask) : Std.HashMap Mask Nat :=
  ms.foldl (fun (map, i) c => (map.insert c i, i+1)) (({} : Std.HashMap Mask Nat), 0) |>.1

def twoSystem (m : Model) : System := Id.run do
  let ms := m.allowed
  let ds := ms.filter (· != full)
  let mi := maskIndex ms
  let x := fun c e => mi.getD c 0 * 10 + e
  let z := fun d e => ms.size * 10 + x d e
  let mut eqs := #[]
  for i in vertices do
    for j in vertices do
      let mut terms := #[]
      for k in vertices do
        if k != j then
          let s := sign k j
          let e := edge k j
          terms := terms.push (x 0 e, s)
          if i != k then
            for c in ms do
              if hasEdge c (edge i k) then
                terms := terms.push (x c e, -s)
      eqs := eqs.push (normalized terms)
  if !m.gramOnly then
    for (i,j,k) in triples do
      for s in exteriors i j k do
        let mut terms := #[]
        for (t,e,sgn) in variants i j k do
          for d in ds do
            if !hasEdge d (edge t s) then
              terms := terms.push (z d e,sgn)
        eqs := eqs.push (normalized terms)
    for e in [0:10] do
      eqs := eqs.push ((#[(x 0 e,-1)] : Row) ++ ds.map (fun c => (z c e,1)))
  let ineqs := if m.geometry then
    (distanceRows ms m.contactNumerator m.contactDenominator).map fun row =>
      normalized (row.map fun (c,e,k) => (x c e,k))
    else #[]
  let axes := (ms ++ ds).flatMap fun c => Array.replicate 10 {c, d := none}
  return {axes, eqs, ineqs}

def threeSystem (m : Model) : System := Id.run do
  let ms := m.allowed
  let ds := ms.filter (· != full)
  let pairs : Array (Mask × Mask) :=
    ms.flatMap fun c => (ds.filter (fun d => subset c d || subset d c)).map fun d => (c,d)
  let idx : Std.HashMap (Mask × Mask) Nat :=
    pairs.foldl (fun (map,i) cd => (map.insert cd i,i+1)) (({} : Std.HashMap _ _),0) |>.1
  let y := fun c e d => (idx.get? (c,d)).map fun i => 10*i+e
  let push := fun (row : Row) c e d w => match y c e d with
    | some k => row.push (k,w)
    | none => row
  let mut eqs := #[]
  let mut ineqs := #[]
  for i in vertices do
    for j in vertices do
      for d in ds do
        let mut terms := #[]
        for k in vertices do
          if k != j then
            let e := edge k j
            let s := sign k j
            terms := push terms 0 e d s
            if i != k then
              for c in ms do
                if hasEdge c (edge i k) then
                  terms := push terms c e d (-s)
        let row := normalized terms
        if !row.isEmpty then eqs := eqs.push row
  for (i,j,k) in triples do
    for s in vertices do
      for c in (if s == i || s == j || s == k then #[0] else ms) do
        let mut terms := #[]
        for (t,e,w) in variants i j k do
          if t != s then
            for d in ds do
              if !hasEdge d (edge t s) then
                terms := push terms c e d w
          else
            for other in vertices do
              if other != s then
                let es := edge other s
                for d in ds do
                  if !hasEdge d es then
                    terms := push terms 0 e d (-w)
                    for h in ms do
                      if hasEdge h es then
                        terms := push terms h e d w
        let row := normalized terms
        if !row.isEmpty then eqs := eqs.push row
  if m.geometry then
    let mi := maskIndex ms
    for dist in distanceRows ms 1 5 do
      let tmp := normalized (dist.map fun (c,e,w) => (mi.getD c 0 * 10 + e,w))
      let dist := tmp.map fun (k,w) => (ms[k/10]!,k%10,w)
      let usesDistance := dist.any fun (c,_,_) => c != 0
      for c in (if usesDistance then #[0] else ms) do
        for d in ds do
          let terms := dist.foldl (fun row (h,e,w) => push row (if h==0 then c else h) e d w) #[]
          let row := normalized terms
          if !row.isEmpty then ineqs := ineqs.push row
    for ci in [0:ds.size] do
      let c := ds[ci]!
      if c != 0 then
        for di in [ci+1:ds.size] do
          let d := ds[di]!
          if subset c d then
            for e in [0:10] do
              let row := push (push #[] c e d 1) d e c (-1)
              if !row.isEmpty then ineqs := ineqs.push row
  if let some rs := m.fixed then
    let q := fun i j => rs[edge i j]!
    let complement := fun e =>
      let (a,b) := edges[e]!
      let es := edges.filter fun (i,j) => i != a && i != b && j != a && j != b
      (es.map fun (i,j) => q i j).mergeSort
    for e in [0:10] do
      for f in [e+1:10] do
        if complement e == complement f then
          for c in ms do
            for d in ds do
              let row := push (push #[] c e d 1) c f d (-1)
              if !row.isEmpty then eqs := eqs.push row
    for center in vertices do
      for (i,j) in edges do
        if i != center && j != center && q center i == q center j then
          for e in [0:10] do
            let mut terms := #[]
            for c in ms do
              if c != 0 then
                for d in ds do
                  for k in exteriors center i j do
                    if !hasEdge d (edge k center) then
                      let w := (if hasEdge c (edge j k) then 1 else 0) -
                        (if hasEdge c (edge i k) then 1 else 0)
                      terms := push terms c e d w
            let row := normalized terms
            if !row.isEmpty then eqs := eqs.push row
  let axes : Array Axis := pairs.flatMap fun (c,d) => Array.replicate 10 {c, d := some d}
  if let some quad := m.strong then
    let slack := axes.size
    for e in [0:10] do
      for d in ds do
        ineqs := ineqs.push ((push (push #[] full e d 5) 0 e d (-4)).push (slack,-1))
    for ci in [0:ds.size] do
      let c := ds[ci]!
      if c != 0 then
        for di in [ci+1:ds.size] do
          let d := ds[di]!
          for e in [0:10] do
            ineqs := ineqs.push ((push (push #[] c e d 1) d e c (-1)).push (slack,-1))
    if quad > 0 then
      let alphabet : List Int := [-1,0,1]
      let zs := (List.range 5).foldl (fun acc _ => acc.flatMap fun l => alphabet.map fun z => l ++ [z]) [[]]
      for z in zs do
        let active := z.filter (· != 0)
        if active.length >= 2 && active[0]! > 0 && (quad != 1 || active.length <= 3) then
          let w := edges.toArray.map fun (i,j) => 2*z[i]!*z[j]!
          for e in [0:10] do
            for d in ds do
              let mut row := push #[] 0 e d (z.sum*z.sum)
              for c in ms do
                if c != 0 then
                  let total := (List.range 10).foldl (fun acc j => if hasEdge c j then acc+w[j]! else acc) 0
                  row := push row c e d (-total)
              let combined := normalized row
              if !combined.isEmpty then ineqs := ineqs.push combined
    return {axes := axes.push {c := 0, d := none}, eqs, ineqs}
  return {axes, eqs, ineqs}

def buildSystem (m : Model) : System :=
  if m.three then threeSystem m else twoSystem m

end FivePointMonotone



