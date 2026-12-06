import Mathlib.Tactic.Eval
import Lean.Meta.Sym.Arith.ToExpr
import FivePointMonotone.Solutions.Foundation.GramContext
import Mathlib.Tactic

namespace FivePointMonotone.Solutions.Foundation.GramChunk

open FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Foundation.GramOrbitCheck
open scoped BigOperators

noncomputable section

/--
A row chunk: a reflected expression together with a closed normalized
polynomial and a proof that they evaluate identically.
-/
structure CheckedPoly where
  expr : Expr
  poly : Poly
  sound : ∀ g : GramEntries, eval g expr = poly.denote (ctxOfGram g)

/-- Wrap the generator's checked equality `poly = toPoly expr`. -/
def CheckedPoly.ofPolyEq (expr : Expr) (poly : Poly)
    (h : poly = toPoly expr) : CheckedPoly where
  expr := expr
  poly := poly
  sound := by
    intro g
    rw [eval_eq_toPoly_denote, h]

theorem CheckedPoly.sound_twist (c : CheckedPoly) (g : GramEntries)
    (hg : UnitDiagonalSymmetric g) (σ : Equiv.Perm (Fin 5)) :
    eval (twist g σ) c.expr = c.poly.denote (ctx g (permuteEdgeVar σ)) := by
  rw [c.sound, ctxOfGram_twist hg.2]

/-- Additive split of a dense row. -/
def CheckedPoly.add (p q : CheckedPoly) : CheckedPoly where
  expr := .add p.expr q.expr
  poly := p.poly.combine q.poly
  sound := by
    intro g
    change eval g p.expr + eval g q.expr =
      (p.poly.combine q.poly).denote (ctxOfGram g)
    rw [p.sound g, q.sound g, Lean.Grind.CommRing.Poly.denote_combine]

/-- Multiplicative split of a dense row. -/
def CheckedPoly.mul (p q : CheckedPoly) : CheckedPoly where
  expr := .mul p.expr q.expr
  poly := p.poly.mul q.poly
  sound := by
    intro g
    change eval g p.expr * eval g q.expr =
      (p.poly.mul q.poly).denote (ctxOfGram g)
    rw [p.sound g, q.sound g, Lean.Grind.CommRing.Poly.denote_mul]

/-- Integer scalar multiplication, useful for weighted rows. -/
def CheckedPoly.scale (z : Int) (p : CheckedPoly) : CheckedPoly where
  expr := .mul (.num z) p.expr
  poly := p.poly.mulConst z
  sound := by
    intro g
    change (z : ℝ) * eval g p.expr =
      (p.poly.mulConst z).denote (ctxOfGram g)
    rw [p.sound g, Lean.Grind.CommRing.Poly.denote_mulConst]

/-- Subtractive split of a dense row. -/
def CheckedPoly.sub (p q : CheckedPoly) : CheckedPoly :=
  p.add (q.scale (-1))

/-- The zero chunk. -/
def CheckedPoly.zero : CheckedPoly where
  expr := .num 0
  poly := .num 0
  sound := by
    intro g
    change ((0 : Int) : ℝ) = 0
    norm_num

/-- Additive reconstruction of a list of checked chunks. -/
def CheckedPoly.sum : List CheckedPoly → CheckedPoly
  | [] => .zero
  | p :: ps => p.add (CheckedPoly.sum ps)

theorem eval_checkedPoly_sum (chunks : List CheckedPoly) (g : GramEntries) :
    eval g (CheckedPoly.sum chunks).expr =
      (chunks.map fun c => eval g c.expr).sum := by
  induction chunks with
  | nil => rfl
  | cons p ps ih =>
      change eval g p.expr + eval g (CheckedPoly.sum ps).expr = _
      rw [ih]
      rfl

/-! ## Dense cross-row split -/

private def crossIdx : Fin 5 → Fin 5 → Fin 10 :=
  ![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]]

private def crossEdge : Fin 10 → GramEdge :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

private def crossEntry (i j : Fin 5) : Expr :=
  if i = j then .num 1 else .var (crossIdx i j)

/-- Additive reflection used by generated cross-row certificates. -/
def crossExprSum (l : List Expr) : Expr :=
  l.foldr Expr.add (.num 0)

private def crossEProd (l : List Expr) : Expr :=
  l.foldr Expr.mul (.num 1)

private def crossFSum {n : Nat} (f : Fin n → Expr) : Expr :=
  crossExprSum ((List.finRange n).map f)

private def crossBasis : List Expr :=
  [.num 1] ++ (List.finRange 10).map Expr.var ++
    (List.finRange 10).flatMap fun e =>
      ((List.finRange 10).filter (e ≤ ·)).map fun f => .mul (.var e) (.var f)

private def crossScalarExpr (v : GramWitness.Vec) : Expr :=
  crossExprSum (v.map fun (i, c) => .mul (.num c) (crossBasis[i]?.getD (.num 0)))

private def crossVectorExpr (v : GramWitness.Vec) (e : Fin 10) : Expr :=
  crossScalarExpr <| v.filterMap fun (i, c) =>
    if i / 11 = e.val then some (i % 11, c) else none

private def crossFactorsExpr (fs : List Bool) : Expr :=
  crossEProd <| fs.map fun b =>
    if b then .add (.num 1) (.var 0) else .sub (.num 1) (.var 0)

private def crossDotExpr (e h : GramEdge) : Expr :=
  .sub (.mul (crossEntry e.1 h.1) (crossEntry e.2 h.2))
    (.mul (crossEntry e.1 h.2) (crossEntry e.2 h.1))

/-- One bounded summand of a dense cross row. -/
def crossPairExpr (v : GramWitness.Vec) (e h : Fin 10) : Expr :=
  .mul (.mul (crossVectorExpr v e) (crossVectorExpr v h))
    (crossDotExpr (crossEdge e) (crossEdge h))

/-- Sum a bounded list of cross pairs. -/
def crossPairListExpr (v : GramWitness.Vec) (pairs : List (Fin 10 × Fin 10)) : Expr :=
  crossExprSum <| pairs.map fun p => crossPairExpr v p.1 p.2

/-- The engine's complete cross-pair enumeration. -/
def allCrossPairs : List (Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap fun e =>
    (List.finRange 10).map fun h => (e, h)

/-- Extract the vector of a cross row. -/
def rowCrossVec : GramWitness.Row → GramWitness.Vec
  | .cross _ _ v => v
  | _ => []

/-- The reflected cross-row expression, split at the `(e,h)` boundary. -/
def crossRowExpr (fs : List Bool) (v : GramWitness.Vec) : Expr :=
  .mul (crossFactorsExpr fs)
    (crossFSum fun e => crossFSum fun h => crossPairExpr v e h)

/-- The cross splitter agrees with the engine's row expression. -/
theorem rowPoly_cross (w : Int) (fs : List Bool) (v : GramWitness.Vec) :
    GramWitness.rowPoly (.cross w fs v) = crossRowExpr fs v := rfl

theorem toPoly_add_expr (a b : Expr) :
    toPoly (.add a b) = (toPoly a).combine (toPoly b) := rfl

theorem toPoly_crossExprSum (l : List Expr) :
    toPoly (crossExprSum l) = polySum (l.map toPoly) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
      change (toPoly e).combine (toPoly (crossExprSum es)) =
        (toPoly e).combine (polySum (es.map toPoly))
      rw [ih]

theorem eval_crossExprSum (g : GramEntries) (l : List Expr) :
    eval g (crossExprSum l) = (l.map fun e => eval g e).sum := by
  induction l with
  | nil => rfl
  | cons e es ih =>
      change eval g e + eval g (crossExprSum es) = _
      rw [ih]
      rfl

theorem eval_mul_expr (g : GramEntries) (a b : Expr) :
    eval g (.mul a b) = eval g a * eval g b := rfl

theorem eval_num_one (g : GramEntries) : eval g (.num 1) = (1 : ℝ) := rfl

theorem eval_crossPairListExpr (g : GramEntries) (v : GramWitness.Vec)
    (pairs : List (Fin 10 × Fin 10)) :
    eval g (crossPairListExpr v pairs) =
      (pairs.map fun p => eval g (crossPairExpr v p.1 p.2)).sum := by
  rw [crossPairListExpr, eval_crossExprSum, List.map_map]
  rfl

attribute [irreducible] crossPairListExpr

private theorem sum_flatMap_real {α : Type} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp [List.flatMap, List.sum_append, ih]
      rfl

theorem eval_crossRowExpr_nil (g : GramEntries) (v : GramWitness.Vec) :
    eval g (crossRowExpr [] v) =
      (allCrossPairs.map fun p => eval g (crossPairExpr v p.1 p.2)).sum := by
  have hleft : eval g (crossRowExpr [] v) =
      ((List.finRange 10).map fun e =>
        ((List.finRange 10).map fun h =>
          eval g (crossPairExpr v e h)).sum).sum := by
    rw [crossRowExpr, eval_mul_expr]
    change eval g (.num 1) *
      eval g (crossFSum fun e => crossFSum fun h => crossPairExpr v e h) = _
    rw [eval_num_one, one_mul]
    change eval g (crossExprSum
      ((List.finRange 10).map fun e =>
        crossFSum fun h => crossPairExpr v e h)) = _
    rw [eval_crossExprSum]
    change ((List.finRange 10).map fun e =>
      eval g (crossExprSum
        ((List.finRange 10).map fun h => crossPairExpr v e h))).sum = _
    simp_rw [eval_crossExprSum]
    rfl
  rw [hleft, allCrossPairs, List.map_flatMap, sum_flatMap_real]
  simp only [List.map_map]
  rfl

theorem eval_crossRowExpr_eq_groupSums (g : GramEntries) (v : GramWitness.Vec)
    (groups : List (List (Fin 10 × Fin 10)))
    (hflat : groups.flatten = allCrossPairs) :
    eval g (crossRowExpr [] v) =
      (groups.map fun ps => (ps.map fun p =>
        eval g (crossPairExpr v p.1 p.2)).sum).sum := by
  rw [eval_crossRowExpr_nil, ← hflat]
  rw [List.flatten_eq_flatMap, List.map_flatMap, sum_flatMap_real]
  rfl

/-- The 100 independently generated cross-pair chunks, in engine order. -/
def crossPairChunks (v : GramWitness.Vec)
    (pairPoly : Fin 10 → Fin 10 → Poly)
    (hp : ∀ e h, pairPoly e h = toPoly (crossPairExpr v e h)) : List CheckedPoly :=
  (List.finRange 10).flatMap fun e =>
    (List.finRange 10).map fun h =>
      CheckedPoly.ofPolyEq (crossPairExpr v e h) (pairPoly e h) (hp e h)

/--
Bounded cross-pair wrapper for `eval%` generation.  `cached` is an untrusted
hint computed by the elaborator; `hk` is the trusted kernel comparison against
the compact reflected pair expression.
-/
def crossPairChunkOfK (v : GramWitness.Vec) (e h : Fin 10) (cached : Poly)
    (hk : (toGrindExpr (crossPairExpr v e h)).toPoly_k.beq' cached = true) :
    CheckedPoly :=
  CheckedPoly.ofPolyEq (crossPairExpr v e h) cached
    (poly_eq_of_k (crossPairExpr v e h) cached hk).symm

/--
Build one dense cross row from a bounded factor check and 100 bounded pair
checks.  The result is semantically the engine's `rowPoly (.cross ...)`.
-/
def crossRowChunk (fs : List Bool) (v : GramWitness.Vec)
    (factorPoly : Poly)
    (hf : factorPoly = toPoly (crossFactorsExpr fs))
    (pairPoly : Fin 10 → Fin 10 → Poly)
    (hp : ∀ e h, pairPoly e h = toPoly (crossPairExpr v e h)) : CheckedPoly :=
  (CheckedPoly.ofPolyEq (crossFactorsExpr fs) factorPoly hf).mul
    (CheckedPoly.sum (crossPairChunks v pairPoly hp))

/-- The combined polynomial checked by the orbit engine. -/
def combinedPoly (chunks : List CheckedPoly) : Poly :=
  polySum (chunks.map CheckedPoly.poly)

/-- The polynomial term corresponding to the combined row expression. -/
def checkChunks (chunks : List CheckedPoly) : Bool :=
  checkPolyOrbitAverageZero (combinedPoly chunks)

/--
If the sum of the independently checked row polynomials has zero orbit average,
then the sum of the corresponding reflected row expressions has zero Gram orbit
average.
-/
theorem gramOrbitAverage_zero_of_checkedChunks (chunks : List CheckedPoly)
    (hcheck : checkChunks chunks = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage
        (fun h => (chunks.map fun c => eval h c.expr).sum) g = 0 := by
  let P := combinedPoly chunks
  have hP : symmPoly P = .num 0 := by
    apply eq_of_beq
    simpa [checkChunks, checkPolyOrbitAverageZero, P] using hcheck
  intro g hg
  unfold gramOrbitAverage
  have hcongr :
      (∑ σ : Equiv.Perm (Fin 5),
        (chunks.map fun c => eval (twist g σ) c.expr).sum) =
      ∑ σ : Equiv.Perm (Fin 5),
        P.denote (ctx g (permuteEdgeVar σ)) := by
    apply Finset.sum_congr rfl
    intro σ _
    have hmap :
        (chunks.map fun c => eval (twist g σ) c.expr) =
        (chunks.map fun c =>
          c.poly.denote (ctx g (permuteEdgeVar σ))) := by
      apply List.map_congr_left
      intro c _
      exact c.sound_twist g hg σ
    rw [hmap]
    change (chunks.map fun c =>
        c.poly.denote (ctx g (permuteEdgeVar σ))).sum =
      (polySum (chunks.map CheckedPoly.poly)).denote
        (ctx g (permuteEdgeVar σ))
    have hpoly := (denote_polySum (ctx g (permuteEdgeVar σ))
      (chunks.map CheckedPoly.poly)).symm
    simpa [List.map_map, Function.comp_def] using hpoly
  have hsum : (∑ σ : Equiv.Perm (Fin 5),
      P.denote (ctx g (permuteEdgeVar σ))) = 0 := by
    have hden := denote_symmPoly g P
    rw [hP] at hden
    simp only [Lean.Grind.CommRing.Poly.denote, Int.cast_zero] at hden
    exact hden.symm
  change (∑ σ : Equiv.Perm (Fin 5),
    (chunks.map fun c => eval (twist g σ) c.expr).sum) / 120 = 0
  rw [hcongr, hsum]
  norm_num

theorem twist_unitDiagonal {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (σ : Equiv.Perm (Fin 5)) : UnitDiagonalSymmetric (twist g σ) :=
  ⟨fun _ => hg.1 _, fun _ _ => hg.2 _ _⟩

/--
F3-facing wrapper: checked rowwise/chunked polynomials suffice for the
`GramWitness.moment_of_zero` certificate.
-/
theorem moment_of_checkedChunks (n D eps : Nat) (rows : List GramWitness.Row)
    (chunks : List CheckedPoly) (hD : 0 < D) (heps : 256 * eps = D)
    (hw : rows.all GramWitness.Row.good = true)
    (hcover : ∀ g : GramEntries, UnitDiagonalSymmetric g →
      eval g (GramWitness.defect n D eps rows) =
        (chunks.map fun c => eval g c.expr).sum)
    (hcheck : checkChunks chunks = true) :
    MomentBound n := by
  apply GramWitness.moment_of_zero n D eps rows hD heps hw
  intro g hg
  have hz := gramOrbitAverage_zero_of_checkedChunks chunks hcheck g hg
  calc
    gramOrbitAverage (fun h => eval h (GramWitness.defect n D eps rows)) g =
        gramOrbitAverage
          (fun h => (chunks.map fun c => eval h c.expr).sum) g := by
      unfold gramOrbitAverage
      apply congrArg (fun x : ℝ => x / 120)
      apply Finset.sum_congr rfl
      intro σ _
      change eval (twist g σ) (GramWitness.defect n D eps rows) =
        (chunks.map fun c => eval (twist g σ) c.expr).sum
      rw [hcover (twist g σ) (twist_unitDiagonal hg σ)]
    _ = 0 := hz

end

open Lean Elab Command

private partial def chunkPairs (size : Nat) : List (Fin 10 × Fin 10) →
    List (List (Fin 10 × Fin 10))
  | [] => []
  | ps =>
      let (a, b) := ps.splitAt size
      a :: chunkPairs size b

private def pairListString (ps : List (Fin 10 × Fin 10)) : String :=
  "[" ++ String.intercalate ", " (ps.map fun p =>
    s!"({p.1.val}, {p.2.val})") ++ "]"

private def groupListString (groups : List (List (Fin 10 × Fin 10))) : String :=
  "[" ++ String.intercalate ", " (groups.map pairListString) ++ "]"

/--
Generate one cross-row normal form and its pointwise evaluation theorem.
Every kernel check covers at most eight cross pairs.
-/
elab "gram_cross" n:num i:num row:ident : command => do
  let env ← getEnv
  let nVal := n.getNat
  let iVal := i.getNat
  let rowName := row.getId.toString
  let base := s!"{nVal}_{iVal}"
  let nfName := s!"nf{base}"
  let specName := nfName ++ "_spec"
  let groupsName := s!"crossGroups{base}"
  let groupsFlatName := groupsName ++ "_flat"
  let groupSize := if nVal == 3 then 8 else 4
  let groups := chunkPairs groupSize allCrossPairs
  let caches := (List.range groups.length).map fun j => s!"crossCache{base}_{j}"
  let cacheSpecs := caches.map (· ++ "_spec")
  let cacheEvalSpecs := caches.map (· ++ "_evalSpec")
  let runOne (src : String) : CommandElabM Unit := do
    let stx ← match Parser.runParserCategory (← getEnv) `command src with
      | .ok stx => pure stx
      | .error err => throwError "gram_cross: failed to parse generated command:\n{err}\n{src}"
    elabCommand stx
  runOne <| s!"private def {groupsName} : List (List (Fin 10 × Fin 10)) := " ++
    groupListString groups
  runOne <| s!"private theorem {groupsFlatName} :\n" ++
    s!"    {groupsName}.flatten = allCrossPairs := by decide +kernel"
  for (group, cache) in groups.zip caches do
    let groupExpr :=
      s!"crossPairListExpr (rowCrossVec {rowName}) {pairListString group}"
    runOne <| s!"private def {cache} : Poly := eval% toPoly ({groupExpr})"
    runOne <| s!"private theorem {cache}_spec :\n" ++
      s!"    toPoly ({groupExpr}) = {cache} :=\n" ++
      "  poly_eq_of_k _ _ (by decide +kernel)"
    runOne <| s!"private theorem {cache}_evalSpec (g : GramEntries) :\n" ++
      s!"    eval g ({groupExpr}) = {cache}.denote (ctxOfGram g) := by\n" ++
      s!"  rw [eval_eq_toPoly_denote, {cache}_spec]"
  runOne <| s!"def {nfName} : Poly := polySum [{String.intercalate ", " caches}]"
  runOne <| s!"theorem {specName} (g : GramEntries) :\n" ++
    s!"    eval g (rowPoly {rowName}) = {nfName}.denote (ctxOfGram g) := by\n" ++
    s!"  have hrow : rowPoly {rowName} = crossRowExpr [] (rowCrossVec {rowName}) := by\n" ++
    s!"    simp [{rowName}, rowPoly_cross, rowCrossVec]\n" ++
    s!"  rw [hrow, eval_crossRowExpr_eq_groupSums g _ {groupsName} {groupsFlatName}]\n" ++
    s!"  simp only [{groupsName}]\n" ++
    String.join (cacheEvalSpecs.map fun spec =>
      "  rw [List.map_cons, List.sum_cons, ← eval_crossPairListExpr]\n" ++
      s!"  rw [{spec}]\n") ++
    "  rw [List.map_nil, List.sum_nil, add_zero]\n" ++
    s!"  rw [show {nfName} = polySum [{String.intercalate ", " caches}] by rfl,\n" ++
    "    denote_polySum]\n" ++
    "  simp"

end FivePointMonotone.Solutions.Foundation.GramChunk
