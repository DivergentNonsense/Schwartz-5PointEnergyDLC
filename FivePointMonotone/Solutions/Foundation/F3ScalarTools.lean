import FivePointMonotone.Solutions.Foundation.GramProduct
import FivePointMonotone.Solutions.Foundation.GramContext

namespace FivePointMonotone.Solutions.Foundation.LowGram
open Lean Elab Command
open FivePointMonotone.Foundation GramChunk GramWitness GramOrbitCheck GramProduct

def squareArgument : GramOrbitCheck.Expr → GramOrbitCheck.Expr
  | .mul _ (.pow p _) => p
  | _ => .num 0

/-- Replay a small row in a single kernel computation. -/
elab "gram_small_row " out:ident " from " row:ident : command => do
  let spec := mkIdent (out.getId.appendAfter "_spec")
  elabCommand (← `(def $out : Poly := eval% toPoly (rowPoly $row)))
  elabCommand (← `(theorem $spec (g : GramEntries) :
    eval g (rowPoly $row) = ($out).denote (ctxOfGram g) := by
      rw [eval_eq_toPoly_denote, poly_eq_of_k _ $out (by decide +kernel)]))

/-- Replay a dense unfactored scalar square using small products. -/
elab "gram_square_row " out:ident " from " row:ident : command => do
  let suffix (s : String) := mkIdent (out.getId.appendAfter s)
  let lin := suffix "_arg"
  let base := suffix "_base"
  let baseSpec := suffix "_base_spec"
  let prod := suffix "_prod"
  let prodSpec := suffix "_prod_spec"
  let spec := suffix "_spec"
  elabCommand (← `(private def $lin : GramOrbitCheck.Expr := squareArgument (rowPoly $row)))
  elabCommand (← `(private def $base : Poly := eval% toPoly $lin))
  elabCommand (← `(private theorem $baseSpec : toPoly $lin = $base := poly_eq_of_k _ _ (by decide +kernel)))
  elabCommand (← `(gram_product $prod from $base times $base width 64))
  elabCommand (← `(def $out : Poly := $prod))
  elabCommand (← `(theorem $spec (g : GramEntries) :
    eval g (rowPoly $row) = ($out).denote (ctxOfGram g) := by
      change ((1 : Int) : ℝ) * (eval g $lin)^2 = ($prod).denote (ctxOfGram g)
      rw [Int.cast_one, one_mul, pow_two, ← $prodSpec, eval_eq_toPoly_denote, ($baseSpec)]))
end FivePointMonotone.Solutions.Foundation.LowGram
