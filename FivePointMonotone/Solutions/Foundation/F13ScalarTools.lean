import FivePointMonotone.Solutions.Foundation.F13Rows
import FivePointMonotone.Solutions.Foundation.GramAssembly
import FivePointMonotone.Solutions.Foundation.GramProduct
import Mathlib.Tactic.Eval
import Lean.Meta.Sym.Arith.ToExpr

open Lean Elab Command
open FivePointMonotone.Solutions.Foundation

namespace FivePointMonotone.Solutions.Foundation.LowGram

open FivePointMonotone.Foundation
open GramAssembly GramChunk GramWitness GramOrbitCheck GramProduct

noncomputable section

set_option maxRecDepth 5000000
set_option maxHeartbeats 4000000

def squareArgument : GramOrbitCheck.Expr → GramOrbitCheck.Expr
  | .mul _ (.pow p _) => p
  | _ => .num 0

def factorArgument : GramOrbitCheck.Expr → GramOrbitCheck.Expr
  | .mul f (.pow _ _) => f
  | _ => .num 1

/--
Check a factored scalar row `factor * argument^2`.  The square is replayed in
bounded `GramProduct` leaves, then multiplied by the separately checked factor.
The public names are `<out>_nf` and `<out>_spec`.
-/
elab "gram_factored_square_row " out:ident " from " row:ident : command => do
  let suffix (s : String) := mkIdent (out.getId.appendAfter s)
  let lin := suffix "_arg"
  let fac := suffix "_fac"
  let base := suffix "_base"
  let baseSpec := suffix "_base_spec"
  let facNF := suffix "_fac_nf"
  let facSpec := suffix "_fac_spec"
  let sq := suffix "_square"
  let sqSpec := suffix "_square_spec"
  let prod := suffix "_product"
  let prodSpec := suffix "_product_spec"
  let nf := suffix "_nf"
  let spec := mkIdent (out.getId.appendAfter "_spec")
  elabCommand (← `(private def $lin : GramOrbitCheck.Expr :=
    squareArgument (rowPoly $row)))
  elabCommand (← `(private def $fac : GramOrbitCheck.Expr :=
    factorArgument (rowPoly $row)))
  elabCommand (← `(private def $base : GramOrbitCheck.Poly := eval% toPoly $lin))
  elabCommand (← `(private theorem $baseSpec : toPoly $lin = $base :=
    poly_eq_of_k _ _ (by decide +kernel)))
  elabCommand (← `(private def $facNF : GramOrbitCheck.Poly := eval% toPoly $fac))
  elabCommand (← `(private theorem $facSpec : toPoly $fac = $facNF :=
    poly_eq_of_k _ _ (by decide +kernel)))
  elabCommand (← `(gram_product $sq from $base times $base width 64))
  elabCommand (← `(private def $prod : GramOrbitCheck.Poly :=
    eval% Lean.Grind.CommRing.Poly.mul $facNF $sq))
  elabCommand (← `(private theorem $prodSpec : ProductSpec $facNF $sq $prod :=
    leaf (by decide +kernel)))
  elabCommand (← `(def $nf : GramOrbitCheck.Poly := $prod))
  elabCommand (← `(theorem $spec : GramAssembly.Spec (rowPoly $row) $nf := by
    intro g
    change eval g ($fac) * (eval g ($lin))^2 =
      ($prod).denote (ctxOfGram g)
    rw [pow_two, eval_eq_toPoly_denote, ($facSpec), eval_eq_toPoly_denote,
      ($baseSpec)]
    have hsq := ($sqSpec) (ctxOfGram g)
    have hprod := ($prodSpec) (ctxOfGram g)
    rw [hsq, hprod]))

/-- Check a small minor row directly. -/
elab "gram_minor_row " out:ident " from " row:ident : command => do
  let nf := mkIdent (out.getId.appendAfter "_nf")
  let spec := mkIdent (out.getId.appendAfter "_spec")
  elabCommand (← `(def $nf : GramOrbitCheck.Poly := eval% toPoly (rowPoly $row)))
  elabCommand (← `(theorem $spec : GramAssembly.Spec (rowPoly $row) $nf := by
    intro g
    rw [eval_eq_toPoly_denote, poly_eq_of_k _ $nf (by decide +kernel)]))

end
end FivePointMonotone.Solutions.Foundation.LowGram
