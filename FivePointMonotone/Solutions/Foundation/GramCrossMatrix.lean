import FivePointMonotone.Solutions.Foundation.GramAssembly
import FivePointMonotone.Solutions.Foundation.GramProduct

namespace FivePointMonotone.Solutions.Foundation.GramCrossMatrix
open GramOrbitCheck GramAssembly GramChunk GramProduct GramWitness

def vector : Row → Vec | .cross _ _ v => v | _ => []
def factors : Row → List Bool | .cross _ fs _ => fs | _ => []

theorem cached {e : Expr} {p : Poly} (h : (toGrindExpr e).toPoly_k.beq' p = true) : Spec e p := by
  intro g
  rw [eval_eq_toPoly_denote, poly_eq_of_k e p h]

theorem product {a b : Expr} {p q r : Poly} (ha : Spec a p) (hb : Spec b q)
    (h : ProductSpec p q r) : Spec (.mul a b) r := by
  intro g
  change eval g a * eval g b = _
  rw [ha, hb, h]

theorem add {a b : Expr} {p q r : Poly} (ha : Spec a p) (hb : Spec b q)
    (h : (p.combine_k q).beq' r = true) : Spec (.add a b) r := by
  simp only [Lean.Grind.CommRing.Poly.beq'_eq, Lean.Grind.CommRing.Poly.combine_k_eq_combine] at h
  intro g
  change eval g a + eval g b = _
  rw [ha, hb, ← h, Lean.Grind.CommRing.Poly.denote_combine]

end FivePointMonotone.Solutions.Foundation.GramCrossMatrix

namespace FivePointMonotone.Solutions.Foundation.GramCrossMatrix
open Lean Elab Command GramOrbitCheck GramAssembly GramProduct GramChunk GramWitness

/-- Evaluate the ten matrix bands separately and multiply by the row's Gram factors. -/
elab "gram_matrix_row " out:ident " from " row:ident " bandWidth " n:num : command => do
  -- With width 4 a matrix band is checked in one kernel multiplication.
  -- The default keeps the existing split for callers with larger products.

  let name (s : String) := mkIdent (out.getId.appendAfter s)
  let cache (p : Ident) (e : Term) : CommandElabM Ident := do
    let h := mkIdent (p.getId.appendAfter "_spec")
    elabCommand (← `(private def $p : Poly := eval% toPoly $e))
    elabCommand (← `(private theorem $h : Spec $e $p := cached (by decide +kernel)))
    return h
  let f := name "_factor"
  let hf ← cache f (← `(matrixFactor (factors $row)))
  let mut s := name "_zero"
  let mut e := name "_nil"
  let mut h := name "_nil_spec"
  elabCommand (← `(private def $s : Poly := .num 0))
  elabCommand (← `(private def $e : GramOrbitCheck.Expr := .num 0))
  elabCommand (← `(private theorem $h : Spec $e $s := by intro g; rfl))
  for i in (List.range 10).reverse do
    let k := Syntax.mkNumLit (toString i)
    let lin := name s!"_lin{i}"
    let band := name s!"_band{i}"
    let a ← `(component (vector $row) $k)
    let b ← `(matrixBand (vector $row) $k)
    let hl ← cache lin a
    let hb ← cache band b
    let p := name s!"_prod{i}"
    let hp := mkIdent (p.getId.appendAfter "_spec")
    elabCommand (← `(gram_product $p from $lin times $band width $n))
    let n := name s!"_sum{i}"
    let en := name s!"_expr{i}"
    let hn := name s!"_sum{i}_spec"
    elabCommand (← `(private def $en : GramOrbitCheck.Expr := .add (.mul $a $b) $e))
    elabCommand (← `(private def $n : Poly := eval% Lean.Grind.CommRing.Poly.combine $p $s))
    elabCommand (← `(private theorem $hn : Spec $en $n :=
      GramCrossMatrix.add (product $hl $hb $hp) $h (by decide +kernel)))
    e := en
    h := hn
    s := n
  let p := name "_final"
  let hp := name "_final_spec"
  let ho := name "_spec"
  elabCommand (← `(gram_product $p from $f times $s width 3))
  elabCommand (← `(def $out : Poly := $p))
  elabCommand (← `(theorem $ho : Spec (rowPoly $row) $out := by
    intro g
    rw [show eval g (rowPoly $row) = eval g (.mul (matrixFactor (factors $row)) $e) from
      eval_cross_factored g _ _ _]
    exact product $hf $h $hp g))
macro "gram_matrix_row " out:ident " from " row:ident : command =>
  `(gram_matrix_row $out from $row bandWidth 12)

end FivePointMonotone.Solutions.Foundation.GramCrossMatrix
