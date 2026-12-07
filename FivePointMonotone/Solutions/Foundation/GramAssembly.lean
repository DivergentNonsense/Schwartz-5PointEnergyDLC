import FivePointMonotone.Solutions.Foundation.GramContext

namespace FivePointMonotone.Solutions.Foundation.GramAssembly
open FivePointMonotone.Foundation GramChunk GramWitness GramOrbitCheck

abbrev RowSum (rows : List Row) : Expr :=
  (rows.map fun r => Expr.mul (.num r.weight) (rowPoly r)).foldr Expr.add (.num 0)
abbrev Spec (e : Expr) (p : Poly) : Prop :=
  ∀ g : GramEntries, eval g e = p.denote (ctxOfGram g)

theorem nilSpec : Spec (RowSum []) (.num 0) := by intro g; rfl

theorem consSpec {row : Row} {rows : List Row} {p q weighted result : Poly}
    (hp : Spec (rowPoly row) p) (hq : Spec (RowSum rows) q)
    (hw : (p.mulConst_k row.weight).beq' weighted = true)
    (hr : (weighted.combine_k q).beq' result = true) :
    Spec (RowSum (row :: rows)) result := by
  simp only [Lean.Grind.CommRing.Poly.beq'_eq, Lean.Grind.CommRing.Poly.mulConst_k_eq_mulConst,
    Lean.Grind.CommRing.Poly.combine_k_eq_combine, decide_eq_true_eq] at hw hr
  intro g
  change (row.weight : ℝ) * eval g (rowPoly row) + eval g (RowSum rows) = _
  rw [hp, hq, ← hr, ← hw, Lean.Grind.CommRing.Poly.denote_combine, Lean.Grind.CommRing.Poly.denote_mulConst]

theorem defectSpec {n D eps : Nat} {rows : List Row} {base p result : Poly}
    (hb : Spec (defect n D eps []) base) (hp : Spec (RowSum rows) p)
    (hr : (base.combine_k p).beq' result = true) : Spec (defect n D eps rows) result := by
  simp only [Lean.Grind.CommRing.Poly.beq'_eq, Lean.Grind.CommRing.Poly.combine_k_eq_combine,
    decide_eq_true_eq] at hr
  intro g
  rw [← hr, Lean.Grind.CommRing.Poly.denote_combine, ← hb, ← hp]
  change (eps : ℝ) * eval g rigid + eval g (RowSum rows) - (D : ℝ) * eval g (momentDiff n) =
    (eps : ℝ) * eval g rigid + (0 : Int) - (D : ℝ) * eval g (momentDiff n) + eval g (RowSum rows)
  simp only [Int.cast_zero]; ring

theorem orbitZero {e : Expr} {p : Poly} (hp : Spec e p) (hz : ∀ g, orbitSum g p = 0) :
    ∀ g, UnitDiagonalSymmetric g → gramOrbitAverage (fun h => eval h e) g = 0 := by
  intro g hg
  unfold gramOrbitAverage
  have h : (∑ σ : Equiv.Perm (Fin 5), eval (twist g σ) e) = orbitSum g p := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [hp, ctxOfGram_twist hg.2]
  change (∑ σ : Equiv.Perm (Fin 5), eval (twist g σ) e) / 120 = 0
  rw [h, hz, zero_div]

end FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation.GramAssembly
open GramOrbitCheck GramWitness

def RowChecks : List (Row × Poly) → Prop
  | [] => True
  | (r, p) :: rs => Spec (rowPoly r) p ∧ RowChecks rs

abbrev SumSpec (rs : List (Row × Poly)) (p : Poly) :=
  RowChecks rs → Spec (RowSum (rs.map Prod.fst)) p

theorem emptySum : SumSpec [] (.num 0) := fun _ => nilSpec

theorem addRow {r : Row} {rs : List (Row × Poly)} {p q weighted result : Poly}
    (hq : SumSpec rs q) (hw : (p.mulConst_k r.weight).beq' weighted = true)
    (hr : (weighted.combine_k q).beq' result = true) : SumSpec ((r,p)::rs) result :=
  fun h => consSpec h.1 (hq h.2) hw hr

end FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation.GramAssembly
open Lean Elab Command GramWitness GramOrbitCheck

/-- Replay the weighted sum bottom up. After each step, the next kernel check
    starts from closed polynomials, so it does not re-expand previous rows. -/
def emptyRows : List (Row × Poly) := []
def initialSum : Poly := .num 0
def initialSum_rows := emptyRows
theorem initialSum_spec : SumSpec initialSum_rows initialSum := emptySum

elab "gram_sum_rows " out:ident " from " "[" rows:ident,* "]" " after " t:ident : command => do
  let name (s : String) := mkIdent (out.getId.appendAfter s)
  let mut pairs := mkIdent (t.getId.appendAfter "_rows")
  let mut total := t
  let mut spec := mkIdent (t.getId.appendAfter "_spec")
  for row in rows.getElems.reverse do
    let base := "_" ++ row.getId.toString
    let p := name (base ++ "_p")
    let w := name (base ++ "_weighted")
    let s := name (base ++ "_sum")
    let rs := name (base ++ "_rows")
    let h := name (base ++ "_spec")
    elabCommand (← `(private def $p : Poly := eval% toPoly (rowPoly $row)))
    elabCommand (← `(private def $w : Poly := eval% Lean.Grind.CommRing.Poly.mulConst (Row.weight $row) $p))
    elabCommand (← `(private def $s : Poly := eval% Lean.Grind.CommRing.Poly.combine $w $total))
    elabCommand (← `(private def $rs : List (Row × Poly) := ($row, $p) :: $pairs))
    elabCommand (← `(private theorem $h : SumSpec $rs $s :=
      addRow (weighted := $w) $spec (by decide +kernel) (by decide +kernel)))
    pairs := rs
    total := s
    spec := h
  let publicRows := name "_rows"
  let publicSpec := name "_spec"
  elabCommand (← `(def $publicRows : List (Row × Poly) := $pairs))
  elabCommand (← `(def $out : Poly := $total))
  elabCommand (← `(theorem $publicSpec : SumSpec $publicRows $out := $spec))

end FivePointMonotone.Solutions.Foundation.GramAssembly

namespace FivePointMonotone.Solutions.Foundation.GramAssembly
open Lean Elab Command

/-- Start a new sum when no preceding block is supplied. -/
elab "gram_sum_rows " out:ident " from " "[" rows:ident,* "]" : command => do
  let start := mkIdent ``initialSum
  elabCommand (← `(gram_sum_rows $out from [$rows,*] after $start))

end FivePointMonotone.Solutions.Foundation.GramAssembly
