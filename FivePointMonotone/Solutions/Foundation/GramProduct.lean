import FivePointMonotone.Solutions.Foundation.GramWitness
import Lean.Meta.Sym.Arith.ToExpr
import Mathlib.Tactic.Eval

namespace FivePointMonotone.Solutions.Foundation.GramProduct
open GramOrbitCheck

/-- Split a normal form at an additive boundary. The constant is in the right part. -/
def pieces : Nat → Poly → Poly × Poly
  | 0, p => (.num 0, p)
  | _ + 1, .num c => (.num 0, .num c)
  | n + 1, .add c m p => let (a,b) := pieces n p; (.add c m a, b)

theorem denote_pieces (ctx : Context ℝ) (p : Poly) (n : Nat) :
    p.denote ctx = (pieces n p).1.denote ctx + (pieces n p).2.denote ctx := by
  induction n generalizing p with
  | zero => simp [pieces, Lean.Grind.CommRing.Poly.denote]
  | succ n ih =>
    cases p with
    | num => simp [pieces, Lean.Grind.CommRing.Poly.denote]
    | add c m p => simp only [pieces, Lean.Grind.CommRing.Poly.denote]; rw [ih p]; ring

abbrev ProductSpec (p q r : Poly) : Prop := ∀ ctx : Context ℝ,
  p.denote ctx * q.denote ctx = r.denote ctx

theorem leaf {p q r : Poly} (h : (p.mul q).beq' r = true) : ProductSpec p q r := by
  have hr : p.mul q = r := by simpa only [Lean.Grind.CommRing.Poly.beq'_eq, decide_eq_true_eq] using h
  intro ctx
  rw [← hr, Lean.Grind.CommRing.Poly.denote_mul]

theorem branch {p q a b r s t : Poly} (n : Nat)
    (ha : (pieces n p).1.beq' a = true) (hb : (pieces n p).2.beq' b = true)
    (hl : ProductSpec a q r) (hr : ProductSpec b q s) (ht : (r.combine_k s).beq' t = true) :
    ProductSpec p q t := by
  simp only [Lean.Grind.CommRing.Poly.beq'_eq, Lean.Grind.CommRing.Poly.combine_k_eq_combine,
    decide_eq_true_eq] at ha hb ht
  intro ctx
  rw [denote_pieces ctx p n, ha, hb, add_mul, hl, hr, ← ht, Lean.Grind.CommRing.Poly.denote_combine]

end FivePointMonotone.Solutions.Foundation.GramProduct
namespace FivePointMonotone.Solutions.Foundation.GramProduct
open Lean Elab Command

/- Each generated normal form is a hint. The companion theorem checks it against
   the inputs, with one kernel computation per leaf or merge. -/
private partial def emitProduct (out p q : Ident) (size : Nat) : CommandElabM Unit := do
  let suffix (i : Ident) (s : String) := mkIdent (i.getId.appendAfter s)
  let spec := suffix out "_spec"
  if size ≤ 4 then
    elabCommand (← `(private def $out : GramOrbitCheck.Poly := eval% Lean.Grind.CommRing.Poly.mul $p $q))
    elabCommand (← `(private theorem $spec : ProductSpec $p $q $out := leaf (by decide +kernel)))
  else
    let k := size / 2
    let n := Syntax.mkNumLit (toString k)
    let a := suffix out "_a"
    let b := suffix out "_b"
    let l := suffix out "_left"
    let r := suffix out "_right"
    let ls := suffix l "_spec"
    let rs := suffix r "_spec"
    elabCommand (← `(private def $a : GramOrbitCheck.Poly := eval% (pieces $n $p).1))
    elabCommand (← `(private def $b : GramOrbitCheck.Poly := eval% (pieces $n $p).2))
    emitProduct l a q k
    emitProduct r b q (size - k)
    elabCommand (← `(private def $out : GramOrbitCheck.Poly := eval% Lean.Grind.CommRing.Poly.combine $l $r))
    elabCommand (← `(private theorem $spec : ProductSpec $p $q $out :=
      branch $n (by decide +kernel) (by decide +kernel) $ls $rs (by decide +kernel)))

/-- Generate a kernel-checked product, splitting the left factor up to the supplied size. -/
elab "gram_product " out:ident " from " p:ident " times " q:ident " width " n:num : command =>
  emitProduct out p q n.getNat

end FivePointMonotone.Solutions.Foundation.GramProduct
