import Mathlib.Tactic.Eval
import Lean.Meta.Sym.Arith.ToExpr
import FivePointMonotone.Solutions.Foundation.GramWitness
import Mathlib.Tactic

namespace FivePointMonotone.Solutions.Foundation.GramChunk

open FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Foundation.GramOrbitCheck
open scoped BigOperators

noncomputable section

/-- The evaluation context induced by a ten-edge Gram matrix. -/
def ctxOfGram (g : GramEntries) : Context ℝ :=
  ctxOf (fun i => g (edge i).1 (edge i).2)

/-- Relabel the vertices of a Gram matrix. -/
def twist (g : GramEntries) (σ : Equiv.Perm (Fin 5)) : GramEntries :=
  fun i j => g (σ i) (σ j)

theorem eval_eq_toPoly_denote (g : GramEntries) (p : Expr) :
    eval g p = (toPoly p).denote (ctxOfGram g) := by
  simpa [eval, ctxOfGram] using
    evalVars_eq_denote (fun i => g (edge i).1 (edge i).2) p

/--
Turn a kernel-checked `toPoly_k` comparison against a closed `Poly` hint into
the generator-facing `poly = toPoly expr` equality.
-/
theorem poly_eq_of_k (e : Expr) (p : Poly)
    (h : (toGrindExpr e).toPoly_k.beq' p = true) : toPoly e = p := by
  simpa only [Lean.Grind.CommRing.Poly.beq'_eq,
    Lean.Grind.CommRing.Expr.toPoly_k_eq_toPoly, decide_eq_true_eq, toPoly] using h

theorem ctxOfGram_twist {g : GramEntries}
    (hs : ∀ i j, g i j = g j i) (σ : Equiv.Perm (Fin 5)) :
    ctxOfGram (twist g σ) = ctx g (permuteEdgeVar σ) := by
  unfold ctxOfGram twist ctx
  congr 1
  funext i
  exact (apply_edge_permuteEdgeVar hs σ i).symm

end
end FivePointMonotone.Solutions.Foundation.GramChunk
