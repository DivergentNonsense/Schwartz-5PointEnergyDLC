import FivePointMonotone.Solutions.Foundation.F11
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# F-12. The mixed quartic kernel for negative Riesz exponents

The exported witness `K` of `Tasks/Data/sos_witnesses.json` (26 squares and two vanishing
`4 × 4` minors, with `ε = 1/256`) is checked by orbit sums: every monomial of degree at most four
in the ten edge variables is assigned to one of the 29 orbits of `S₅`, and the identity holds as
soon as the orbit sums agree.  The integer orbit sums are computed by `decide_cbv`; their soundness
is proved below, and F-11 turns the identity into the sharp bound.
-/

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone FivePointMonotone.Foundation
open scoped BigOperators

/-! ### Computable layer: integer polynomials in the ten edge variables -/

/-- Polynomials with integer coefficients; a monomial is a list of edge indices `0, …, 9`. -/
abbrev F12Poly := List (ℤ × List ℕ)

/-- Edge index table for `(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)`. -/
def f12eTab : List (List ℕ) :=
  [[0, 0, 1, 2, 3], [0, 0, 4, 5, 6], [1, 4, 0, 7, 8], [2, 5, 7, 0, 9], [3, 6, 8, 9, 0]]

def f12eIdx (i j : ℕ) : ℕ := (f12eTab.getD i []).getD j 0

def f12eA (e : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 1, 2, 2, 3].getD e 0

def f12eB (e : ℕ) : ℕ := [1, 2, 3, 4, 2, 3, 4, 3, 4, 4].getD e 0

/-- The action of a permutation (given by its values) on edge indices. -/
def f12eactV (v : List ℕ) (e : ℕ) : ℕ := f12eIdx (v.getD (f12eA e) 0) (v.getD (f12eB e) 0)

def f12pmul (P R : F12Poly) : F12Poly :=
  P.flatMap fun p => R.map fun q => (p.1 * q.1, p.2 ++ q.2)

def f12neg (P : F12Poly) : F12Poly := P.map fun p => (-p.1, p.2)

def f12smul (c : ℤ) (P : F12Poly) : F12Poly := P.map fun p => (c * p.1, p.2)

/-- The Gram entry `g i j` for unit-diagonal symmetric `g`. -/
def f12gP (i j : ℕ) : F12Poly := if i = j then [(1, [])] else [(1, [f12eIdx i j])]

def f12crossP (e f : ℕ) : F12Poly :=
  f12pmul (f12gP (f12eA e) (f12eA f)) (f12gP (f12eB e) (f12eB f)) ++
    f12neg (f12pmul (f12gP (f12eA e) (f12eB f)) (f12gP (f12eB e) (f12eA f)))

def f12crossPoly (C : ℕ → F12Poly) : F12Poly :=
  (List.range 10).flatMap fun e => (List.range 10).flatMap fun f =>
    f12pmul (f12pmul (C e) (C f)) (f12crossP e f)

def f12coef (ent : List (ℕ × ℤ × List ℕ)) (k : ℕ) : F12Poly :=
  ent.filterMap fun t => if t.1 = k then some (t.2.1, t.2.2) else none

/-- Leibniz expansion of the `4 × 4` minor with the given rows and columns. -/
def f12perm4 : List (List ℕ × ℤ) :=
  [([0,1,2,3], 1), ([0,1,3,2], -1), ([0,2,1,3], -1), ([0,2,3,1], 1), ([0,3,1,2], 1), ([0,3,2,1], -1),
   ([1,0,2,3], -1), ([1,0,3,2], 1), ([1,2,0,3], 1), ([1,2,3,0], -1), ([1,3,0,2], -1), ([1,3,2,0], 1),
   ([2,0,1,3], 1), ([2,0,3,1], -1), ([2,1,0,3], -1), ([2,1,3,0], 1), ([2,3,0,1], 1), ([2,3,1,0], -1),
   ([3,0,1,2], -1), ([3,0,2,1], 1), ([3,1,0,2], 1), ([3,1,2,0], -1), ([3,2,0,1], -1), ([3,2,1,0], 1)]

def f12minorPoly (rows cols : List ℕ) : F12Poly :=
  f12perm4.flatMap fun p =>
    f12smul p.2 ((List.range 4).foldr (fun i acc =>
      f12pmul (f12gP (rows.getD i 0) (cols.getD (p.1.getD i 0) 0)) acc) [(1, [])])

/-- Rigidity squares `(1 + g₀₁ + g₀₂ + g₀₃ + g₀₄)² + (g₀₁ (g₀₂ - g₁₂))²`. -/
def f12rig : F12Poly :=
  f12pmul [(1, []), (1, [0]), (1, [1]), (1, [2]), (1, [3])]
      [(1, []), (1, [0]), (1, [1]), (1, [2]), (1, [3])] ++
    f12pmul [(1, [0, 1]), (-1, [0, 4])] [(1, [0, 1]), (-1, [0, 4])]

/-- The left side `Σₑ K(2(1+xₑ)) - 252`. -/
def f12lhs : F12Poly :=
  (List.range 10).flatMap (fun e => [(16, [e, e, e, e]), (48, [e, e, e]), (68, [e, e]), (72, [e])]) ++
    [(108, [])]

/-! ### Orbit invariant of a monomial under the action of `S₅` on edges -/

def f12sort (m : List ℕ) : List ℕ := m.insertionSort (· ≤ ·)

def f12deg (s : List ℕ) (v : ℕ) : ℕ := (s.filter fun e => f12eA e == v || f12eB e == v).length

def f12code (m : List ℕ) : List ℕ :=
  let s := f12sort m
  s.length :: (f12sort ((List.range 5).map (f12deg s)) ++
    f12sort (s.eraseDups.map fun e =>
      s.count e * 100 + min (f12deg s (f12eA e)) (f12deg s (f12eB e)) * 10 +
        max (f12deg s (f12eA e)) (f12deg s (f12eB e))))

/-! ### The certificate -/

inductive F12Entry
  | sc (w : ℚ) (V : F12Poly)
  | cr (w : ℚ) (ent : List (ℕ × ℤ × List ℕ))
  | mi (w : ℚ) (rows cols : List ℕ) (sign : ℤ)

def F12Entry.weight : F12Entry → ℚ
  | .sc w _ => w
  | .cr w _ => w
  | .mi w _ _ s => w * s

def F12Entry.poly : F12Entry → F12Poly
  | .sc _ V => f12pmul V V
  | .cr _ ent => f12crossPoly (f12coef ent)
  | .mi _ rows cols _ => f12minorPoly rows cols
/-- Invariant codes of the 29 orbits of monomials of degree at most four. -/
def f12codes : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 1, 111],
   [2, 0, 0, 0, 2, 2, 222],
   [2, 0, 0, 1, 1, 2, 112, 112],
   [2, 0, 1, 1, 1, 1, 111, 111],
   [3, 0, 0, 0, 3, 3, 333],
   [3, 0, 0, 1, 2, 3, 113, 223],
   [3, 0, 1, 1, 2, 2, 111, 222],
   [3, 0, 1, 1, 1, 3, 113, 113, 113],
   [3, 0, 0, 2, 2, 2, 122, 122, 122],
   [3, 0, 1, 1, 2, 2, 112, 112, 122],
   [3, 1, 1, 1, 1, 2, 111, 112, 112],
   [4, 0, 0, 0, 4, 4, 444],
   [4, 0, 0, 1, 3, 4, 114, 334],
   [4, 0, 1, 1, 3, 3, 111, 333],
   [4, 0, 0, 2, 2, 4, 224, 224],
   [4, 0, 1, 1, 2, 4, 114, 114, 224],
   [4, 0, 0, 2, 3, 3, 123, 123, 233],
   [4, 0, 1, 1, 3, 3, 113, 113, 233],
   [4, 0, 1, 2, 2, 3, 112, 123, 223],
   [4, 1, 1, 1, 2, 3, 111, 113, 223],
   [4, 0, 2, 2, 2, 2, 222, 222],
   [4, 1, 1, 2, 2, 2, 112, 112, 222],
   [4, 1, 1, 1, 1, 4, 114, 114, 114, 114],
   [4, 0, 1, 2, 2, 3, 113, 122, 123, 123],
   [4, 1, 1, 1, 2, 3, 112, 113, 113, 123],
   [4, 1, 1, 2, 2, 2, 111, 122, 122, 122],
   [4, 0, 2, 2, 2, 2, 122, 122, 122, 122],
   [4, 1, 1, 2, 2, 2, 112, 112, 122, 122]]

/-- One representative monomial for each orbit. -/
def f12reps : List (List ℕ) :=
  [[],
   [0],
   [0, 0],
   [0, 1],
   [0, 7],
   [0, 0, 0],
   [0, 0, 1],
   [0, 0, 7],
   [0, 1, 2],
   [0, 1, 4],
   [0, 1, 5],
   [0, 1, 9],
   [0, 0, 0, 0],
   [0, 0, 0, 1],
   [0, 0, 0, 7],
   [0, 0, 1, 1],
   [0, 0, 1, 2],
   [0, 0, 1, 4],
   [0, 0, 1, 5],
   [0, 0, 1, 7],
   [0, 0, 1, 9],
   [0, 0, 7, 7],
   [0, 0, 7, 8],
   [0, 1, 2, 3],
   [0, 1, 2, 4],
   [0, 1, 2, 6],
   [0, 1, 4, 9],
   [0, 1, 5, 7],
   [0, 1, 5, 8]]

/-- The 120 permutations of `Fin 5`, as value lists. -/
def f12perms : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2], [0, 1, 4, 2, 3], [0, 1, 4, 3, 2],
   [0, 2, 1, 3, 4], [0, 2, 1, 4, 3], [0, 2, 3, 1, 4], [0, 2, 3, 4, 1], [0, 2, 4, 1, 3], [0, 2, 4, 3, 1],
   [0, 3, 1, 2, 4], [0, 3, 1, 4, 2], [0, 3, 2, 1, 4], [0, 3, 2, 4, 1], [0, 3, 4, 1, 2], [0, 3, 4, 2, 1],
   [0, 4, 1, 2, 3], [0, 4, 1, 3, 2], [0, 4, 2, 1, 3], [0, 4, 2, 3, 1], [0, 4, 3, 1, 2], [0, 4, 3, 2, 1],
   [1, 0, 2, 3, 4], [1, 0, 2, 4, 3], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 0, 4, 3, 2],
   [1, 2, 0, 3, 4], [1, 2, 0, 4, 3], [1, 2, 3, 0, 4], [1, 2, 3, 4, 0], [1, 2, 4, 0, 3], [1, 2, 4, 3, 0],
   [1, 3, 0, 2, 4], [1, 3, 0, 4, 2], [1, 3, 2, 0, 4], [1, 3, 2, 4, 0], [1, 3, 4, 0, 2], [1, 3, 4, 2, 0],
   [1, 4, 0, 2, 3], [1, 4, 0, 3, 2], [1, 4, 2, 0, 3], [1, 4, 2, 3, 0], [1, 4, 3, 0, 2], [1, 4, 3, 2, 0],
   [2, 0, 1, 3, 4], [2, 0, 1, 4, 3], [2, 0, 3, 1, 4], [2, 0, 3, 4, 1], [2, 0, 4, 1, 3], [2, 0, 4, 3, 1],
   [2, 1, 0, 3, 4], [2, 1, 0, 4, 3], [2, 1, 3, 0, 4], [2, 1, 3, 4, 0], [2, 1, 4, 0, 3], [2, 1, 4, 3, 0],
   [2, 3, 0, 1, 4], [2, 3, 0, 4, 1], [2, 3, 1, 0, 4], [2, 3, 1, 4, 0], [2, 3, 4, 0, 1], [2, 3, 4, 1, 0],
   [2, 4, 0, 1, 3], [2, 4, 0, 3, 1], [2, 4, 1, 0, 3], [2, 4, 1, 3, 0], [2, 4, 3, 0, 1], [2, 4, 3, 1, 0],
   [3, 0, 1, 2, 4], [3, 0, 1, 4, 2], [3, 0, 2, 1, 4], [3, 0, 2, 4, 1], [3, 0, 4, 1, 2], [3, 0, 4, 2, 1],
   [3, 1, 0, 2, 4], [3, 1, 0, 4, 2], [3, 1, 2, 0, 4], [3, 1, 2, 4, 0], [3, 1, 4, 0, 2], [3, 1, 4, 2, 0],
   [3, 2, 0, 1, 4], [3, 2, 0, 4, 1], [3, 2, 1, 0, 4], [3, 2, 1, 4, 0], [3, 2, 4, 0, 1], [3, 2, 4, 1, 0],
   [3, 4, 0, 1, 2], [3, 4, 0, 2, 1], [3, 4, 1, 0, 2], [3, 4, 1, 2, 0], [3, 4, 2, 0, 1], [3, 4, 2, 1, 0],
   [4, 0, 1, 2, 3], [4, 0, 1, 3, 2], [4, 0, 2, 1, 3], [4, 0, 2, 3, 1], [4, 0, 3, 1, 2], [4, 0, 3, 2, 1],
   [4, 1, 0, 2, 3], [4, 1, 0, 3, 2], [4, 1, 2, 0, 3], [4, 1, 2, 3, 0], [4, 1, 3, 0, 2], [4, 1, 3, 2, 0],
   [4, 2, 0, 1, 3], [4, 2, 0, 3, 1], [4, 2, 1, 0, 3], [4, 2, 1, 3, 0], [4, 2, 3, 0, 1], [4, 2, 3, 1, 0],
   [4, 3, 0, 1, 2], [4, 3, 0, 2, 1], [4, 3, 1, 0, 2], [4, 3, 1, 2, 0], [4, 3, 2, 0, 1], [4, 3, 2, 1, 0]]

/-- The exported mixed-kernel witness: 26 squares and two vanishing minors. -/
def f12cert : List F12Entry :=
  [F12Entry.sc (448865285177661932907391259500207 / 384106109012744378611313065425568 : ℚ) [(-1, [1]), (-2, [1, 1]), (4, [5, 6]), (1, [0]), (2, [0, 0]), (-4, [7, 9])],
   F12Entry.sc (71166160648765095368670926915382291 / 12291395488407820115562018093618176 : ℚ) [(-1, [1]), (-2, [1, 1]), (4, [5, 6]), (1, [0]), (2, [0, 0]), (-4, [7, 8])],
   F12Entry.sc (18362256419203617095896895979324991 / 36874186465223460346686054280854528 : ℚ) [(-5, [1]), (2, [2]), (2, [4]), (-5, [5]), (6, [2, 4]), (-6, [1, 1]), (-6, [5, 5])],
   F12Entry.cr (3678999796946846728380340930113949 / 1493404551841550144040785198374608384 : ℚ) [(1, -18, [1]), (4, -18, [1]), (7, 18, [1]), (8, 18, [1])],
   F12Entry.cr (47356556847252368756026284038628395 / 12291395488407820115562018093618176 : ℚ) [(0, 2, [0]), (0, 1, [1]), (0, 1, [2]), (1, 1, [0]), (1, 2, [1]), (1, 1, [2]), (2, 1, [0]), (2, 1, [1]), (2, 2, [2]), (3, -1, [])],
   F12Entry.cr (6510613752128020510857191355900525 / 6145697744203910057781009046809088 : ℚ) [(2, -1, []), (2, -1, [0]), (2, -3, [1]), (2, -2, [4]), (2, 2, [9]), (0, -1, [1]), (0, 1, [2]), (0, 2, [5]), (1, 1, [0]), (1, -2, [1]), (1, 1, [2]), (1, 2, [5]), (2, 2, [5]), (3, 2, [8])],
   F12Entry.cr (13862418562588575728738992746461005 / 9218546616305865086671513570213632 : ℚ) [(0, 1, [0]), (0, 1, [1]), (0, 1, [2]), (0, 1, [3]), (4, 1, []), (5, 1, []), (6, 1, [])],
   F12Entry.cr (3393954547547821853084923072749021 / 1536424436050977514445252261702272 : ℚ) [(0, 1, []), (1, 1, []), (2, 1, []), (3, 1, []), (0, -1, [0]), (1, -1, [0]), (2, -1, [0]), (3, -1, [0])],
   F12Entry.sc (995073904476245196320833677849299 / 768212218025488757222626130851136 : ℚ) [(-3, []), (5, [0]), (-2, [1]), (-2, [2]), (-2, [4]), (-2, [5]), (6, [0, 0]), (8, [0, 1]), (8, [0, 2]), (4, [7, 7]), (4, [8, 9])],
   F12Entry.cr (562177048731903243765968967099081 / 768212218025488757222626130851136 : ℚ) [(0, 1, [1]), (0, 1, [2]), (0, 3, [5]), (1, -1, [0]), (1, -1, [2]), (1, 2, [5]), (2, -1, [0]), (2, -1, [1]), (2, 1, [5]), (3, 2, [8]), (0, 1, []), (0, 2, [0]), (0, 2, [4]), (1, -2, []), (2, -2, []), (2, -2, [4]), (8, -3, [5])],
   F12Entry.sc (599496339381639543308075248961963 / 6145697744203910057781009046809088 : ℚ) [(-3, []), (-9, [0]), (6, [1]), (-2, [2]), (-2, [4]), (-4, [5]), (-6, [0, 0]), (-12, [0, 2]), (8, [1, 1]), (12, [2, 7]), (-4, [5, 9])],
   F12Entry.sc (829358749519041503013467969309261 / 9218546616305865086671513570213632 : ℚ) [(3, []), (-3, [0]), (9, [1]), (6, [2]), (-6, [0, 0]), (6, [2, 6]), (6, [1, 1]), (-6, [3, 7])],
   F12Entry.sc (14349267406542657193661080816140623 / 36874186465223460346686054280854528 : ℚ) [(-3, []), (-9, [0]), (-4, [1]), (-2, [2]), (-2, [4]), (5, [5]), (-6, [0, 0]), (-12, [0, 1]), (12, [4, 7]), (6, [5, 5])],
   F12Entry.cr (117630813457159556198491371425074807 / 61456977442039100577810090468090880 : ℚ) [(0, 2, []), (1, 1, []), (2, 1, []), (3, 1, []), (4, -1, []), (5, -1, []), (6, -1, [])],
   F12Entry.cr (4398135863108935850673063187706961 / 12291395488407820115562018093618176 : ℚ) [(0, 2, []), (1, 2, []), (2, 2, []), (3, 1, []), (0, 1, [1]), (0, 1, [2]), (1, 1, [0]), (1, 1, [2]), (2, 1, [0]), (2, 1, [1]), (3, -2, [3])],
   F12Entry.cr (388064337626930511080736762736011 / 3072848872101955028890504523404544 : ℚ) [(0, 3, []), (0, 1, [0]), (0, 3, [4]), (0, 3, [5]), (0, 1, [6]), (0, 1, [1]), (0, 1, [2]), (1, 2, []), (1, 1, [0]), (1, 1, [2]), (1, 2, [4]), (1, 2, [5]), (2, 2, []), (2, 1, [0]), (2, 1, [1]), (2, 2, [4]), (2, 2, [5]), (3, -2, [7])],
   F12Entry.cr (2284831314034028249167066132058137 / 9218546616305865086671513570213632 : ℚ) [(0, 4, []), (0, 8, [0]), (0, 1, [1]), (0, 6, [4]), (0, 6, [5]), (1, -2, []), (1, 1, [0]), (1, 2, [4]), (1, -2, [5]), (2, -2, []), (2, 1, [0]), (2, -2, [4]), (2, 2, [5]), (4, 6, [7]), (0, 1, [2]), (1, -3, [2]), (2, -3, [1]), (5, 6, [7])],
   F12Entry.sc (6129438966940721468365616139201915 / 12291395488407820115562018093618176 : ℚ) [(6, []), (3, [0]), (9, [1]), (4, [2]), (4, [4]), (9, [5]), (-2, [0, 0]), (4, [0, 1]), (4, [0, 2]), (6, [1, 1]), (6, [5, 5]), (-4, [7, 7])],
   F12Entry.cr (24919766566970530890428738059629 / 3072848872101955028890504523404544 : ℚ) [(0, 4, []), (0, -4, [0]), (0, 3, [1]), (0, 5, [2]), (1, 4, []), (1, 1, [0]), (1, 5, [2]), (1, -2, [4]), (1, 5, [5]), (2, 4, []), (2, 1, [0]), (2, 3, [1]), (2, 4, [4]), (2, -1, [5]), (6, 6, [7]), (0, -2, [4]), (0, -1, [5]), (1, -2, [1]), (4, 3, [5]), (7, -3, [5])],
   F12Entry.cr (306974824934353858053508522752505 / 768212218025488757222626130851136 : ℚ) [(0, 5, []), (0, -2, [0]), (0, 6, [1]), (0, 4, [2]), (1, 5, []), (1, 2, [0]), (1, 4, [2]), (1, -1, [4]), (1, 4, [5]), (2, 5, []), (2, 2, [0]), (2, 6, [1]), (2, 2, [4]), (2, -2, [5]), (6, 6, [7]), (0, -1, [4]), (0, -2, [5]), (1, 2, [1]), (9, 3, [4])],
   F12Entry.cr (529042798043215149061425679344499 / 36874186465223460346686054280854528 : ℚ) [(0, 1, []), (0, 2, [0]), (0, -6, [1]), (0, 8, [2]), (0, -8, [4]), (0, 2, [5]), (1, 4, []), (1, 10, [0]), (1, -4, [1]), (1, 10, [2]), (1, -6, [4]), (1, 6, [5]), (2, 7, []), (2, 4, [0]), (2, -6, [1]), (2, -2, [4]), (2, 8, [5]), (4, 6, []), (4, 12, [0]), (4, 6, [1]), (4, 6, [2]), (4, 12, [5]), (5, 6, [0]), (5, -6, [1]), (9, 12, [6]), (5, 9, []), (7, 9, []), (9, 18, [9])],
   F12Entry.cr (8121284067800281108974462313729 / 55311279697835190520029081421281792 : ℚ) [(0, -1, []), (0, -2, [0]), (0, -8, [1]), (0, 4, [4]), (0, -10, [5]), (1, 8, []), (1, 2, [0]), (1, -6, [1]), (1, -6, [2]), (1, 10, [4]), (1, 2, [5]), (2, 5, []), (2, -4, [0]), (2, 14, [4]), (2, -8, [5]), (4, -6, []), (4, -12, [0]), (4, -6, [1]), (4, -6, [2]), (4, -12, [5]), (5, -18, [0]), (8, 18, [1]), (0, -12, [2]), (5, -9, []), (7, -9, []), (9, -18, [9])],
   F12Entry.cr (8310920413790014110549407018173 / 27655639848917595260014540710640896 : ℚ) [(0, -1, []), (0, -2, [0]), (0, 10, [1]), (0, -14, [4]), (0, -10, [5]), (1, 8, []), (1, -52, [0]), (1, 6, [2]), (1, -14, [4]), (1, 8, [5]), (2, 14, []), (2, -40, [0]), (2, 14, [4]), (2, -8, [5]), (4, 12, []), (4, -48, [0]), (4, -6, [1]), (4, 12, [2]), (4, 6, [5]), (5, -36, [0]), (7, 9, []), (8, 18, [9]), (0, 6, [2]), (5, 18, []), (5, 18, [1]), (9, 36, [8])],
   F12Entry.cr (2586357511598616615824001796735135 / 165933839093505571560087244263845376 : ℚ) [(0, 6, [1]), (0, -6, [4]), (0, -12, [5]), (1, 18, []), (1, 18, [2]), (1, 18, [5]), (2, 9, []), (2, -18, [0]), (4, 18, []), (4, 18, [2]), (4, 18, [5]), (5, -18, [0]), (8, 18, [9]), (0, 12, [2]), (5, 9, []), (9, 18, [9])],
   F12Entry.cr (383232879778412734992909149327413 / 73748372930446920693372108561709056 : ℚ) [(0, -14, [1]), (0, 2, [2]), (0, 32, [4]), (0, 4, [5]), (1, -6, []), (1, 18, [0]), (1, -4, [1]), (1, -2, [2]), (1, 28, [4]), (1, -4, [5]), (2, 12, []), (2, -18, [0]), (2, -6, [1]), (2, 12, [4]), (4, 24, [0]), (4, 12, [1]), (5, -12, [0]), (5, 12, [1]), (9, 12, [5]), (5, 18, []), (7, 18, []), (9, 36, [7])],
   F12Entry.cr (599496339381639543308075248961963 / 442490237582681524160232651370254336 : ℚ) [(0, 6, []), (0, 12, [0]), (0, -12, [1]), (0, -12, [2]), (0, 36, [4]), (0, 36, [5]), (1, 24, []), (1, 24, [0]), (1, 48, [4]), (1, 24, [5]), (2, 24, []), (2, 24, [0]), (2, 24, [4]), (2, 48, [5]), (8, 36, [7]), (9, 36, [7])],
   F12Entry.mi (7011241692814334475967837522634657 / 192053054506372189305656532712784 : ℚ) [0, 1, 2, 3] [0, 1, 2, 3] (-1),
   F12Entry.mi (10706496399061108979092048928671387 / 192053054506372189305656532712784 : ℚ) [0, 1, 2, 3] [0, 1, 2, 4] (1)]

def f12orbit (m : List ℕ) : Option ℕ := f12codes.findIdx? (· == f12code m)

def f12sortedFrom : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | k, d + 1 => (List.range' k (10 - k)).flatMap fun a => (f12sortedFrom a d).map (a :: ·)

def f12allMonos : List (List ℕ) := (List.range 5).flatMap fun d => f12sortedFrom 0 d

def f12isPerm (v : List ℕ) : Bool := v.length == 5 && v.all (· < 5) && decide v.Nodup

/-- Every sorted monomial of degree at most four is moved onto its orbit representative. -/
def f12tableOk : Bool :=
  f12perms.all f12isPerm &&
    f12allMonos.all fun s => match f12orbit s with
      | some k => f12perms.any fun v => f12sort (s.map (f12eactV v)) == f12reps.getD k []
      | none => false

/-! ### Orbit sums -/

def f12upd : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | a :: l, 0, c => (a + c) :: l
  | a :: l, k + 1, c => a :: f12upd l k c

def f12step (acc : List ℤ) (p : ℤ × List ℕ) : List ℤ :=
  match f12orbit p.2 with
  | some k => f12upd acc k p.1
  | none => acc

def f12accum (P : F12Poly) : List ℤ := P.foldl f12step (List.replicate 29 0)

def f12valid (P : F12Poly) : Bool :=
  P.all fun p => decide (p.2.length ≤ 4) && p.2.all (· < 10) && (f12orbit p.2).isSome


def f12eps : ℚ := 1 / 256

/-- The whole certificate check: validity and the 29 orbit-sum identities. -/
def f12check : Bool :=
  f12valid f12rig && f12valid f12lhs && f12cert.all (fun E => f12valid E.poly) &&
    (List.range 29).all fun k =>
      f12eps * ((f12accum f12rig).getD k 0 : ℚ) +
          (f12cert.map fun E => E.weight * ((f12accum E.poly).getD k 0 : ℚ)).sum ==
        ((f12accum f12lhs).getD k 0 : ℚ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 200000000 in
theorem f12_tableOk : f12tableOk = true := by
  decide_cbv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 200000000 in
theorem f12_checkOk : f12check = true := by
  decide_cbv

/-! ### Semantics of the computable layer -/

noncomputable section

def f12mono (x : ℕ → ℝ) (m : List ℕ) : ℝ := (m.map x).prod

def f12eval (x : ℕ → ℝ) (P : F12Poly) : ℝ := (P.map fun p => (p.1 : ℝ) * f12mono x p.2).sum

theorem f12eval_cons (x : ℕ → ℝ) (p : ℤ × List ℕ) (P : F12Poly) :
    f12eval x (p :: P) = p.1 * f12mono x p.2 + f12eval x P := by
  simp [f12eval]

theorem f12eval_append (x : ℕ → ℝ) (P R : F12Poly) :
    f12eval x (P ++ R) = f12eval x P + f12eval x R := by
  simp [f12eval]

theorem f12eval_mapmul (x : ℕ → ℝ) (a : ℤ) (m : List ℕ) (R : F12Poly) :
    f12eval x (R.map fun q => (a * q.1, m ++ q.2)) = a * f12mono x m * f12eval x R := by
  induction R with
  | nil => simp [f12eval]
  | cons q R ih =>
    rw [List.map_cons, f12eval_cons, ih, f12eval_cons]
    simp only [f12mono, List.map_append, List.prod_append]
    push_cast
    ring

theorem f12eval_pmul (x : ℕ → ℝ) (P R : F12Poly) :
    f12eval x (f12pmul P R) = f12eval x P * f12eval x R := by
  induction P with
  | nil => simp [f12pmul, f12eval]
  | cons p P ih =>
    simp only [f12pmul, List.flatMap_cons, f12eval_append] at ih ⊢
    rw [f12eval_mapmul, ih, f12eval_cons]
    ring

theorem f12eval_neg (x : ℕ → ℝ) (P : F12Poly) : f12eval x (f12neg P) = -f12eval x P := by
  induction P with
  | nil => simp [f12neg, f12eval]
  | cons p P ih =>
    simp only [f12neg, List.map_cons] at ih ⊢
    rw [f12eval_cons, f12eval_cons, ih]
    push_cast
    ring

theorem f12eval_smul (x : ℕ → ℝ) (c : ℤ) (P : F12Poly) :
    f12eval x (f12smul c P) = c * f12eval x P := by
  induction P with
  | nil => simp [f12smul, f12eval]
  | cons p P ih =>
    simp only [f12smul, List.map_cons] at ih ⊢
    rw [f12eval_cons, f12eval_cons, ih]
    push_cast
    ring

theorem f12eval_flatMap {α : Type} (x : ℕ → ℝ) (l : List α) (F : α → F12Poly) :
    f12eval x (l.flatMap F) = (l.map fun a => f12eval x (F a)).sum := by
  induction l with
  | nil => simp [f12eval]
  | cons a l ih => rw [List.flatMap_cons, f12eval_append, ih, List.map_cons, List.sum_cons]

theorem f12eval_congr {x y : ℕ → ℝ} {P : F12Poly} (h : ∀ p ∈ P, ∀ e ∈ p.2, x e = y e) :
    f12eval x P = f12eval y P := by
  unfold f12eval
  congr 1
  refine List.map_congr_left fun p hp => ?_
  unfold f12mono
  rw [List.map_congr_left (h p hp)]

theorem f12_list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### Edge tables -/

def f12fin (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩

theorem f12fin_val (i : Fin 5) : f12fin (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem f12fin_val' {n : ℕ} (h : n < 5) : (f12fin n : ℕ) = n := Nat.mod_eq_of_lt h

theorem f12_tab : ∀ i < 5, ∀ j < 5, i ≠ j → f12eIdx i j < 10 ∧
    ((f12eA (f12eIdx i j) = i ∧ f12eB (f12eIdx i j) = j) ∨
      (f12eA (f12eIdx i j) = j ∧ f12eB (f12eIdx i j) = i)) := by
  decide

theorem f12_edge : ∀ e < 10, f12eA e < 5 ∧ f12eB e < 5 ∧ f12eA e ≠ f12eB e ∧
    f12eIdx (f12eA e) (f12eB e) = e := by
  decide

theorem f12_symm : ∀ i < 5, ∀ j < 5, f12eIdx i j = f12eIdx j i := by
  decide

/-- The ten edge variables of a Gram matrix. -/
def f12x (g : GramEntries) (e : ℕ) : ℝ := g (f12fin (f12eA e)) (f12fin (f12eB e))

theorem f12_gP {g : GramEntries} (hg : UnitDiagonalSymmetric g) (i j : Fin 5) :
    g i j = f12eval (f12x g) (f12gP i j) := by
  by_cases h : (i : ℕ) = j
  · have : i = j := Fin.ext h
    subst this
    simp [f12gP, f12eval, f12mono, hg.1]
  · obtain ⟨-, hk⟩ := f12_tab i i.isLt j j.isLt h
    simp only [f12gP, h, ite_false, f12eval, f12mono, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_cons, List.prod_nil]
    unfold f12x
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, f12fin_val, f12fin_val]
      push_cast
      ring
    · rw [ha, hb, f12fin_val, f12fin_val, hg.2 j i]
      push_cast
      ring

/-! ### The action of `S₅` on edges -/

def f12eact (σ : Equiv.Perm (Fin 5)) (e : ℕ) : ℕ :=
  f12eIdx (σ (f12fin (f12eA e))) (σ (f12fin (f12eB e)))

theorem f12_ne_of_edge (σ : Equiv.Perm (Fin 5)) {e : ℕ} (he : e < 10) :
    (σ (f12fin (f12eA e)) : ℕ) ≠ σ (f12fin (f12eB e)) := by
  obtain ⟨ha, hb, hab, -⟩ := f12_edge e he
  intro h
  have h2 := congrArg Fin.val (σ.injective (Fin.ext h))
  rw [f12fin_val' ha, f12fin_val' hb] at h2
  exact hab h2

theorem f12eact_lt (σ : Equiv.Perm (Fin 5)) {e : ℕ} (he : e < 10) : f12eact σ e < 10 :=
  (f12_tab _ (σ _).isLt _ (σ _).isLt (f12_ne_of_edge σ he)).1

theorem f12x_perm {g : GramEntries} (hg : UnitDiagonalSymmetric g) (σ : Equiv.Perm (Fin 5))
    {e : ℕ} (he : e < 10) : f12x (fun i j => g (σ i) (σ j)) e = f12x g (f12eact σ e) := by
  obtain ⟨-, hk⟩ := f12_tab _ (σ (f12fin (f12eA e))).isLt _ (σ (f12fin (f12eB e))).isLt
    (f12_ne_of_edge σ he)
  unfold f12x f12eact
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, f12fin_val, f12fin_val]
  · rw [h1, h2, f12fin_val, f12fin_val, hg.2]

theorem f12eact_mul (σ τ : Equiv.Perm (Fin 5)) {e : ℕ} (he : e < 10) :
    f12eact (σ * τ) e = f12eact σ (f12eact τ e) := by
  obtain ⟨-, hk⟩ := f12_tab _ (τ (f12fin (f12eA e))).isLt _ (τ (f12fin (f12eB e))).isLt
    (f12_ne_of_edge τ he)
  unfold f12eact
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, f12fin_val, f12fin_val]
  · rw [h1, h2, f12fin_val, f12fin_val, f12_symm _ (σ _).isLt _ (σ _).isLt]

theorem f12eact_one {e : ℕ} (he : e < 10) : f12eact 1 e = e := by
  obtain ⟨ha, hb, -, hidx⟩ := f12_edge e he
  unfold f12eact
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, f12fin_val' ha, f12fin_val' hb, hidx]

end

/-! ### Orbit invariance -/

noncomputable section

/-- Sum over the orbit of `S₅`. -/
def f12sym (P : F12Poly) (x : ℕ → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 5), f12eval (fun e => x (f12eact σ e)) P

theorem f12eval_single (x : ℕ → ℝ) (m : List ℕ) : f12eval x [(1, m)] = f12mono x m := by
  simp [f12eval]

theorem f12sym_expand (P : F12Poly) (x : ℕ → ℝ) :
    f12sym P x = (P.map fun p => (p.1 : ℝ) * f12sym [(1, p.2)] x).sum := by
  induction P with
  | nil => simp [f12sym, f12eval]
  | cons p P ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    unfold f12sym
    simp only [f12eval_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [f12eval]

theorem f12sym_single_perm (x : ℕ → ℝ) {l l' : List ℕ} (h : l.Perm l') :
    f12sym [(1, l)] x = f12sym [(1, l')] x := by
  unfold f12sym
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [f12eval_single, f12eval_single]
  exact (h.map _).prod_eq

theorem f12sym_mono_perm (x : ℕ → ℝ) (τ : Equiv.Perm (Fin 5)) {m : List ℕ}
    (hm : ∀ e ∈ m, e < 10) : f12sym [(1, m.map (f12eact τ))] x = f12sym [(1, m)] x := by
  unfold f12sym
  have h : ∀ σ : Equiv.Perm (Fin 5), f12eval (fun e => x (f12eact σ e)) [(1, m.map (f12eact τ))] =
      f12eval (fun e => x (f12eact (σ * τ) e)) [(1, m)] := by
    intro σ
    rw [f12eval_single, f12eval_single]
    unfold f12mono
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply, f12eact_mul σ τ (hm e he)]
  rw [Finset.sum_congr rfl fun σ _ => h σ]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f12eval (fun e => x (f12eact σ e)) [(1, m)])

/-! ### Sorted monomials and the orbit table -/

theorem f12_mem_sortedFrom : ∀ (d k : ℕ) (l : List ℕ), l.length = d → l.Pairwise (· ≤ ·) →
    (∀ x ∈ l, k ≤ x ∧ x < 10) → l ∈ f12sortedFrom k d
  | 0, k, l, hl, _, _ => by
    rw [List.eq_nil_of_length_eq_zero hl]
    simp [f12sortedFrom]
  | d + 1, k, [], hl, _, _ => by simp at hl
  | d + 1, k, a :: t, hl, hs, hb => by
    have ha := hb a (List.mem_cons_self ..)
    have hs' := List.pairwise_cons.1 hs
    have ht : t ∈ f12sortedFrom a d :=
      f12_mem_sortedFrom d a t (by simpa using hl) hs'.2
        (fun x hx => ⟨hs'.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩)
    simp only [f12sortedFrom, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨a, ⟨ha.1, by omega⟩, t, ht, rfl⟩

theorem f12_mem_allMonos {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hb : ∀ x ∈ l, x < 10)
    (hlen : l.length ≤ 4) : l ∈ f12allMonos := by
  unfold f12allMonos
  rw [List.mem_flatMap]
  exact ⟨l.length, List.mem_range.2 (by omega),
    f12_mem_sortedFrom _ 0 l rfl hs fun x hx => ⟨Nat.zero_le _, hb x hx⟩⟩

theorem f12_sort_sort (m : List ℕ) : f12sort (f12sort m) = f12sort m :=
  List.Pairwise.insertionSort_eq (List.pairwise_insertionSort _ m)

theorem f12_orbit_sort (m : List ℕ) : f12orbit (f12sort m) = f12orbit m := by
  unfold f12orbit f12code
  rw [f12_sort_sort]

theorem f12_table {s : List ℕ} (hs : s ∈ f12allMonos) {k : ℕ} (hk : f12orbit s = some k) :
    ∃ v ∈ f12perms, f12isPerm v = true ∧ f12sort (s.map (f12eactV v)) = f12reps.getD k [] := by
  have h := f12_tableOk
  unfold f12tableOk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h2 := h.2 s hs
  rw [hk] at h2
  obtain ⟨v, hv, hv2⟩ := List.any_eq_true.1 h2
  exact ⟨v, hv, h.1 v hv, by simpa using hv2⟩

theorem f12_perm_of_vec {v : List ℕ} (hv : f12isPerm v = true) :
    ∃ τ : Equiv.Perm (Fin 5), ∀ e < 10, f12eact τ e = f12eactV v e := by
  simp only [f12isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hlen, hlt⟩, hnd⟩ := hv
  have hget : ∀ i : Fin 5, v.getD i 0 < 5 := by
    intro i
    have hi : (i : ℕ) < v.length := by rw [hlen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hlt _ (List.getElem_mem hi)
  let φ : Fin 5 → Fin 5 := fun i => f12fin (v.getD i 0)
  have hval : ∀ i : Fin 5, (φ i : ℕ) = v.getD i 0 := fun i => f12fin_val' (hget i)
  have hinj : Function.Injective φ := by
    intro i j hij
    have h := congrArg Fin.val hij
    rw [hval, hval] at h
    have hi : (i : ℕ) < v.length := by rw [hlen]; exact i.isLt
    have hj : (j : ℕ) < v.length := by rw [hlen]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact Fin.ext ((hnd.getElem_inj_iff).1 h)
  refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hinj), fun e he => ?_⟩
  obtain ⟨ha, hb, -, -⟩ := f12_edge e he
  simp only [f12eact, f12eactV, Equiv.ofBijective_apply, hval, f12fin_val' ha, f12fin_val' hb]

/-- Every monomial has the same orbit sum as its tabulated representative. -/
theorem f12_orbit_sym (x : ℕ → ℝ) {m : List ℕ} (hlen : m.length ≤ 4) (hlt : ∀ e ∈ m, e < 10)
    {k : ℕ} (hk : f12orbit m = some k) :
    f12sym [(1, m)] x = f12sym [(1, f12reps.getD k [])] x := by
  have hperm : (f12sort m).Perm m := List.perm_insertionSort _ _
  have hsorted : (f12sort m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hslt : ∀ e ∈ f12sort m, e < 10 := fun e he => hlt e (hperm.subset he)
  have hsmem : f12sort m ∈ f12allMonos :=
    f12_mem_allMonos hsorted hslt (by rw [hperm.length_eq]; exact hlen)
  have hk' : f12orbit (f12sort m) = some k := by rw [f12_orbit_sort]; exact hk
  obtain ⟨v, -, hv, hrep⟩ := f12_table hsmem hk'
  obtain ⟨τ, hτ⟩ := f12_perm_of_vec hv
  rw [f12sym_single_perm x hperm.symm, ← f12sym_mono_perm x τ hslt,
    List.map_congr_left fun e he => hτ e (hslt e he), ← hrep]
  exact f12sym_single_perm x (List.perm_insertionSort _ _).symm

/-! ### Soundness of the orbit sums -/

def f12vdot : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: l, T => a * T 0 + f12vdot l fun k => T (k + 1)

theorem f12vdot_upd : ∀ (l : List ℤ) (k : ℕ) (c : ℤ) (T : ℕ → ℝ), k < l.length →
    f12vdot (f12upd l k c) T = f12vdot l T + c * T k
  | [], _, _, _, h => absurd h (by simp)
  | a :: l, 0, c, T, _ => by
    simp only [f12upd, f12vdot]
    push_cast
    ring
  | a :: l, k + 1, c, T, h => by
    simp only [f12upd, f12vdot]
    rw [f12vdot_upd l k c _ (by simpa using h)]
    ring

theorem f12upd_length : ∀ (l : List ℤ) (k : ℕ) (c : ℤ), (f12upd l k c).length = l.length
  | [], _, _ => rfl
  | a :: l, 0, c => rfl
  | a :: l, k + 1, c => by simp [f12upd, f12upd_length l k c]

theorem f12orbit_lt {m : List ℕ} {k : ℕ} (h : f12orbit m = some k) : k < 29 := by
  unfold f12orbit at h
  obtain ⟨hk, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  simpa [f12codes] using hk

theorem f12vdot_replicate (n : ℕ) (T : ℕ → ℝ) : f12vdot (List.replicate n 0) T = 0 := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, f12vdot, ih]

theorem f12_foldl (T : ℕ → ℝ) : ∀ (P : F12Poly) (acc : List ℤ), acc.length = 29 →
    (∀ p ∈ P, (f12orbit p.2).isSome) →
    f12vdot (P.foldl f12step acc) T =
      f12vdot acc T + (P.map fun p => (p.1 : ℝ) * T ((f12orbit p.2).getD 0)).sum
  | [], acc, _, _ => by simp
  | p :: P, acc, hacc, hP => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hP p (List.mem_cons_self ..))
    have hstep : f12step acc p = f12upd acc k p.1 := by simp [f12step, hk]
    rw [List.foldl_cons, f12_foldl T P (f12step acc p)
      (by rw [hstep, f12upd_length]; exact hacc) (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      hstep, f12vdot_upd _ _ _ _ (by rw [hacc]; exact f12orbit_lt hk), List.map_cons,
      List.sum_cons, hk, Option.getD_some]
    ring

theorem f12_valid_spec {P : F12Poly} (hP : f12valid P = true) :
    ∀ p ∈ P, p.2.length ≤ 4 ∧ (∀ e ∈ p.2, e < 10) ∧ (f12orbit p.2).isSome := by
  intro p hp
  have h := List.all_eq_true.1 hP p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun e he => by simpa using h.1.2 e he, h.2⟩

theorem f12_accum_sym {P : F12Poly} (hP : f12valid P = true) (x : ℕ → ℝ) :
    f12sym P x = f12vdot (f12accum P) fun k => f12sym [(1, f12reps.getD k [])] x := by
  have hv := f12_valid_spec hP
  unfold f12accum
  rw [f12_foldl _ P _ (List.length_replicate ..) (fun p hp => (hv p hp).2.2), f12vdot_replicate,
    zero_add, f12sym_expand]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hv p hp).2.2
  rw [hk, Option.getD_some, f12_orbit_sym x (hv p hp).1 (hv p hp).2.1 hk]

end

/-! ### The certificate as `GramSOSTerm`s -/

def f12emb (l : List ℕ) : Fin 4 ↪ Fin 5 :=
  if l = [0, 1, 2, 4] then ⟨![0, 1, 2, 4], by decide⟩ else ⟨![0, 1, 2, 3], by decide⟩

def F12Entry.miOk : F12Entry → Bool
  | .mi _ rows cols _ => rows == [0, 1, 2, 3] && (cols == [0, 1, 2, 3] || cols == [0, 1, 2, 4])
  | _ => true

def F12Entry.wOk : F12Entry → Bool
  | .sc w _ => decide (0 ≤ w)
  | .cr w _ => decide (0 ≤ w)
  | .mi _ _ _ _ => true

theorem f12_miOk : f12cert.all F12Entry.miOk = true := by decide_cbv

theorem f12_wOk : f12cert.all F12Entry.wOk = true := by decide_cbv

noncomputable section

def F12Entry.term : F12Entry → GramSOSTerm
  | .sc w V => .scalar w [] fun g => f12eval (f12x g) V
  | .cr w ent => .cross w [] fun g e => f12eval (f12x g) (f12coef ent (f12eIdx e.1 e.2))
  | .mi w rows cols s => .minor w (f12emb rows) (f12emb cols) fun _ => (s : ℝ)

/-- The 28 certificate terms. -/
def f12terms : List GramSOSTerm := f12cert.map F12Entry.term

theorem f12vdot_eq : ∀ (l : List ℤ) (T : ℕ → ℝ),
    f12vdot l T = ∑ k ∈ Finset.range l.length, (l.getD k 0 : ℝ) * T k
  | [], T => by simp [f12vdot]
  | a :: l, T => by
    rw [f12vdot, f12vdot_eq l, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem f12accum_length (P : F12Poly) : (f12accum P).length = 29 := by
  suffices h : ∀ (P : F12Poly) (acc : List ℤ), (P.foldl f12step acc).length = acc.length by
    unfold f12accum
    rw [h]
    simp
  intro P
  induction P with
  | nil => intro acc; rfl
  | cons p P ih =>
    intro acc
    rw [List.foldl_cons, ih]
    unfold f12step
    split <;> simp [f12upd_length]

theorem f12_check_spec :
    f12valid f12rig = true ∧ f12valid f12lhs = true ∧ (∀ E ∈ f12cert, f12valid E.poly = true) ∧
      ∀ k < 29, f12eps * ((f12accum f12rig).getD k 0 : ℚ) +
          (f12cert.map fun E => E.weight * ((f12accum E.poly).getD k 0 : ℚ)).sum =
        ((f12accum f12lhs).getD k 0 : ℚ) := by
  have h := f12_checkOk
  unfold f12check at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem f12_list_fin_comm (L : List F12Entry) (a : F12Entry → ℕ → ℝ) (w : F12Entry → ℝ)
    (T : ℕ → ℝ) :
    (L.map fun E => w E * ∑ k ∈ Finset.range 29, a E k * T k).sum =
      ∑ k ∈ Finset.range 29, (L.map fun E => w E * a E k).sum * T k := by
  induction L with
  | nil => simp
  | cons E L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The orbit-sum identity of the certificate, for every assignment of the edge variables. -/
theorem f12_core (x : ℕ → ℝ) :
    (f12eps : ℝ) * f12sym f12rig x + (f12cert.map fun E => (E.weight : ℝ) * f12sym E.poly x).sum =
      f12sym f12lhs x := by
  obtain ⟨hR, hL, hC, hk⟩ := f12_check_spec
  have hE : (f12cert.map fun E => (E.weight : ℝ) * f12sym E.poly x) =
      f12cert.map fun E => (E.weight : ℝ) * ∑ k ∈ Finset.range 29,
        ((f12accum E.poly).getD k 0 : ℝ) * f12sym [(1, f12reps.getD k [])] x := by
    refine List.map_congr_left fun E hE' => ?_
    rw [f12_accum_sym (hC E hE'), f12vdot_eq, f12accum_length]
  rw [hE, f12_list_fin_comm, f12_accum_sym hR, f12_accum_sym hL, f12vdot_eq, f12vdot_eq,
    f12accum_length, f12accum_length, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk' => ?_
  have h := congrArg (fun q : ℚ => (q : ℝ)) (hk k (Finset.mem_range.1 hk'))
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_list_sum, List.map_map] at h
  rw [← h]
  simp only [Function.comp_def, Rat.cast_mul, Rat.cast_intCast]
  ring

end

/-! ### Gram entries and the certificate terms -/

noncomputable section

theorem f12_pairs :
    pairs = (Finset.range 10).image fun k => (f12fin (f12eA k), f12fin (f12eB k)) := by
  decide

theorem f12_pairs_inj : ∀ k < 10, ∀ l < 10,
    (f12fin (f12eA k), f12fin (f12eB k)) = (f12fin (f12eA l), f12fin (f12eB l)) → k = l := by
  decide

theorem f12_pairs_sum (F : GramEdge → ℝ) :
    ∑ e ∈ pairs, F e = ∑ k ∈ Finset.range 10, F (f12fin (f12eA k), f12fin (f12eB k)) := by
  rw [f12_pairs, Finset.sum_image]
  intro k hk l hl hkl
  exact f12_pairs_inj k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl) hkl

theorem f12_det {g : GramEntries} (hg : UnitDiagonalSymmetric g) {cols : List ℕ}
    (hc : cols = [0, 1, 2, 3] ∨ cols = [0, 1, 2, 4]) :
    (Matrix.of fun i j => g (f12emb [0, 1, 2, 3] i) (f12emb cols j)).det =
      f12eval (f12x g) (f12minorPoly [0, 1, 2, 3] cols) := by
  have hr : f12emb [0, 1, 2, 3] = ⟨![0, 1, 2, 3], by decide⟩ := rfl
  have h4 : List.range 4 = [0, 1, 2, 3] := rfl
  rcases hc with rfl | rfl
  · have : f12emb [0, 1, 2, 3] = ⟨![0, 1, 2, 3], by decide⟩ := hr
    rw [this]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique, Fin.sum_univ_zero]
    simp only [f12_gP hg]
    simp [f12minorPoly, f12perm4, f12pmul, f12smul, f12gP, f12eIdx, f12eTab, f12eval, f12mono,
      Matrix.submatrix, Fin.succAbove, Fin.castSucc, Fin.succ, h4]
    ring
  · have h2 : f12emb [0, 1, 2, 4] = ⟨![0, 1, 2, 4], by decide⟩ := rfl
    rw [hr, h2]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique, Fin.sum_univ_zero]
    simp only [f12_gP hg]
    simp [f12minorPoly, f12perm4, f12pmul, f12smul, f12gP, f12eIdx, f12eTab, f12eval, f12mono,
      Matrix.submatrix, Fin.succAbove, Fin.castSucc, Fin.succ, h4]
    ring

end

noncomputable section

theorem f12_idx_edge {k : ℕ} (hk : k < 10) :
    f12eIdx (f12fin (f12eA k) : ℕ) (f12fin (f12eB k) : ℕ) = k := by
  obtain ⟨ha, hb, -, h⟩ := f12_edge k hk
  rw [f12fin_val' ha, f12fin_val' hb, h]

theorem f12_crossDot {g : GramEntries} (hg : UnitDiagonalSymmetric g) {k l : ℕ} (hk : k < 10)
    (hl : l < 10) :
    gramCrossDot g (f12fin (f12eA k), f12fin (f12eB k)) (f12fin (f12eA l), f12fin (f12eB l)) =
      f12eval (f12x g) (f12crossP k l) := by
  obtain ⟨hak, hbk, -, -⟩ := f12_edge k hk
  obtain ⟨hal, hbl, -, -⟩ := f12_edge l hl
  simp only [gramCrossDot, f12crossP, f12eval_append, f12eval_neg, f12eval_pmul, f12_gP hg,
    f12fin_val' hak, f12fin_val' hbk, f12fin_val' hal, f12fin_val' hbl]
  ring

theorem f12_sc_eval (g : GramEntries) (w : ℚ) (V : F12Poly) :
    (F12Entry.sc w V).term.eval g = (w : ℝ) * f12eval (f12x g) (f12pmul V V) := by
  simp only [F12Entry.term, GramSOSTerm.eval, gramWeight, List.map_nil, List.prod_nil, mul_one,
    f12eval_pmul, sq]

theorem f12_cr_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) (w : ℚ)
    (ent : List (ℕ × ℤ × List ℕ)) :
    (F12Entry.cr w ent).term.eval g = (w : ℝ) * f12eval (f12x g) (f12crossPoly (f12coef ent)) := by
  simp only [F12Entry.term, GramSOSTerm.eval, gramWeight, List.map_nil, List.prod_nil, mul_one]
  refine congrArg _ ?_
  rw [f12_pairs_sum, f12crossPoly, f12eval_flatMap, f12_list_range_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [f12_pairs_sum, f12eval_flatMap, f12_list_range_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hk' := Finset.mem_range.1 hk
  have hl' := Finset.mem_range.1 hl
  rw [f12eval_pmul, f12eval_pmul, f12_crossDot hg hk' hl', f12_idx_edge hk', f12_idx_edge hl']

theorem f12_entry_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) (E : F12Entry)
    (hE : E.miOk = true) : E.term.eval g = (E.weight : ℝ) * f12eval (f12x g) E.poly := by
  cases E with
  | sc w V => exact f12_sc_eval g w V
  | cr w ent => exact f12_cr_eval hg w ent
  | mi w rows cols s =>
    simp only [F12Entry.miOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hE
    obtain ⟨rfl, hc⟩ := hE
    simp only [F12Entry.term, GramSOSTerm.eval, F12Entry.weight, F12Entry.poly]
    rw [f12_det hg hc]
    push_cast
    ring

theorem f12_terms_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    (f12terms.map (GramSOSTerm.eval g)).sum =
      (f12cert.map fun E => (E.weight : ℝ) * f12eval (f12x g) E.poly).sum := by
  unfold f12terms
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun E hE =>
    f12_entry_eval hg E (List.all_eq_true.1 f12_miOk E hE))

theorem f12_rig_eval {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    rigiditySquares g = f12eval (f12x g) f12rig := by
  unfold rigiditySquares f12rig
  rw [f12eval_append, f12eval_pmul, f12eval_pmul, Fin.sum_univ_five]
  simp only [f12_gP hg]
  simp [f12gP, f12eIdx, f12eTab, f12eval, f12mono]
  ring

theorem f12_lhs_formula (y : ℕ → ℝ) :
    f12eval y f12lhs =
      ∑ k ∈ Finset.range 10, (16 * y k ^ 4 + 48 * y k ^ 3 + 68 * y k ^ 2 + 72 * y k) + 108 := by
  rw [f12lhs, f12eval_append, f12eval_flatMap, f12_list_range_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by simp [f12eval, f12mono]; ring
  · simp [f12eval, f12mono]

theorem f12_lhs_eval (g : GramEntries) :
    gramEnergy mixedKernel g - (mixedKernel 0 + 3 * mixedKernel 1 + 6 * mixedKernel 2) =
      f12eval (f12x g) f12lhs := by
  unfold gramEnergy
  rw [f12_pairs_sum, f12_lhs_formula]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [mixedKernel, f12x]
  ring

theorem f12_lhs_sym (x : ℕ → ℝ) (σ : Equiv.Perm (Fin 5)) :
    f12eval (fun e => x (f12eact σ e)) f12lhs = f12eval x f12lhs := by
  rw [f12_lhs_formula, f12_lhs_formula]
  congr 1
  refine Finset.sum_nbij' (f12eact σ) (f12eact σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_coe.2 (Finset.mem_range.2 (f12eact_lt σ (Finset.mem_range.1 ha)))
  · intro a ha
    exact Finset.mem_coe.2 (Finset.mem_range.2 (f12eact_lt σ⁻¹ (Finset.mem_range.1 ha)))
  · intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [← f12eact_mul σ⁻¹ σ ha', inv_mul_cancel, f12eact_one ha']
  · intro a ha
    have ha' := Finset.mem_range.1 ha
    rw [← f12eact_mul σ σ⁻¹ ha', mul_inv_cancel, f12eact_one ha']
  · intro a _
    rfl

theorem f12_sum_list_comm (L : List F12Entry) (F : F12Entry → Equiv.Perm (Fin 5) → ℝ)
    (w : F12Entry → ℝ) :
    ∑ σ : Equiv.Perm (Fin 5), (L.map fun E => w E * F E σ).sum =
      (L.map fun E => w E * ∑ σ, F E σ).sum := by
  induction L with
  | nil => simp
  | cons E L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]

/-- The certified identity `GramSOSIdentity` for the mixed kernel. -/
theorem f12_identity : GramSOSIdentity mixedKernel f12eps f12terms := by
  intro g hg
  obtain ⟨hR, -, hC, -⟩ := f12_check_spec
  rw [f12_lhs_eval g]
  unfold gramOrbitAverage
  have key : ∀ σ : Equiv.Perm (Fin 5),
      (f12eps : ℝ) * rigiditySquares (fun i j => g (σ i) (σ j)) +
          (f12terms.map (GramSOSTerm.eval fun i j => g (σ i) (σ j))).sum =
        (f12eps : ℝ) * f12eval (fun e => f12x g (f12eact σ e)) f12rig +
          (f12cert.map fun E =>
            (E.weight : ℝ) * f12eval (fun e => f12x g (f12eact σ e)) E.poly).sum := by
    intro σ
    have hgσ : UnitDiagonalSymmetric fun i j => g (σ i) (σ j) :=
      ⟨fun i => hg.1 _, fun i j => hg.2 _ _⟩
    have hcongr : ∀ {P : F12Poly}, f12valid P = true →
        f12eval (f12x fun i j => g (σ i) (σ j)) P = f12eval (fun e => f12x g (f12eact σ e)) P :=
      fun hP => f12eval_congr fun p hp e he => f12x_perm hg σ ((f12_valid_spec hP p hp).2.1 e he)
    rw [f12_rig_eval hgσ, f12_terms_eval hgσ, hcongr hR]
    exact congrArg _ (congrArg List.sum (List.map_congr_left fun E hE => by rw [hcongr (hC E hE)]))
  rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_add_distrib, ← Finset.mul_sum,
    f12_sum_list_comm]
  have hcore := f12_core (f12x g)
  unfold f12sym at hcore
  rw [hcore, Finset.sum_congr rfl fun σ _ => f12_lhs_sym (f12x g) σ, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

end

/-- F-12. The mixed quartic kernel is sharply minimized by the triangular bipyramid. -/
theorem f12 : MixedKernelBound := by
  intro X hX
  have hnn : ∀ term ∈ f12terms, term.hasNonnegativeWeight := by
    intro t ht
    obtain ⟨E, hE, rfl⟩ := List.mem_map.1 ht
    have h := List.all_eq_true.1 f12_wOk E hE
    cases E with
    | sc w V =>
      simp only [F12Entry.wOk, decide_eq_true_eq] at h
      exact h
    | cr w ent =>
      simp only [F12Entry.wOk, decide_eq_true_eq] at h
      exact h
    | mi w rows cols s => trivial
  exact f11.certified mixedKernel f12eps f12terms (by norm_num [f12eps]) hnn f12_identity X hX

end FivePointMonotone.Solutions.Foundation
