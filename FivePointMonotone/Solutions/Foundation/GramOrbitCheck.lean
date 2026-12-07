import FivePointMonotone.TaskStatements.Foundation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
import Lean.Data.RArray
import Init.Grind.Ring.CommSolver

/-!
# Verified polynomial orbit checks on the ten lexicographic Gram edges

This file provides a small reflected syntax for integer polynomials in the ten
off-diagonal Gram entries.  Expressions are normalized with
`Lean.Grind.CommRing.Poly`; the orbit average is then checked after the four
insertion stages generating `Perm (Fin 5)`.
-/

namespace FivePointMonotone.Solutions.Foundation
namespace GramOrbitCheck

open FivePointMonotone.Foundation
open scoped BigOperators

noncomputable section

abbrev Poly := Lean.Grind.CommRing.Poly
abbrev Mon := Lean.Grind.CommRing.Mon
abbrev Power := Lean.Grind.CommRing.Power
abbrev Context := Lean.Grind.CommRing.Context

/-- Integer polynomial expressions in ten Gram-edge variables. -/
inductive Expr where
  | num : Int → Expr
  | var : Fin 10 → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | pow : Expr → Nat → Expr
  deriving Repr, DecidableEq

/-- The ten undirected Gram edges, in lexicographic order. -/
def edge : Fin 10 → GramEdge :=
  ![(0, 1), (0, 2), (0, 3), (0, 4),
    (1, 2), (1, 3), (1, 4),
    (2, 3), (2, 4),
    (3, 4)]

@[simp] theorem edge_zero : edge 0 = (0, 1) := rfl
@[simp] theorem edge_one : edge 1 = (0, 2) := rfl
@[simp] theorem edge_two : edge 2 = (0, 3) := rfl
@[simp] theorem edge_three : edge 3 = (0, 4) := rfl
@[simp] theorem edge_four : edge 4 = (1, 2) := rfl
@[simp] theorem edge_five : edge 5 = (1, 3) := rfl
@[simp] theorem edge_six : edge 6 = (1, 4) := rfl
@[simp] theorem edge_seven : edge 7 = (2, 3) := rfl
@[simp] theorem edge_eight : edge 8 = (2, 4) := rfl
@[simp] theorem edge_nine : edge 9 = (3, 4) := rfl

private def edgeIndexAux : Nat → Nat → Fin 10
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 1, 4 => 6
  | 2, 3 => 7
  | 2, 4 => 8
  | 3, 4 => 9
  | _, _ => 0

/-- The lexicographic index of an ordered pair known to satisfy `a < b`. -/
def edgeIndex (a b : Fin 5) : Fin 10 :=
  edgeIndexAux a.val b.val

theorem edge_edgeIndex {a b : Fin 5} (h : a < b) :
    (edge (edgeIndex a b)).1 = a ∧ (edge (edgeIndex a b)).2 = b := by
  fin_cases a <;> fin_cases b <;> simp_all [edgeIndex, edgeIndexAux, edge]

/-- Action on the ten undirected edge variables: apply `σ`, then restore lex order. -/
def permuteEdgeVar (σ : Equiv.Perm (Fin 5)) (i : Fin 10) : Fin 10 :=
  let a := σ (edge i).1
  let b := σ (edge i).2
  if a < b then edgeIndex a b else edgeIndex b a

theorem permuteEdgeVar_edgeIndex (σ : Equiv.Perm (Fin 5)) {a b : Fin 5} (h : a < b) :
    permuteEdgeVar σ (edgeIndex a b) =
      if σ a < σ b then edgeIndex (σ a) (σ b) else edgeIndex (σ b) (σ a) := by
  unfold permuteEdgeVar
  simp only [edge_edgeIndex h]

theorem apply_edge_permuteEdgeVar
    {g : GramEntries} (hs : ∀ i j, g i j = g j i)
    (σ : Equiv.Perm (Fin 5)) (i : Fin 10) :
    g (edge (permuteEdgeVar σ i)).1 (edge (permuteEdgeVar σ i)).2 =
      g (σ (edge i).1) (σ (edge i).2) := by
  dsimp only [permuteEdgeVar]
  split_ifs with h
  · simp [edge_edgeIndex h]
  · have hne : σ (edge i).1 ≠ σ (edge i).2 := by
      intro heq
      have hedge : (edge i).1 < (edge i).2 := by
        fin_cases i <;> decide
      exact (ne_of_lt hedge) (σ.injective heq)
    have hlt : σ (edge i).2 < σ (edge i).1 := by
      exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
    simp [edge_edgeIndex hlt, hs]

theorem permuteEdgeVar_mul (σ ρ : Equiv.Perm (Fin 5)) (i : Fin 10) :
    permuteEdgeVar (σ * ρ) i =
      permuteEdgeVar σ (permuteEdgeVar ρ i) := by
  let a := (edge i).1
  let b := (edge i).2
  have hi : edgeIndex a b = i := by
    fin_cases i <;> rfl
  have hab : a < b := by
    fin_cases i <;> decide
  rw [← hi, permuteEdgeVar_edgeIndex (σ * ρ) hab]
  by_cases hρ : ρ a < ρ b
  · rw [permuteEdgeVar_edgeIndex ρ hab, ite_eq_left hρ,
      permuteEdgeVar_edgeIndex σ hρ]
    simp only [Equiv.Perm.mul_apply]
    by_cases hσ : σ (ρ a) < σ (ρ b)
    · simp [hσ]
    · simp [hσ]
  · have hρ' : ρ b < ρ a := by
      have hne : ρ a ≠ ρ b := fun h => (ne_of_lt hab) (ρ.injective h)
      exact lt_of_le_of_ne (le_of_not_gt hρ) (Ne.symm hne)
    rw [permuteEdgeVar_edgeIndex ρ hab, ite_eq_right hρ,
      permuteEdgeVar_edgeIndex σ hρ']
    simp only [Equiv.Perm.mul_apply]
    by_cases hσ : σ (ρ a) < σ (ρ b)
    · have hσ' : ¬ σ (ρ b) < σ (ρ a) := not_lt.mpr (le_of_lt hσ)
      simp [hσ, hσ']
    · have hσ' : σ (ρ b) < σ (ρ a) := by
        have hne : σ (ρ a) ≠ σ (ρ b) := by
          intro h
          exact (ne_of_lt hρ').symm (σ.injective h)
        exact lt_of_le_of_ne (le_of_not_gt hσ) (Ne.symm hne)
      simp [hσ, hσ']

/-- Evaluate in an arbitrary ten-variable environment. -/
def evalVars (v : Fin 10 → ℝ) : Expr → ℝ
  | .num k => (k : ℝ)
  | .var i => v i
  | .add p q => evalVars v p + evalVars v q
  | .sub p q => evalVars v p - evalVars v q
  | .mul p q => evalVars v p * evalVars v q
  | .pow p k => evalVars v p ^ k

/-- Evaluation of a polynomial expression at a real Gram matrix. -/
def eval (g : GramEntries) (p : Expr) : ℝ :=
  evalVars (fun i => g (edge i).1 (edge i).2) p

/-- Substitute variables according to `ρ`. -/
def renameVars (ρ : Fin 10 → Fin 10) : Expr → Expr
  | .num k => .num k
  | .var i => .var (ρ i)
  | .add p q => .add (renameVars ρ p) (renameVars ρ q)
  | .sub p q => .sub (renameVars ρ p) (renameVars ρ q)
  | .mul p q => .mul (renameVars ρ p) (renameVars ρ q)
  | .pow p k => .pow (renameVars ρ p) k

theorem evalVars_renameVars (v : Fin 10 → ℝ) (ρ : Fin 10 → Fin 10) (p : Expr) :
    evalVars v (renameVars ρ p) = evalVars (fun i => v (ρ i)) p := by
  induction p with
  | num k => rfl
  | var i => rfl
  | add p q ihp ihq => simp [renameVars, evalVars, ihp, ihq]
  | sub p q ihp ihq => simp [renameVars, evalVars, ihp, ihq]
  | mul p q ihp ihq => simp [renameVars, evalVars, ihp, ihq]
  | pow p k ih => simp [renameVars, evalVars, ih]

/-- Translation of the reflected syntax into Lean's Grind commutative-ring syntax. -/
def toGrindExpr : Expr → Lean.Grind.CommRing.Expr
  | .num k => .num k
  | .var i => .var i.val
  | .add p q => .add (toGrindExpr p) (toGrindExpr q)
  | .sub p q => .sub (toGrindExpr p) (toGrindExpr q)
  | .mul p q => .mul (toGrindExpr p) (toGrindExpr q)
  | .pow p k => .pow (toGrindExpr p) k

/-- Integer polynomial normal form of an expression. -/
def toPoly (p : Expr) : Poly :=
  (toGrindExpr p).toPoly

/-- A Grind polynomial context in which variable `i` has value `v i`. -/
def ctxOf (v : Fin 10 → ℝ) : Context ℝ :=
  .branch 10 (Lean.RArray.ofFn v (by decide)) (.leaf 0)

@[simp] theorem ctxOf_get (v : Fin 10 → ℝ) (i : Fin 10) :
    (ctxOf v).get i = v i := by
  rw [ctxOf, Lean.RArray.get_eq_getImpl]
  simp only [Lean.RArray.getImpl]
  split_ifs with h
  · rw [← Lean.RArray.get_eq_getImpl]
    exact Lean.RArray.get_ofFn v (by decide) i
  · exact (False.elim (h i.isLt))

@[simp] theorem ctxOf_get_nat (v : Fin 10 → ℝ) (i : Nat) :
    (ctxOf v).get i = if h : i < 10 then v ⟨i, h⟩ else 0 := by
  rw [ctxOf, Lean.RArray.get_eq_getImpl]
  simp only [Lean.RArray.getImpl]
  split_ifs with h
  · rw [← Lean.RArray.get_eq_getImpl]
    exact Lean.RArray.get_ofFn v (by decide) ⟨i, h⟩
  · rfl

theorem evalVars_eq_grindDenote (v : Fin 10 → ℝ) (p : Expr) :
    evalVars v p = (toGrindExpr p).denote (ctxOf v) := by
  induction p with
  | num k =>
      simp [evalVars, toGrindExpr, ctxOf, Lean.Grind.CommRing.Expr.denote,
        Lean.Grind.CommRing.denoteInt_eq]
  | var i =>
      simp only [evalVars, toGrindExpr, Lean.Grind.CommRing.Expr.denote,
        Lean.Grind.CommRing.Var.denote]
      rw [ctxOf_get_nat]
      simp [i.isLt]
  | add p q ihp ihq =>
      simp [evalVars, toGrindExpr, ihp, ihq, Lean.Grind.CommRing.Expr.denote]
  | sub p q ihp ihq =>
      simp [evalVars, toGrindExpr, ihp, ihq, Lean.Grind.CommRing.Expr.denote]
  | mul p q ihp ihq =>
      simp [evalVars, toGrindExpr, ihp, ihq, Lean.Grind.CommRing.Expr.denote]
  | pow p k ih =>
      simp [evalVars, toGrindExpr, ih, Lean.Grind.CommRing.Expr.denote]

theorem evalVars_eq_denote (v : Fin 10 → ℝ) (p : Expr) :
    evalVars v p = (toPoly p).denote (ctxOf v) := by
  rw [evalVars_eq_grindDenote, toPoly]
  exact (Lean.Grind.CommRing.Expr.denote_toPoly (ctxOf v) (toGrindExpr p)).symm

/-- Variables outside the ten-edge range are left untouched. -/
def moveIndex (ρ : Fin 10 → Fin 10) (x : Nat) : Nat :=
  if h : x < 10 then (ρ ⟨x, h⟩).val else x

/-- Rename the variables of a Grind monomial.  `Mon.mul` restores the canonical order. -/
def movePower (ρ : Fin 10 → Fin 10) (p : Power) : Power :=
  { x := moveIndex ρ p.x, k := p.k }

def moveMon (ρ : Fin 10 → Fin 10) : Mon → Mon
  | .unit => .unit
  | .mult p m =>
      Lean.Grind.CommRing.Mon.mul
        (.mult (movePower ρ p) .unit) (moveMon ρ m)

theorem denote_movePower (ctx ctx' : Context ℝ) (ρ : Fin 10 → Fin 10)
    (h : ∀ x, ctx'.get x = ctx.get (moveIndex ρ x)) (p : Power) :
    (movePower ρ p).denote ctx = p.denote ctx' := by
  rcases p with ⟨x, k⟩
  cases k with
  | zero => simp [movePower, Lean.Grind.CommRing.Power.denote]
  | succ k =>
      cases k with
      | zero =>
          simp only [movePower, Lean.Grind.CommRing.Power.denote,
            Lean.Grind.CommRing.Var.denote]
          exact (h x).symm
      | succ k =>
          simp only [movePower, Lean.Grind.CommRing.Power.denote,
            Lean.Grind.CommRing.Var.denote]
          rw [← h x]

theorem denote_moveMon (ctx ctx' : Context ℝ) (ρ : Fin 10 → Fin 10)
    (h : ∀ x, ctx'.get x = ctx.get (moveIndex ρ x)) (m : Mon) :
    (moveMon ρ m).denote ctx = m.denote ctx' := by
  induction m with
  | unit => simp [moveMon, Lean.Grind.CommRing.Mon.denote]
  | mult p m ih =>
      simp [moveMon, Lean.Grind.CommRing.Mon.denote,
        Lean.Grind.CommRing.Mon.denote_mul, denote_movePower ctx ctx' ρ h, ih]

/-- A single normalized term as a polynomial. -/
def termPoly (k : Int) (m : Mon) : Poly :=
  (Lean.Grind.CommRing.Poly.num 0).insert k m

theorem denote_termPoly (ctx : Context ℝ) (k : Int) (m : Mon) :
    (termPoly k m).denote ctx = k * m.denote ctx := by
  simp [termPoly, Lean.Grind.CommRing.Poly.denote_insert,
    Lean.Grind.CommRing.Poly.denote]

/-- Rename all variables, producing one normalized polynomial for each source term. -/
def renameTerms (ρ : Fin 10 → Fin 10) : Poly → List Poly
  | .num k => [.num k]
  | .add k m p => termPoly k (moveMon ρ m) :: renameTerms ρ p

/-- Pair adjacent polynomials.  Iterating this gives a balanced merge tree. -/
def combinePairs : List Poly → List Poly
  | [] => []
  | [p] => [p]
  | p :: q :: ps => p.combine q :: combinePairs ps

/-- Balanced merge with an explicit fuel argument, so no large insertion scan is needed. -/
def mergeBalancedFuel : Nat → List Poly → Poly
  | 0, _ => .num 0
  | _ + 1, [] => .num 0
  | _ + 1, [p] => p
  | fuel + 1, ps => mergeBalancedFuel fuel (combinePairs ps)

/-- Balanced divide-and-conquer addition of a list of polynomials. -/
def mergeBalanced (ps : List Poly) : Poly :=
  mergeBalancedFuel ps.length ps

/-- Rename all variables of a normalized polynomial and merge the term list in
balanced fashion. -/
def renamePoly (ρ : Fin 10 → Fin 10) (p : Poly) : Poly :=
  mergeBalanced (renameTerms ρ p)

theorem combinePairs_length_le (ps : List Poly) :
    (combinePairs ps).length ≤ (ps.length + 1) / 2 := by
  fun_induction combinePairs ps <;> simp_all
  omega

theorem denote_renameTerms (ctx ctx' : Context ℝ) (ρ : Fin 10 → Fin 10)
    (h : ∀ x, ctx'.get x = ctx.get (moveIndex ρ x)) (p : Poly) :
    ((renameTerms ρ p).map fun q => q.denote ctx).sum = p.denote ctx' := by
  induction p with
  | num k => simp [renameTerms, Lean.Grind.CommRing.Poly.denote]
  | add k m p ih =>
      simp [renameTerms, denote_termPoly,
        denote_moveMon ctx ctx' ρ h, ih, Lean.Grind.CommRing.Poly.denote]

theorem denote_combinePairs (ctx : Context ℝ) (ps : List Poly) :
    ((combinePairs ps).map fun p => p.denote ctx).sum =
      (ps.map fun p => p.denote ctx).sum := by
  fun_induction combinePairs ps <;>
    simp_all [Lean.Grind.CommRing.Poly.denote_combine, add_assoc]

theorem denote_mergeBalancedFuel (ctx : Context ℝ) (fuel : Nat) (ps : List Poly)
    (h : ps.length ≤ fuel) :
    (mergeBalancedFuel fuel ps).denote ctx =
      (ps.map fun p => p.denote ctx).sum := by
  induction fuel generalizing ps with
  | zero =>
      have : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ps
      simp [mergeBalancedFuel, Lean.Grind.CommRing.Poly.denote]
  | succ fuel ih =>
      cases ps with
      | nil => simp [mergeBalancedFuel, Lean.Grind.CommRing.Poly.denote]
      | cons p ps =>
          cases ps with
          | nil => simp [mergeBalancedFuel]
          | cons q ps =>
              simp only [mergeBalancedFuel]
              rw [ih]
              · exact denote_combinePairs ctx (p :: q :: ps)
              · have hlen : (combinePairs (p :: q :: ps)).length ≤ ps.length + 1 := by
                  have := combinePairs_length_le (p :: q :: ps)
                  simp only [List.length_cons] at this ⊢
                  omega
                have hfuel : ps.length + 1 ≤ fuel := by
                  simp only [List.length_cons] at h
                  omega
                exact le_trans hlen hfuel

theorem denote_mergeBalanced (ctx : Context ℝ) (ps : List Poly) :
    (mergeBalanced ps).denote ctx =
      (ps.map fun p => p.denote ctx).sum :=
  denote_mergeBalancedFuel ctx ps.length ps le_rfl

theorem denote_renamePoly (ctx ctx' : Context ℝ) (ρ : Fin 10 → Fin 10)
    (h : ∀ x, ctx'.get x = ctx.get (moveIndex ρ x)) (p : Poly) :
    (renamePoly ρ p).denote ctx = p.denote ctx' := by
  rw [renamePoly, denote_mergeBalanced, denote_renameTerms ctx ctx' ρ h]

/-- Four insertion choices, one for each passage from `Fin k` to `Fin (k+1)`. -/
abbrev StageChoices := Fin 5 × Fin 4 × Fin 3 × Fin 2

/-- The verified four-stage enumeration of all 120 vertex permutations. -/
def stageChoices : List StageChoices :=
  (List.finRange 5).flatMap fun p5 =>
    (List.finRange 4).flatMap fun p4 =>
      (List.finRange 3).flatMap fun p3 =>
        (List.finRange 2).map fun p2 => (p5, p4, p3, p2)

theorem stageChoices_nodup : stageChoices.Nodup := by
  decide

set_option maxRecDepth 10000 in
theorem stageChoices_toFinset :
    stageChoices.toFinset = (Finset.univ : Finset StageChoices) := by
  decide

theorem stageChoices_perm_univ_toList :
    stageChoices.Perm (Finset.univ : Finset StageChoices).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq stageChoices_nodup
    (Finset.nodup_toList _)
  rw [stageChoices_toFinset, Finset.toList_toFinset]

def dec5 : Equiv.Perm (Fin 5) ≃ Fin 5 × Equiv.Perm (Fin 4) :=
  Equiv.Perm.decomposeFin

def dec4 : Equiv.Perm (Fin 4) ≃ Fin 4 × Equiv.Perm (Fin 3) :=
  Equiv.Perm.decomposeFin

def dec3 : Equiv.Perm (Fin 3) ≃ Fin 3 × Equiv.Perm (Fin 2) :=
  Equiv.Perm.decomposeFin

def dec2 : Equiv.Perm (Fin 2) ≃ Fin 2 × Equiv.Perm (Fin 1) :=
  Equiv.Perm.decomposeFin

/--
Build a permutation from four insertion choices.  The `k`-th stage inserts the
new point into one of the `k+1` positions, equivalently applies one of the swaps
`(i,k)` for `0 ≤ i ≤ k`.
-/
def permOfChoice : StageChoices → Equiv.Perm (Fin 5)
  | ⟨p5, p4, p3, p2⟩ =>
      dec5.symm
        (p5, dec4.symm
          (p4, dec3.symm
            (p3, dec2.symm
              (p2, 1))))

theorem permOfChoice_injective : Function.Injective permOfChoice := by
  intro a b h
  rcases a with ⟨a5, a4, a3, a2⟩
  rcases b with ⟨b5, b4, b3, b2⟩
  simp only [permOfChoice] at h
  have h5p := dec5.symm.injective h
  have h5 := congrArg Prod.fst h5p
  have h4p := dec4.symm.injective (congrArg Prod.snd h5p)
  have h4 := congrArg Prod.fst h4p
  have h3p := dec3.symm.injective (congrArg Prod.snd h4p)
  have h3 := congrArg Prod.fst h3p
  have h2p := dec2.symm.injective (congrArg Prod.snd h3p)
  have h2 := congrArg Prod.fst h2p
  exact Prod.ext (by simpa using h5)
    (Prod.ext (by simpa using h4)
      (Prod.ext (by simpa using h3) (by simpa using h2)))

theorem permOfChoice_bijective : Function.Bijective permOfChoice := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨permOfChoice_injective, ?_⟩
  norm_num [Fintype.card_perm, Fintype.card_fin]

def choiceEquiv : StageChoices ≃ Equiv.Perm (Fin 5) :=
  Equiv.ofBijective permOfChoice permOfChoice_bijective

@[simp] theorem choiceEquiv_apply (c : StageChoices) :
    choiceEquiv c = permOfChoice c := rfl

attribute [irreducible] choiceEquiv

theorem sum_choice_comp (F : Equiv.Perm (Fin 5) → ℝ) :
    (∑ c : StageChoices, F (choiceEquiv c)) =
      ∑ σ : Equiv.Perm (Fin 5), F σ :=
  Equiv.sum_comp choiceEquiv F

/-- Sum a list of normalized polynomials by canonical polynomial addition. -/
def polySum : List Poly → Poly
  | [] => .num 0
  | p :: ps => p.combine (polySum ps)

theorem denote_polySum (ctx : Context ℝ) (ps : List Poly) :
    (polySum ps).denote ctx = (ps.map fun p => p.denote ctx).sum := by
  induction ps with
  | nil => simp [polySum, Lean.Grind.CommRing.Poly.denote]
  | cons p ps ih =>
      simp [polySum, Lean.Grind.CommRing.Poly.denote_combine, ih]

/-- The full symmetrized polynomial, computed in four stages. -/
def symmPoly (p : Poly) : Poly :=
  polySum <| stageChoices.map fun c =>
    renamePoly (permuteEdgeVar (permOfChoice c)) p

/-- Kernel-checkable certificate that the orbit average of `p` is zero. -/
def checkPolyOrbitAverageZero (p : Poly) : Bool :=
  (symmPoly p).beq' (.num 0)

/-- Kernel-checkable certificate for an integer polynomial expression. -/
def checkOrbitAverageZero (p : Expr) : Bool :=
  checkPolyOrbitAverageZero (toPoly p)

/-- The new vertex introduced by additive stage `k`. -/
def stageNew (k : Fin 4) : Fin 5 :=
  ⟨k.val + 1, by omega⟩

/-- One of the `k+2` insertion positions in additive stage `k`. -/
def stageOld (k : Fin 4) (i : Fin (k.val + 2)) : Fin 5 :=
  ⟨i.val, by omega⟩

/-- The swap used by one summand of additive stage `k`. -/
def stageSwap (k : Fin 4) (i : Fin (k.val + 2)) : Equiv.Perm (Fin 5) :=
  Equiv.swap (stageOld k i) (stageNew k)

/-- One relabeling in additive stage `k`. -/
def stageTerm (k : Fin 4) (p : Poly) (i : Fin (k.val + 2)) : Poly :=
  renamePoly (permuteEdgeVar (stageSwap k i)) p

/-- Additive stage `k`: sum all `k+2` genuine insertion swaps, merged in
balanced fashion. -/
def stagePoly (k : Fin 4) (p : Poly) : Poly :=
  mergeBalanced (List.ofFn (stageTerm k p))

/-- Fast symmetrization via four additive stages of sizes `2`, `3`, `4`, `5`. -/
def fastSymmPoly (p : Poly) : Poly :=
  stagePoly 3 (stagePoly 2 (stagePoly 1 (stagePoly 0 p)))

/-- Fast kernel-checkable certificate on a normalized polynomial. -/
def checkPolyOrbitAverageZeroFast (p : Poly) : Bool :=
  (fastSymmPoly p).beq' (.num 0)

/-- Fast kernel-checkable certificate on an integer polynomial expression. -/
def checkOrbitAverageZeroFast (p : Expr) : Bool :=
  checkPolyOrbitAverageZeroFast (toPoly p)

def ctx (g : GramEntries) (ρ : Fin 10 → Fin 10) : Context ℝ :=
  ctxOf (fun i => g (edge (ρ i)).1 (edge (ρ i)).2)

@[simp] theorem ctx_get (g : GramEntries) (ρ : Fin 10 → Fin 10) (x : Nat) :
    (ctx g ρ).get x =
      if h : x < 10 then
        g (edge (ρ ⟨x, h⟩)).1 (edge (ρ ⟨x, h⟩)).2
      else 0 := by
  change (ctxOf (fun i => g (edge (ρ i)).1 (edge (ρ i)).2)).get x = _
  rw [ctxOf_get_nat]

/-- Relabeling commutes with postcomposition of the vertex permutation. -/
theorem denote_renamePoly_comp (g : GramEntries)
    (σ ρ : Equiv.Perm (Fin 5)) (p : Poly) :
    (renamePoly (permuteEdgeVar ρ) p).denote (ctx g (permuteEdgeVar σ)) =
      p.denote (ctx g (permuteEdgeVar (σ * ρ))) := by
  apply denote_renamePoly (ctx g (permuteEdgeVar σ))
    (ctx g (permuteEdgeVar (σ * ρ)))
    (permuteEdgeVar ρ)
  · intro x
    by_cases hx : x < 10
    · simp [ctx_get, moveIndex, hx, permuteEdgeVar_mul]
    · simp [ctx_get, moveIndex, hx]

/-- The full sum over all vertex relabelings. -/
def orbitSum (g : GramEntries) (p : Poly) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 5), p.denote (ctx g (permuteEdgeVar σ))

theorem sum_mulRight (F : Equiv.Perm (Fin 5) → ℝ) (ρ : Equiv.Perm (Fin 5)) :
    (∑ σ : Equiv.Perm (Fin 5), F (σ * ρ)) =
      ∑ σ : Equiv.Perm (Fin 5), F σ := by
  simpa using Function.Bijective.sum_comp (Group.mulRight_bijective ρ) F

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Each additive stage multiplies the full orbit sum by its number of swaps. -/
theorem orbitSum_stagePoly (g : GramEntries) (k : Fin 4) (p : Poly) :
    orbitSum g (stagePoly k p) =
      ((k.val + 2 : Nat) : ℝ) * orbitSum g p := by
  rw [orbitSum, stagePoly]
  simp_rw [denote_mergeBalanced]
  simp only [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, stageTerm]
  simp_rw [denote_renamePoly_comp]
  rw [Finset.sum_comm]
  trans ∑ y : Fin (k.val + 2), orbitSum g p
  · apply Finset.sum_congr rfl
    intro y _
    exact sum_mulRight (fun τ => p.denote (ctx g (permuteEdgeVar τ)))
      (stageSwap k y)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [orbitSum, nsmul_eq_mul]

/-- The four additive stages multiply the orbit sum by `2 * 3 * 4 * 5 = 120`. -/
theorem orbitSum_fastSymmPoly (g : GramEntries) (p : Poly) :
    orbitSum g (fastSymmPoly p) = (120 : ℝ) * orbitSum g p := by
  simp only [fastSymmPoly]
  rw [orbitSum_stagePoly, orbitSum_stagePoly, orbitSum_stagePoly,
    orbitSum_stagePoly]
  norm_num
  ring

set_option maxRecDepth 10000 in
theorem orbitSum_eq_zero_of_fastSymmPoly_eq_zero
    (g : GramEntries) (p : Poly) (hp : fastSymmPoly p = .num 0) :
    orbitSum g p = 0 := by
  have h := orbitSum_fastSymmPoly g p
  rw [hp] at h
  have h0 : orbitSum g (.num 0) = 0 := by
    simp [orbitSum, Lean.Grind.CommRing.Poly.denote]
  rw [h0] at h
  have h' : (120 : ℝ) * orbitSum g p = 0 := h.symm
  exact (mul_eq_zero.mp h').resolve_left (by norm_num)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem denote_symmPoly (g : GramEntries) (p : Poly) :
    (symmPoly p).denote (ctx g id) =
      ∑ σ : Equiv.Perm (Fin 5),
        p.denote (ctx g (permuteEdgeVar σ)) := by
  rw [symmPoly, denote_polySum]
  let f : StageChoices → ℝ := fun c =>
    (renamePoly (permuteEdgeVar (permOfChoice c)) p).denote (ctx g id)
  change (stageChoices.map f).sum = _
  rw [(stageChoices_perm_univ_toList.map f).sum_eq,
    Finset.sum_map_toList]
  trans ∑ c : StageChoices,
      p.denote (ctx g (permuteEdgeVar (permOfChoice c)))
  · apply Finset.sum_congr rfl
    intro c _
    exact denote_renamePoly (ctx g id)
      (ctx g (permuteEdgeVar (permOfChoice c)))
      (permuteEdgeVar (permOfChoice c))
      (by
        intro x
        by_cases hx : x < 10
        · simp [ctx_get, moveIndex, hx]
        · simp [ctx_get, moveIndex, hx])
      p
  · simpa only [choiceEquiv_apply] using
      (sum_choice_comp (fun σ =>
        p.denote (ctx g (permuteEdgeVar σ))))

/-- The reflected orbit average. -/
def orbitAverage (p : Expr) (g : GramEntries) : ℝ :=
  gramOrbitAverage (fun h => eval h p) g

private theorem sum_eval_twist_eq_zero
    (p : Expr) (g : GramEntries) (hs : ∀ i j, g i j = g j i)
    (hp : symmPoly (toPoly p) = .num 0) :
    (∑ σ : Equiv.Perm (Fin 5),
      eval (fun i j => g (σ i) (σ j)) p) = 0 := by
  have hden := denote_symmPoly g (toPoly p)
  rw [hp] at hden
  simp only [Lean.Grind.CommRing.Poly.denote, Int.cast_zero] at hden
  rw [hden]
  apply Finset.sum_congr rfl
  intro σ _
  change evalVars (fun i => g (σ (edge i).1) (σ (edge i).2)) p =
    (toPoly p).denote (ctx g (permuteEdgeVar σ))
  have hv : (fun i => g (σ (edge i).1) (σ (edge i).2)) =
      (fun i => g (edge (permuteEdgeVar σ i)).1
        (edge (permuteEdgeVar σ i)).2) := by
    funext i
    exact (apply_edge_permuteEdgeVar hs σ i).symm
  rw [hv, evalVars_eq_denote]
  rfl

theorem orbitSum_toPoly_eq_eval_sum
    (p : Expr) (g : GramEntries) (hs : ∀ i j, g i j = g j i) :
    orbitSum g (toPoly p) =
      ∑ σ : Equiv.Perm (Fin 5),
        eval (fun i j => g (σ i) (σ j)) p := by
  rw [orbitSum]
  apply Finset.sum_congr rfl
  intro σ _
  change (toPoly p).denote (ctx g (permuteEdgeVar σ)) =
    evalVars (fun i => g (σ (edge i).1) (σ (edge i).2)) p
  have hv : (fun i => g (σ (edge i).1) (σ (edge i).2)) =
      (fun i => g (edge (permuteEdgeVar σ i)).1
        (edge (permuteEdgeVar σ i)).2) := by
    funext i
    exact (apply_edge_permuteEdgeVar hs σ i).symm
  rw [hv, evalVars_eq_denote]
  rfl

/-- Soundness of the four-stage orbit certificate. -/
theorem gramOrbitAverage_eq_zero_of_check
    (p : Expr) (h : checkOrbitAverageZero p = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage (fun h => eval h p) g = 0 := by
  intro g hg
  have hs : ∀ i j, g i j = g j i := hg.2
  have hp : symmPoly (toPoly p) = .num 0 := by
    apply eq_of_beq
    simpa [checkOrbitAverageZero, checkPolyOrbitAverageZero] using h
  have hsum := sum_eval_twist_eq_zero p g hs hp
  unfold gramOrbitAverage
  rw [hsum]
  norm_num

theorem orbitAverage_eq_zero_of_check
    (p : Expr) (h : checkOrbitAverageZero p = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g → orbitAverage p g = 0 := by
  intro g hg
  exact gramOrbitAverage_eq_zero_of_check p h g hg

/-- Soundness of the fast additive-stage orbit certificate. -/
theorem gramOrbitAverage_eq_zero_of_checkOrbitAverageZeroFast
    (p : Expr) (h : checkOrbitAverageZeroFast p = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage (fun h => eval h p) g = 0 := by
  intro g hg
  have hs : ∀ i j, g i j = g j i := hg.2
  have hp : fastSymmPoly (toPoly p) = .num 0 := by
    apply eq_of_beq
    simpa [checkOrbitAverageZeroFast, checkPolyOrbitAverageZeroFast] using h
  have hsum := orbitSum_eq_zero_of_fastSymmPoly_eq_zero g (toPoly p) hp
  rw [orbitSum_toPoly_eq_eval_sum p g hs] at hsum
  unfold gramOrbitAverage
  rw [hsum]
  norm_num

theorem gramOrbitAverage_eq_zero_of_checkFast
    (p : Expr) (h : checkOrbitAverageZeroFast p = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage (fun h => eval h p) g = 0 :=
  gramOrbitAverage_eq_zero_of_checkOrbitAverageZeroFast p h

theorem checkOrbitAverageZeroFast_sound
    (p : Expr) (h : checkOrbitAverageZeroFast p = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage (fun h => eval h p) g = 0 :=
  gramOrbitAverage_eq_zero_of_checkOrbitAverageZeroFast p h

theorem orbitAverage_eq_zero_of_checkFast
    (p : Expr) (h : checkOrbitAverageZeroFast p = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g → orbitAverage p g = 0 := by
  intro g hg
  exact gramOrbitAverage_eq_zero_of_checkFast p h g hg

/-! ## Tiny kernel tests -/

/-- A genuinely nontrivial orbit cancellation: two different edge variables
have the same orbit average. -/
example : checkOrbitAverageZero (.sub (.var 0) (.var 4)) = true := by
  set_option maxRecDepth 100000 in
  decide

example : checkOrbitAverageZero (.var 0) = false := by
  set_option maxRecDepth 100000 in
  decide

example : checkOrbitAverageZeroFast (.sub (.var 0) (.var 4)) = true := by
  set_option maxRecDepth 100000 in
  decide

example : checkOrbitAverageZeroFast (.var 0) = false := by
  set_option maxRecDepth 100000 in
  decide

end

end GramOrbitCheck
end FivePointMonotone.Solutions.Foundation
