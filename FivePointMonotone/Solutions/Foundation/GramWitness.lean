import FivePointMonotone.Solutions.Foundation.GramOrbitCheck
import FivePointMonotone.Solutions.Foundation.GramMomentBridge
import Mathlib.Tactic

namespace FivePointMonotone.Solutions.Foundation.GramWitness
open FivePointMonotone.Foundation GramOrbitCheck
open scoped BigOperators

abbrev Vec := List (Nat × Int)
inductive Row
  | scalar (weight : Int) (factors : List Bool) (v : Vec)
  | cross (weight : Int) (factors : List Bool) (v : Vec)
  | minor (weight : Int) (rows cols : Fin 4 ↪ Fin 5) (monomial : List (Fin 10))

def Row.good : Row → Bool
  | .scalar w .. | .cross w .. => decide (0 ≤ w)
  | .minor .. => true

private def idx : Fin 5 → Fin 5 → Fin 10 :=
  ![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]]
private def entry (i j : Fin 5) : Expr := if i=j then .num 1 else .var (idx i j)
private def edgeAt : Fin 10 → GramEdge :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

private def esum (l : List Expr) : Expr := l.foldr Expr.add (.num 0)
private def eprod (l : List Expr) : Expr := l.foldr Expr.mul (.num 1)
private def fsum {n : Nat} (f : Fin n → Expr) : Expr := esum ((List.finRange n).map f)
private def basis : List Expr := [.num 1] ++ (List.finRange 10).map Expr.var ++
  (List.finRange 10).flatMap fun e => ((List.finRange 10).filter (e ≤ ·)).map fun f => .mul (.var e) (.var f)
private def scalarP (v : Vec) : Expr := esum (v.map fun (i,c) => .mul (.num c) (basis[i]?.getD (.num 0)))
private def crossP (v : Vec) (e : Fin 10) : Expr :=
  scalarP ((v.filterMap fun (i,c) => if i/11 = e.val then some (i%11,c) else none))
private def fac (fs : List Bool) : Expr := eprod (fs.map fun b =>
  if b then .add (.num 1) (.var 0) else .sub (.num 1) (.var 0))
private def crossDot (e h : GramEdge) : Expr := .sub (.mul (entry e.1 h.1) (entry e.2 h.2))
  (.mul (entry e.1 h.2) (entry e.2 h.1))
private def det : (n : Nat) → (Fin n → Fin n → Expr) → Expr
  | 0, _ => .num 1
  | n+1, a => fsum fun j => .mul (.mul (.pow (.num (-1)) j.val) (a 0 j))
      (det n (fun i k => a i.succ (j.succAbove k)))
private def raw : Row → Expr
  | .scalar _ fs v => .mul (fac fs) (.pow (scalarP v) 2)
  | .cross _ fs v => .mul (fac fs) (fsum fun e => fsum fun h =>
      .mul (.mul (crossP v e) (crossP v h)) (crossDot (edgeAt e) (edgeAt h)))
  | .minor _ r c m => .mul (eprod (m.map Expr.var)) (det 4 fun i j => entry (r i) (c j))
def Row.weight : Row → Int
  | .scalar w .. | .cross w .. | .minor w .. => w
/-- Denominator-free polynomial of a single certificate row before scaling by its integer weight. -/
abbrev rowPoly (r : Row) := raw r
def rigid : Expr := .add (.pow (fsum fun j : Fin 5 => entry 0 j) 2)
  (.pow (.mul (entry 0 1) (.sub (entry 0 2) (entry 1 2))) 2)
def momentDiff (n : Nat) : Expr := .sub (fsum fun e : Fin 10 => .pow (.mul (.num 2) (.add (.num 1) (.var e))) n)
  (.num ((0:Int)^n + 3*1^n + 6*2^n))

def defect (n D eps : Nat) (rows : List Row) : Expr := .sub
  (.add (.mul (.num eps) rigid) (esum (rows.map fun r => .mul (.num r.weight) (raw r))))
  (.mul (.num D) (momentDiff n))

private noncomputable def term (D : Nat) : Row → GramSOSTerm
  | .scalar w fs v => .scalar ((w:ℚ)/D) (fs.map fun b => ((0,1),b)) (fun g => eval g (scalarP v))
  | .cross w fs v => .cross ((w:ℚ)/D) (fs.map fun b => ((0,1),b)) (fun g e => eval g (crossP v (idx e.1 e.2)))
  | .minor w r c m => .minor ((w:ℚ)/D) r c (fun g => eval g (eprod (m.map Expr.var)))

private theorem en (g : GramEntries) (k : Int) : eval g (.num k) = k := rfl
private theorem ea (g : GramEntries) (x y : Expr) : eval g (.add x y) = eval g x + eval g y := rfl
private theorem es (g : GramEntries) (x y : Expr) : eval g (.sub x y) = eval g x - eval g y := rfl
private theorem em (g : GramEntries) (x y : Expr) : eval g (.mul x y) = eval g x * eval g y := rfl
private theorem ep (g : GramEntries) (x : Expr) (n : Nat) : eval g (.pow x n) = eval g x ^ n := rfl

private theorem eval_entry (g : GramEntries) (hg : UnitDiagonalSymmetric g) (i j) : eval g (entry i j) = g i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hg.1 _).symm | exact hg.2 _ _
private theorem eval_var (g : GramEntries) (i : Fin 10) : eval g (.var i) = g (edgeAt i).1 (edgeAt i).2 := by fin_cases i <;> rfl
private theorem eval_esum (g : GramEntries) (l : List Expr) : eval g (esum l) = (l.map (eval g)).sum := by
  induction l with
  | nil => simp [en,ea,es,em,ep, esum]
  | cons a l ih => change eval g a + eval g (esum l) = _; simp [ih]
private theorem eval_fsum {n : Nat} (g : GramEntries) (f : Fin n → Expr) : eval g (fsum f) = ∑ i, eval g (f i) := by
  rw [fsum,eval_esum,List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl
private theorem eval_fac (g : GramEntries) (fs : List Bool) : eval g (fac fs) = gramWeight (fs.map fun b => ((0,1),b)) g := by
  induction fs with
  | nil => simp [en,ea,es,em,ep,fac,eprod,gramWeight]
  | cons a fs ih => cases a <;> change _ * eval g (fac fs) = _ <;> rw [ih] <;> simp only [gramWeight,List.map_cons,List.prod_cons] <;> congr 1 <;> change _ = _ <;> first | rfl | exact sub_eq_add_neg _ _
private theorem eval_det (g : GramEntries) (n : Nat) (a : Fin n → Fin n → Expr) :
    eval g (det n a) = (Matrix.of fun i j => eval g (a i j)).det := by
  induction n with
  | zero => simp [det,en,ea,es,em,ep]
  | succ n ih =>
    rw [det,eval_fsum, Matrix.det_succ_row_zero]; apply Finset.sum_congr rfl; intro j _
    simp only [en,ea,es,em,ep, ih, Matrix.of_apply, Int.cast_neg, Int.cast_one]; rfl

private theorem sum_pairs (f : GramEdge → ℝ) : (∑ i : Fin 10, f (edgeAt i)) = ∑ e ∈ pairs, f e := by
  have he : pairs = {((0:Fin 5),1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} := by decide
  rw [he]; simp [Fin.sum_univ_succ,edgeAt]

private theorem eval_raw (g : GramEntries) (hg : UnitDiagonalSymmetric g) (D : Nat) (hD : 0<D) (r : Row) :
    (r.weight : ℝ)*eval g (raw r) = (D:ℝ)*(term D r).eval g := by
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  cases r with
  | scalar w fs v => simp [raw, term, Row.weight, GramSOSTerm.eval, em, ep, eval_fac, Rat.cast_div]; field_simp
  | minor w r c m =>
    simp only [raw,term,Row.weight,GramSOSTerm.eval,en,ea,es,em,ep,eval_det,eval_entry _ hg,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    field_simp
  | cross w fs v =>
    have hi (i : Fin 10) : idx (edgeAt i).1 (edgeAt i).2 = i := by fin_cases i <;> rfl
    simp only [term,raw,Row.weight,GramSOSTerm.eval,en,ea,es,em,ep, eval_fac, Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    rw [←sum_pairs]; simp_rw [←sum_pairs]; simp only [hi,eval_fsum,en,ea,es,em,ep,crossDot,gramCrossDot,eval_entry _ hg]
    field_simp

private theorem eval_rigid (g : GramEntries) (hg : UnitDiagonalSymmetric g) : eval g rigid = rigiditySquares g := by
  simp [rigid,en,ea,es,em,ep,eval_fsum,eval_entry _ hg,rigiditySquares]

private theorem eval_diff (n : Nat) (g : GramEntries) : eval g (momentDiff n) =
    gramEnergy (fun q => q^n) g - ((0:ℝ)^n + 3*1^n + 6*2^n) := by
  simp only [momentDiff,en,ea,es,em,ep,eval_fsum,eval_var,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_one,Int.cast_zero]
  congr 1
  all_goals exact sum_pairs _

private theorem eval_terms (g : GramEntries) (hg : UnitDiagonalSymmetric g) (D : Nat) (hD : 0<D) (rs : List Row) :
    eval g (esum (rs.map fun r => .mul (.num r.weight) (raw r))) =
      (D:ℝ) * ((rs.map (term D)).map (GramSOSTerm.eval g)).sum := by
  induction rs with
  | nil => simp [esum,en,ea,es,em,ep]
  | cons r rs ih => change (r.weight:ℝ)*eval g (raw r) + eval g (esum _) = _
                    rw [eval_raw g hg D hD,ih]; simp [mul_add]

/-- Interpret the integer polynomial as a rational Gram certificate after clearing its one denominator. -/
theorem moment_of_zero (n D eps : Nat) (rows : List Row) (hD : 0<D) (heps : 256*eps=D)
    (hw : rows.all Row.good = true)
    (hz : ∀ g, UnitDiagonalSymmetric g → gramOrbitAverage (fun h => eval h (defect n D eps rows)) g = 0) : MomentBound n := by
  apply gramMoment_of_defect n (rows.map (term D)) D hD
  · intro t ht; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have h := List.all_eq_true.mp hw r hr
    cases r with
    | scalar w fs v => change 0 ≤ (w:ℚ)/D; exact div_nonneg (by exact_mod_cast (of_decide_eq_true h : 0≤w)) (by positivity)
    | cross w fs v => change 0 ≤ (w:ℚ)/D; exact div_nonneg (by exact_mod_cast (of_decide_eq_true h : 0≤w)) (by positivity)
    | minor w r c m => trivial
  · intro g hg
    refine Eq.trans ?_ (hz g hg)
    unfold gramOrbitAverage; apply congrArg (fun s : ℝ => s / 120); apply Finset.sum_congr rfl; intro σ _
    let h : GramEntries := fun i j => g (σ i) (σ j)
    have hh : UnitDiagonalSymmetric h := ⟨fun i => hg.1 _,fun i j => hg.2 _ _⟩
    change _ = eval h (defect n D eps rows)
    simp only [defect,en,ea,es,em,ep,eval_rigid _ hh,eval_terms _ hh D hD,eval_diff,Int.cast_natCast]
    have h' : (256:ℝ)*eps = D := by exact_mod_cast heps
    linear_combination -(rigiditySquares h)/256 * h'

end FivePointMonotone.Solutions.Foundation.GramWitness

namespace FivePointMonotone.Solutions.Foundation.GramWitness
open FivePointMonotone.Foundation GramOrbitCheck

/-- Linear coefficient of one cross-product basis vector. -/
abbrev component := crossP
/-- One row of the matrix of cross-product inner products applied to the vector. -/
def matrixBand (v : Vec) (i : Fin 10) : Expr := fsum fun j : Fin 10 =>
  .mul (component v j) (crossDot (edgeAt i) (edgeAt j))
abbrev matrixFactor := fac
abbrev matrixCore (v : Vec) : Expr := fsum fun i : Fin 10 =>
  .mul (component v i) (matrixBand v i)

theorem eval_cross_factored (g : GramEntries) (w : Int) (fs : List Bool) (v : Vec) :
    eval g (rowPoly (.cross w fs v)) = eval g (.mul (matrixFactor fs) (matrixCore v)) := by
  simp only [rowPoly, raw, matrixCore, matrixBand, component, matrixFactor, em, eval_fsum,
    Finset.mul_sum, mul_assoc]

end FivePointMonotone.Solutions.Foundation.GramWitness
