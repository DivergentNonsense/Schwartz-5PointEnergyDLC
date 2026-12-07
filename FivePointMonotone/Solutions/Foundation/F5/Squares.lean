import FivePointMonotone.Solutions.Foundation.F5.Orbit
import Mathlib.LinearAlgebra.Matrix.Rank

namespace FivePointMonotone.Solutions.Foundation.ContactSOS

def times (c : ℤ) (m : Word) (p : Poly) : Poly :=
  p.map fun t => (m ++ t.1,c*t.2)

def minors : (n : ℕ) → (Fin n → V) → (Fin n → V) → Poly
  | 0, _, _ => [([],1)]
  | n+1, a, b => (List.finRange (n+1)).flatMap fun j =>
      times ((-1)^j.val) (gram (a 0) (b j))
        (minors n (a ∘ Fin.succ) (b ∘ j.succAbove))

def minor (i j : V) := minors 4 i.succAbove j.succAbove

/-- A column denotes a point times a Gram monomial. The entries of its
coefficient list belong to different squares of the same block. -/
structure Column where
  v : V
  w : Word
  z : List ℤ
  deriving Inhabited

abbrev Block := List Column

def inner : ℕ → List ℤ → List ℤ → ℤ
  | 0, _, _ => 0
  | _+1, [], _ | _+1, _, [] => 0
  | n+1, x::xs, y::ys => x*y + inner n xs ys

def part (n : ℕ) (a : Column) (b : Block) : Poly :=
  b.map fun t => (gram a.v t.v ++ a.w ++ t.w, inner n a.z t.z)

def square (n : ℕ) (b : Block) : Poly := b.flatMap fun a => part n a b

def weighted (p : Poly) := times 16 [(0,1)] p ++ times (-3) [] p

noncomputable section

theorem eval_times (X : Config) (c : ℤ) (m : Word) (p : Poly) :
    eval X (times c m p) = c * value X m * eval X p := by
  induction p with
  | nil => simp [times]
  | cons t p ih =>
    rw [show times c m (t::p) = (m++t.1,c*t.2)::times c m p from rfl]
    simp only [eval_cons,ih,Int.cast_mul,value_append]
    ring

theorem eval_flat {α : Type} (X : Config) (u : List α) (f : α → Poly) :
    eval X (u.flatMap f) = (u.map fun a => eval X (f a)).sum := by
  induction u <;> simp_all

open Finset in
theorem eval_minors {X : Config} (h : OnSphere X) (n : ℕ) (a b : Fin n → V) :
    eval X (minors n a b) = Matrix.det (Matrix.of fun i j => ip X (a i) (b j)) := by
  induction n with
  | zero => simp [minors]
  | succ n ih =>
    rw [minors,eval_flat,Matrix.det_succ_row_zero]
    simp only [eval_times,Int.cast_pow,Int.cast_neg,Int.cast_one,value_gram h,ih,
      Matrix.of_apply]
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    rfl

theorem eval_minor {X : Config} (h : OnSphere X) (i j : V) : eval X (minor i j) = 0 := by
  rw [minor,eval_minors h]
  let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun r k => X (i.succAbove r) k
  let B : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun k r => X (j.succAbove r) k
  change (A * B).det = 0
  by_contra hn
  have hk := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hn] at hk
  norm_num at hk

theorem eval_weighted (X : Config) (p : Poly) :
    eval X (weighted p) = (16*ip X 0 1-3)*eval X p := by
  simp only [weighted,eval_append,eval_times,value_cons,value_nil,Int.cast_ofNat,
    Int.cast_neg]
  ring

def coeff (a : Column) (i : ℕ) : ℝ := (a.z[i]?.getD 0 : ℤ)

lemma inner_sum (n : ℕ) (x y : List ℤ) :
    (inner n x y : ℝ) =
      ∑ i ∈ Finset.range n, ((x[i]?.getD 0 : ℤ) : ℝ) * ((y[i]?.getD 0 : ℤ) : ℝ) := by
  induction n generalizing x y with
  | zero => simp [inner]
  | succ n ih =>
    cases x <;> cases y <;> simp [inner,Finset.sum_range_succ',ih,add_comm]

def component (X : Config) (a : Column) (i : ℕ) (k : Fin 3) :=
  coeff a i * value X a.w * X a.v k

open Finset in
lemma eval_part {X : Config} (h : OnSphere X) (n : ℕ) (a : Column) (b : Block) :
    eval X (part n a b) =
      ∑ i ∈ range n, ∑ k, component X a i k * (b.map fun t => component X t i k).sum := by
  induction b with
  | nil => simp [part]
  | cons t b ih =>
    rw [show part n a (t::b) =
      (gram a.v t.v ++ a.w ++ t.w,inner n a.z t.z)::part n a b from rfl]
    simp only [eval_cons,ih,value_append,value_gram h,inner_sum,List.map_cons,List.sum_cons,
      mul_add,sum_add_distrib]
    congr 1
    simp only [component,coeff,ip,dot,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring

open Finset in
theorem square_nonneg {X : Config} (h : OnSphere X) (n : ℕ) (b : Block) :
    0 ≤ eval X (square n b) := by
  have eq (l : Block) : eval X (l.flatMap fun a => part n a b) =
      ∑ i ∈ range n, ∑ k, (l.map fun a => component X a i k).sum *
        (b.map fun a => component X a i k).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,eval_append,eval_part h,ih,List.map_cons,List.sum_cons,
        add_mul,sum_add_distrib]
  rw [square,eq]
  exact sum_nonneg fun i _ => sum_nonneg fun k _ => mul_self_nonneg _

end
end FivePointMonotone.Solutions.Foundation.ContactSOS
