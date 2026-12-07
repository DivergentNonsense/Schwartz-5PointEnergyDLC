import FivePointMonotone.Solutions.Foundation.F2

namespace FivePointMonotone.Solutions.Foundation.ContactSOS

abbrev V := Fin 5
abbrev Letter := V × V
abbrev Word := List Letter
abbrev Term := Word × ℤ
abbrev Poly := List Term

def order (i j : V) : Letter := (min i j,max i j)

def gram (i j : V) : Word := if i = j then [] else [order i j]

/-- The group preserving the distinguished edge as an unordered pair. -/
def group01 : Subgroup (Equiv.Perm V) where
  carrier := {p | (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0)}
  one_mem' := .inl ⟨rfl,rfl⟩
  mul_mem' := by
    rintro a b (⟨a0,a1⟩|⟨a0,a1⟩) (⟨b0,b1⟩|⟨b0,b1⟩) <;>
      simp [Equiv.Perm.mul_apply,a0,a1,b0,b1]
  inv_mem' := by
    rintro a (⟨a0,a1⟩|⟨a0,a1⟩) <;>
      simp [Equiv.Perm.inv_def,Equiv.symm_apply_eq,a0,a1]

def pick (n : ℕ) : Equiv.Perm V :=
  let a := if n % 2 = 0 then 0 else 1
  let b := if n / 2 % 2 = 0 then 3 else 4
  let c := (⟨2 + n / 4 % 3, by omega⟩ : V)
  Equiv.swap (0 : V) a * Equiv.swap (2 : V) c * Equiv.swap (3 : V) b

theorem pick_mem (n : ℕ) : pick n ∈ group01 := by
  have h : ∀ i : Fin 12, pick i.val 0 = 0 ∧ pick i.val 1 = 1 ∨
      pick i.val 0 = 1 ∧ pick i.val 1 = 0 := by decide
  have eq : pick n = pick (n%12) := by
    have h₀ : n % 12 % 2 = n % 2 := by omega
    have h₁ : n % 12 / 2 % 2 = n / 2 % 2 := by omega
    have h₂ : n % 12 / 4 % 3 = n / 4 % 3 := by omega
    simp only [pick,h₀,h₁,h₂]
  rw [eq]
  exact h ⟨n%12,by omega⟩

def letterNo (e : Letter) : ℕ :=
  e.1.val * (9-e.1.val) / 2 + e.2.val - e.1.val - 1

def code (m : Word) := m.foldl (fun k e => 11*k + (1+letterNo e)) 0

def renameWord (p : V → V) (m : Word) : Word :=
  (m.map fun e => order (p e.1) (p e.2)).insertionSort (fun a b => letterNo a ≤ letterNo b)

/- These four-bit hints just select relabellings. Their correctness is
irrelevant: even an arbitrary table preserves the sum over the group. -/
def address (m : Word) : ℕ := (m.map (fun e => 5^letterNo e)).sum % 20743

private def suggestions : ℕ := Id.run do
  let mut table : ℕ := 0
  let es := (List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (i < ·)).map fun j => (i,j)
  let mut words : List Word := [[]]
  for _ in [:4] do
    words := words.flatMap fun w =>
      (es.filter fun e => (w.head?.map letterNo).getD 10 ≥ letterNo e).map fun e => e::w
    for w in words do
      let best := (List.range 12).foldl (fun b i =>
        let k := code (renameWord (pick i) w)
        if k < b.1 then (k,i) else b) (20000,0)
      table := table ||| (best.2 <<< (4*address w))
  return table

open Lean in
elab "orbit_hints%" : term => return toExpr suggestions

def hints : ℕ := orbit_hints%

def canonical (m : Word) : Word :=
  renameWord (pick ((hints >>> (4*address m)) &&& 15)) m

def joinTerm (a : Term) : Poly → Poly
  | [] => [a]
  | b::p => if a.1 == b.1 then (a.1,a.2+b.2)::p else a::b::p

/-- The key determines only the bucket. The final comparison is on
actual monomials, so there is no injectivity or degree side condition. -/
def buckets : ℕ → List (ℕ × Term) → Poly
  | 0, xs => (xs.map Prod.snd).foldr joinTerm []
  | _+1, [] => []
  | n+1, x::xs =>
    let p := (x::xs).partition fun u => u.1.testBit n
    buckets n p.1 ++ buckets n p.2

def reduce (p : Poly) : Poly :=
  buckets 14 (p.map fun t => (code t.1,t))

def collect (p : Poly) : Poly :=
  (reduce (p.map fun t => (canonical t.1,t.2))).filter fun t => t.2 != 0

def margin (p : Poly) : ℤ :=
  (p.map fun t => if t.1.isEmpty then t.2 else -|t.2|).sum

noncomputable section
open Finset
open scoped Classical

def value (X : Config) (m : Word) : ℝ := (m.map fun e => ip X e.1 e.2).prod

def eval (X : Config) (p : Poly) : ℝ := (p.map fun t => (t.2 : ℝ) * value X t.1).sum

@[simp] theorem value_nil (X : Config) : value X [] = 1 := rfl
@[simp] theorem value_cons (X : Config) (e : Letter) (w : Word) :
    value X (e::w) = ip X e.1 e.2 * value X w := by simp [value]
@[simp] theorem value_append (X : Config) (w v : Word) :
    value X (w ++ v) = value X w * value X v := by simp [value]
@[simp] theorem eval_nil (X : Config) : eval X [] = 0 := rfl
@[simp] theorem eval_cons (X : Config) (t : Term) (p : Poly) :
    eval X (t::p) = t.2 * value X t.1 + eval X p := by simp [eval]
@[simp] theorem eval_append (X : Config) (p q : Poly) :
    eval X (p ++ q) = eval X p + eval X q := by simp [eval]

theorem ip_order (X : Config) (i j : V) : ip X (order i j).1 (order i j).2 = ip X i j := by
  rcases le_total i j with h | h
  · simp [order,min_eq_left h,max_eq_right h]
  · simp [order,min_eq_right h,max_eq_left h,ip,dot,mul_comm]

theorem value_gram {X : Config} (hx : OnSphere X) (i j : V) :
    value X (gram i j) = ip X i j := by
  by_cases e : i = j
  · subst j
    simp [gram,ip,hx i]
  · simp [gram,e,ip_order]

theorem value_rename (X : Config) (p : V → V) (w : Word) :
    value X (renameWord p w) = value (X ∘ p) w := by
  unfold value renameWord
  rw [((List.perm_insertionSort _ _).map _).prod_eq,List.map_map]
  simp only [Function.comp_def,ip_order]
  rfl

def orbit (X : Config) (f : Config → ℝ) : ℝ := ∑ p : group01, f (X ∘ p.val)

theorem orbit_canonical (X : Config) (w : Word) :
    orbit X (fun Y => value Y (canonical w)) = orbit X (fun Y => value Y w) := by
  let q : group01 := ⟨pick ((hints >>> (4*address w)) &&& 15),pick_mem _⟩
  unfold orbit canonical
  simp only [value_rename]
  exact Fintype.sum_equiv (Equiv.mulRight q) _ _ (fun _ => rfl)

theorem eval_join (X : Config) (a : Term) (p : Poly) :
    eval X (joinTerm a p) = eval X (a::p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    simp only [joinTerm]
    split
    · rename_i e
      simp only [eval_cons,beq_iff_eq.mp e,Int.cast_add]
      ring
    · rfl

theorem eval_collect (X : Config) (p : Poly) :
    orbit X (fun Y => eval Y (collect p)) = orbit X (fun Y => eval Y p) := by
  have fold (Y : Config) (a : Poly) : eval Y (a.foldr joinTerm []) = eval Y a := by
    induction a with
    | nil => rfl
    | cons t a ih => rw [List.foldr_cons,eval_join,eval_cons,ih,eval_cons]
  have filt (Y : Config) (a : Poly) : eval Y (a.filter fun t => t.2 != 0) = eval Y a := by
    induction a with
    | nil => rfl
    | cons t a ih =>
      by_cases h : t.2 = 0 <;> simp [h,ih]
  have buck (Y : Config) (n : ℕ) (a : List (ℕ × Term)) :
      eval Y (buckets n a) = eval Y (a.map Prod.snd) := by
    induction n generalizing a with
    | zero => exact fold Y _
    | succ n ih =>
      cases a with
      | nil => rfl
      | cons x xs =>
        rw [buckets]
        rw [eval_append,ih,ih,← eval_append,← List.map_append,List.partition_eq_filter_filter]
        exact (((List.filter_append_perm (fun u : ℕ × Term => u.1.testBit n)
          (x::xs)).map Prod.snd).map (fun t => (t.2 : ℝ) * value Y t.1)).sum_eq
  have sort (Y : Config) (a : Poly) : eval Y (reduce a) = eval Y a := by
    rw [reduce,buck]
    simp [Function.comp_def]
  unfold collect orbit
  simp only [filt,sort]
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [List.map_cons,eval_cons,sum_add_distrib,← mul_sum,ih]
    rw [show (∑ q : group01, value (X ∘ q.val) (canonical t.1)) =
          ∑ q : group01, value (X ∘ q.val) t.1 from orbit_canonical X t.1]

theorem eval_ge {X : Config} (hx : OnSphere X) (p : Poly) :
    (margin p : ℝ) ≤ eval X p := by
  have bound (i j : V) : |ip X i j| ≤ 1 := by
    have h (a : ℝ) : 0 ≤ dot (X i) (X i) + a^2 * dot (X j) (X j) - 2*a*ip X i j := by
      simp only [ip,dot,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact sum_nonneg fun k _ => by nlinarith [sq_nonneg (X i k-a*X j k)]
    rw [abs_le]
    constructor <;> linarith [h 1,h (-1),hx i,hx j]
  have unit (w : Word) : |value X w| ≤ 1 := by
    induction w with
    | nil => simp
    | cons e w ih =>
      rw [value_cons,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans (bound _ _)
  induction p with
  | nil => simp [margin]
  | cons t p ih =>
    rw [eval_cons]
    change (((if t.1.isEmpty then t.2 else -|t.2|) + margin p : ℤ) : ℝ) ≤ _
    rw [Int.cast_add]
    refine add_le_add ?_ ih
    split
    · rename_i h
      simp [List.isEmpty_iff.mp h]
    · rw [Int.cast_neg,Int.cast_abs]
      exact (neg_le_neg (show |(t.2:ℝ) * value X t.1| ≤ |(t.2:ℝ)| by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (unit _))).trans (neg_abs_le _)

end
end FivePointMonotone.Solutions.Foundation.ContactSOS
