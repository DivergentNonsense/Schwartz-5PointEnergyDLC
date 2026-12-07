import FivePointMonotone.Solutions.Foundation.F5.Squares
import FivePointMonotone.Solutions.Foundation.F5.Data

namespace FivePointMonotone.Solutions.Foundation.ContactSOS

def es : List Letter :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def linear : List Word := [] :: es.map fun e => [e]

def quadratic : List Word := linear ++ es.flatMap fun a =>
  (es.filter fun b => letterNo a ≤ letterNo b).map fun b => [a,b]

def basis (k : ℕ) : List (V × Word) :=
  if k < 2 then quadratic.map fun w => (0,w)
  else (List.finRange 5).flatMap fun v => linear.map fun w => (v,w)

def rows (d : Data) (k : ℕ) := (d.drop 1).filter fun l => l.head? == some (k : ℤ)

def columns (d : Data) (k : ℕ) : Block :=
  ((basis k).zipIdx.filterMap fun (vw,i) =>
    let z := (rows d k).map fun l => l[i+1]?.getD 0
    if z.all (· == 0) then none else some ⟨vw.1,vw.2,z⟩)

def block (d : Data) (k : ℕ) : Poly :=
  let p := square (rows d k).length (columns d k)
  if k%2 = 0 then p else weighted p

def dets (d : Data) : Poly :=
  let c := d.head?.getD []
  ([(0,0),(2,2),(0,1),(0,2),(2,3)] : List Letter).zipIdx.flatMap fun (ij,k) =>
    times (c[k]?.getD 0) [] (minor ij.1 ij.2)

def proofPoly (d : Data) : Poly :=
  dets d ++ block d 0 ++ block d 1 ++ block d 2 ++ block d 3

/-- Coefficients of 64 times a degree-four minorant, in the inner
product. The last two minorants agree with the power at all TBP edges. -/
def weights (n : ℕ) : List ℤ :=
  match n with
  | 2 => [64,128,64,0,0]
  | 3 => [64,192,192,64,0]
  | 4 => [64,256,384,256,64]
  | 5 => [64,320,624,560,192]
  | _ => [64,384,896,944,368]

def edgePoly (n : ℕ) (e : Letter) : Poly :=
  (weights n).zipIdx.map fun (a,k) => (List.replicate k e,a)

def goalPoly (n : ℕ) : Poly :=
  times 15625000000 [] (([], -(384+3*2^(6-n))) :: es.flatMap (edgePoly n))

def residual (n : ℕ) (d : Data) : Poly := goalPoly n ++ times (-1) [] (proofPoly d)


noncomputable section

theorem block_nonneg {X : Config} (hx : OnSphere X) (hu : 3/16 ≤ ip X 0 1)
    (d : Data) (k : ℕ) : 0 ≤ eval X (block d k) := by
  unfold block
  dsimp only
  split
  · exact square_nonneg hx _ _
  · rw [eval_weighted]
    exact mul_nonneg (by linarith) (square_nonneg hx _ _)

theorem proof_nonneg {X : Config} (hx : OnSphere X) (hu : 3/16 ≤ ip X 0 1)
    (d : Data) : 0 ≤ eval X (proofPoly d) := by
  have h : eval X (dets d) = 0 := by
    rw [dets]
    dsimp only
    rw [eval_flat]
    simp [eval_times,eval_minor hx]
  simp only [proofPoly,eval_append,h]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg le_rfl
    (block_nonneg hx hu d _)) (block_nonneg hx hu d _)) (block_nonneg hx hu d _))
    (block_nonneg hx hu d _)

def low (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 2 => 64 * (1+x)^2
  | 3 => 64 * (1+x)^3
  | 4 => 64 * (1+x)^4
  | 5 => 64 * ((1+x)^5 - (1+x)*x^2*(x+1/2)^2)
  | _ => 64 * ((1+x)^6 - (1+x)*x^2*(x+1/2)^2*(4+x))

lemma low_le {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ 6) {x : ℝ} (hx : -1 ≤ x) :
    low n x ≤ 64 * (1+x)^n := by
  have h : 0 ≤ (1+x)*x^2*(x+1/2)^2 :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
  have h' := mul_nonneg h (show 0 ≤ 4+x by linarith)
  interval_cases n <;> norm_num [low] <;> linarith

set_option maxHeartbeats 900000 in
lemma edge_low (X : Config) {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ 6) (e : Letter) :
    eval X (edgePoly n e) = low n (ip X e.1 e.2) := by
  interval_cases n <;>
    norm_num [edgePoly,weights,List.zipIdx,List.replicate_succ,low] <;> ring

open Finset in
lemma goal_le {X : Config} (hx : Valid X) {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ 6) :
    eval X (goalPoly n) ≤ 1000000000000 * (moment n X - moment n tbp) := by
  have per : eval X (es.flatMap (edgePoly n)) ≤ 64 * moment n X := by
    rw [eval_flat,moment,mul_sum,show pairs = es.toFinset by decide]
    rw [List.sum_toFinset _ (show es.Nodup by decide)]
    apply List.sum_le_sum
    intro i hi
    rw [edge_low X hn hm]
    have he : i ∈ pairs := by
      rw [show pairs = es.toFinset by decide]
      exact List.mem_toFinset.mpr hi
    exact low_le hn hm (f1.bounds X hx i.1 i.2 (Finset.mem_filter.mp he).2.ne).1
  have tbpBound : ((384 + 3 * 2 ^ (6-n) : ℤ) : ℝ) = 64 * moment n tbp := by
    rw [f1.momentT n (by omega)]
    interval_cases n <;> norm_num
  rw [goalPoly,eval_times,eval_cons,value_nil,Int.cast_neg,tbpBound]
  norm_num
  linarith

open scoped Classical in
def Positive (p : Poly) : Prop :=
  ∀ X : Config, OnSphere X → 0 < orbit X (fun Y => eval Y p)

open scoped Classical in
theorem strict_of_check {n : ℕ} {d : Data} (hn : 2 ≤ n) (hm : n ≤ 6)
    (h : Positive (residual n d)) {X : Config} (hx : Valid X) (hu : 3/16 ≤ ip X 0 1) :
    moment n tbp < moment n X := by
  have hs := h X hx.1
  by_contra! hle
  apply hs.not_ge
  refine Finset.sum_nonpos fun p _ => ?_
  let Y := X ∘ p.val
  have hy : Valid Y := ⟨fun i => hx.1 _,hx.2.comp p.val.injective⟩
  have hpair : 3/16 ≤ ip Y 0 1 := by
    change 3/16 ≤ ip X (p.val 0) (p.val 1)
    have hp : (p.val 0 = 0 ∧ p.val 1 = 1) ∨ (p.val 0 = 1 ∧ p.val 1 = 0) := p.property
    rcases hp with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    · exact hu
    · simpa [ip,dot,mul_comm] using hu
  have hc : Congruent Y X := ⟨1,p.val,by simp,fun _ => (Matrix.one_mulVec _).symm⟩
  have heq : moment n Y = moment n X := f1.congruentEnergy (fun t => (1+t)^n) Y X hc
  change eval Y (residual n d) ≤ 0
  rw [residual,eval_append,eval_times,value_nil]
  norm_num
  linarith only [goal_le hy hn hm,heq,hle,proof_nonneg hy.1 hpair d]

end
end FivePointMonotone.Solutions.Foundation.ContactSOS
