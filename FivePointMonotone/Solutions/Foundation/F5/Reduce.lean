import FivePointMonotone.Solutions.Foundation.F5.Certificate

namespace FivePointMonotone.Solutions.Foundation.ContactSOS

open scoped Classical

/-- Process a prefix, replacing it by any polynomial that the kernel
identifies with its collected form. No bound on the remaining length. -/
theorem step {p s : Poly} {i : ℕ} (k : ℕ) (t : Poly)
    (eq : collect (s ++ (p.drop i).take k) = t)
    (next : Positive (t ++ p.drop (i+k))) : Positive (s ++ p.drop i) := by
  intro X hx
  have h := next X hx
  have he : s ++ p.drop i = (s ++ (p.drop i).take k) ++ p.drop (i+k) := by
    rw [List.append_assoc,← List.drop_drop,List.take_append_drop]
  rw [he]
  rw [← eq] at h
  unfold orbit at h ⊢
  simp only [eval_append,Finset.sum_add_distrib] at h ⊢
  have e := eval_collect X (s ++ (p.drop i).take k)
  unfold orbit at e
  simp only [eval_append,Finset.sum_add_distrib] at e
  rwa [e] at h

theorem finish {p : Poly} (e : 0 < margin (collect p)) : Positive p := by
  intro X hx
  rw [← eval_collect]
  exact Finset.sum_pos (fun q _ => lt_of_lt_of_le (by exact_mod_cast e)
    (eval_ge (X := X ∘ q.val) (fun i => hx _) _)) Finset.univ_nonempty

def chunkSize : ℕ := 1536

private def dataFor : ℕ → Data
  | 2 => cert2
  | 3 => cert3
  | 4 => cert4
  | 5 => cert5
  | _ => cert6

private def propose (n k : ℕ) : Poly := Id.run do
  let p := residual n (dataFor n)
  let mut s : Poly := []
  for i in [:k] do
    s := collect (s ++ (p.drop (i*chunkSize)).take chunkSize)
  return s

/- This elaborator supplies candidate coefficients, never a proof.
Every call to 'step' still requires the exact polynomial equality. -/
open Lean in
elab "partial_sum% " n:num k:num : term => return toExpr (propose n.getNat k.getNat)

end FivePointMonotone.Solutions.Foundation.ContactSOS
