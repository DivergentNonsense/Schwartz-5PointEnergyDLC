import FivePointMonotone.TaskStatements.Foundation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation
open scoped BigOperators

private theorem dot_comm (x y : Point) : dot x y = dot y x := by
  simp only [dot, mul_comm]

private theorem chord (X : Config) (h : OnSphere X) (i j : Fin 5) :
    dot (X i - X j) (X i - X j) = 2 * (1 - ip X i j) := by
  have hi := h i
  have hj := h j
  simp [dot, ip, Fin.sum_univ_succ] at hi hj ⊢
  linarith only [hi, hj]

private theorem bounds (X : Config) (h : Valid X) (i j : Fin 5) (hne : i ≠ j) :
    ip X i j ∈ physicalInterval := by
  have hi := h.1 i
  have hj := h.1 j
  have hn (x : Point) : 0 ≤ dot x x := Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)
  have hl := hn (X i + X j)
  have hc := chord X h.1 i j
  have le1 : ip X i j ≤ 1 := by linarith [hn (X i - X j)]
  refine ⟨?_, lt_of_le_of_ne le1 ?_⟩
  · simp [dot, ip, Fin.sum_univ_succ] at hi hj hl ⊢
    nlinarith only [hi, hj, hl]
  · intro he
    apply hne (h.2 ?_)
    funext k
    have zero : dot (X i - X j) (X i - X j) = 0 := by rw [hc, he]; ring
    have eq : (X i k - X j k) * (X i k - X j k) = 0 := by
      have hs := Finset.single_le_sum
        (f := fun t : Fin 3 => (X i t - X j t) * (X i t - X j t))
        (fun t _ => mul_self_nonneg _) (Finset.mem_univ k)
      change dot (X i - X j) (X i - X j) = 0 at zero
      exact le_antisymm (zero ▸ hs) (mul_self_nonneg _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).elim id id)

private theorem edges_eq : pairs =
    {((0 : Fin 5), (1 : Fin 5)), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)} := by
  decide

private theorem depth_valid (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) :
    Valid (depthConfig a b) := by
  have a0 : 0 < 1 - a^2 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp ha
    nlinarith [mul_pos (show 0 < 1-a by linarith) (show 0 < 1+a by linarith)]
  have b0 : 0 < 1 - b^2 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hb
    nlinarith [mul_pos (show 0 < 1-b by linarith) (show 0 < 1+b by linarith)]
  have sa := Real.sq_sqrt a0.le
  have sb := Real.sq_sqrt b0.le
  have pa := Real.sqrt_pos.2 a0
  have pb := Real.sqrt_pos.2 b0
  constructor
  · intro i
    fin_cases i <;> simp [depthConfig, dot, Fin.sum_univ_succ] <;> nlinarith
  · intro i j h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;> simp [depthConfig] at h0 h1 ⊢ <;> linarith

private theorem depth_energy (f : ℝ → ℝ) (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    energy f (depthConfig a b) = depthEnergy f a b := by
  have nonneg (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ 1 - x^2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  have sa := Real.sq_sqrt (nonneg a ha)
  have sb := Real.sq_sqrt (nonneg b hb)
  have double (x : ℝ) : x^2 - (1-x^2) = -1 + x^2 * 2 := by ring
  simp [energy, edges_eq, ip, dot, depthConfig, Fin.sum_univ_succ, depthEnergy]
  ring_nf
  simp only [sa, sb, double]
  ring

private theorem matrix_dot (q : Matrix (Fin 3) (Fin 3) ℝ) (hq : q.transpose * q = 1)
    (x y : Point) : dot (q.mulVec x) (q.mulVec y) = dot x y := by
  change dotProduct (q.mulVec x) (q.mulVec y) = dotProduct x y
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hq, Matrix.one_mulVec]

private def sortedPair (a b : Fin 5) : Fin 5 × Fin 5 := (min a b, max a b)

private theorem sortedPair_mem {a b : Fin 5} (h : a ≠ b) : sortedPair a b ∈ pairs := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [sortedPair, pairs, min_eq_left h.le, max_eq_right h.le, h]
  · simp [sortedPair, pairs, min_eq_right h.le, max_eq_left h.le, h]

private theorem reverse_sorted (σ : Equiv.Perm (Fin 5)) (p : Fin 5 × Fin 5)
    (hp : p ∈ pairs) :
    sortedPair (σ.symm (min (σ p.1) (σ p.2))) (σ.symm (max (σ p.1) (σ p.2))) = p := by
  have h : p.1 < p.2 := by simpa [pairs] using hp
  rcases le_total (σ p.1) (σ p.2) with hσ | hσ
  · simp [sortedPair, min_eq_left hσ, max_eq_right hσ, min_eq_left h.le, max_eq_right h.le]
  · simp [sortedPair, min_eq_right hσ, max_eq_left hσ, min_eq_right h.le, max_eq_left h.le]

private theorem congruent_valid (X Y : Config) (h : Congruent X Y) (hv : Valid X) : Valid Y := by
  obtain ⟨q,σ,hq,he⟩ := h
  constructor
  · intro i
    have ht := hv.1 (σ.symm i)
    rw [he, σ.apply_symm_apply, matrix_dot q hq] at ht
    exact ht
  · intro i j hij
    have hh := hv.2 (show X (σ.symm i) = X (σ.symm j) by simp [he, hij])
    exact σ.symm.injective hh

private theorem congruent_energy (f : ℝ → ℝ) (X Y : Config) (h : Congruent X Y) :
    energy f X = energy f Y := by
  obtain ⟨q,σ,hq,he⟩ := h
  unfold energy
  refine Finset.sum_bij'
    (fun p _ => sortedPair (σ p.1) (σ p.2))
    (fun p _ => sortedPair (σ.symm p.1) (σ.symm p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact sortedPair_mem (fun h => (show p.1 < p.2 by simpa [pairs] using hp).ne (σ.injective h))
  · intro p hp
    exact sortedPair_mem
      (fun h => (show p.1 < p.2 by simpa [pairs] using hp).ne (σ.symm.injective h))
  · intro p hp
    exact reverse_sorted σ p hp
  · intro p hp
    exact reverse_sorted σ.symm p hp
  · intro p hp
    rcases le_total (σ p.1) (σ p.2) with hs | hs
    · simp [ip, he, matrix_dot q hq, sortedPair, min_eq_left hs, max_eq_right hs]
    · simp [ip, he, matrix_dot q hq, sortedPair, min_eq_right hs, max_eq_left hs, dot_comm]

private theorem moment_one (X : Config) (h : OnSphere X) :
    moment 1 X = (15 + dot (centroidSum X) (centroidSum X)) / 2 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp [moment, edges_eq, ip, dot, centroidSum, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 ⊢
  linarith only [h0, h1, h2, h3, h4]

private theorem moment_t (n : ℕ) (h : 0 < n) :
    moment n tbp = 6 + 3 / (2 : ℝ)^n := by
  change energy (fun t => (1 + t) ^ n) (depthConfig 0 (1/2)) = _
  rw [depth_energy _ _ _ (by norm_num) (by norm_num)]
  norm_num [depthEnergy, zero_pow h.ne', div_pow]
  ring

theorem f1 : CoreIdentities where
  bounds := bounds
  squaredChord := chord
  depthValid := depth_valid
  depthEnergy_eq := depth_energy
  tbpValid := depth_valid 0 (1/2) (by norm_num) (by norm_num)
  congruentValid := congruent_valid
  congruentEnergy := congruent_energy
  momentOne := moment_one
  momentT := moment_t

end FivePointMonotone.Solutions.Foundation
