import FivePointMonotone.TaskStatements.Geometry
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry
open scoped BigOperators

noncomputable section

/-- Coordinates of a kernel relation `∑ i, w i • X i = 0`. -/
private theorem kernel_coord (X : Config) (w : Weights) (h : weightedSum X w = 0) (p : Fin 3) :
    w 0 * X 0 p + w 1 * X 1 p + w 2 * X 2 p + w 3 * X 3 p + w 4 * X 4 p = 0 := by
  have h' := congrFun h p
  simp only [weightedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
    Pi.zero_apply] at h'
  exact h'

/-- The `3 × 3` determinant with the three chosen points as columns. -/
private theorem tripleDet_eq (X : Config) (i j k : Vertex) :
    tripleDet X i j k =
      X i 0 * X j 1 * X k 2 - X i 0 * X k 1 * X j 2 - X j 0 * X i 1 * X k 2 +
        X j 0 * X k 1 * X i 2 + X k 0 * X i 1 * X j 2 - X k 0 * X j 1 * X i 2 := by
  unfold tripleDet
  refine (Matrix.det_fin_three _).trans ?_
  simp

private theorem plucker_pos {f : ℝ → ℝ} {X : Config} (data : StressData f X)
    (hmono : StrictMono (galeRatio data)) {i j : Vertex} (hij : i < j) :
    0 < plucker data i j := by
  have h := hmono hij
  simp only [galeRatio] at h
  rw [div_lt_div_iff₀ (data.thetaPos i) (data.thetaPos j)] at h
  simp only [plucker]
  linarith

private theorem plucker_gram_kernel {f : ℝ → ℝ} {X : Config} (data : StressData f X)
    (i j : Vertex) : (∑ k, ip X i k * plucker data k j) = 0 := by
  have hθ := kernel_coord X data.θ data.thetaKernel
  have hξ := kernel_coord X data.ξ data.xiKernel
  simp only [ip, dot, plucker, Fin.sum_univ_five, Fin.sum_univ_three]
  linear_combination (data.ξ j * X i 0) * hθ 0 + (data.ξ j * X i 1) * hθ 1 +
    (data.ξ j * X i 2) * hθ 2 - (data.θ j * X i 0) * hξ 0 - (data.θ j * X i 1) * hξ 1 -
    (data.θ j * X i 2) * hξ 2

private theorem plucker_row_sum {f : ℝ → ℝ} {X : Config} (data : StressData f X) (i : Vertex) :
    (∑ j, plucker data i j) = -data.ξ i := by
  have hθ := data.thetaSum
  have hξ := data.xiSum
  simp only [plucker, Fin.sum_univ_five] at hθ hξ ⊢
  linear_combination data.θ i * hξ - data.ξ i * hθ

/-- If the first three points span, the Plücker coordinate `P₃₄` cannot vanish. Otherwise
`ξ₃ θ - θ₃ ξ` lies in the kernel and vanishes on the last two coordinates, hence everywhere;
summing then gives `ξ₃ = 0`, and positivity of `θ₃` forces `ξ = 0`. -/
private theorem plucker_three_four_ne {f : ℝ → ℝ} {X : Config} (data : StressData f X)
    (hD : tripleDet X 0 1 2 ≠ 0) : data.θ 3 * data.ξ 4 - data.ξ 3 * data.θ 4 ≠ 0 := by
  intro hP
  have hθ := kernel_coord X data.θ data.thetaKernel
  have hξ := kernel_coord X data.ξ data.xiKernel
  have hw : Matrix.mulVec (fun p q : Fin 3 => (![X 0, X 1, X 2] q) p)
      ![data.ξ 3 * data.θ 0 - data.θ 3 * data.ξ 0, data.ξ 3 * data.θ 1 - data.θ 3 * data.ξ 1,
        data.ξ 3 * data.θ 2 - data.θ 3 * data.ξ 2] = 0 := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply]
    linear_combination data.ξ 3 * hθ p - data.θ 3 * hξ p + X 4 p * hP
  have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hD hw
  have e0 := congrFun hw0 0
  have e1 := congrFun hw0 1
  have e2 := congrFun hw0 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at e0 e1 e2
  have hθs := data.thetaSum
  have hξs := data.xiSum
  simp only [Fin.sum_univ_five] at hθs hξs
  have hθ3 := (data.thetaPos 3).ne'
  have h3 : data.ξ 3 = 0 := by
    linear_combination e0 + e1 + e2 - hP - data.ξ 3 * hθs + data.θ 3 * hξs
  have m0 : data.θ 3 * data.ξ 0 = 0 := by linear_combination -e0 + data.θ 0 * h3
  have m1 : data.θ 3 * data.ξ 1 = 0 := by linear_combination -e1 + data.θ 1 * h3
  have m2 : data.θ 3 * data.ξ 2 = 0 := by linear_combination -e2 + data.θ 2 * h3
  have m4 : data.θ 3 * data.ξ 4 = 0 := by linear_combination hP + data.θ 4 * h3
  have h0 := (mul_eq_zero.mp m0).resolve_left hθ3
  have h1 := (mul_eq_zero.mp m1).resolve_left hθ3
  have h2 := (mul_eq_zero.mp m2).resolve_left hθ3
  have h4 := (mul_eq_zero.mp m4).resolve_left hθ3
  apply data.xiNonzero
  funext c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem remaining_table :
    remaining 0 1 2 = [3, 4] ∧ remaining 0 1 3 = [2, 4] ∧ remaining 0 1 4 = [2, 3] ∧
      remaining 0 2 3 = [1, 4] ∧ remaining 0 2 4 = [1, 3] ∧ remaining 0 3 4 = [1, 2] ∧
      remaining 1 2 3 = [0, 4] ∧ remaining 1 2 4 = [0, 3] ∧ remaining 1 3 4 = [0, 2] ∧
      remaining 2 3 4 = [0, 1] := by
  decide

private theorem val_three : ((3 : Vertex) : ℕ) = 3 := rfl

private theorem val_four : ((4 : Vertex) : ℕ) = 4 := rfl

private theorem increasing_triples : ∀ i j k : Vertex, i < j → j < k →
    (i, j, k) ∈ ([(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3),
      (1, 2, 4), (1, 3, 4), (2, 3, 4)] : List (Vertex × Vertex × Vertex)) := by
  decide

/-- Solving the two kernel relations for the last two points expresses every maximal minor
through `det (X₀, X₁, X₂)`, which yields the complementary identity with
`s = -det (X₀, X₁, X₂) / P₃₄`. -/
private theorem complementary_minors {f : ℝ → ℝ} {X : Config} (data : StressData f X)
    (hD : tripleDet X 0 1 2 ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ i j k, i < j → j < k →
      tripleDet X i j k =
        s * (-1 : ℝ)^(i.val+j.val+k.val) *
          plucker data ((remaining i j k).getD 0 0) ((remaining i j k).getD 1 0) := by
  have hP := plucker_three_four_ne data hD
  have hθ := kernel_coord X data.θ data.thetaKernel
  have hξ := kernel_coord X data.ξ data.xiKernel
  have h3 : ∀ p, X 3 p = -((data.θ 0 * data.ξ 4 - data.ξ 0 * data.θ 4) * X 0 p +
      (data.θ 1 * data.ξ 4 - data.ξ 1 * data.θ 4) * X 1 p +
      (data.θ 2 * data.ξ 4 - data.ξ 2 * data.θ 4) * X 2 p) /
      (data.θ 3 * data.ξ 4 - data.ξ 3 * data.θ 4) := by
    intro p
    rw [eq_div_iff hP]
    linear_combination data.ξ 4 * hθ p - data.θ 4 * hξ p
  have h4 : ∀ p, X 4 p = ((data.θ 0 * data.ξ 3 - data.ξ 0 * data.θ 3) * X 0 p +
      (data.θ 1 * data.ξ 3 - data.ξ 1 * data.θ 3) * X 1 p +
      (data.θ 2 * data.ξ 3 - data.ξ 2 * data.θ 3) * X 2 p) /
      (data.θ 3 * data.ξ 4 - data.ξ 3 * data.θ 4) := by
    intro p
    rw [eq_div_iff hP]
    linear_combination -data.ξ 3 * hθ p + data.θ 3 * hξ p
  refine ⟨-tripleDet X 0 1 2 / (data.θ 3 * data.ξ 4 - data.ξ 3 * data.θ 4),
    div_ne_zero (neg_ne_zero.mpr hD) hP, ?_⟩
  obtain ⟨r012, r013, r014, r023, r024, r034, r123, r124, r134, r234⟩ := remaining_table
  intro i j k hij hjk
  have hmem := increasing_triples i j k hij hjk
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · simp only [r012, List.getD_cons_zero, List.getD_cons_succ, plucker, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    field_simp
    ring
  all_goals
    simp only [r013, r014, r023, r024, r034, r123, r124, r134, r234, List.getD_cons_zero,
      List.getD_cons_succ, plucker, Fin.val_zero, Fin.val_one, Fin.val_two, val_three,
      val_four]
    rw [tripleDet_eq, tripleDet_eq]
    simp only [h3, h4]
    generalize hd : data.θ 3 * data.ξ 4 - data.ξ 3 * data.θ 4 = d at hP ⊢
    field_simp
    subst hd
    ring

/-- G-21. Positive Plücker coordinates, the Gram-kernel and row-sum relations, and the
complementary determinant identity. -/
theorem g21 : GaleCofactorIdentities where
  positive _ _ data hmono _ _ hij := plucker_pos data hmono hij
  gramKernel _ _ data i j := plucker_gram_kernel data i j
  xiFromP _ _ data i := plucker_row_sum data i
  complementary _ _ data hD := complementary_minors data hD

end

end FivePointMonotone.Solutions.Geometry
