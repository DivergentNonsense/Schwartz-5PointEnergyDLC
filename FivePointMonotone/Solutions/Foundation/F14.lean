import FivePointMonotone.TaskStatements.Foundation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two proofs of the five-point contact bound. Both use the same planar coordinates.
The first sorts the arguments. The second uses only the first three harmonics.
-/

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation
open scoped Matrix Real

/-- In the plane normal to n, use u and n × u as the two coordinate axes. -/
private lemma plane_dot (n u x y : Point) (hn : n ⬝ᵥ n = 1) (hu : u ⬝ᵥ u = 1)
    (hnu : n ⬝ᵥ u = 0) (hx : n ⬝ᵥ x = 0) (hy : n ⬝ᵥ y = 0) :
    x ⬝ᵥ y = (x ⬝ᵥ u) * (y ⬝ᵥ u) + (x ⬝ᵥ n ⨯₃ u) * (y ⬝ᵥ n ⨯₃ u) := by
  have hb : n ⨯₃ u ⬝ᵥ n ⨯₃ u = 1 := by
    rw [cross_dot_cross, hn, hu, hnu, zero_mul, sub_zero, one_mul]
  have h := cross_dot_cross x (n ⨯₃ u) y (n ⨯₃ u)
  rw [hb, mul_one, dotProduct_comm (n ⨯₃ u) y] at h
  simpa only [cross_cross_eq_smul_sub_smul', hx, hy, zero_smul, sub_zero, smul_dotProduct,
    dotProduct_smul, hn, smul_eq_mul, mul_one, mul_comm] using (eq_sub_iff_add_eq.mp h).symm

/-- The four successive gaps and the gap across the cut of arg sum to one turn. -/
private lemma close_args (z : Fin 5 → ℂ) :
    ∃ i j, i ≠ j ∧ Real.cos (2 * π / 5) ≤ Real.cos ((z i).arg - (z j).arg) := by
  by_contra! h
  let θ := fun i => (z i).arg
  let σ := Tuple.sort θ
  let a := θ ∘ σ
  have ha : Monotone a := Tuple.monotone_sort θ
  have gap {d : ℝ} (hd : 0 ≤ d) (hc : Real.cos d < Real.cos (2 * π / 5)) :
      2 * π / 5 < d :=
    lt_of_not_ge fun hle => hc.not_ge
      (Real.cos_le_cos_of_nonneg_of_le_pi hd (by linarith [Real.pi_pos]) hle)
  have step (i j : Fin 5) (hij : i < j) : 2 * π / 5 < a j - a i :=
    gap (sub_nonneg.mpr (ha hij.le)) (h _ _ (σ.injective.ne hij.ne'))
  have wrap : 2 * π / 5 < 2 * π - (a 4 - a 0) := by
    apply gap
    · have hl : -π < a 0 := Complex.neg_pi_lt_arg _
      have hr : a 4 ≤ π := Complex.arg_le_pi _
      linarith
    · rw [Real.cos_two_pi_sub]
      exact h _ _ (σ.injective.ne (by decide : (4 : Fin 5) ≠ 0))
  linarith only [wrap, step 0 1 (by decide), step 1 2 (by decide),
    step 2 3 (by decide), step 3 4 (by decide)]

/-- Geometric proof by consecutive arcs. -/
private lemma nearby_arcs (X : Config) (n : Point) (hX : OnSphere X) (hn : dot n n = 1)
    (hp : ∀ i, dot n (X i) = 0) :
    ∃ i j, i ≠ j ∧ Real.cos (2 * π / 5) ≤ ip X i j := by
  let z : Fin 5 → ℂ := fun i => ⟨X i ⬝ᵥ X 0, X i ⬝ᵥ n ⨯₃ X 0⟩
  have coord (i j) : ip X i j = (z i).re * (z j).re + (z i).im * (z j).im :=
    plane_dot n (X 0) (X i) (X j) hn (hX 0) (hp 0) (hp i) (hp j)
  have hz (i) : ‖z i‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← coord i i, show ip X i i = 1 from hX i,
      Real.sqrt_one]
  have hnz (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  obtain ⟨i, j, hij, h⟩ := close_args z
  refine ⟨i, j, hij, ?_⟩
  rw [coord]
  simpa only [Real.cos_sub, Complex.cos_arg (hnz i), Complex.cos_arg (hnz j),
    Complex.sin_arg, hz, div_one] using h

private lemma threshold :
    3 / 10 < Real.cos (2 * π / 5) ∧
    4 * Real.cos (2 * π / 5)^2 + 2 * Real.cos (2 * π / 5) - 1 = 0 := by
  have hs : (11 : ℝ) / 5 < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have he : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [mul_div_assoc, Real.cos_two_mul, Real.cos_pi_div_five]
    linarith
  rw [he]
  constructor <;> linarith

/-- A planar Gram matrix sums to the squared norm of the sum of its vectors. -/
private lemma gram_sum (a b : Fin 5 → ℝ) {t : Fin 5 → Fin 5 → ℝ}
    (h : ∀ i j, t i j = a i * a j + b i * b j) :
    0 ≤ ∑ i, ∑ j, t i j := by
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The second and third harmonics are the real and imaginary parts of z² and z³. -/
private lemma harmonics (a b : Fin 5 → ℝ) (t : Fin 5 → Fin 5 → ℝ)
    (ht : ∀ i j, t i j = a i * a j + b i * b j) (hd : ∀ i, t i i = 1) :
    0 ≤ ∑ i, ∑ j, (2 * t i j ^ 2 - 1) ∧
    0 ≤ ∑ i, ∑ j, (4 * t i j ^ 3 - 3 * t i j) := by
  have unit (i j) : (a i ^ 2 + b i ^ 2) * (a j ^ 2 + b j ^ 2) = 1 := by
    simp only [sq, ← ht, hd, one_mul]
  constructor
  · refine gram_sum (fun i => a i ^ 2 - b i ^ 2) (fun i => 2 * a i * b i) ?_
    intro i j
    rw [ht]
    linear_combination unit i j
  · refine gram_sum (fun i => a i ^ 3 - 3 * a i * b i ^ 2)
      (fun i => 3 * a i ^ 2 * b i - b i ^ 3) ?_
    intro i j
    rw [ht]
    linear_combination 3 * (a i * a j + b i * b j) * unit i j

private lemma saturated {f g : Fin 5 → Fin 5 → ℝ} (hle : ∀ i j, f i j ≤ g i j)
    (h : ∑ i, ∑ j, g i j ≤ ∑ i, ∑ j, f i j) : ∀ i j, f i j = g i j := by
  have rows (i) : ∑ j, f i j ≤ ∑ j, g i j := Finset.sum_le_sum fun j _ => hle i j
  have he := (Finset.sum_le_sum fun i _ => rows i).antisymm h
  intro i j
  have hi := (Finset.sum_eq_sum_iff_of_le fun k _ => rows k).mp he i (Finset.mem_univ _)
  exact (Finset.sum_eq_sum_iff_of_le fun k _ => hle i k).mp hi j (Finset.mem_univ _)

/-- The constant Chebyshev coefficient is exactly one fifth of the diagonal value. -/
private lemma contact (a b : Fin 5 → ℝ) (t : Fin 5 → Fin 5 → ℝ)
    (ht : ∀ i j, t i j = a i * a j + b i * b j) (hd : ∀ i, t i i = 1)
    (c : ℝ) (hc : 0 < c) (hq : 4 * c ^ 2 + 2 * c - 1 = 0) :
    ∃ i j, i ≠ j ∧ c ≤ t i j := by
  let R := fun x : ℝ => (2*c + 3) + (4*c + 6)*x +
    (4*c + 4)*(2*x^2 - 1) + 2*(4*x^3 - 3*x)
  have factor (x) : R x = 2 * (x - c) * (2*x + 2*c + 1)^2 := by
    dsimp [R]
    linear_combination (2*x + 2*c + 1) * hq
  have diag : R 1 = 5 * (2*c + 3) := by dsimp [R]; ring
  have h₁ := gram_sum a b ht
  obtain ⟨h₂, h₃⟩ := harmonics a b t ht hd
  have lower : 25 * (2*c + 3) ≤ ∑ i, ∑ j, R (t i j) := by
    simp only [R, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith only [mul_nonneg (show 0 ≤ 4*c + 6 by positivity) h₁,
      mul_nonneg (show 0 ≤ 4*c + 4 by positivity) h₂, h₃]
  by_contra! small
  let D := fun i j : Fin 5 => if i = j then 5 * (2*c + 3) else 0
  have upper (i j) : R (t i j) ≤ D i j := by
    by_cases hij : i = j
    · simp [D, hij, hd, diag]
    · rw [factor, show D i j = 0 from ite_eq_right hij]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (small i j hij).le))
        (sq_nonneg _)
  have total : ∑ i, ∑ j, D i j = 25 * (2*c + 3) := by
    simp [D]
    ring
  have tight := saturated upper (total.le.trans lower)
  -- Every off-diagonal entry would have to be the double root, contradicting h₁.
  have table (i j) : t i j = (if i = j then 1 + (c + 1/2) else 0) - (c + 1/2) := by
    by_cases hij : i = j
    · simp [hij, hd]
    · have he := tight i j
      rw [factor, show D i j = 0 from ite_eq_right hij] at he
      have hz := (mul_eq_zero.mp he).resolve_left (by linarith [small i j hij])
      rw [ite_eq_right hij]
      linarith [sq_eq_zero_iff.mp hz]
  simp only [table, Finset.sum_sub_distrib] at h₁
  simp at h₁
  linarith

private lemma nearby_cubic (X : Config) (n : Point) (hX : OnSphere X) (hn : dot n n = 1)
    (hp : ∀ i, dot n (X i) = 0) :
    ∃ i j, i ≠ j ∧ Real.cos (2 * π / 5) ≤ ip X i j := by
  exact contact (fun i => X i ⬝ᵥ X 0) (fun i => X i ⬝ᵥ n ⨯₃ X 0) (ip X)
    (fun i j => plane_dot n (X 0) (X i) (X j) hn (hX 0) (hp 0) (hp i) (hp j))
    hX _ (by linarith [threshold.1]) threshold.2

private lemma of_nearby
    (close : ∀ (X : Config) (n : Point), OnSphere X → dot n n = 1 →
      (∀ i, dot n (X i) = 0) → ∃ i j, i ≠ j ∧ Real.cos (2 * π / 5) ≤ ip X i j) :
    GreatCircleContact where
  nearby X n hX := close X n hX.1
  excludes X hX hbound := by
    rintro ⟨n, hn, hp⟩
    obtain ⟨i, j, hij, h⟩ := close X n hX.1 hn hp
    exact (hbound i j hij).not_ge (threshold.1.le.trans h)

/-- F-14 by ordering the five points around the circle. -/
theorem f14 : GreatCircleContact := of_nearby nearby_arcs

/-- F-14 by the cubic Delsarte bound, without choosing arguments. -/
theorem f14_delsarte : GreatCircleContact := of_nearby nearby_cubic

end FivePointMonotone.Solutions.Foundation
