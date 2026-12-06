import FivePointMonotone.TaskStatements.Riesz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone.Riesz

noncomputable section

/-! ### Rational enclosures of real powers

The endpoint table `Tasks/Data/riesz_endpoints.json` stores, for a rational base `n / m` and a
rational exponent `k / l`, two adjacent numerators over `S = 2⁵²`. Raising to the `l`-th power
turns each enclosure into one exact comparison of natural numbers, checked by `decide`. -/

private theorem rpow_pow_eq {β : ℝ} (hβ : 0 ≤ β) {k l : ℕ} (hl : l ≠ 0) :
    (β ^ ((k : ℝ) / l)) ^ l = β ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ, div_mul_cancel₀ _ (by exact_mod_cast hl),
    Real.rpow_natCast]

private theorem rpow_lower {L S n m k l : ℕ} (hl : l ≠ 0) (hS : 0 < S) (hm : 0 < m)
    (h : L ^ l * m ^ k ≤ n ^ k * S ^ l) :
    (L : ℝ) / S ≤ ((n : ℝ) / m) ^ ((k : ℝ) / l) := by
  have hβ : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hβ _) hl, rpow_pow_eq hβ hl,
    div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem rpow_upper {U S n m k l : ℕ} (hl : l ≠ 0) (hS : 0 < S) (hm : 0 < m)
    (h : n ^ k * S ^ l ≤ U ^ l * m ^ k) :
    ((n : ℝ) / m) ^ ((k : ℝ) / l) ≤ (U : ℝ) / S := by
  have hβ : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hβ _) (by positivity) hl, rpow_pow_eq hβ hl,
    div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem two_neg_rpow (x : ℝ) : (2 : ℝ) ^ (-x) = (1 / 2 : ℝ) ^ x := by
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div]

/-! ### The optimal depth and the optimal square energy -/

private theorem rootResidual_anti {p a b : ℝ} (hp : 0 < p + 1) (hab : a < b) (hb : b < 1) :
    rootResidual p b < rootResidual p a := by
  have h1 : (1 - b) ^ (p + 1) < (1 - a) ^ (p + 1) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hp
  have h2 : 0 < 2 + (2 : ℝ) ^ (-p) := by positivity
  simp only [rootResidual, Real.rpow_eq_pow]
  nlinarith [mul_lt_mul_of_pos_left hab h2]

/-- Strict monotonicity of the residual locates every root between two trial depths. -/
private theorem bracket {p a lo hi : ℝ} (hp : 0 < p + 1) (ha1 : a < 1) (hlo1 : lo < 1)
    (hroot : rootResidual p a = 0) (hpos : 0 < rootResidual p lo)
    (hneg : rootResidual p hi < 0) : lo < a ∧ a < hi := by
  refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · rcases h.lt_or_eq with h | h
    · linarith [rootResidual_anti hp h hlo1]
    · rw [h] at hroot
      linarith
  · rcases h.lt_or_eq with h | h
    · linarith [rootResidual_anti hp h ha1]
    · rw [← h] at hroot
      linarith

/-- At a root of the depth equation the square energy is `2 (1 + a)^(1 - p) / a`. -/
private theorem squareEnergy_root {p a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hroot : rootResidual p a = 0) : squareEnergy p a = 2 * (1 + a) ^ (1 - p) / a := by
  have hx : 0 < 1 + a := by linarith
  have hy : 0 < 1 - a := by linarith
  have hsq : (2 * (1 - a ^ 2)) ^ (-p) = (2 : ℝ) ^ (-p) * (1 - a) ^ (-p) * (1 + a) ^ (-p) := by
    rw [show 2 * (1 - a ^ 2) = 2 * (1 - a) * (1 + a) by ring,
      Real.mul_rpow (mul_nonneg zero_le_two hy.le) hx.le, Real.mul_rpow zero_le_two hy.le]
  have hcross : (1 - a * a) ^ (-p) = (1 - a) ^ (-p) * (1 + a) ^ (-p) := by
    rw [show 1 - a * a = (1 - a) * (1 + a) by ring, Real.mul_rpow hy.le hx.le]
  have hB : (1 - a) ^ (-p) * (1 - a) ^ (p + 1) = 1 - a := by
    rw [← Real.rpow_add hy, show -p + (p + 1) = 1 by ring, Real.rpow_one]
  have hA : (1 + a) ^ (1 - p) = (1 + a) * (1 + a) ^ (-p) := by
    rw [show 1 - p = 1 + -p by ring, Real.rpow_add hx, Real.rpow_one]
  have hr : (1 - a) ^ (p + 1) = (2 + (2 : ℝ) ^ (-p)) * a := by
    simp only [rootResidual, Real.rpow_eq_pow] at hroot
    linarith
  simp only [squareEnergy, planarEnergy, latitudeTerm, Real.rpow_eq_pow]
  rw [hsq, hcross, hA, eq_div_iff ha0.ne']
  linear_combination (-2 * (1 + a) ^ (-p) * (1 - a) ^ (-p)) * hr + (2 * (1 + a) ^ (-p)) * hB

private theorem squareForm_anti {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hab : a < b) :
    2 * (1 + b) ^ (1 - p) / b < 2 * (1 + a) ^ (1 - p) / a := by
  have hb : 0 < b := ha.trans hab
  have h1 : (1 + b) ^ (1 - p) < (1 + a) ^ (1 - p) :=
    Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
  have hpos : 0 < (1 + b) ^ (1 - p) := Real.rpow_pos_of_pos (by linarith) _
  rw [div_lt_div_iff₀ hb ha]
  nlinarith [mul_lt_mul_of_pos_left hab hpos, mul_lt_mul_of_pos_right h1 hb]

/-! ### Exact integer comparisons for the endpoint table -/

section Certificates

set_option exponentiation.threshold 1024

private theorem c1_half_lo : 24471885173763 ^ 21 * 2 ^ 158 ≤ 1 ^ 158 * 4503599627370496 ^ 21 := by
  decide
private theorem c1_half_hi : 1 ^ 158 * 4503599627370496 ^ 21 ≤ 24471885173764 ^ 21 * 2 ^ 158 := by
  decide
private theorem c1_twothirds_hi :
    2 ^ 158 * 4503599627370496 ^ 21 ≤ 213148697235599 ^ 21 * 3 ^ 158 := by
  decide
private theorem c1_root_lo :
    1256322364539014 ^ 21 * 20000000 ^ 179 ≤ 17217963 ^ 179 * 4503599627370496 ^ 21 := by
  decide
private theorem c1_root_hi :
    86089813 ^ 179 * 4503599627370496 ^ 21 ≤ 1256322115760420 ^ 21 * 100000000 ^ 179 := by
  decide
private theorem c1_shift_hi :
    113910187 ^ 137 * 4503599627370496 ^ 21 ≤ 10533268955757713 ^ 21 * 100000000 ^ 137 := by
  decide

private theorem c2_half_lo : 24462036622814 ^ 82 * 2 ^ 617 ≤ 1 ^ 617 * 4503599627370496 ^ 82 := by
  decide
private theorem c2_half_hi : 1 ^ 617 * 4503599627370496 ^ 82 ≤ 24462036622815 ^ 82 * 2 ^ 617 := by
  decide
private theorem c2_twothirds_lo :
    213098514781735 ^ 82 * 3 ^ 617 ≤ 2 ^ 617 * 4503599627370496 ^ 82 := by
  decide
private theorem c2_root_lo :
    1256275538351727 ^ 82 * 100000000 ^ 699 ≤ 86090317 ^ 699 * 4503599627370496 ^ 82 := by
  decide
private theorem c2_root_hi :
    21522579 ^ 699 * 4503599627370496 ^ 82 ≤ 1256275413959313 ^ 82 * 25000000 ^ 699 := by
  decide
private theorem c2_shift_lo :
    10533761561650462 ^ 82 * 100000000 ^ 535 ≤ 113909683 ^ 535 * 4503599627370496 ^ 82 := by
  decide

end Certificates

/-! ### The two endpoints -/

private theorem endpoint_low (a : ℝ) (ha : OptimalDepth (158 / 21) a) :
    1 / 100000 < squareEnergy (158 / 21) a - bipyramidEnergy (158 / 21) := by
  obtain ⟨ha0, ha1, hroot⟩ := ha
  have hT0 : (24471885173763 : ℝ) / 4503599627370496 ≤ (2 : ℝ) ^ (-(158 / 21 : ℝ)) := by
    rw [two_neg_rpow]
    exact_mod_cast rpow_lower (n := 1) (m := 2) (k := 158) (l := 21) (by norm_num) (by norm_num)
      (by norm_num) c1_half_lo
  have hT1 : (2 : ℝ) ^ (-(158 / 21 : ℝ)) ≤ 24471885173764 / 4503599627370496 := by
    rw [two_neg_rpow]
    exact_mod_cast rpow_upper (n := 1) (m := 2) (k := 158) (l := 21) (by norm_num) (by norm_num)
      (by norm_num) c1_half_hi
  have hU1 : (2 / 3 : ℝ) ^ (158 / 21 : ℝ) ≤ 213148697235599 / 4503599627370496 := by
    exact_mod_cast rpow_upper (n := 2) (m := 3) (k := 158) (l := 21) (by norm_num) (by norm_num)
      (by norm_num) c1_twothirds_hi
  have hR0 : (1256322364539014 : ℝ) / 4503599627370496 ≤
      (1 - 13910185 / 100000000 : ℝ) ^ ((158 / 21 : ℝ) + 1) := by
    rw [show (1 - 13910185 / 100000000 : ℝ) = 17217963 / 20000000 by norm_num,
      show (158 / 21 : ℝ) + 1 = 179 / 21 by norm_num]
    exact_mod_cast rpow_lower (n := 17217963) (m := 20000000) (k := 179) (l := 21) (by norm_num)
      (by norm_num) (by norm_num) c1_root_lo
  have hR1 : (1 - 13910187 / 100000000 : ℝ) ^ ((158 / 21 : ℝ) + 1) ≤
      1256322115760420 / 4503599627370496 := by
    rw [show (1 - 13910187 / 100000000 : ℝ) = 86089813 / 100000000 by norm_num,
      show (158 / 21 : ℝ) + 1 = 179 / 21 by norm_num]
    exact_mod_cast rpow_upper (n := 86089813) (m := 100000000) (k := 179) (l := 21) (by norm_num)
      (by norm_num) (by norm_num) c1_root_hi
  have hX1 : (1 + 13910187 / 100000000 : ℝ) ^ ((137 : ℝ) / 21) ≤
      10533268955757713 / 4503599627370496 := by
    rw [show (1 + 13910187 / 100000000 : ℝ) = 113910187 / 100000000 by norm_num]
    exact_mod_cast rpow_upper (n := 113910187) (m := 100000000) (k := 137) (l := 21)
      (by norm_num) (by norm_num) (by norm_num) c1_shift_hi
  have hpos : 0 < rootResidual (158 / 21) (13910185 / 100000000) := by
    simp only [rootResidual, Real.rpow_eq_pow]
    nlinarith
  have hneg : rootResidual (158 / 21) (13910187 / 100000000) < 0 := by
    simp only [rootResidual, Real.rpow_eq_pow]
    nlinarith
  obtain ⟨-, hahi⟩ := bracket (by norm_num) (by linarith) (by norm_num) hroot hpos hneg
  have hC := squareForm_anti (p := 158 / 21) (by norm_num) ha0 hahi
  have hX : (4503599627370496 : ℝ) / 10533268955757713 ≤
      (1 + 13910187 / 100000000 : ℝ) ^ (1 - 158 / 21 : ℝ) := by
    rw [show (1 - 158 / 21 : ℝ) = -((137 : ℝ) / 21) by norm_num, Real.rpow_neg (by norm_num),
      show (4503599627370496 : ℝ) / 10533268955757713 =
        (10533268955757713 / 4503599627370496)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) hX1
  rw [squareEnergy_root ha0 (by linarith) hroot]
  simp only [bipyramidEnergy, Real.rpow_eq_pow]
  have hX' : 2 * ((4503599627370496 : ℝ) / 10533268955757713) / (13910187 / 100000000) ≤
      2 * (1 + 13910187 / 100000000 : ℝ) ^ (1 - 158 / 21 : ℝ) / (13910187 / 100000000) := by
    gcongr
  linarith

private theorem endpoint_high (a : ℝ) (ha : OptimalDepth (617 / 82) a) :
    squareEnergy (617 / 82) a - bipyramidEnergy (617 / 82) < -1 / 60000 := by
  obtain ⟨ha0, ha1, hroot⟩ := ha
  have hT0 : (24462036622814 : ℝ) / 4503599627370496 ≤ (2 : ℝ) ^ (-(617 / 82 : ℝ)) := by
    rw [two_neg_rpow]
    exact_mod_cast rpow_lower (n := 1) (m := 2) (k := 617) (l := 82) (by norm_num) (by norm_num)
      (by norm_num) c2_half_lo
  have hT1 : (2 : ℝ) ^ (-(617 / 82 : ℝ)) ≤ 24462036622815 / 4503599627370496 := by
    rw [two_neg_rpow]
    exact_mod_cast rpow_upper (n := 1) (m := 2) (k := 617) (l := 82) (by norm_num) (by norm_num)
      (by norm_num) c2_half_hi
  have hU0 : (213098514781735 : ℝ) / 4503599627370496 ≤ (2 / 3 : ℝ) ^ (617 / 82 : ℝ) := by
    exact_mod_cast rpow_lower (n := 2) (m := 3) (k := 617) (l := 82) (by norm_num) (by norm_num)
      (by norm_num) c2_twothirds_lo
  have hR0 : (1256275538351727 : ℝ) / 4503599627370496 ≤
      (1 - 13909683 / 100000000 : ℝ) ^ ((617 / 82 : ℝ) + 1) := by
    rw [show (1 - 13909683 / 100000000 : ℝ) = 86090317 / 100000000 by norm_num,
      show (617 / 82 : ℝ) + 1 = 699 / 82 by norm_num]
    exact_mod_cast rpow_lower (n := 86090317) (m := 100000000) (k := 699) (l := 82) (by norm_num)
      (by norm_num) (by norm_num) c2_root_lo
  have hR1 : (1 - 13909684 / 100000000 : ℝ) ^ ((617 / 82 : ℝ) + 1) ≤
      1256275413959313 / 4503599627370496 := by
    rw [show (1 - 13909684 / 100000000 : ℝ) = 21522579 / 25000000 by norm_num,
      show (617 / 82 : ℝ) + 1 = 699 / 82 by norm_num]
    exact_mod_cast rpow_upper (n := 21522579) (m := 25000000) (k := 699) (l := 82) (by norm_num)
      (by norm_num) (by norm_num) c2_root_hi
  have hX0 : (10533761561650462 : ℝ) / 4503599627370496 ≤
      (1 + 13909683 / 100000000 : ℝ) ^ ((535 : ℝ) / 82) := by
    rw [show (1 + 13909683 / 100000000 : ℝ) = 113909683 / 100000000 by norm_num]
    exact_mod_cast rpow_lower (n := 113909683) (m := 100000000) (k := 535) (l := 82)
      (by norm_num) (by norm_num) (by norm_num) c2_shift_lo
  have hpos : 0 < rootResidual (617 / 82) (13909683 / 100000000) := by
    simp only [rootResidual, Real.rpow_eq_pow]
    nlinarith
  have hneg : rootResidual (617 / 82) (13909684 / 100000000) < 0 := by
    simp only [rootResidual, Real.rpow_eq_pow]
    nlinarith
  obtain ⟨halo, -⟩ := bracket (by norm_num) (by linarith) (by norm_num) hroot hpos hneg
  have hC := squareForm_anti (p := 617 / 82) (by norm_num) (by norm_num) halo
  have hX : (1 + 13909683 / 100000000 : ℝ) ^ (1 - 617 / 82 : ℝ) ≤
      (4503599627370496 : ℝ) / 10533761561650462 := by
    rw [show (1 - 617 / 82 : ℝ) = -((535 : ℝ) / 82) by norm_num, Real.rpow_neg (by norm_num),
      show (4503599627370496 : ℝ) / 10533761561650462 =
        (10533761561650462 / 4503599627370496)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hX0
  rw [squareEnergy_root ha0 (by linarith) hroot]
  simp only [bipyramidEnergy, Real.rpow_eq_pow]
  have hX' : 2 * (1 + 13909683 / 100000000 : ℝ) ^ (1 - 617 / 82 : ℝ) / (13909683 / 100000000) ≤
      2 * ((4503599627370496 : ℝ) / 10533761561650462) / (13909683 / 100000000) := by
    gcongr
  linarith

/-- RZ-16. The certified signs of the square-minus-bipyramid energy gap at the two
phase-transition endpoints `158/21` and `617/82`. -/
theorem rz16 : PhaseEndpointSigns := ⟨endpoint_low, endpoint_high⟩

end

end FivePointMonotone.Solutions.Riesz
