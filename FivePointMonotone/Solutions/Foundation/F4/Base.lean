import FivePointMonotone.Solutions.Foundation.F11
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Foundation.F4Proof

open FivePointMonotone FivePointMonotone.Foundation Finset
open scoped BigOperators Matrix

noncomputable section

def q5DenomNat : ℕ := nat_lit 1045413310086376641050609118750145296887004920935210871342172301203127872820640932103333882140745975278230444816354611995053371014678312921345504692912092264332550706586008310952805583004669362345134850160243325258973764215462872545491531140399500568317729883345548800
def q5DenomInt : ℤ := (q5DenomNat : ℤ)
def q5EpsInt : ℤ := (Int.ofNat (nat_lit 4083645742524908754103941870117755065964862972403167466180360551574718253205628641028647977112288965930587675063885203105677230526087159849005877706687860407549026197601594964659396808611989696660683008438450489292866266466651845880826293517185549094991132356818550))

def mkQ5Weight (n : ℤ) : ℚ := (n : ℚ) / (q5DenomNat : ℚ)

def invQ5Denom : ℝ := (q5DenomNat : ℝ)⁻¹

def q5RealW (n : ℤ) : ℝ := (n : ℝ) * invQ5Denom

lemma cast_mkQ5Weight (n : ℤ) : (mkQ5Weight n : ℝ) = q5RealW n := by
  unfold mkQ5Weight q5RealW invQ5Denom
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]

lemma q5RealW_def (n : ℤ) : q5RealW n = (n : ℝ) * invQ5Denom := rfl

lemma q5Denom_mul_inv : (q5DenomInt : ℝ) * invQ5Denom = 1 := by
  have hDne : (q5DenomNat : ℝ) ≠ 0 := by exact_mod_cast (by decide : q5DenomNat ≠ 0)
  unfold q5DenomInt invQ5Denom
  rw [Int.cast_natCast, mul_inv_cancel₀ hDne]

lemma q5Eps_eq : ((1 / 256 : ℚ) : ℝ) = (q5EpsInt : ℝ) * invQ5Denom := by
  have hz : q5EpsInt * 256 = q5DenomInt := by decide
  have h256 : (q5EpsInt : ℝ) * 256 = (q5DenomInt : ℝ) := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using congrArg (Int.cast (R := ℝ)) hz
  push_cast
  calc (1 / 256 : ℝ) = (1 / 256 : ℝ) * ((q5DenomInt : ℝ) * invQ5Denom) := by rw [q5Denom_mul_inv, mul_one]
    _ = (1 / 256 : ℝ) * (((q5EpsInt : ℝ) * 256) * invQ5Denom) := by rw [← h256]
    _ = (q5EpsInt : ℝ) * invQ5Denom := by ring

attribute [irreducible] invQ5Denom q5RealW

lemma gramWeight_nil (h : GramEntries) : gramWeight [] h = 1 := rfl

lemma gramWeight_pos (h : GramEntries) :
    gramWeight [((0, 1), true)] h = 1 + h 0 1 := by
  simp [gramWeight]

lemma gramWeight_neg (h : GramEntries) :
    gramWeight [((0, 1), false)] h = 1 + -h 0 1 := by
  simp [gramWeight]

def edgePair : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

def edgeEmb : Fin 10 ↪ Fin 5 × Fin 5 :=
  ⟨edgePair, by intro a b; fin_cases a <;> fin_cases b <;> simp [edgePair]⟩

lemma pairs_eq_map : pairs = Finset.univ.map edgeEmb := by
  ext ⟨i, j⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, edgeEmb]
  fin_cases i <;> fin_cases j <;> decide

lemma edgeEmb_apply (k : Fin 10) : edgeEmb k = edgePair k := rfl

lemma sum_pairs_eq (f : Fin 5 × Fin 5 → ℝ) :
    ∑ p ∈ pairs, f p =
      f (0, 1) + f (0, 2) + f (0, 3) + f (0, 4) + f (1, 2) +
      f (1, 3) + f (1, 4) + f (2, 3) + f (2, 4) + f (3, 4) := by
  rw [pairs_eq_map, Finset.sum_map]
  simp only [edgeEmb_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [edgePair]
  ring

def gPerm (g : GramEntries) (σ : Equiv.Perm (Fin 5)) : GramEntries :=
  fun i j => g (σ i) (σ j)

lemma gPerm_uds {g : GramEntries} (hg : UnitDiagonalSymmetric g) (σ : Equiv.Perm (Fin 5)) :
    UnitDiagonalSymmetric (gPerm g σ) :=
  ⟨fun i => hg.1 (σ i), fun i j => hg.2 (σ i) (σ j)⟩

def orb (f : GramEntries → ℝ) (g : GramEntries) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 5), f (gPerm g σ)

lemma orb_add (f₁ f₂ : GramEntries → ℝ) (g : GramEntries) :
    orb (fun h => f₁ h + f₂ h) g = orb f₁ g + orb f₂ g := by
  unfold orb; exact Finset.sum_add_distrib

lemma orb_sub (f₁ f₂ : GramEntries → ℝ) (g : GramEntries) :
    orb (fun h => f₁ h - f₂ h) g = orb f₁ g - orb f₂ g := by
  unfold orb; exact Finset.sum_sub_distrib _ _

lemma orb_mul_const (c : ℝ) (f : GramEntries → ℝ) (g : GramEntries) :
    orb (fun h => c * f h) g = c * orb f g := by
  unfold orb; rw [← Finset.mul_sum]

lemma orb_comp_perm (f : GramEntries → ℝ) (τ : Equiv.Perm (Fin 5)) (g : GramEntries) :
    orb (fun h => f (gPerm h τ)) g = orb f g :=
  Equiv.sum_comp (Equiv.mulRight τ) (fun ρ => f (gPerm g ρ))

def actPair (σ : Equiv.Perm (Fin 5)) (p : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

lemma actPair_mem_pairs (σ : Equiv.Perm (Fin 5)) {p : Fin 5 × Fin 5} (hp : p ∈ pairs) :
    actPair σ p ∈ pairs := by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  unfold actPair
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne hp.ne')

lemma actPair_left_inv (σ : Equiv.Perm (Fin 5)) {p : Fin 5 × Fin 5} (hp : p ∈ pairs) :
    actPair σ⁻¹ (actPair σ p) = p := by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases p with ⟨a, b⟩
  dsimp only at hp
  by_cases h1 : σ a < σ b
  · have ha : actPair σ (a, b) = (σ a, σ b) := ite_eq_left h1
    rw [ha]
    unfold actPair
    simp only [Equiv.symm_apply_apply, Equiv.Perm.inv_def, hp, ↓reduceIte]
  · have ha : actPair σ (a, b) = (σ b, σ a) := ite_eq_right h1
    rw [ha]
    unfold actPair
    have hba : ¬ b < a := not_lt_of_gt hp
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, hba, ↓reduceIte]

lemma gramEnergy_gPerm (J : ℝ → ℝ) {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (σ : Equiv.Perm (Fin 5)) :
    gramEnergy J (gPerm g σ) = gramEnergy J g := by
  unfold gramEnergy gPerm
  refine Finset.sum_nbij' (actPair σ) (actPair σ⁻¹)
    (fun p hp => actPair_mem_pairs σ hp)
    (fun p hp => actPair_mem_pairs σ⁻¹ hp)
    (fun p hp => actPair_left_inv σ hp)
    (fun p hp => by simpa using actPair_left_inv σ⁻¹ hp)
    (fun p _ => ?_)
  unfold actPair
  split_ifs
  · rfl
  · dsimp only
    rw [hg.2 (σ p.1) (σ p.2)]

lemma orb_gramEnergy_sub (J : ℝ → ℝ) (c : ℝ) {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    gramEnergy J g - c = (orb (fun h => gramEnergy J h - c) g) / 120 := by
  unfold orb
  have h1 : ∀ σ : Equiv.Perm (Fin 5), gramEnergy J (gPerm g σ) - c = gramEnergy J g - c :=
    fun σ => by rw [gramEnergy_gPerm J hg σ]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm]
  norm_num

def mkCrossCoeff (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : GramEntries → ℝ)
    (h : GramEntries) (e : GramEdge) : ℝ :=
  if e = (0, 1) then c0 h
  else if e = (0, 2) then c1 h
  else if e = (0, 3) then c2 h
  else if e = (0, 4) then c3 h
  else if e = (1, 2) then c4 h
  else if e = (1, 3) then c5 h
  else if e = (1, 4) then c6 h
  else if e = (2, 3) then c7 h
  else if e = (2, 4) then c8 h
  else c9 h

def crossUpper55 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((((((c0 * c0 * (1 - x0 * x0)) + ((2 * c0 * c1 * (x4 - x1 * x0)) + (2 * c0 * c2 * (x5 - x2 * x0)))) + ((2 * c0 * c3 * (x6 - x3 * x0)) + ((2 * c0 * c4 * (x0 * x4 - x1)) + (2 * c0 * c5 * (x0 * x5 - x2))))) + (((2 * c0 * c6 * (x0 * x6 - x3)) + ((2 * c0 * c7 * (x1 * x5 - x2 * x4)) + (2 * c0 * c8 * (x1 * x6 - x3 * x4)))) + (((2 * c0 * c9 * (x2 * x6 - x3 * x5)) + (c1 * c1 * (1 - x1 * x1))) + ((2 * c1 * c2 * (x7 - x2 * x1)) + (2 * c1 * c3 * (x8 - x3 * x1)))))) + ((((2 * c1 * c4 * (x0 - x1 * x4)) + ((2 * c1 * c5 * (x0 * x7 - x2 * x4)) + (2 * c1 * c6 * (x0 * x8 - x3 * x4)))) + (((2 * c1 * c7 * (x1 * x7 - x2)) + (2 * c1 * c8 * (x1 * x8 - x3))) + ((2 * c1 * c9 * (x2 * x8 - x3 * x7)) + (c2 * c2 * (1 - x2 * x2))))) + (((2 * c2 * c3 * (x9 - x3 * x2)) + ((2 * c2 * c4 * (x0 * x7 - x1 * x5)) + (2 * c2 * c5 * (x0 - x2 * x5)))) + (((2 * c2 * c6 * (x0 * x9 - x3 * x5)) + (2 * c2 * c7 * (x1 - x2 * x7))) + ((2 * c2 * c8 * (x1 * x9 - x3 * x7)) + (2 * c2 * c9 * (x2 * x9 - x3))))))) + (((((c3 * c3 * (1 - x3 * x3)) + ((2 * c3 * c4 * (x0 * x8 - x1 * x6)) + (2 * c3 * c5 * (x0 * x9 - x2 * x6)))) + (((2 * c3 * c6 * (x0 - x3 * x6)) + (2 * c3 * c7 * (x1 * x9 - x2 * x8))) + ((2 * c3 * c8 * (x1 - x3 * x8)) + (2 * c3 * c9 * (x2 - x3 * x9))))) + (((c4 * c4 * (1 - x4 * x4)) + ((2 * c4 * c5 * (x7 - x5 * x4)) + (2 * c4 * c6 * (x8 - x6 * x4)))) + (((2 * c4 * c7 * (x4 * x7 - x5)) + (2 * c4 * c8 * (x4 * x8 - x6))) + ((2 * c4 * c9 * (x5 * x8 - x6 * x7)) + (c5 * c5 * (1 - x5 * x5)))))) + ((((2 * c5 * c6 * (x9 - x6 * x5)) + ((2 * c5 * c7 * (x4 - x5 * x7)) + (2 * c5 * c8 * (x4 * x9 - x6 * x7)))) + (((2 * c5 * c9 * (x5 * x9 - x6)) + (c6 * c6 * (1 - x6 * x6))) + ((2 * c6 * c7 * (x4 * x9 - x5 * x8)) + (2 * c6 * c8 * (x4 - x6 * x8))))) + (((2 * c6 * c9 * (x5 - x6 * x9)) + ((c7 * c7 * (1 - x7 * x7)) + (2 * c7 * c8 * (x9 - x8 * x7)))) + (((2 * c7 * c9 * (x7 * x9 - x8)) + (c8 * c8 * (1 - x8 * x8))) + ((2 * c8 * c9 * (x7 - x8 * x9)) + (c9 * c9 * (1 - x9 * x9))))))))

set_option maxHeartbeats 0 in
lemma cross_eval_eq (w : ℚ) (factors : List (GramEdge × Bool))
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : GramEntries → ℝ)
    {h : GramEntries} (hh : UnitDiagonalSymmetric h) :
    GramSOSTerm.eval h (.cross w factors (mkCrossCoeff c0 c1 c2 c3 c4 c5 c6 c7 c8 c9)) =
      (w : ℝ) * gramWeight factors h *
        crossUpper55 (c0 h) (c1 h) (c2 h) (c3 h) (c4 h) (c5 h) (c6 h) (c7 h) (c8 h) (c9 h)
          (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4) := by
  dsimp only [GramSOSTerm.eval]
  rw [mul_assoc, mul_assoc]
  congr 2
  rw [sum_pairs_eq]
  simp only [sum_pairs_eq]
  have d0 := hh.1 0; have d1 := hh.1 1; have d2 := hh.1 2; have d3 := hh.1 3; have d4 := hh.1 4
  have s10 := hh.2 1 0; have s20 := hh.2 2 0; have s21 := hh.2 2 1
  have s30 := hh.2 3 0; have s31 := hh.2 3 1; have s32 := hh.2 3 2
  have s40 := hh.2 4 0; have s41 := hh.2 4 1; have s42 := hh.2 4 2; have s43 := hh.2 4 3
  dsimp only [mkCrossCoeff, gramCrossDot, crossUpper55]
  norm_num [Prod.mk.injEq]
  simp only [d0, d1, d2, d3, d4, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43]
  ring

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 0 in
lemma det_0_1_eq {h : GramEntries} (hh : UnitDiagonalSymmetric h) :
    (Matrix.of fun i j => h (Fin.succAboveEmb 0 i) (Fin.succAboveEmb 1 j)).det =
      ((((h 0 4 * (((h 1 4 * ((-1 : ℝ) + h 2 3 * (h 2 3 * (1 : ℝ)))) + h 1 3 * ((h 3 4 * (1 : ℝ)) + h 2 3 * (h 2 4 * (-1 : ℝ)))) + h 1 2 * ((h 2 4 * (1 : ℝ)) + h 2 3 * (h 3 4 * (-1 : ℝ))))) + h 0 3 * (((h 1 4 * ((h 3 4 * (1 : ℝ)) + h 2 3 * (h 2 4 * (-1 : ℝ)))) + h 1 3 * ((-1 : ℝ) + h 2 4 * (h 2 4 * (1 : ℝ)))) + h 1 2 * ((h 2 4 * (h 3 4 * (-1 : ℝ))) + h 2 3 * (1 : ℝ)))) + h 0 2 * (((h 1 4 * ((h 2 4 * (1 : ℝ)) + h 2 3 * (h 3 4 * (-1 : ℝ)))) + h 1 3 * ((h 2 4 * (h 3 4 * (-1 : ℝ))) + h 2 3 * (1 : ℝ))) + h 1 2 * ((-1 : ℝ) + h 3 4 * (h 3 4 * (1 : ℝ))))) + h 0 1 * ((((1 : ℝ) + h 3 4 * (h 3 4 * (-1 : ℝ))) + h 2 4 * (h 2 4 * (-1 : ℝ))) + h 2 3 * ((h 2 4 * (h 3 4 * (2 : ℝ))) + h 2 3 * (-1 : ℝ)))) := by
  have d0 := hh.1 0; have d1 := hh.1 1; have d2 := hh.1 2; have d3 := hh.1 3; have d4 := hh.1 4
  have s10 := hh.2 1 0; have s20 := hh.2 2 0; have s21 := hh.2 2 1
  have s30 := hh.2 3 0; have s31 := hh.2 3 1; have s32 := hh.2 3 2
  have s40 := hh.2 4 0; have s41 := hh.2 4 1; have s42 := hh.2 4 2; have s43 := hh.2 4 3
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.succAboveEmb_apply]
  norm_num [Fin.succAbove, Fin.lt_def]
  simp only [d0, d1, d2, d3, d4, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43]
  ring

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 0 in
lemma det_0_0_eq {h : GramEntries} (hh : UnitDiagonalSymmetric h) :
    (Matrix.of fun i j => h (Fin.succAboveEmb 0 i) (Fin.succAboveEmb 0 j)).det =
      (((((((1 : ℝ) + h 3 4 * (h 3 4 * (-1 : ℝ))) + h 2 4 * (h 2 4 * (-1 : ℝ))) + h 2 3 * ((h 2 4 * (h 3 4 * (2 : ℝ))) + h 2 3 * (-1 : ℝ))) + h 1 4 * (h 1 4 * ((-1 : ℝ) + h 2 3 * (h 2 3 * (1 : ℝ))))) + h 1 3 * ((h 1 4 * ((h 3 4 * (2 : ℝ)) + h 2 3 * (h 2 4 * (-2 : ℝ)))) + h 1 3 * ((-1 : ℝ) + h 2 4 * (h 2 4 * (1 : ℝ))))) + h 1 2 * (((h 1 4 * ((h 2 4 * (2 : ℝ)) + h 2 3 * (h 3 4 * (-2 : ℝ)))) + h 1 3 * ((h 2 4 * (h 3 4 * (-2 : ℝ))) + h 2 3 * (2 : ℝ))) + h 1 2 * ((-1 : ℝ) + h 3 4 * (h 3 4 * (1 : ℝ))))) := by
  have d0 := hh.1 0; have d1 := hh.1 1; have d2 := hh.1 2; have d3 := hh.1 3; have d4 := hh.1 4
  have s10 := hh.2 1 0; have s20 := hh.2 2 0; have s21 := hh.2 2 1
  have s30 := hh.2 3 0; have s31 := hh.2 3 1; have s32 := hh.2 3 2
  have s40 := hh.2 4 0; have s41 := hh.2 4 1; have s42 := hh.2 4 2; have s43 := hh.2 4 3
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.succAboveEmb_apply]
  norm_num [Fin.succAbove, Fin.lt_def]
  simp only [d0, d1, d2, d3, d4, s10, s20, s21, s30, s31, s32, s40, s41, s42, s43]
  ring

def orbS0 (g : GramEntries) : ℝ := orb (fun _h => (1 : ℝ)) g
def orbS1 (g : GramEntries) : ℝ := orb (fun h => h 0 1) g
def orbS2 (g : GramEntries) : ℝ := orb (fun h => (h 0 1 * h 0 1)) g
def orbS3 (g : GramEntries) : ℝ := orb (fun h => ((h 0 1 * h 0 1) * h 0 1)) g
def orbS4 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 1) * h 0 1)) g
def orbS5 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 1) * h 0 1)) g
def orbS6 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 1) * h 0 2)) g
def orbS7 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 1) * h 2 3)) g
def orbS8 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 1) * h 0 2)) g
def orbS9 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 2) * h 0 2)) g
def orbS10 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 2) * h 0 3)) g
def orbS11 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 2) * h 1 2)) g
def orbS12 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 2) * h 1 3)) g
def orbS13 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 2) * h 2 3)) g
def orbS14 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 0 2) * h 3 4)) g
def orbS15 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 1) * h 2 3)) g
def orbS16 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 2 3) * h 2 3)) g
def orbS17 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 1) * h 2 3) * h 2 4)) g
def orbS18 (g : GramEntries) : ℝ := orb (fun h => ((h 0 1 * h 0 1) * h 0 2)) g
def orbS19 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 2) * h 0 2)) g
def orbS20 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 2) * h 0 3)) g
def orbS21 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 2) * h 1 2)) g
def orbS22 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 2) * h 1 3)) g
def orbS23 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 2) * h 3 4)) g
def orbS24 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 2) * h 0 3)) g
def orbS25 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 3) * h 0 4)) g
def orbS26 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 3) * h 1 2)) g
def orbS27 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 3) * h 1 4)) g
def orbS28 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 3) * h 2 3)) g
def orbS29 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 0 3) * h 2 4)) g
def orbS30 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 2) * h 1 2)) g
def orbS31 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 1 2) * h 2 3)) g
def orbS32 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 1 2) * h 3 4)) g
def orbS33 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 2) * h 1 3)) g
def orbS34 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 1 3) * h 2 3)) g
def orbS35 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 1 3) * h 2 4)) g
def orbS36 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 2) * h 2 3)) g
def orbS37 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 2 3) * h 2 3)) g
def orbS38 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 2 3) * h 2 4)) g
def orbS39 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 2 3) * h 3 4)) g
def orbS40 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 0 2) * h 3 4)) g
def orbS41 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 0 2) * h 3 4) * h 3 4)) g
def orbS42 (g : GramEntries) : ℝ := orb (fun h => ((h 0 1 * h 0 1) * h 2 3)) g
def orbS43 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 2 3) * h 2 3)) g
def orbS44 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 1) * h 2 3) * h 2 4)) g
def orbS45 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 1) * h 2 3) * h 2 4) * h 3 4)) g
def orbS46 (g : GramEntries) : ℝ := orb (fun h => (h 0 1 * h 0 2)) g
def orbS47 (g : GramEntries) : ℝ := orb (fun h => ((h 0 1 * h 0 2) * h 0 3)) g
def orbS48 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 2) * h 0 3) * h 0 4)) g
def orbS49 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 2) * h 0 3) * h 0 4) * h 1 2)) g
def orbS50 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 2) * h 0 3) * h 1 2)) g
def orbS51 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 2) * h 0 3) * h 1 2) * h 1 3)) g
def orbS52 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 2) * h 0 3) * h 1 2) * h 1 4)) g
def orbS53 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 2) * h 0 3) * h 1 2) * h 3 4)) g
def orbS54 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 2) * h 0 3) * h 1 4)) g
def orbS55 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 2) * h 0 3) * h 1 4) * h 2 4)) g
def orbS56 (g : GramEntries) : ℝ := orb (fun h => ((h 0 1 * h 0 2) * h 1 2)) g
def orbS57 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 2) * h 1 2) * h 3 4)) g
def orbS58 (g : GramEntries) : ℝ := orb (fun h => ((h 0 1 * h 0 2) * h 1 3)) g
def orbS59 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 2) * h 1 3) * h 2 3)) g
def orbS60 (g : GramEntries) : ℝ := orb (fun h => (((h 0 1 * h 0 2) * h 1 3) * h 2 4)) g
def orbS61 (g : GramEntries) : ℝ := orb (fun h => ((((h 0 1 * h 0 2) * h 1 3) * h 2 4) * h 3 4)) g
def orbS62 (g : GramEntries) : ℝ := orb (fun h => ((h 0 1 * h 0 2) * h 3 4)) g
def orbS63 (g : GramEntries) : ℝ := orb (fun h => (h 0 1 * h 2 3)) g

lemma orb_shift_0 {g : GramEntries} (_hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := rfl
lemma orb_shift_1 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 0 2) (h 0 4) (h 0 3) (h 1 2) (h 1 4) (h 1 3) (h 2 4) (h 2 3) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 0 2) (h 0 4) (h 0 3) (h 1 2) (h 1 4) (h 1 3) (h 2 4) (h 2 3) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_2 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 0 3) (h 0 2) (h 0 4) (h 1 3) (h 1 2) (h 1 4) (h 2 3) (h 3 4) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 0 3) (h 0 2) (h 0 4) (h 1 3) (h 1 2) (h 1 4) (h 2 3) (h 3 4) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_3 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 0 3) (h 0 4) (h 0 2) (h 1 3) (h 1 4) (h 1 2) (h 3 4) (h 2 3) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 0 3) (h 0 4) (h 0 2) (h 1 3) (h 1 4) (h 1 2) (h 3 4) (h 2 3) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_4 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 0 4) (h 0 2) (h 0 3) (h 1 4) (h 1 2) (h 1 3) (h 2 4) (h 3 4) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 0 4) (h 0 2) (h 0 3) (h 1 4) (h 1 2) (h 1 3) (h 2 4) (h 3 4) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_5 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 0 4) (h 0 3) (h 0 2) (h 1 4) (h 1 3) (h 1 2) (h 3 4) (h 2 4) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 0 4) (h 0 3) (h 0 2) (h 1 4) (h 1 3) (h 1 2) (h 3 4) (h 2 4) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 2, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_6 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 0 1) (h 0 3) (h 0 4) (h 1 2) (h 2 3) (h 2 4) (h 1 3) (h 1 4) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 0 1) (h 0 3) (h 0 4) (h 1 2) (h 2 3) (h 2 4) (h 1 3) (h 1 4) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_7 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 0 1) (h 0 4) (h 0 3) (h 1 2) (h 2 4) (h 2 3) (h 1 4) (h 1 3) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 0 1) (h 0 4) (h 0 3) (h 1 2) (h 2 4) (h 2 3) (h 1 4) (h 1 3) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_8 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 0 3) (h 0 1) (h 0 4) (h 2 3) (h 1 2) (h 2 4) (h 1 3) (h 3 4) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 0 3) (h 0 1) (h 0 4) (h 2 3) (h 1 2) (h 2 4) (h 1 3) (h 3 4) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_9 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 0 3) (h 0 4) (h 0 1) (h 2 3) (h 2 4) (h 1 2) (h 3 4) (h 1 3) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 0 3) (h 0 4) (h 0 1) (h 2 3) (h 2 4) (h 1 2) (h 3 4) (h 1 3) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 3 1, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_10 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 0 4) (h 0 1) (h 0 3) (h 2 4) (h 1 2) (h 2 3) (h 1 4) (h 3 4) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 0 4) (h 0 1) (h 0 3) (h 2 4) (h 1 2) (h 2 3) (h 1 4) (h 3 4) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 4 1, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_11 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 0 4) (h 0 3) (h 0 1) (h 2 4) (h 2 3) (h 1 2) (h 3 4) (h 1 4) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 0 4) (h 0 3) (h 0 1) (h 2 4) (h 2 3) (h 1 2) (h 3 4) (h 1 4) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 4 3, hh.2 4 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_12 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 0 1) (h 0 2) (h 0 4) (h 1 3) (h 2 3) (h 3 4) (h 1 2) (h 1 4) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 0 1) (h 0 2) (h 0 4) (h 1 3) (h 2 3) (h 3 4) (h 1 2) (h 1 4) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_13 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 0 1) (h 0 4) (h 0 2) (h 1 3) (h 3 4) (h 2 3) (h 1 4) (h 1 2) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 0 1) (h 0 4) (h 0 2) (h 1 3) (h 3 4) (h 2 3) (h 1 4) (h 1 2) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 2, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_14 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 0 2) (h 0 1) (h 0 4) (h 2 3) (h 1 3) (h 3 4) (h 1 2) (h 2 4) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 0 2) (h 0 1) (h 0 4) (h 2 3) (h 1 3) (h 3 4) (h 1 2) (h 2 4) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_15 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 0 2) (h 0 4) (h 0 1) (h 2 3) (h 3 4) (h 1 3) (h 2 4) (h 1 2) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 0 2) (h 0 4) (h 0 1) (h 2 3) (h 3 4) (h 1 3) (h 2 4) (h 1 2) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 1, hh.2 2 1, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_16 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 0 4) (h 0 1) (h 0 2) (h 3 4) (h 1 3) (h 2 3) (h 1 4) (h 2 4) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 0 4) (h 0 1) (h 0 2) (h 3 4) (h 1 3) (h 2 3) (h 1 4) (h 2 4) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 2, hh.2 4 1, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_17 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 0 4) (h 0 2) (h 0 1) (h 3 4) (h 2 3) (h 1 3) (h 2 4) (h 1 4) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 0 4) (h 0 2) (h 0 1) (h 3 4) (h 2 3) (h 1 3) (h 2 4) (h 1 4) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 1, hh.2 4 2, hh.2 4 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_18 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 0 1) (h 0 2) (h 0 3) (h 1 4) (h 2 4) (h 3 4) (h 1 2) (h 1 3) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 0 1) (h 0 2) (h 0 3) (h 1 4) (h 2 4) (h 3 4) (h 1 2) (h 1 3) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 2, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_19 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 0 1) (h 0 3) (h 0 2) (h 1 4) (h 3 4) (h 2 4) (h 1 3) (h 1 2) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 0 1) (h 0 3) (h 0 2) (h 1 4) (h 3 4) (h 2 4) (h 1 3) (h 1 2) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 3, hh.2 4 2, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_20 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 0 2) (h 0 1) (h 0 3) (h 2 4) (h 1 4) (h 3 4) (h 1 2) (h 2 3) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 0 2) (h 0 1) (h 0 3) (h 2 4) (h 1 4) (h 3 4) (h 1 2) (h 2 3) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 1, hh.2 4 3, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_21 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 0 2) (h 0 3) (h 0 1) (h 2 4) (h 3 4) (h 1 4) (h 2 3) (h 1 2) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 0 2) (h 0 3) (h 0 1) (h 2 4) (h 3 4) (h 1 4) (h 2 3) (h 1 2) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 3, hh.2 4 1, hh.2 2 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_22 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 0 3) (h 0 1) (h 0 2) (h 3 4) (h 1 4) (h 2 4) (h 1 3) (h 2 3) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 0 3) (h 0 1) (h 0 2) (h 3 4) (h 1 4) (h 2 4) (h 1 3) (h 2 3) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 1, hh.2 4 2, hh.2 3 1, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_23 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 0 3) (h 0 2) (h 0 1) (h 3 4) (h 2 4) (h 1 4) (h 2 3) (h 1 3) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 0 3) (h 0 2) (h 0 1) (h 3 4) (h 2 4) (h 1 4) (h 2 3) (h 1 3) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 2, hh.2 4 1, hh.2 3 2, hh.2 3 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_24 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 1 2) (h 1 3) (h 1 4) (h 0 2) (h 0 3) (h 0 4) (h 2 3) (h 2 4) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 1 2) (h 1 3) (h 1 4) (h 0 2) (h 0 3) (h 0 4) (h 2 3) (h 2 4) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_25 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 1 2) (h 1 4) (h 1 3) (h 0 2) (h 0 4) (h 0 3) (h 2 4) (h 2 3) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 1 2) (h 1 4) (h 1 3) (h 0 2) (h 0 4) (h 0 3) (h 2 4) (h 2 3) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_26 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 1 3) (h 1 2) (h 1 4) (h 0 3) (h 0 2) (h 0 4) (h 2 3) (h 3 4) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 1 3) (h 1 2) (h 1 4) (h 0 3) (h 0 2) (h 0 4) (h 2 3) (h 3 4) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_27 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 1 3) (h 1 4) (h 1 2) (h 0 3) (h 0 4) (h 0 2) (h 3 4) (h 2 3) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 1 3) (h 1 4) (h 1 2) (h 0 3) (h 0 4) (h 0 2) (h 3 4) (h 2 3) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 2, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_28 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 1 4) (h 1 2) (h 1 3) (h 0 4) (h 0 2) (h 0 3) (h 2 4) (h 3 4) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 1 4) (h 1 2) (h 1 3) (h 0 4) (h 0 2) (h 0 3) (h 2 4) (h 3 4) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 2, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_29 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 1) (h 1 4) (h 1 3) (h 1 2) (h 0 4) (h 0 3) (h 0 2) (h 3 4) (h 2 4) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 1) (h 1 4) (h 1 3) (h 1 2) (h 0 4) (h 0 3) (h 0 2) (h 3 4) (h 2 4) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 3, hh.2 4 2, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_30 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 0 1) (h 1 3) (h 1 4) (h 0 2) (h 2 3) (h 2 4) (h 0 3) (h 0 4) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 0 1) (h 1 3) (h 1 4) (h 0 2) (h 2 3) (h 2 4) (h 0 3) (h 0 4) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_31 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 0 1) (h 1 4) (h 1 3) (h 0 2) (h 2 4) (h 2 3) (h 0 4) (h 0 3) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 0 1) (h 1 4) (h 1 3) (h 0 2) (h 2 4) (h 2 3) (h 0 4) (h 0 3) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 2 0, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_32 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 1 3) (h 0 1) (h 1 4) (h 2 3) (h 0 2) (h 2 4) (h 0 3) (h 3 4) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 1 3) (h 0 1) (h 1 4) (h 2 3) (h 0 2) (h 2 4) (h 0 3) (h 3 4) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 2 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_33 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 1 3) (h 1 4) (h 0 1) (h 2 3) (h 2 4) (h 0 2) (h 3 4) (h 0 3) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 1 3) (h 1 4) (h 0 1) (h 2 3) (h 2 4) (h 0 2) (h 3 4) (h 0 3) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 2 0, hh.2 3 0, hh.2 4 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_34 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 1 4) (h 0 1) (h 1 3) (h 2 4) (h 0 2) (h 2 3) (h 0 4) (h 3 4) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 1 4) (h 0 1) (h 1 3) (h 2 4) (h 0 2) (h 2 3) (h 0 4) (h 3 4) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 2 0, hh.2 4 0, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_35 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 1 4) (h 1 3) (h 0 1) (h 2 4) (h 2 3) (h 0 2) (h 3 4) (h 0 4) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 1 4) (h 1 3) (h 0 1) (h 2 4) (h 2 3) (h 0 2) (h 3 4) (h 0 4) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 2 0, hh.2 4 3, hh.2 4 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_36 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 0 1) (h 1 2) (h 1 4) (h 0 3) (h 2 3) (h 3 4) (h 0 2) (h 0 4) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 0 1) (h 1 2) (h 1 4) (h 0 3) (h 2 3) (h 3 4) (h 0 2) (h 0 4) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 0, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_37 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 0 1) (h 1 4) (h 1 2) (h 0 3) (h 3 4) (h 2 3) (h 0 4) (h 0 2) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 0 1) (h 1 4) (h 1 2) (h 0 3) (h 3 4) (h 2 3) (h 0 4) (h 0 2) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 0, hh.2 3 2, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_38 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 1 2) (h 0 1) (h 1 4) (h 2 3) (h 0 3) (h 3 4) (h 0 2) (h 2 4) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 1 2) (h 0 1) (h 1 4) (h 2 3) (h 0 3) (h 3 4) (h 0 2) (h 2 4) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 2, hh.2 3 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_39 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 1 2) (h 1 4) (h 0 1) (h 2 3) (h 3 4) (h 0 3) (h 2 4) (h 0 2) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 1 2) (h 1 4) (h 0 1) (h 2 3) (h 3 4) (h 0 3) (h 2 4) (h 0 2) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 2, hh.2 3 0, hh.2 2 0, hh.2 4 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_40 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 1 4) (h 0 1) (h 1 2) (h 3 4) (h 0 3) (h 2 3) (h 0 4) (h 2 4) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 1 4) (h 0 1) (h 1 2) (h 3 4) (h 0 3) (h 2 3) (h 0 4) (h 2 4) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 0, hh.2 3 2, hh.2 4 0, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_41 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 1 4) (h 1 2) (h 0 1) (h 3 4) (h 2 3) (h 0 3) (h 2 4) (h 0 4) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 1 4) (h 1 2) (h 0 1) (h 3 4) (h 2 3) (h 0 3) (h 2 4) (h 0 4) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 3 2, hh.2 3 0, hh.2 4 2, hh.2 4 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_42 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 0 1) (h 1 2) (h 1 3) (h 0 4) (h 2 4) (h 3 4) (h 0 2) (h 0 3) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 0 1) (h 1 2) (h 1 3) (h 0 4) (h 2 4) (h 3 4) (h 0 2) (h 0 3) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 0, hh.2 4 2, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_43 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 0 1) (h 1 3) (h 1 2) (h 0 4) (h 3 4) (h 2 4) (h 0 3) (h 0 2) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 0 1) (h 1 3) (h 1 2) (h 0 4) (h 3 4) (h 2 4) (h 0 3) (h 0 2) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 0, hh.2 4 3, hh.2 4 2, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_44 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 1 2) (h 0 1) (h 1 3) (h 2 4) (h 0 4) (h 3 4) (h 0 2) (h 2 3) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 1 2) (h 0 1) (h 1 3) (h 2 4) (h 0 4) (h 3 4) (h 0 2) (h 2 3) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 2, hh.2 4 0, hh.2 4 3, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_45 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 1 2) (h 1 3) (h 0 1) (h 2 4) (h 3 4) (h 0 4) (h 2 3) (h 0 2) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 1 2) (h 1 3) (h 0 1) (h 2 4) (h 3 4) (h 0 4) (h 2 3) (h 0 2) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 2, hh.2 4 3, hh.2 4 0, hh.2 2 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_46 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 1 3) (h 0 1) (h 1 2) (h 3 4) (h 0 4) (h 2 4) (h 0 3) (h 2 3) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 1 3) (h 0 1) (h 1 2) (h 3 4) (h 0 4) (h 2 4) (h 0 3) (h 2 3) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 3, hh.2 4 0, hh.2 4 2, hh.2 3 0, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_47 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 1 3) (h 1 2) (h 0 1) (h 3 4) (h 2 4) (h 0 4) (h 2 3) (h 0 3) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 1 3) (h 1 2) (h 0 1) (h 3 4) (h 2 4) (h 0 4) (h 2 3) (h 0 3) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 1 0, hh.2 4 3, hh.2 4 2, hh.2 4 0, hh.2 3 2, hh.2 3 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_48 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 1 2) (h 2 3) (h 2 4) (h 0 1) (h 0 3) (h 0 4) (h 1 3) (h 1 4) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 1 2) (h 2 3) (h 2 4) (h 0 1) (h 0 3) (h 0 4) (h 1 3) (h 1 4) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_49 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 1 2) (h 2 4) (h 2 3) (h 0 1) (h 0 4) (h 0 3) (h 1 4) (h 1 3) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 1 2) (h 2 4) (h 2 3) (h 0 1) (h 0 4) (h 0 3) (h 1 4) (h 1 3) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_50 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 2 3) (h 1 2) (h 2 4) (h 0 3) (h 0 1) (h 0 4) (h 1 3) (h 3 4) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 2 3) (h 1 2) (h 2 4) (h 0 3) (h 0 1) (h 0 4) (h 1 3) (h 3 4) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_51 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 2 3) (h 2 4) (h 1 2) (h 0 3) (h 0 4) (h 0 1) (h 3 4) (h 1 3) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 2 3) (h 2 4) (h 1 2) (h 0 3) (h 0 4) (h 0 1) (h 3 4) (h 1 3) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 3 1, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_52 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 2 4) (h 1 2) (h 2 3) (h 0 4) (h 0 1) (h 0 3) (h 1 4) (h 3 4) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 2 4) (h 1 2) (h 2 3) (h 0 4) (h 0 1) (h 0 3) (h 1 4) (h 3 4) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 4 1, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_53 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 2) (h 2 4) (h 2 3) (h 1 2) (h 0 4) (h 0 3) (h 0 1) (h 3 4) (h 1 4) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 2) (h 2 4) (h 2 3) (h 1 2) (h 0 4) (h 0 3) (h 0 1) (h 3 4) (h 1 4) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 4 3, hh.2 4 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_54 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 0 2) (h 2 3) (h 2 4) (h 0 1) (h 1 3) (h 1 4) (h 0 3) (h 0 4) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 0 2) (h 2 3) (h 2 4) (h 0 1) (h 1 3) (h 1 4) (h 0 3) (h 0 4) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_55 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 0 2) (h 2 4) (h 2 3) (h 0 1) (h 1 4) (h 1 3) (h 0 4) (h 0 3) (h 3 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 0 2) (h 2 4) (h 2 3) (h 0 1) (h 1 4) (h 1 3) (h 0 4) (h 0 3) (h 3 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 1 0, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_56 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 2 3) (h 0 2) (h 2 4) (h 1 3) (h 0 1) (h 1 4) (h 0 3) (h 3 4) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 2 3) (h 0 2) (h 2 4) (h 1 3) (h 0 1) (h 1 4) (h 0 3) (h 3 4) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 1 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_57 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 2 3) (h 2 4) (h 0 2) (h 1 3) (h 1 4) (h 0 1) (h 3 4) (h 0 3) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 2 3) (h 2 4) (h 0 2) (h 1 3) (h 1 4) (h 0 1) (h 3 4) (h 0 3) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 1 0, hh.2 3 0, hh.2 4 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_58 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 2 4) (h 0 2) (h 2 3) (h 1 4) (h 0 1) (h 1 3) (h 0 4) (h 3 4) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 2 4) (h 0 2) (h 2 3) (h 1 4) (h 0 1) (h 1 3) (h 0 4) (h 3 4) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 1 0, hh.2 4 0, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_59 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 2) (h 2 4) (h 2 3) (h 0 2) (h 1 4) (h 1 3) (h 0 1) (h 3 4) (h 0 4) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 2) (h 2 4) (h 2 3) (h 0 2) (h 1 4) (h 1 3) (h 0 1) (h 3 4) (h 0 4) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 1 0, hh.2 4 3, hh.2 4 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_60 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 3 0, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_61 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 0 2) (h 2 4) (h 1 2) (h 0 3) (h 3 4) (h 1 3) (h 0 4) (h 0 1) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 0 2) (h 2 4) (h 1 2) (h 0 3) (h 3 4) (h 1 3) (h 0 4) (h 0 1) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 3 0, hh.2 3 1, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_62 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 1 2) (h 0 2) (h 2 4) (h 1 3) (h 0 3) (h 3 4) (h 0 1) (h 1 4) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 1 2) (h 0 2) (h 2 4) (h 1 3) (h 0 3) (h 3 4) (h 0 1) (h 1 4) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 3 1, hh.2 3 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_63 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 1 2) (h 2 4) (h 0 2) (h 1 3) (h 3 4) (h 0 3) (h 1 4) (h 0 1) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 1 2) (h 2 4) (h 0 2) (h 1 3) (h 3 4) (h 0 3) (h 1 4) (h 0 1) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 3 1, hh.2 3 0, hh.2 1 0, hh.2 4 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_64 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 2 4) (h 0 2) (h 1 2) (h 3 4) (h 0 3) (h 1 3) (h 0 4) (h 1 4) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 2 4) (h 0 2) (h 1 2) (h 3 4) (h 0 3) (h 1 3) (h 0 4) (h 1 4) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 3 0, hh.2 3 1, hh.2 4 0, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_65 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 2 4) (h 1 2) (h 0 2) (h 3 4) (h 1 3) (h 0 3) (h 1 4) (h 0 4) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 2 4) (h 1 2) (h 0 2) (h 3 4) (h 1 3) (h 0 3) (h 1 4) (h 0 4) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 3 1, hh.2 3 0, hh.2 4 1, hh.2 4 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_66 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 4 0, hh.2 4 1, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_67 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 0 2) (h 2 3) (h 1 2) (h 0 4) (h 3 4) (h 1 4) (h 0 3) (h 0 1) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 0 2) (h 2 3) (h 1 2) (h 0 4) (h 3 4) (h 1 4) (h 0 3) (h 0 1) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 4 0, hh.2 4 3, hh.2 4 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_68 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 1 2) (h 0 2) (h 2 3) (h 1 4) (h 0 4) (h 3 4) (h 0 1) (h 1 3) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 1 2) (h 0 2) (h 2 3) (h 1 4) (h 0 4) (h 3 4) (h 0 1) (h 1 3) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 4 1, hh.2 4 0, hh.2 4 3, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_69 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 1 2) (h 2 3) (h 0 2) (h 1 4) (h 3 4) (h 0 4) (h 1 3) (h 0 1) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 1 2) (h 2 3) (h 0 2) (h 1 4) (h 3 4) (h 0 4) (h 1 3) (h 0 1) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 4 1, hh.2 4 3, hh.2 4 0, hh.2 1 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_70 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 2 3) (h 0 2) (h 1 2) (h 3 4) (h 0 4) (h 1 4) (h 0 3) (h 1 3) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 2 3) (h 0 2) (h 1 2) (h 3 4) (h 0 4) (h 1 4) (h 0 3) (h 1 3) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 0, hh.2 2 1, hh.2 4 3, hh.2 4 0, hh.2 4 1, hh.2 3 0, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_71 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 2 3) (h 1 2) (h 0 2) (h 3 4) (h 1 4) (h 0 4) (h 1 3) (h 0 3) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 2 3) (h 1 2) (h 0 2) (h 3 4) (h 1 4) (h 0 4) (h 1 3) (h 0 3) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 2 1, hh.2 2 0, hh.2 4 3, hh.2 4 1, hh.2 4 0, hh.2 3 1, hh.2 3 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 2) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_72 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 1 3) (h 2 3) (h 3 4) (h 0 1) (h 0 2) (h 0 4) (h 1 2) (h 1 4) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 1 3) (h 2 3) (h 3 4) (h 0 1) (h 0 2) (h 0 4) (h 1 2) (h 1 4) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 1, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_73 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 1 3) (h 3 4) (h 2 3) (h 0 1) (h 0 4) (h 0 2) (h 1 4) (h 1 2) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 1 3) (h 3 4) (h 2 3) (h 0 1) (h 0 4) (h 0 2) (h 1 4) (h 1 2) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 1, hh.2 3 2, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_74 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 2 3) (h 1 3) (h 3 4) (h 0 2) (h 0 1) (h 0 4) (h 1 2) (h 2 4) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 2 3) (h 1 3) (h 3 4) (h 0 2) (h 0 1) (h 0 4) (h 1 2) (h 2 4) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 2, hh.2 3 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_75 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 2 3) (h 3 4) (h 1 3) (h 0 2) (h 0 4) (h 0 1) (h 2 4) (h 1 2) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 2 3) (h 3 4) (h 1 3) (h 0 2) (h 0 4) (h 0 1) (h 2 4) (h 1 2) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 2, hh.2 3 1, hh.2 2 1, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_76 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 3 4) (h 1 3) (h 2 3) (h 0 4) (h 0 1) (h 0 2) (h 1 4) (h 2 4) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 3 4) (h 1 3) (h 2 3) (h 0 4) (h 0 1) (h 0 2) (h 1 4) (h 2 4) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 1, hh.2 3 2, hh.2 4 1, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_77 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 3) (h 3 4) (h 2 3) (h 1 3) (h 0 4) (h 0 2) (h 0 1) (h 2 4) (h 1 4) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 3) (h 3 4) (h 2 3) (h 1 3) (h 0 4) (h 0 2) (h 0 1) (h 2 4) (h 1 4) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 2, hh.2 3 1, hh.2 4 2, hh.2 4 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_78 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 0 3) (h 2 3) (h 3 4) (h 0 1) (h 1 2) (h 1 4) (h 0 2) (h 0 4) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 0 3) (h 2 3) (h 3 4) (h 0 1) (h 1 2) (h 1 4) (h 0 2) (h 0 4) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 0, hh.2 3 2, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_79 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 0 3) (h 3 4) (h 2 3) (h 0 1) (h 1 4) (h 1 2) (h 0 4) (h 0 2) (h 2 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 0 3) (h 3 4) (h 2 3) (h 0 1) (h 1 4) (h 1 2) (h 0 4) (h 0 2) (h 2 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 0, hh.2 3 2, hh.2 1 0, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_80 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 2 3) (h 0 3) (h 3 4) (h 1 2) (h 0 1) (h 1 4) (h 0 2) (h 2 4) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 2 3) (h 0 3) (h 3 4) (h 1 2) (h 0 1) (h 1 4) (h 0 2) (h 2 4) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 2, hh.2 3 0, hh.2 1 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_81 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 2 3) (h 3 4) (h 0 3) (h 1 2) (h 1 4) (h 0 1) (h 2 4) (h 0 2) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 2 3) (h 3 4) (h 0 3) (h 1 2) (h 1 4) (h 0 1) (h 2 4) (h 0 2) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 2, hh.2 3 0, hh.2 1 0, hh.2 2 0, hh.2 4 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_82 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 3 4) (h 0 3) (h 2 3) (h 1 4) (h 0 1) (h 1 2) (h 0 4) (h 2 4) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 3 4) (h 0 3) (h 2 3) (h 1 4) (h 0 1) (h 1 2) (h 0 4) (h 2 4) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 0, hh.2 3 2, hh.2 1 0, hh.2 4 0, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_83 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 3) (h 3 4) (h 2 3) (h 0 3) (h 1 4) (h 1 2) (h 0 1) (h 2 4) (h 0 4) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 3) (h 3 4) (h 2 3) (h 0 3) (h 1 4) (h 1 2) (h 0 1) (h 2 4) (h 0 4) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 2, hh.2 3 0, hh.2 1 0, hh.2 4 2, hh.2 4 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_84 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 0 3) (h 1 3) (h 3 4) (h 0 2) (h 1 2) (h 2 4) (h 0 1) (h 0 4) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 0 3) (h 1 3) (h 3 4) (h 0 2) (h 1 2) (h 2 4) (h 0 1) (h 0 4) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 0, hh.2 3 1, hh.2 2 0, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_85 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 0 3) (h 3 4) (h 1 3) (h 0 2) (h 2 4) (h 1 2) (h 0 4) (h 0 1) (h 1 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 0 3) (h 3 4) (h 1 3) (h 0 2) (h 2 4) (h 1 2) (h 0 4) (h 0 1) (h 1 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 0, hh.2 3 1, hh.2 2 0, hh.2 2 1, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_86 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 1 3) (h 0 3) (h 3 4) (h 1 2) (h 0 2) (h 2 4) (h 0 1) (h 1 4) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 1 3) (h 0 3) (h 3 4) (h 1 2) (h 0 2) (h 2 4) (h 0 1) (h 1 4) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 1, hh.2 3 0, hh.2 2 1, hh.2 2 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_87 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 1 3) (h 3 4) (h 0 3) (h 1 2) (h 2 4) (h 0 2) (h 1 4) (h 0 1) (h 0 4)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 1 3) (h 3 4) (h 0 3) (h 1 2) (h 2 4) (h 0 2) (h 1 4) (h 0 1) (h 0 4) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 1, hh.2 3 0, hh.2 2 1, hh.2 2 0, hh.2 1 0, hh.2 4 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_88 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 3 4) (h 0 3) (h 1 3) (h 2 4) (h 0 2) (h 1 2) (h 0 4) (h 1 4) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 3 4) (h 0 3) (h 1 3) (h 2 4) (h 0 2) (h 1 2) (h 0 4) (h 1 4) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 0, hh.2 3 1, hh.2 2 0, hh.2 2 1, hh.2 4 0, hh.2 4 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_89 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 3) (h 3 4) (h 1 3) (h 0 3) (h 2 4) (h 1 2) (h 0 2) (h 1 4) (h 0 4) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 3) (h 3 4) (h 1 3) (h 0 3) (h 2 4) (h 1 2) (h 0 2) (h 1 4) (h 0 4) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 1, hh.2 3 0, hh.2 2 1, hh.2 2 0, hh.2 4 1, hh.2 4 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_90 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 1, hh.2 3 2, hh.2 4 0, hh.2 4 1, hh.2 4 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_91 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 0 3) (h 2 3) (h 1 3) (h 0 4) (h 2 4) (h 1 4) (h 0 2) (h 0 1) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 0 3) (h 2 3) (h 1 3) (h 0 4) (h 2 4) (h 1 4) (h 0 2) (h 0 1) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 0, hh.2 3 2, hh.2 3 1, hh.2 4 0, hh.2 4 2, hh.2 4 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_92 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 1 3) (h 0 3) (h 2 3) (h 1 4) (h 0 4) (h 2 4) (h 0 1) (h 1 2) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 1 3) (h 0 3) (h 2 3) (h 1 4) (h 0 4) (h 2 4) (h 0 1) (h 1 2) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 0, hh.2 3 2, hh.2 4 1, hh.2 4 0, hh.2 4 2, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_93 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 1 3) (h 2 3) (h 0 3) (h 1 4) (h 2 4) (h 0 4) (h 1 2) (h 0 1) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 1 3) (h 2 3) (h 0 3) (h 1 4) (h 2 4) (h 0 4) (h 1 2) (h 0 1) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 1, hh.2 3 2, hh.2 3 0, hh.2 4 1, hh.2 4 2, hh.2 4 0, hh.2 1 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_94 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 2 3) (h 0 3) (h 1 3) (h 2 4) (h 0 4) (h 1 4) (h 0 2) (h 1 2) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 2 3) (h 0 3) (h 1 3) (h 2 4) (h 0 4) (h 1 4) (h 0 2) (h 1 2) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 0, hh.2 3 1, hh.2 4 2, hh.2 4 0, hh.2 4 1, hh.2 2 0, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_95 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 2 3) (h 1 3) (h 0 3) (h 2 4) (h 1 4) (h 0 4) (h 1 2) (h 0 2) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 2 3) (h 1 3) (h 0 3) (h 2 4) (h 1 4) (h 0 4) (h 1 2) (h 0 2) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 3 2, hh.2 3 1, hh.2 3 0, hh.2 4 2, hh.2 4 1, hh.2 4 0, hh.2 2 1, hh.2 2 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 3) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_96 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 1 4) (h 2 4) (h 3 4) (h 0 1) (h 0 2) (h 0 3) (h 1 2) (h 1 3) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 1 4) (h 2 4) (h 3 4) (h 0 1) (h 0 2) (h 0 3) (h 1 2) (h 1 3) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 0, hh.2 4 1, hh.2 4 2, hh.2 4 3]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_97 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 1 4) (h 3 4) (h 2 4) (h 0 1) (h 0 3) (h 0 2) (h 1 3) (h 1 2) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 1 4) (h 3 4) (h 2 4) (h 0 1) (h 0 3) (h 0 2) (h 1 3) (h 1 2) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 0, hh.2 4 1, hh.2 4 3, hh.2 4 2, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_98 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 2 4) (h 1 4) (h 3 4) (h 0 2) (h 0 1) (h 0 3) (h 1 2) (h 2 3) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 2 4) (h 1 4) (h 3 4) (h 0 2) (h 0 1) (h 0 3) (h 1 2) (h 2 3) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 0, hh.2 4 2, hh.2 4 1, hh.2 4 3, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_99 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 2 4) (h 3 4) (h 1 4) (h 0 2) (h 0 3) (h 0 1) (h 2 3) (h 1 2) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 2 4) (h 3 4) (h 1 4) (h 0 2) (h 0 3) (h 0 1) (h 2 3) (h 1 2) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 0, hh.2 4 2, hh.2 4 3, hh.2 4 1, hh.2 2 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_100 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 3 4) (h 1 4) (h 2 4) (h 0 3) (h 0 1) (h 0 2) (h 1 3) (h 2 3) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 3 4) (h 1 4) (h 2 4) (h 0 3) (h 0 1) (h 0 2) (h 1 3) (h 2 3) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 0, hh.2 4 3, hh.2 4 1, hh.2 4 2, hh.2 3 1, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_101 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 0 4) (h 3 4) (h 2 4) (h 1 4) (h 0 3) (h 0 2) (h 0 1) (h 2 3) (h 1 3) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 0 4) (h 3 4) (h 2 4) (h 1 4) (h 0 3) (h 0 2) (h 0 1) (h 2 3) (h 1 3) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 0, hh.2 4 3, hh.2 4 2, hh.2 4 1, hh.2 3 2, hh.2 3 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_102 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 0 4) (h 2 4) (h 3 4) (h 0 1) (h 1 2) (h 1 3) (h 0 2) (h 0 3) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 0 4) (h 2 4) (h 3 4) (h 0 1) (h 1 2) (h 1 3) (h 0 2) (h 0 3) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 0, hh.2 4 2, hh.2 4 3, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_103 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 0 4) (h 3 4) (h 2 4) (h 0 1) (h 1 3) (h 1 2) (h 0 3) (h 0 2) (h 2 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 0 4) (h 3 4) (h 2 4) (h 0 1) (h 1 3) (h 1 2) (h 0 3) (h 0 2) (h 2 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 0, hh.2 4 3, hh.2 4 2, hh.2 1 0, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_104 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 2 4) (h 0 4) (h 3 4) (h 1 2) (h 0 1) (h 1 3) (h 0 2) (h 2 3) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 2 4) (h 0 4) (h 3 4) (h 1 2) (h 0 1) (h 1 3) (h 0 2) (h 2 3) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 2, hh.2 4 0, hh.2 4 3, hh.2 1 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_105 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 2 4) (h 3 4) (h 0 4) (h 1 2) (h 1 3) (h 0 1) (h 2 3) (h 0 2) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 2 4) (h 3 4) (h 0 4) (h 1 2) (h 1 3) (h 0 1) (h 2 3) (h 0 2) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 2, hh.2 4 3, hh.2 4 0, hh.2 1 0, hh.2 2 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_106 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 3 4) (h 0 4) (h 2 4) (h 1 3) (h 0 1) (h 1 2) (h 0 3) (h 2 3) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 3 4) (h 0 4) (h 2 4) (h 1 3) (h 0 1) (h 1 2) (h 0 3) (h 2 3) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 3, hh.2 4 0, hh.2 4 2, hh.2 1 0, hh.2 3 0, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_107 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 1 4) (h 3 4) (h 2 4) (h 0 4) (h 1 3) (h 1 2) (h 0 1) (h 2 3) (h 0 3) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 1 4) (h 3 4) (h 2 4) (h 0 4) (h 1 3) (h 1 2) (h 0 1) (h 2 3) (h 0 3) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 1, hh.2 4 3, hh.2 4 2, hh.2 4 0, hh.2 1 0, hh.2 3 2, hh.2 3 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_108 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 0 4) (h 1 4) (h 3 4) (h 0 2) (h 1 2) (h 2 3) (h 0 1) (h 0 3) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 0 4) (h 1 4) (h 3 4) (h 0 2) (h 1 2) (h 2 3) (h 0 1) (h 0 3) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 0, hh.2 4 1, hh.2 4 3, hh.2 2 0, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_109 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 0 4) (h 3 4) (h 1 4) (h 0 2) (h 2 3) (h 1 2) (h 0 3) (h 0 1) (h 1 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 0 4) (h 3 4) (h 1 4) (h 0 2) (h 2 3) (h 1 2) (h 0 3) (h 0 1) (h 1 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 0, hh.2 4 3, hh.2 4 1, hh.2 2 0, hh.2 2 1, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_110 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 1 4) (h 0 4) (h 3 4) (h 1 2) (h 0 2) (h 2 3) (h 0 1) (h 1 3) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 1 4) (h 0 4) (h 3 4) (h 1 2) (h 0 2) (h 2 3) (h 0 1) (h 1 3) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 1, hh.2 4 0, hh.2 4 3, hh.2 2 1, hh.2 2 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (3 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_111 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 1 4) (h 3 4) (h 0 4) (h 1 2) (h 2 3) (h 0 2) (h 1 3) (h 0 1) (h 0 3)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 1 4) (h 3 4) (h 0 4) (h 1 2) (h 2 3) (h 0 2) (h 1 3) (h 0 1) (h 0 3) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 1, hh.2 4 3, hh.2 4 0, hh.2 2 1, hh.2 2 0, hh.2 1 0, hh.2 3 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_112 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 3, hh.2 4 0, hh.2 4 1, hh.2 2 0, hh.2 2 1, hh.2 3 0, hh.2 3 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_113 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 2 4) (h 3 4) (h 1 4) (h 0 4) (h 2 3) (h 1 2) (h 0 2) (h 1 3) (h 0 3) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 2 4) (h 3 4) (h 1 4) (h 0 4) (h 2 3) (h 1 2) (h 0 2) (h 1 3) (h 0 3) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 2, hh.2 4 3, hh.2 4 1, hh.2 4 0, hh.2 2 1, hh.2 2 0, hh.2 3 1, hh.2 3 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_114 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 0 4) (h 1 4) (h 2 4) (h 0 3) (h 1 3) (h 2 3) (h 0 1) (h 0 2) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 0 4) (h 1 4) (h 2 4) (h 0 3) (h 1 3) (h 2 3) (h 0 1) (h 0 2) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 0, hh.2 4 1, hh.2 4 2, hh.2 3 0, hh.2 3 1, hh.2 3 2]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_115 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 0 4) (h 2 4) (h 1 4) (h 0 3) (h 2 3) (h 1 3) (h 0 2) (h 0 1) (h 1 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 0 4) (h 2 4) (h 1 4) (h 0 3) (h 2 3) (h 1 3) (h 0 2) (h 0 1) (h 1 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 0, hh.2 4 2, hh.2 4 1, hh.2 3 0, hh.2 3 2, hh.2 3 1, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_116 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 1 4) (h 0 4) (h 2 4) (h 1 3) (h 0 3) (h 2 3) (h 0 1) (h 1 2) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 1 4) (h 0 4) (h 2 4) (h 1 3) (h 0 3) (h 2 3) (h 0 1) (h 1 2) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 1, hh.2 4 0, hh.2 4 2, hh.2 3 1, hh.2 3 0, hh.2 3 2, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 0 * Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_117 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 1 4) (h 2 4) (h 0 4) (h 1 3) (h 2 3) (h 0 3) (h 1 2) (h 0 1) (h 0 2)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 1 4) (h 2 4) (h 0 4) (h 1 3) (h 2 3) (h 0 3) (h 1 2) (h 0 1) (h 0 2) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 1, hh.2 4 2, hh.2 4 0, hh.2 3 1, hh.2 3 2, hh.2 3 0, hh.2 1 0, hh.2 2 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (2 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_118 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 2 4) (h 0 4) (h 1 4) (h 2 3) (h 0 3) (h 1 3) (h 0 2) (h 1 2) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 2 4) (h 0 4) (h 1 4) (h 2 3) (h 0 3) (h 1 3) (h 0 2) (h 1 2) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 2, hh.2 4 0, hh.2 4 1, hh.2 3 2, hh.2 3 0, hh.2 3 1, hh.2 2 0, hh.2 2 1]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 0 * Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)
lemma orb_shift_119 {g : GramEntries} (hg : UnitDiagonalSymmetric g)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    orb (fun h => P (h 3 4) (h 2 4) (h 1 4) (h 0 4) (h 2 3) (h 1 3) (h 0 3) (h 1 2) (h 0 2) (h 0 1)) g = orb (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) g := by
  have hpt : ∀ h, UnitDiagonalSymmetric h →
      P (h 3 4) (h 2 4) (h 1 4) (h 0 4) (h 2 3) (h 1 3) (h 0 3) (h 1 2) (h 0 2) (h 0 1) = (fun h' => P (h' 0 1) (h' 0 2) (h' 0 3) (h' 0 4) (h' 1 2) (h' 1 3) (h' 1 4) (h' 2 3) (h' 2 4) (h' 3 4)) (gPerm h (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4)) := by
    intro h hh
    dsimp only [gPerm, Equiv.Perm.coe_mul, Function.comp_apply]
    norm_num [Equiv.swap_apply_def]
    simp only [hh.2 4 3, hh.2 4 2, hh.2 4 1, hh.2 4 0, hh.2 3 2, hh.2 3 1, hh.2 3 0, hh.2 2 1, hh.2 2 0, hh.2 1 0]
  rw [← orb_comp_perm (fun h => P (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 4) g]
  exact Finset.sum_congr rfl fun σ _ => hpt (gPerm g σ) (gPerm_uds hg σ)

end
end FivePointMonotone.Solutions.Foundation.F4Proof
