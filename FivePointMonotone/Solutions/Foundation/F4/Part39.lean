import FivePointMonotone.Solutions.Foundation.F4.Part38

namespace FivePointMonotone.Solutions.Foundation.F4Proof

open FivePointMonotone FivePointMonotone.Foundation Finset
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def q5W_58 : ℤ := (Int.ofNat (nat_lit 42073034059642895801024275025888992117008479407771249586059291079798539928704191938697471690029185153481829623016911616920106442406722893146431208183046321380082508745448858244950080948982053278717942168212424709816594935740355036532898748084935540315609526725834345020))

def q5Term_58 : GramSOSTerm :=
  .minor (mkQ5Weight q5W_58) (Fin.succAboveEmb 0) (Fin.succAboveEmb 1) (fun h => h 0 1)

private def t58_P0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((((1 : ℝ) * (x0 * x0)) + (((-1 : ℝ) * (((x0 * x0) * x7) * x7)) + ((2 : ℝ) * ((((x0 * x0) * x7) * x8) * x9)))) + (((-1 : ℝ) * ((x0 * x1) * x4)) + (((1 : ℝ) * (((x0 * x1) * x5) * x7)) + ((-1 : ℝ) * ((((x0 * x1) * x5) * x8) * x9)))))

private def t58_P1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * (((x0 * x0) * x7) * x7)) + (((-1 : ℝ) * ((((x0 * x1) * x5) * x8) * x9)) + ((1 : ℝ) * (((x0 * x1) * x5) * x7))))

private def t58_P2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((1 : ℝ) * (((x0 * x1) * x5) * x7)) + (((-1 : ℝ) * ((((x0 * x1) * x5) * x8) * x9)) + ((-1 : ℝ) * ((x0 * x1) * x4))))

private def t58_P3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * (((x0 * x0) * x7) * x7)) + (((-1 : ℝ) * ((((x0 * x1) * x5) * x8) * x9)) + ((1 : ℝ) * (((x0 * x1) * x5) * x7))))

private def t58_P4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * ((((x0 * x1) * x5) * x8) * x9)) + (((1 : ℝ) * (((x0 * x1) * x5) * x7)) + ((-1 : ℝ) * ((x0 * x1) * x4))))

private def t58_P5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * ((((x0 * x1) * x5) * x8) * x9)) + ((1 : ℝ) * (((x0 * x1) * x5) * x7)))

private def t58_P60 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((((x0 * x0) * x7) * x8) * x9))

private def t58_P66 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((((x0 * x0) * x7) * x8) * x9))

private def t58_P90 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((((x0 * x0) * x7) * x8) * x9))

lemma q5Term_orb_58 {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    orb (fun h => GramSOSTerm.eval h q5Term_58) g =
      q5RealW q5W_58 * ((((((1 : ℤ) : ℝ) * orbS2 g) + ((((-3 : ℤ) : ℝ) * orbS43 g) + (((5 : ℤ) : ℝ) * orbS45 g))) + ((((-3 : ℤ) : ℝ) * orbS56 g) + ((((6 : ℤ) : ℝ) * orbS59 g) + (((-6 : ℤ) : ℝ) * orbS61 g))))) := by
  have hpoint : ∀ h, UnitDiagonalSymmetric h → GramSOSTerm.eval h q5Term_58 = q5RealW q5W_58 * (((((t58_P0 (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) + (t58_P1 (h 0 1) (h 0 2) (h 0 4) (h 0 3) (h 1 2) (h 1 4) (h 1 3) (h 2 4) (h 2 3) (h 3 4))) + ((t58_P2 (h 0 1) (h 0 3) (h 0 2) (h 0 4) (h 1 3) (h 1 2) (h 1 4) (h 2 3) (h 3 4) (h 2 4)) + (t58_P3 (h 0 1) (h 0 3) (h 0 4) (h 0 2) (h 1 3) (h 1 4) (h 1 2) (h 3 4) (h 2 3) (h 2 4)))) + (((t58_P4 (h 0 1) (h 0 4) (h 0 2) (h 0 3) (h 1 4) (h 1 2) (h 1 3) (h 2 4) (h 3 4) (h 2 3)) + (t58_P5 (h 0 1) (h 0 4) (h 0 3) (h 0 2) (h 1 4) (h 1 3) (h 1 2) (h 3 4) (h 2 4) (h 2 3))) + ((t58_P60 (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4)) + ((t58_P66 (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3)) + (t58_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2))))))) := by
    intro h hh
    dsimp only [q5Term_58, GramSOSTerm.eval]
    rw [det_0_1_eq hh, cast_mkQ5Weight, mul_assoc]
    refine congrArg (q5RealW q5W_58 * ·) ?_
    dsimp only [t58_P0, t58_P1, t58_P2, t58_P3, t58_P4, t58_P5, t58_P60, t58_P66, t58_P90]
    ring
  have horb : orb (fun h => GramSOSTerm.eval h q5Term_58) g =
      q5RealW q5W_58 * orb (fun h => ((((t58_P0 (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) + (t58_P1 (h 0 1) (h 0 2) (h 0 4) (h 0 3) (h 1 2) (h 1 4) (h 1 3) (h 2 4) (h 2 3) (h 3 4))) + ((t58_P2 (h 0 1) (h 0 3) (h 0 2) (h 0 4) (h 1 3) (h 1 2) (h 1 4) (h 2 3) (h 3 4) (h 2 4)) + (t58_P3 (h 0 1) (h 0 3) (h 0 4) (h 0 2) (h 1 3) (h 1 4) (h 1 2) (h 3 4) (h 2 3) (h 2 4)))) + (((t58_P4 (h 0 1) (h 0 4) (h 0 2) (h 0 3) (h 1 4) (h 1 2) (h 1 3) (h 2 4) (h 3 4) (h 2 3)) + (t58_P5 (h 0 1) (h 0 4) (h 0 3) (h 0 2) (h 1 4) (h 1 3) (h 1 2) (h 3 4) (h 2 4) (h 2 3))) + ((t58_P60 (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4)) + ((t58_P66 (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3)) + (t58_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2))))))) g := by
    rw [← orb_mul_const]
    exact Finset.sum_congr rfl fun σ _ => hpoint (gPerm g σ) (gPerm_uds hg σ)
  rw [horb]
  refine congrArg (q5RealW q5W_58 * ·) ?_
  have hs_1 := orb_shift_1 hg t58_P1
  have hs_2 := orb_shift_2 hg t58_P2
  have hs_3 := orb_shift_3 hg t58_P3
  have hs_4 := orb_shift_4 hg t58_P4
  have hs_5 := orb_shift_5 hg t58_P5
  have hs_60 := orb_shift_60 hg t58_P60
  have hs_66 := orb_shift_66 hg t58_P66
  have hs_90 := orb_shift_90 hg t58_P90
  simp only [orb_add]
  rw [hs_1, hs_2, hs_3, hs_4, hs_5, hs_60, hs_66, hs_90]
  dsimp only [t58_P0, t58_P1, t58_P2, t58_P3, t58_P4, t58_P5, t58_P60, t58_P66, t58_P90]
  simp only [orb_add, orb_mul_const]
  dsimp only [orbS2, orbS43, orbS45, orbS56, orbS59, orbS61]
  push_cast
  ring

def q5W_59 : ℤ := (Int.ofNat (nat_lit 176244006067862646731413043649779938739058561867126936327826045670962980905058736109603116230034083016483324929411021387204698095521398909345017835997112756549127013130864978268620359799772657846923090379308071317794304543659211022622608192384580115062105999333031619310))

def q5Term_59 : GramSOSTerm :=
  .minor (mkQ5Weight q5W_59) (Fin.succAboveEmb 0) (Fin.succAboveEmb 0) (fun h => h 0 4)

private def t59_P18 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * x0)

private def t59_P31 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x7))

private def t59_P32 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * (((x0 * x1) * x4) * x9))

private def t59_P37 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x7))

private def t59_P61 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x7))

private def t59_P102 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * ((x0 * x0) * x1)) + ((1 : ℝ) * ((((x0 * x0) * x1) * x9) * x9)))

private def t59_P104 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((2 : ℝ) * (((x0 * x1) * x2) * x4)) + ((-2 : ℝ) * ((((x0 * x1) * x2) * x6) * x8)))

private def t59_P106 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-2 : ℝ) * ((((x0 * x1) * x2) * x6) * x8)) + ((2 : ℝ) * (((x0 * x1) * x2) * x4)))

private def t59_P108 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((1 : ℝ) * ((((x0 * x0) * x1) * x9) * x9)) + ((-1 : ℝ) * ((x0 * x0) * x1)))

private def t59_P112 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-2 : ℝ) * ((((x0 * x1) * x2) * x6) * x8)) + ((2 : ℝ) * (((x0 * x1) * x2) * x4)))

private def t59_P114 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((1 : ℝ) * ((((x0 * x0) * x1) * x9) * x9)) + ((-1 : ℝ) * ((x0 * x0) * x1)))

lemma q5Term_orb_59 {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    orb (fun h => GramSOSTerm.eval h q5Term_59) g =
      q5RealW q5W_59 * ((((((1 : ℤ) : ℝ) * orbS1 g) + ((((-3 : ℤ) : ℝ) * orbS18 g) + (((3 : ℤ) : ℝ) * orbS41 g))) + (((((-3 : ℤ) : ℝ) * orbS42 g) + (((6 : ℤ) : ℝ) * orbS50 g)) + ((((-6 : ℤ) : ℝ) * orbS55 g) + (((2 : ℤ) : ℝ) * orbS57 g))))) := by
  have hpoint : ∀ h, UnitDiagonalSymmetric h → GramSOSTerm.eval h q5Term_59 = q5RealW q5W_59 * (((((t59_P18 (h 0 4) (h 0 1) (h 0 2) (h 0 3) (h 1 4) (h 2 4) (h 3 4) (h 1 2) (h 1 3) (h 2 3)) + (t59_P31 (h 1 2) (h 0 1) (h 1 4) (h 1 3) (h 0 2) (h 2 4) (h 2 3) (h 0 4) (h 0 3) (h 3 4))) + ((t59_P32 (h 1 2) (h 1 3) (h 0 1) (h 1 4) (h 2 3) (h 0 2) (h 2 4) (h 0 3) (h 3 4) (h 0 4)) + ((t59_P37 (h 1 3) (h 0 1) (h 1 4) (h 1 2) (h 0 3) (h 3 4) (h 2 3) (h 0 4) (h 0 2) (h 2 4)) + (t59_P61 (h 2 3) (h 0 2) (h 2 4) (h 1 2) (h 0 3) (h 3 4) (h 1 3) (h 0 4) (h 0 1) (h 1 4))))) + (((t59_P102 (h 1 4) (h 0 4) (h 2 4) (h 3 4) (h 0 1) (h 1 2) (h 1 3) (h 0 2) (h 0 3) (h 2 3)) + ((t59_P104 (h 1 4) (h 2 4) (h 0 4) (h 3 4) (h 1 2) (h 0 1) (h 1 3) (h 0 2) (h 2 3) (h 0 3)) + (t59_P106 (h 1 4) (h 3 4) (h 0 4) (h 2 4) (h 1 3) (h 0 1) (h 1 2) (h 0 3) (h 2 3) (h 0 2)))) + ((t59_P108 (h 2 4) (h 0 4) (h 1 4) (h 3 4) (h 0 2) (h 1 2) (h 2 3) (h 0 1) (h 0 3) (h 1 3)) + ((t59_P112 (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1)) + (t59_P114 (h 3 4) (h 0 4) (h 1 4) (h 2 4) (h 0 3) (h 1 3) (h 2 3) (h 0 1) (h 0 2) (h 1 2))))))) := by
    intro h hh
    dsimp only [q5Term_59, GramSOSTerm.eval]
    rw [det_0_0_eq hh, cast_mkQ5Weight, mul_assoc]
    refine congrArg (q5RealW q5W_59 * ·) ?_
    dsimp only [t59_P18, t59_P31, t59_P32, t59_P37, t59_P61, t59_P102, t59_P104, t59_P106, t59_P108, t59_P112, t59_P114]
    ring
  have horb : orb (fun h => GramSOSTerm.eval h q5Term_59) g =
      q5RealW q5W_59 * orb (fun h => ((((t59_P18 (h 0 4) (h 0 1) (h 0 2) (h 0 3) (h 1 4) (h 2 4) (h 3 4) (h 1 2) (h 1 3) (h 2 3)) + (t59_P31 (h 1 2) (h 0 1) (h 1 4) (h 1 3) (h 0 2) (h 2 4) (h 2 3) (h 0 4) (h 0 3) (h 3 4))) + ((t59_P32 (h 1 2) (h 1 3) (h 0 1) (h 1 4) (h 2 3) (h 0 2) (h 2 4) (h 0 3) (h 3 4) (h 0 4)) + ((t59_P37 (h 1 3) (h 0 1) (h 1 4) (h 1 2) (h 0 3) (h 3 4) (h 2 3) (h 0 4) (h 0 2) (h 2 4)) + (t59_P61 (h 2 3) (h 0 2) (h 2 4) (h 1 2) (h 0 3) (h 3 4) (h 1 3) (h 0 4) (h 0 1) (h 1 4))))) + (((t59_P102 (h 1 4) (h 0 4) (h 2 4) (h 3 4) (h 0 1) (h 1 2) (h 1 3) (h 0 2) (h 0 3) (h 2 3)) + ((t59_P104 (h 1 4) (h 2 4) (h 0 4) (h 3 4) (h 1 2) (h 0 1) (h 1 3) (h 0 2) (h 2 3) (h 0 3)) + (t59_P106 (h 1 4) (h 3 4) (h 0 4) (h 2 4) (h 1 3) (h 0 1) (h 1 2) (h 0 3) (h 2 3) (h 0 2)))) + ((t59_P108 (h 2 4) (h 0 4) (h 1 4) (h 3 4) (h 0 2) (h 1 2) (h 2 3) (h 0 1) (h 0 3) (h 1 3)) + ((t59_P112 (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1)) + (t59_P114 (h 3 4) (h 0 4) (h 1 4) (h 2 4) (h 0 3) (h 1 3) (h 2 3) (h 0 1) (h 0 2) (h 1 2))))))) g := by
    rw [← orb_mul_const]
    exact Finset.sum_congr rfl fun σ _ => hpoint (gPerm g σ) (gPerm_uds hg σ)
  rw [horb]
  refine congrArg (q5RealW q5W_59 * ·) ?_
  have hs_18 := orb_shift_18 hg t59_P18
  have hs_31 := orb_shift_31 hg t59_P31
  have hs_32 := orb_shift_32 hg t59_P32
  have hs_37 := orb_shift_37 hg t59_P37
  have hs_61 := orb_shift_61 hg t59_P61
  have hs_102 := orb_shift_102 hg t59_P102
  have hs_104 := orb_shift_104 hg t59_P104
  have hs_106 := orb_shift_106 hg t59_P106
  have hs_108 := orb_shift_108 hg t59_P108
  have hs_112 := orb_shift_112 hg t59_P112
  have hs_114 := orb_shift_114 hg t59_P114
  simp only [orb_add]
  rw [hs_18, hs_31, hs_32, hs_37, hs_61, hs_102, hs_104, hs_106, hs_108, hs_112, hs_114]
  dsimp only [t59_P18, t59_P31, t59_P32, t59_P37, t59_P61, t59_P102, t59_P104, t59_P106, t59_P108, t59_P112, t59_P114]
  simp only [orb_add, orb_mul_const]
  dsimp only [orbS1, orbS18, orbS41, orbS42, orbS50, orbS55, orbS57]
  push_cast
  ring

end
end FivePointMonotone.Solutions.Foundation.F4Proof
