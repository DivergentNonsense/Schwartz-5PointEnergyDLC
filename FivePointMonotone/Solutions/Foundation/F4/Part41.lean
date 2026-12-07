import FivePointMonotone.Solutions.Foundation.F4.Part40

namespace FivePointMonotone.Solutions.Foundation.F4Proof

open FivePointMonotone FivePointMonotone.Foundation Finset
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def q5W_62 : ℤ := (Int.negSucc (nat_lit 302609736112216984489841877650288718357422545709259182220999662431519668810151662571773724139340949000158043312554678626031385566382099898922714230655825886672661483896463259642622690461657623791670929333808466127411003762813256099722787225721147780273741309063887326553))

def q5Term_62 : GramSOSTerm :=
  .minor (mkQ5Weight q5W_62) (Fin.succAboveEmb 0) (Fin.succAboveEmb 0) (fun h => (1 : ℝ))

private def t62_P0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * (1 : ℝ))

private def t62_P30 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x0))

private def t62_P32 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * ((x0 * x1) * x4))

private def t62_P33 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((1 : ℝ) * (((x0 * x0) * x7) * x7)) + ((-2 : ℝ) * (((x0 * x1) * x5) * x7)))

private def t62_P34 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * ((x0 * x1) * x4))

private def t62_P35 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-2 : ℝ) * (((x0 * x1) * x5) * x7))

private def t62_P36 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x0))

private def t62_P39 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * (((x0 * x0) * x7) * x7))

private def t62_P40 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * ((x0 * x1) * x4))

private def t62_P41 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-2 : ℝ) * (((x0 * x1) * x5) * x7))

private def t62_P42 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x0))

private def t62_P45 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * (((x0 * x0) * x7) * x7))

private def t62_P60 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x0))

private def t62_P64 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * ((x0 * x1) * x4))

private def t62_P66 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x0))

private def t62_P90 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x0))

lemma q5Term_orb_62 {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    orb (fun h => GramSOSTerm.eval h q5Term_62) g =
      q5RealW q5W_62 * ((((((1 : ℤ) : ℝ) * orbS0 g) + (((-6 : ℤ) : ℝ) * orbS2 g)) + ((((3 : ℤ) : ℝ) * orbS43 g) + ((((8 : ℤ) : ℝ) * orbS56 g) + (((-6 : ℤ) : ℝ) * orbS59 g))))) := by
  have hpoint : ∀ h, UnitDiagonalSymmetric h → GramSOSTerm.eval h q5Term_62 = q5RealW q5W_62 * ((((((t62_P0 (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) + (t62_P30 (h 1 2) (h 0 1) (h 1 3) (h 1 4) (h 0 2) (h 2 3) (h 2 4) (h 0 3) (h 0 4) (h 3 4))) + ((t62_P32 (h 1 2) (h 1 3) (h 0 1) (h 1 4) (h 2 3) (h 0 2) (h 2 4) (h 0 3) (h 3 4) (h 0 4)) + (t62_P33 (h 1 2) (h 1 3) (h 1 4) (h 0 1) (h 2 3) (h 2 4) (h 0 2) (h 3 4) (h 0 3) (h 0 4)))) + (((t62_P34 (h 1 2) (h 1 4) (h 0 1) (h 1 3) (h 2 4) (h 0 2) (h 2 3) (h 0 4) (h 3 4) (h 0 3)) + (t62_P35 (h 1 2) (h 1 4) (h 1 3) (h 0 1) (h 2 4) (h 2 3) (h 0 2) (h 3 4) (h 0 4) (h 0 3))) + ((t62_P36 (h 1 3) (h 0 1) (h 1 2) (h 1 4) (h 0 3) (h 2 3) (h 3 4) (h 0 2) (h 0 4) (h 2 4)) + (t62_P39 (h 1 3) (h 1 2) (h 1 4) (h 0 1) (h 2 3) (h 3 4) (h 0 3) (h 2 4) (h 0 2) (h 0 4))))) + ((((t62_P40 (h 1 3) (h 1 4) (h 0 1) (h 1 2) (h 3 4) (h 0 3) (h 2 3) (h 0 4) (h 2 4) (h 0 2)) + (t62_P41 (h 1 3) (h 1 4) (h 1 2) (h 0 1) (h 3 4) (h 2 3) (h 0 3) (h 2 4) (h 0 4) (h 0 2))) + ((t62_P42 (h 1 4) (h 0 1) (h 1 2) (h 1 3) (h 0 4) (h 2 4) (h 3 4) (h 0 2) (h 0 3) (h 2 3)) + (t62_P45 (h 1 4) (h 1 2) (h 1 3) (h 0 1) (h 2 4) (h 3 4) (h 0 4) (h 2 3) (h 0 2) (h 0 3)))) + (((t62_P60 (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4)) + (t62_P64 (h 2 3) (h 2 4) (h 0 2) (h 1 2) (h 3 4) (h 0 3) (h 1 3) (h 0 4) (h 1 4) (h 0 1))) + ((t62_P66 (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3)) + (t62_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2))))))) := by
    intro h hh
    dsimp only [q5Term_62, GramSOSTerm.eval]
    rw [det_0_0_eq hh, cast_mkQ5Weight, mul_assoc]
    refine congrArg (q5RealW q5W_62 * ·) ?_
    dsimp only [t62_P0, t62_P30, t62_P32, t62_P33, t62_P34, t62_P35, t62_P36, t62_P39, t62_P40, t62_P41, t62_P42, t62_P45, t62_P60, t62_P64, t62_P66, t62_P90]
    ring
  have horb : orb (fun h => GramSOSTerm.eval h q5Term_62) g =
      q5RealW q5W_62 * orb (fun h => (((((t62_P0 (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) + (t62_P30 (h 1 2) (h 0 1) (h 1 3) (h 1 4) (h 0 2) (h 2 3) (h 2 4) (h 0 3) (h 0 4) (h 3 4))) + ((t62_P32 (h 1 2) (h 1 3) (h 0 1) (h 1 4) (h 2 3) (h 0 2) (h 2 4) (h 0 3) (h 3 4) (h 0 4)) + (t62_P33 (h 1 2) (h 1 3) (h 1 4) (h 0 1) (h 2 3) (h 2 4) (h 0 2) (h 3 4) (h 0 3) (h 0 4)))) + (((t62_P34 (h 1 2) (h 1 4) (h 0 1) (h 1 3) (h 2 4) (h 0 2) (h 2 3) (h 0 4) (h 3 4) (h 0 3)) + (t62_P35 (h 1 2) (h 1 4) (h 1 3) (h 0 1) (h 2 4) (h 2 3) (h 0 2) (h 3 4) (h 0 4) (h 0 3))) + ((t62_P36 (h 1 3) (h 0 1) (h 1 2) (h 1 4) (h 0 3) (h 2 3) (h 3 4) (h 0 2) (h 0 4) (h 2 4)) + (t62_P39 (h 1 3) (h 1 2) (h 1 4) (h 0 1) (h 2 3) (h 3 4) (h 0 3) (h 2 4) (h 0 2) (h 0 4))))) + ((((t62_P40 (h 1 3) (h 1 4) (h 0 1) (h 1 2) (h 3 4) (h 0 3) (h 2 3) (h 0 4) (h 2 4) (h 0 2)) + (t62_P41 (h 1 3) (h 1 4) (h 1 2) (h 0 1) (h 3 4) (h 2 3) (h 0 3) (h 2 4) (h 0 4) (h 0 2))) + ((t62_P42 (h 1 4) (h 0 1) (h 1 2) (h 1 3) (h 0 4) (h 2 4) (h 3 4) (h 0 2) (h 0 3) (h 2 3)) + (t62_P45 (h 1 4) (h 1 2) (h 1 3) (h 0 1) (h 2 4) (h 3 4) (h 0 4) (h 2 3) (h 0 2) (h 0 3)))) + (((t62_P60 (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4)) + (t62_P64 (h 2 3) (h 2 4) (h 0 2) (h 1 2) (h 3 4) (h 0 3) (h 1 3) (h 0 4) (h 1 4) (h 0 1))) + ((t62_P66 (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3)) + (t62_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2))))))) g := by
    rw [← orb_mul_const]
    exact Finset.sum_congr rfl fun σ _ => hpoint (gPerm g σ) (gPerm_uds hg σ)
  rw [horb]
  refine congrArg (q5RealW q5W_62 * ·) ?_
  have hs_30 := orb_shift_30 hg t62_P30
  have hs_32 := orb_shift_32 hg t62_P32
  have hs_33 := orb_shift_33 hg t62_P33
  have hs_34 := orb_shift_34 hg t62_P34
  have hs_35 := orb_shift_35 hg t62_P35
  have hs_36 := orb_shift_36 hg t62_P36
  have hs_39 := orb_shift_39 hg t62_P39
  have hs_40 := orb_shift_40 hg t62_P40
  have hs_41 := orb_shift_41 hg t62_P41
  have hs_42 := orb_shift_42 hg t62_P42
  have hs_45 := orb_shift_45 hg t62_P45
  have hs_60 := orb_shift_60 hg t62_P60
  have hs_64 := orb_shift_64 hg t62_P64
  have hs_66 := orb_shift_66 hg t62_P66
  have hs_90 := orb_shift_90 hg t62_P90
  simp only [orb_add]
  rw [hs_30, hs_32, hs_33, hs_34, hs_35, hs_36, hs_39, hs_40, hs_41, hs_42, hs_45, hs_60, hs_64, hs_66, hs_90]
  dsimp only [t62_P0, t62_P30, t62_P32, t62_P33, t62_P34, t62_P35, t62_P36, t62_P39, t62_P40, t62_P41, t62_P42, t62_P45, t62_P60, t62_P64, t62_P66, t62_P90]
  simp only [orb_add, orb_mul_const]
  dsimp only [orbS0, orbS2, orbS43, orbS56, orbS59]
  push_cast
  ring

end
end FivePointMonotone.Solutions.Foundation.F4Proof
