import FivePointMonotone.Solutions.Foundation.F4.Part39

namespace FivePointMonotone.Solutions.Foundation.F4Proof

open FivePointMonotone FivePointMonotone.Foundation Finset
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def q5W_60 : ℤ := (Int.ofNat (nat_lit 98998158604489080820531524224148904775551265710368144189646972587561368894354740729247335674362106231703724925516271973176091323544598559838975338499848941791465770671334580727214556662763796736411354955609804520170809817301369671850381955286913377304390762379363627080))

def q5Term_60 : GramSOSTerm :=
  .minor (mkQ5Weight q5W_60) (Fin.succAboveEmb 0) (Fin.succAboveEmb 1) (fun h => (1 : ℝ))

private def t60_P0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * x0)

private def t60_P48 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x1))

private def t60_P60 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * ((x0 * x0) * x7)) + ((1 : ℝ) * ((x0 * x1) * x5)))

private def t60_P62 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((x0 * x1) * x5))

private def t60_P64 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((2 : ℝ) * (((x0 * x1) * x4) * x9)) + (((-1 : ℝ) * (((x0 * x1) * x5) * x8)) + ((1 : ℝ) * (((x0 * x0) * x7) * x8))))

private def t60_P65 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (((x0 * x1) * x5) * x8))

private def t60_P66 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * ((x0 * x0) * x7)) + ((1 : ℝ) * ((x0 * x1) * x5)))

private def t60_P68 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((x0 * x1) * x5))

private def t60_P70 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * (((x0 * x0) * x7) * x8))

private def t60_P72 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x1))

private def t60_P88 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (((x0 * x1) * x5) * x8))

private def t60_P89 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (((x0 * x1) * x5) * x8))

private def t60_P90 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((-1 : ℝ) * ((x0 * x0) * x7)) + ((1 : ℝ) * ((x0 * x1) * x5)))

private def t60_P92 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((x0 * x1) * x5))

private def t60_P94 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * (((x0 * x0) * x7) * x8))

private def t60_P96 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (x0 * x1))

private def t60_P112 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (((x0 * x1) * x5) * x8))

private def t60_P113 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * (((x0 * x1) * x5) * x8))

lemma q5Term_orb_60 {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    orb (fun h => GramSOSTerm.eval h q5Term_60) g =
      q5RealW q5W_60 * ((((((1 : ℤ) : ℝ) * orbS1 g) + ((((-3 : ℤ) : ℝ) * orbS42 g) + (((3 : ℤ) : ℝ) * orbS44 g))) + (((((-3 : ℤ) : ℝ) * orbS46 g) + (((2 : ℤ) : ℝ) * orbS57 g)) + ((((6 : ℤ) : ℝ) * orbS58 g) + (((-6 : ℤ) : ℝ) * orbS60 g))))) := by
  have hpoint : ∀ h, UnitDiagonalSymmetric h → GramSOSTerm.eval h q5Term_60 = q5RealW q5W_60 * ((((((t60_P0 (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) + (t60_P48 (h 0 2) (h 1 2) (h 2 3) (h 2 4) (h 0 1) (h 0 3) (h 0 4) (h 1 3) (h 1 4) (h 3 4))) + ((t60_P60 (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4)) + (t60_P62 (h 2 3) (h 1 2) (h 0 2) (h 2 4) (h 1 3) (h 0 3) (h 3 4) (h 0 1) (h 1 4) (h 0 4)))) + (((t60_P64 (h 2 3) (h 2 4) (h 0 2) (h 1 2) (h 3 4) (h 0 3) (h 1 3) (h 0 4) (h 1 4) (h 0 1)) + (t60_P65 (h 2 3) (h 2 4) (h 1 2) (h 0 2) (h 3 4) (h 1 3) (h 0 3) (h 1 4) (h 0 4) (h 0 1))) + ((t60_P66 (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3)) + ((t60_P68 (h 2 4) (h 1 2) (h 0 2) (h 2 3) (h 1 4) (h 0 4) (h 3 4) (h 0 1) (h 1 3) (h 0 3)) + (t60_P70 (h 2 4) (h 2 3) (h 0 2) (h 1 2) (h 3 4) (h 0 4) (h 1 4) (h 0 3) (h 1 3) (h 0 1)))))) + ((((t60_P72 (h 0 3) (h 1 3) (h 2 3) (h 3 4) (h 0 1) (h 0 2) (h 0 4) (h 1 2) (h 1 4) (h 2 4)) + (t60_P88 (h 2 3) (h 3 4) (h 0 3) (h 1 3) (h 2 4) (h 0 2) (h 1 2) (h 0 4) (h 1 4) (h 0 1))) + ((t60_P89 (h 2 3) (h 3 4) (h 1 3) (h 0 3) (h 2 4) (h 1 2) (h 0 2) (h 1 4) (h 0 4) (h 0 1)) + (t60_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2)))) + (((t60_P92 (h 3 4) (h 1 3) (h 0 3) (h 2 3) (h 1 4) (h 0 4) (h 2 4) (h 0 1) (h 1 2) (h 0 2)) + (t60_P94 (h 3 4) (h 2 3) (h 0 3) (h 1 3) (h 2 4) (h 0 4) (h 1 4) (h 0 2) (h 1 2) (h 0 1))) + ((t60_P96 (h 0 4) (h 1 4) (h 2 4) (h 3 4) (h 0 1) (h 0 2) (h 0 3) (h 1 2) (h 1 3) (h 2 3)) + ((t60_P112 (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1)) + (t60_P113 (h 2 4) (h 3 4) (h 1 4) (h 0 4) (h 2 3) (h 1 2) (h 0 2) (h 1 3) (h 0 3) (h 0 1)))))))) := by
    intro h hh
    dsimp only [q5Term_60, GramSOSTerm.eval]
    rw [det_0_1_eq hh, cast_mkQ5Weight, mul_assoc]
    refine congrArg (q5RealW q5W_60 * ·) ?_
    dsimp only [t60_P0, t60_P48, t60_P60, t60_P62, t60_P64, t60_P65, t60_P66, t60_P68, t60_P70, t60_P72, t60_P88, t60_P89, t60_P90, t60_P92, t60_P94, t60_P96, t60_P112, t60_P113]
    ring
  have horb : orb (fun h => GramSOSTerm.eval h q5Term_60) g =
      q5RealW q5W_60 * orb (fun h => (((((t60_P0 (h 0 1) (h 0 2) (h 0 3) (h 0 4) (h 1 2) (h 1 3) (h 1 4) (h 2 3) (h 2 4) (h 3 4)) + (t60_P48 (h 0 2) (h 1 2) (h 2 3) (h 2 4) (h 0 1) (h 0 3) (h 0 4) (h 1 3) (h 1 4) (h 3 4))) + ((t60_P60 (h 2 3) (h 0 2) (h 1 2) (h 2 4) (h 0 3) (h 1 3) (h 3 4) (h 0 1) (h 0 4) (h 1 4)) + (t60_P62 (h 2 3) (h 1 2) (h 0 2) (h 2 4) (h 1 3) (h 0 3) (h 3 4) (h 0 1) (h 1 4) (h 0 4)))) + (((t60_P64 (h 2 3) (h 2 4) (h 0 2) (h 1 2) (h 3 4) (h 0 3) (h 1 3) (h 0 4) (h 1 4) (h 0 1)) + (t60_P65 (h 2 3) (h 2 4) (h 1 2) (h 0 2) (h 3 4) (h 1 3) (h 0 3) (h 1 4) (h 0 4) (h 0 1))) + ((t60_P66 (h 2 4) (h 0 2) (h 1 2) (h 2 3) (h 0 4) (h 1 4) (h 3 4) (h 0 1) (h 0 3) (h 1 3)) + ((t60_P68 (h 2 4) (h 1 2) (h 0 2) (h 2 3) (h 1 4) (h 0 4) (h 3 4) (h 0 1) (h 1 3) (h 0 3)) + (t60_P70 (h 2 4) (h 2 3) (h 0 2) (h 1 2) (h 3 4) (h 0 4) (h 1 4) (h 0 3) (h 1 3) (h 0 1)))))) + ((((t60_P72 (h 0 3) (h 1 3) (h 2 3) (h 3 4) (h 0 1) (h 0 2) (h 0 4) (h 1 2) (h 1 4) (h 2 4)) + (t60_P88 (h 2 3) (h 3 4) (h 0 3) (h 1 3) (h 2 4) (h 0 2) (h 1 2) (h 0 4) (h 1 4) (h 0 1))) + ((t60_P89 (h 2 3) (h 3 4) (h 1 3) (h 0 3) (h 2 4) (h 1 2) (h 0 2) (h 1 4) (h 0 4) (h 0 1)) + (t60_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2)))) + (((t60_P92 (h 3 4) (h 1 3) (h 0 3) (h 2 3) (h 1 4) (h 0 4) (h 2 4) (h 0 1) (h 1 2) (h 0 2)) + (t60_P94 (h 3 4) (h 2 3) (h 0 3) (h 1 3) (h 2 4) (h 0 4) (h 1 4) (h 0 2) (h 1 2) (h 0 1))) + ((t60_P96 (h 0 4) (h 1 4) (h 2 4) (h 3 4) (h 0 1) (h 0 2) (h 0 3) (h 1 2) (h 1 3) (h 2 3)) + ((t60_P112 (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1)) + (t60_P113 (h 2 4) (h 3 4) (h 1 4) (h 0 4) (h 2 3) (h 1 2) (h 0 2) (h 1 3) (h 0 3) (h 0 1)))))))) g := by
    rw [← orb_mul_const]
    exact Finset.sum_congr rfl fun σ _ => hpoint (gPerm g σ) (gPerm_uds hg σ)
  rw [horb]
  refine congrArg (q5RealW q5W_60 * ·) ?_
  have hs_48 := orb_shift_48 hg t60_P48
  have hs_60 := orb_shift_60 hg t60_P60
  have hs_62 := orb_shift_62 hg t60_P62
  have hs_64 := orb_shift_64 hg t60_P64
  have hs_65 := orb_shift_65 hg t60_P65
  have hs_66 := orb_shift_66 hg t60_P66
  have hs_68 := orb_shift_68 hg t60_P68
  have hs_70 := orb_shift_70 hg t60_P70
  have hs_72 := orb_shift_72 hg t60_P72
  have hs_88 := orb_shift_88 hg t60_P88
  have hs_89 := orb_shift_89 hg t60_P89
  have hs_90 := orb_shift_90 hg t60_P90
  have hs_92 := orb_shift_92 hg t60_P92
  have hs_94 := orb_shift_94 hg t60_P94
  have hs_96 := orb_shift_96 hg t60_P96
  have hs_112 := orb_shift_112 hg t60_P112
  have hs_113 := orb_shift_113 hg t60_P113
  simp only [orb_add]
  rw [hs_48, hs_60, hs_62, hs_64, hs_65, hs_66, hs_68, hs_70, hs_72, hs_88, hs_89, hs_90, hs_92, hs_94, hs_96, hs_112, hs_113]
  dsimp only [t60_P0, t60_P48, t60_P60, t60_P62, t60_P64, t60_P65, t60_P66, t60_P68, t60_P70, t60_P72, t60_P88, t60_P89, t60_P90, t60_P92, t60_P94, t60_P96, t60_P112, t60_P113]
  simp only [orb_add, orb_mul_const]
  dsimp only [orbS1, orbS42, orbS44, orbS46, orbS57, orbS58, orbS60]
  push_cast
  ring

def q5W_61 : ℤ := (Int.negSucc (nat_lit 306624098405552727855565385595782498923546878500148497196406946104414284163449112336151002015138913989520409447896917644371163558189160333163913335297369925295085473180687314671228492794542227752300981394695567534836389131196500450502704527523595892777889341728393513407))

def q5Term_61 : GramSOSTerm :=
  .minor (mkQ5Weight q5W_61) (Fin.succAboveEmb 0) (Fin.succAboveEmb 0) (fun h => h 3 4)

private def t61_P33 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x7))

private def t61_P81 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * (((x0 * x1) * x2) * x4))

private def t61_P82 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x1))

private def t61_P83 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((((x0 * x0) * x1) * x7) * x7))

private def t61_P88 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x1))

private def t61_P89 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((1 : ℝ) * ((((x0 * x0) * x1) * x7) * x7))

private def t61_P90 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((1 : ℝ) * x0) + ((-1 : ℝ) * ((x0 * x0) * x0)))

private def t61_P92 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * (((x0 * x0) * x1) * x4))

private def t61_P93 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  (((1 : ℝ) * ((((x0 * x0) * x0) * x7) * x7)) + (((-2 : ℝ) * ((((x0 * x0) * x1) * x5) * x7)) + ((-2 : ℝ) * ((((x0 * x1) * x2) * x4) * x5))))

private def t61_P94 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * (((x0 * x0) * x1) * x4))

private def t61_P95 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-2 : ℝ) * ((((x0 * x0) * x1) * x5) * x7))

private def t61_P105 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((2 : ℝ) * (((x0 * x1) * x2) * x4))

private def t61_P106 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x1))

private def t61_P112 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) : ℝ :=
  ((-1 : ℝ) * ((x0 * x0) * x1))

lemma q5Term_orb_61 {g : GramEntries} (hg : UnitDiagonalSymmetric g) :
    orb (fun h => GramSOSTerm.eval h q5Term_61) g =
      q5RealW q5W_61 * (((((((1 : ℤ) : ℝ) * orbS1 g) + (((-1 : ℤ) : ℝ) * orbS3 g)) + ((((1 : ℤ) : ℝ) * orbS16 g) + ((((-4 : ℤ) : ℝ) * orbS18 g) + (((4 : ℤ) : ℝ) * orbS30 g)))) + (((((-4 : ℤ) : ℝ) * orbS34 g) + (((2 : ℤ) : ℝ) * orbS37 g)) + ((((-1 : ℤ) : ℝ) * orbS42 g) + ((((4 : ℤ) : ℝ) * orbS50 g) + (((-2 : ℤ) : ℝ) * orbS51 g)))))) := by
  have hpoint : ∀ h, UnitDiagonalSymmetric h → GramSOSTerm.eval h q5Term_61 = q5RealW q5W_61 * (((((t61_P33 (h 1 2) (h 1 3) (h 1 4) (h 0 1) (h 2 3) (h 2 4) (h 0 2) (h 3 4) (h 0 3) (h 0 4)) + ((t61_P81 (h 1 3) (h 2 3) (h 3 4) (h 0 3) (h 1 2) (h 1 4) (h 0 1) (h 2 4) (h 0 2) (h 0 4)) + (t61_P82 (h 1 3) (h 3 4) (h 0 3) (h 2 3) (h 1 4) (h 0 1) (h 1 2) (h 0 4) (h 2 4) (h 0 2)))) + (((t61_P83 (h 1 3) (h 3 4) (h 2 3) (h 0 3) (h 1 4) (h 1 2) (h 0 1) (h 2 4) (h 0 4) (h 0 2)) + (t61_P88 (h 2 3) (h 3 4) (h 0 3) (h 1 3) (h 2 4) (h 0 2) (h 1 2) (h 0 4) (h 1 4) (h 0 1))) + ((t61_P89 (h 2 3) (h 3 4) (h 1 3) (h 0 3) (h 2 4) (h 1 2) (h 0 2) (h 1 4) (h 0 4) (h 0 1)) + (t61_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2))))) + (((t61_P92 (h 3 4) (h 1 3) (h 0 3) (h 2 3) (h 1 4) (h 0 4) (h 2 4) (h 0 1) (h 1 2) (h 0 2)) + ((t61_P93 (h 3 4) (h 1 3) (h 2 3) (h 0 3) (h 1 4) (h 2 4) (h 0 4) (h 1 2) (h 0 1) (h 0 2)) + (t61_P94 (h 3 4) (h 2 3) (h 0 3) (h 1 3) (h 2 4) (h 0 4) (h 1 4) (h 0 2) (h 1 2) (h 0 1)))) + (((t61_P95 (h 3 4) (h 2 3) (h 1 3) (h 0 3) (h 2 4) (h 1 4) (h 0 4) (h 1 2) (h 0 2) (h 0 1)) + (t61_P105 (h 1 4) (h 2 4) (h 3 4) (h 0 4) (h 1 2) (h 1 3) (h 0 1) (h 2 3) (h 0 2) (h 0 3))) + ((t61_P106 (h 1 4) (h 3 4) (h 0 4) (h 2 4) (h 1 3) (h 0 1) (h 1 2) (h 0 3) (h 2 3) (h 0 2)) + (t61_P112 (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1))))))) := by
    intro h hh
    dsimp only [q5Term_61, GramSOSTerm.eval]
    rw [det_0_0_eq hh, cast_mkQ5Weight, mul_assoc]
    refine congrArg (q5RealW q5W_61 * ·) ?_
    dsimp only [t61_P33, t61_P81, t61_P82, t61_P83, t61_P88, t61_P89, t61_P90, t61_P92, t61_P93, t61_P94, t61_P95, t61_P105, t61_P106, t61_P112]
    ring
  have horb : orb (fun h => GramSOSTerm.eval h q5Term_61) g =
      q5RealW q5W_61 * orb (fun h => ((((t61_P33 (h 1 2) (h 1 3) (h 1 4) (h 0 1) (h 2 3) (h 2 4) (h 0 2) (h 3 4) (h 0 3) (h 0 4)) + ((t61_P81 (h 1 3) (h 2 3) (h 3 4) (h 0 3) (h 1 2) (h 1 4) (h 0 1) (h 2 4) (h 0 2) (h 0 4)) + (t61_P82 (h 1 3) (h 3 4) (h 0 3) (h 2 3) (h 1 4) (h 0 1) (h 1 2) (h 0 4) (h 2 4) (h 0 2)))) + (((t61_P83 (h 1 3) (h 3 4) (h 2 3) (h 0 3) (h 1 4) (h 1 2) (h 0 1) (h 2 4) (h 0 4) (h 0 2)) + (t61_P88 (h 2 3) (h 3 4) (h 0 3) (h 1 3) (h 2 4) (h 0 2) (h 1 2) (h 0 4) (h 1 4) (h 0 1))) + ((t61_P89 (h 2 3) (h 3 4) (h 1 3) (h 0 3) (h 2 4) (h 1 2) (h 0 2) (h 1 4) (h 0 4) (h 0 1)) + (t61_P90 (h 3 4) (h 0 3) (h 1 3) (h 2 3) (h 0 4) (h 1 4) (h 2 4) (h 0 1) (h 0 2) (h 1 2))))) + (((t61_P92 (h 3 4) (h 1 3) (h 0 3) (h 2 3) (h 1 4) (h 0 4) (h 2 4) (h 0 1) (h 1 2) (h 0 2)) + ((t61_P93 (h 3 4) (h 1 3) (h 2 3) (h 0 3) (h 1 4) (h 2 4) (h 0 4) (h 1 2) (h 0 1) (h 0 2)) + (t61_P94 (h 3 4) (h 2 3) (h 0 3) (h 1 3) (h 2 4) (h 0 4) (h 1 4) (h 0 2) (h 1 2) (h 0 1)))) + (((t61_P95 (h 3 4) (h 2 3) (h 1 3) (h 0 3) (h 2 4) (h 1 4) (h 0 4) (h 1 2) (h 0 2) (h 0 1)) + (t61_P105 (h 1 4) (h 2 4) (h 3 4) (h 0 4) (h 1 2) (h 1 3) (h 0 1) (h 2 3) (h 0 2) (h 0 3))) + ((t61_P106 (h 1 4) (h 3 4) (h 0 4) (h 2 4) (h 1 3) (h 0 1) (h 1 2) (h 0 3) (h 2 3) (h 0 2)) + (t61_P112 (h 2 4) (h 3 4) (h 0 4) (h 1 4) (h 2 3) (h 0 2) (h 1 2) (h 0 3) (h 1 3) (h 0 1))))))) g := by
    rw [← orb_mul_const]
    exact Finset.sum_congr rfl fun σ _ => hpoint (gPerm g σ) (gPerm_uds hg σ)
  rw [horb]
  refine congrArg (q5RealW q5W_61 * ·) ?_
  have hs_33 := orb_shift_33 hg t61_P33
  have hs_81 := orb_shift_81 hg t61_P81
  have hs_82 := orb_shift_82 hg t61_P82
  have hs_83 := orb_shift_83 hg t61_P83
  have hs_88 := orb_shift_88 hg t61_P88
  have hs_89 := orb_shift_89 hg t61_P89
  have hs_90 := orb_shift_90 hg t61_P90
  have hs_92 := orb_shift_92 hg t61_P92
  have hs_93 := orb_shift_93 hg t61_P93
  have hs_94 := orb_shift_94 hg t61_P94
  have hs_95 := orb_shift_95 hg t61_P95
  have hs_105 := orb_shift_105 hg t61_P105
  have hs_106 := orb_shift_106 hg t61_P106
  have hs_112 := orb_shift_112 hg t61_P112
  simp only [orb_add]
  rw [hs_33, hs_81, hs_82, hs_83, hs_88, hs_89, hs_90, hs_92, hs_93, hs_94, hs_95, hs_105, hs_106, hs_112]
  dsimp only [t61_P33, t61_P81, t61_P82, t61_P83, t61_P88, t61_P89, t61_P90, t61_P92, t61_P93, t61_P94, t61_P95, t61_P105, t61_P106, t61_P112]
  simp only [orb_add, orb_mul_const]
  dsimp only [orbS1, orbS3, orbS16, orbS18, orbS30, orbS34, orbS37, orbS42, orbS50, orbS51]
  push_cast
  ring

end
end FivePointMonotone.Solutions.Foundation.F4Proof
