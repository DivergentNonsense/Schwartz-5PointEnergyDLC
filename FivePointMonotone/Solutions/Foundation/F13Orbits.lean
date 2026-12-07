import FivePointMonotone.Solutions.Foundation.F13Rows
import FivePointMonotone.Solutions.Foundation.GramOrbitBuckets
import Mathlib.Tactic.Eval
import Lean.Meta.Sym.Arith.ToExpr

/-!
# Closed orbit proof for the sixth-degree Gram defect

This file uses only the public q6 data in `F13Rows.lean`.  The normalized
defect is evaluated as a closed polynomial and its 2567 monomials are checked in
small independent compact-witness chunks.
-/

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation GramWitness GramOrbitCheck
noncomputable section
namespace LowGram

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def q6OrbitCache : Poly :=
  eval% toPoly (defect 6 q6Den q6Eps q6Rows)

def q6OrbitWitnesses : List GramOrbitBuckets.CompactMonomialWitness :=
  eval% GramOrbitBuckets.canonicalCompactWitnesses q6OrbitCache

abbrev Q6CheckedChunk := GramOrbitBuckets.CheckedCompactWitnessChunk

private def q6OrbitChunk0 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 0 |>.take 64
    witnesses := q6OrbitWitnesses.drop 0 |>.take 64
    valid := by decide }

private def q6OrbitChunk1 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 64 |>.take 64
    witnesses := q6OrbitWitnesses.drop 64 |>.take 64
    valid := by decide }

private def q6OrbitChunk2 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 128 |>.take 64
    witnesses := q6OrbitWitnesses.drop 128 |>.take 64
    valid := by decide }

private def q6OrbitChunk3 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 192 |>.take 64
    witnesses := q6OrbitWitnesses.drop 192 |>.take 64
    valid := by decide }

private def q6OrbitChunk4 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 256 |>.take 64
    witnesses := q6OrbitWitnesses.drop 256 |>.take 64
    valid := by decide }

private def q6OrbitChunk5 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 320 |>.take 64
    witnesses := q6OrbitWitnesses.drop 320 |>.take 64
    valid := by decide }

private def q6OrbitChunk6 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 384 |>.take 64
    witnesses := q6OrbitWitnesses.drop 384 |>.take 64
    valid := by decide }

private def q6OrbitChunk7 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 448 |>.take 64
    witnesses := q6OrbitWitnesses.drop 448 |>.take 64
    valid := by decide }

private def q6OrbitChunk8 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 512 |>.take 64
    witnesses := q6OrbitWitnesses.drop 512 |>.take 64
    valid := by decide }

private def q6OrbitChunk9 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 576 |>.take 64
    witnesses := q6OrbitWitnesses.drop 576 |>.take 64
    valid := by decide }

private def q6OrbitChunk10 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 640 |>.take 64
    witnesses := q6OrbitWitnesses.drop 640 |>.take 64
    valid := by decide }

private def q6OrbitChunk11 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 704 |>.take 64
    witnesses := q6OrbitWitnesses.drop 704 |>.take 64
    valid := by decide }

private def q6OrbitChunk12 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 768 |>.take 64
    witnesses := q6OrbitWitnesses.drop 768 |>.take 64
    valid := by decide }

private def q6OrbitChunk13 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 832 |>.take 64
    witnesses := q6OrbitWitnesses.drop 832 |>.take 64
    valid := by decide }

private def q6OrbitChunk14 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 896 |>.take 64
    witnesses := q6OrbitWitnesses.drop 896 |>.take 64
    valid := by decide }

private def q6OrbitChunk15 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 960 |>.take 64
    witnesses := q6OrbitWitnesses.drop 960 |>.take 64
    valid := by decide }

private def q6OrbitChunk16 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1024 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1024 |>.take 64
    valid := by decide }

private def q6OrbitChunk17 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1088 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1088 |>.take 64
    valid := by decide }

private def q6OrbitChunk18 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1152 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1152 |>.take 64
    valid := by decide }

private def q6OrbitChunk19 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1216 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1216 |>.take 64
    valid := by decide }

private def q6OrbitChunk20 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1280 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1280 |>.take 64
    valid := by decide }

private def q6OrbitChunk21 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1344 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1344 |>.take 64
    valid := by decide }

private def q6OrbitChunk22 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1408 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1408 |>.take 64
    valid := by decide }

private def q6OrbitChunk23 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1472 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1472 |>.take 64
    valid := by decide }

private def q6OrbitChunk24 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1536 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1536 |>.take 64
    valid := by decide }

private def q6OrbitChunk25 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1600 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1600 |>.take 64
    valid := by decide }

private def q6OrbitChunk26 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1664 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1664 |>.take 64
    valid := by decide }

private def q6OrbitChunk27 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1728 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1728 |>.take 64
    valid := by decide }

private def q6OrbitChunk28 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1792 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1792 |>.take 64
    valid := by decide }

private def q6OrbitChunk29 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1856 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1856 |>.take 64
    valid := by decide }

private def q6OrbitChunk30 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1920 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1920 |>.take 64
    valid := by decide }

private def q6OrbitChunk31 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 1984 |>.take 64
    witnesses := q6OrbitWitnesses.drop 1984 |>.take 64
    valid := by decide }

private def q6OrbitChunk32 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2048 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2048 |>.take 64
    valid := by decide }

private def q6OrbitChunk33 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2112 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2112 |>.take 64
    valid := by decide }

private def q6OrbitChunk34 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2176 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2176 |>.take 64
    valid := by decide }

private def q6OrbitChunk35 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2240 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2240 |>.take 64
    valid := by decide }

private def q6OrbitChunk36 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2304 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2304 |>.take 64
    valid := by decide }

private def q6OrbitChunk37 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2368 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2368 |>.take 64
    valid := by decide }

private def q6OrbitChunk38 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2432 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2432 |>.take 64
    valid := by decide }

private def q6OrbitChunk39 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2496 |>.take 64
    witnesses := q6OrbitWitnesses.drop 2496 |>.take 64
    valid := by decide }

private def q6OrbitChunk40 : Q6CheckedChunk :=
  { terms := (GramOrbitBuckets.polyTerms q6OrbitCache).drop 2560 |>.take 7
    witnesses := q6OrbitWitnesses.drop 2560 |>.take 7
    valid := by decide }

def q6OrbitChunks : List Q6CheckedChunk := [
  q6OrbitChunk0,
  q6OrbitChunk1,
  q6OrbitChunk2,
  q6OrbitChunk3,
  q6OrbitChunk4,
  q6OrbitChunk5,
  q6OrbitChunk6,
  q6OrbitChunk7,
  q6OrbitChunk8,
  q6OrbitChunk9,
  q6OrbitChunk10,
  q6OrbitChunk11,
  q6OrbitChunk12,
  q6OrbitChunk13,
  q6OrbitChunk14,
  q6OrbitChunk15,
  q6OrbitChunk16,
  q6OrbitChunk17,
  q6OrbitChunk18,
  q6OrbitChunk19,
  q6OrbitChunk20,
  q6OrbitChunk21,
  q6OrbitChunk22,
  q6OrbitChunk23,
  q6OrbitChunk24,
  q6OrbitChunk25,
  q6OrbitChunk26,
  q6OrbitChunk27,
  q6OrbitChunk28,
  q6OrbitChunk29,
  q6OrbitChunk30,
  q6OrbitChunk31,
  q6OrbitChunk32,
  q6OrbitChunk33,
  q6OrbitChunk34,
  q6OrbitChunk35,
  q6OrbitChunk36,
  q6OrbitChunk37,
  q6OrbitChunk38,
  q6OrbitChunk39,
  q6OrbitChunk40,
]

theorem q6OrbitCache_zero :
    ∀ g : GramEntries, orbitSum g q6OrbitCache = 0 :=
  GramOrbitBuckets.orbitSum_eq_zero_of_checkedCompactChunks
    q6OrbitCache q6OrbitChunks (by decide) (by decide)

end LowGram
end
end FivePointMonotone.Solutions.Foundation
