import FivePointMonotone.Solutions.Foundation.F3Rows
import FivePointMonotone.Solutions.Foundation.GramOrbitBuckets
import Mathlib.Tactic.Eval
import Lean.Meta.Sym.Arith.ToExpr

/-!
# Closed orbit caches for the degree two, three and four Gram defects

The caches below are evaluated closed polynomials.  Their orbit-zero proofs use
only the generated monomial bucket witnesses, not any cached-row equality proof.
-/

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone.Foundation GramWitness GramOrbitCheck
noncomputable section
namespace LowGram

abbrev OrbitWitness := GramOrbitBuckets.CompactMonomialWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def orbitCache2 : Poly :=
  eval% toPoly (defect 2 den2 (den2 / 256) rows2)

def orbitWitnesses2 : List OrbitWitness :=
  eval% GramOrbitBuckets.canonicalCompactWitnesses orbitCache2

theorem orbitCache2_zero : ∀ g : GramEntries, orbitSum g orbitCache2 = 0 :=
  GramOrbitBuckets.orbitSum_eq_zero_of_checkPolyOrbitBucketsCompact
    orbitCache2 orbitWitnesses2 (by decide)

def orbitCache3 : Poly :=
  eval% toPoly (defect 3 den3 (den3 / 256) rows3)

def orbitWitnesses3 : List OrbitWitness :=
  eval% GramOrbitBuckets.canonicalCompactWitnesses orbitCache3

theorem orbitCache3_zero : ∀ g : GramEntries, orbitSum g orbitCache3 = 0 :=
  GramOrbitBuckets.orbitSum_eq_zero_of_checkPolyOrbitBucketsCompact
    orbitCache3 orbitWitnesses3 (by decide)

def orbitCache4 : Poly :=
  eval% toPoly (defect 4 den4 (den4 / 256) rows4)

def orbitWitnesses4 : List OrbitWitness :=
  eval% GramOrbitBuckets.canonicalCompactWitnesses orbitCache4

theorem orbitCache4_zero : ∀ g : GramEntries, orbitSum g orbitCache4 = 0 :=
  GramOrbitBuckets.orbitSum_eq_zero_of_checkPolyOrbitBucketsCompact
    orbitCache4 orbitWitnesses4 (by decide)

end LowGram
end
end FivePointMonotone.Solutions.Foundation
