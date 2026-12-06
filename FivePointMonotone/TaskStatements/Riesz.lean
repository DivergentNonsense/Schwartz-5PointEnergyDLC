import FivePointMonotone.Problem.Riesz
import Mathlib.Algebra.Polynomial.Derivative

namespace FivePointMonotone.Riesz

open Set
open scoped BigOperators ContDiff

noncomputable section

/-- Relabel the exchanged pair first and the three fixed points last. The
midpoint belongs to the convex hull of the fixed points. -/
def HasRieszMirror (X : Config) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 5)) (β : Fin 3 → ℝ),
    let fixed := fun j : Fin 3 => X (σ (Fin.natAdd 2 j))
    (∀ j, dot (X (σ 0)) (fixed j) = dot (X (σ 1)) (fixed j)) ∧
    (∀ j, 0 ≤ β j) ∧ (∑ j, β j) = 1 ∧
    ∀ k : Fin 3, (X (σ 0) k + X (σ 1) k) / 2 = ∑ j, β j * fixed j k

/-- RZ-1: the special Riesz stress comparison forces a mirror pair. -/
def MirrorReduction : Prop :=
  ∀ p : ℝ, 0 < p → ∀ X : Config,
    IsMinimizer (normalizedPotential p) X → HasRieszMirror X

/-- RZ-2: normalization, existence, and the shared centered triangle
comparison reduce positive Riesz minimizers to the two-depth domain. -/
def PlanarReduction : Prop :=
  (∀ p : ℝ, 0 < p → ∀ X : Config, Valid X →
    energy (positivePotential (2 * p)) X =
      Real.rpow 2 (-p) * energy (normalizedPotential p) X) ∧
  (∀ p : ℝ, 0 < p → ∀ a b : ℝ, |a| < 1 → |b| < 1 →
    energy (normalizedPotential p) (depthConfig a b) = planarEnergy p a b) ∧
  (∀ p : ℝ, 0 < p →
    energy (normalizedPotential p) tbp = bipyramidEnergy p) ∧
  (∀ p : ℝ, 0 < p → ∃ X : Config, IsMinimizer (normalizedPotential p) X) ∧
  (∀ p : ℝ, 0 < p → ∀ X : Config,
    IsMinimizer (normalizedPotential p) X → InFamily X)

/-- RZ-10: the partial derivatives and the fixed-difference curvature bound. -/
def DepthDifferentialBounds : Prop :=
  (∀ p x y : ℝ, 0 < p → x ∈ Icc (0 : ℝ) (1 / 2) → y ∈ Icc (0 : ℝ) (1 / 2) →
    HasDerivAt (fun t => planarEnergy p t y)
      (2 * p * (2 * y * Real.rpow (1 - x * y) (-(p + 1)) -
        depthForce (p + 1) x)) x ∧
    HasDerivAt (fun t => planarEnergy p x t)
      (2 * p * (2 * x * Real.rpow (1 - x * y) (-(p + 1)) -
        depthForce (p + 1) y)) y) ∧
  (∀ p x : ℝ, 0 < p → x ∈ Icc (0 : ℝ) (1 / 2) →
    HasDerivAt (depthForce (p + 1)) (-depthCurvature (p + 1) x) x ∧
      0 < depthCurvature (p + 1) x) ∧
  (∀ p x y : ℝ, 0 < p → DepthDomain x y →
    8 * p ≤ deriv (deriv (fun h => planarEnergy p (x + h) (y + h))) 0)

/-- RZ-3: the optimal diagonal branch and its derivative in the exponent. -/
def OptimalDiagonal : Prop :=
  ∃ a : ℝ → ℝ, ContinuousOn a (Ioi 0) ∧
    DifferentiableOn ℝ a (Ioi 0) ∧ StrictMonoOn (fun p => p * a p) (Ioi 0) ∧
    ∀ p : ℝ, 0 < p →
      OptimalDepth p (a p) ∧ (∀ b, OptimalDepth p b → b = a p) ∧
      (p ≤ 6 → 3 / 20 < a p) ∧
      squareEnergy p (a p) = 2 * Real.rpow (1 + a p) (1 - p) / a p ∧
      (∀ x ∈ Icc (0 : ℝ) (1 / 2),
        squareEnergy p (a p) ≤ squareEnergy p x ∧
        (squareEnergy p x = squareEnergy p (a p) ↔ x = a p)) ∧
      (-deriv (fun q => Real.log (squareEnergy q (a q))) p =
        ((1 + a p) * Real.log (1 + a p) + (1 - a p) * Real.log (1 - a p)) /
          (1 + a p) +
        (1 - a p) / (1 + a p) * Real.rpow 2 (-p) /
          (2 + Real.rpow 2 (-p)) * Real.log 2)

def secondDepthDividedDifference (q x y : ℝ) : ℝ :=
  let first := fun t => (depthRatio q t - 1) / t
  if x = y then deriv first x else (first y - first x) / (y - x)

/-- RZ-11: the strict interior divided-difference estimate, including
coincident positive nodes. -/
def SmallDividedDifference : Prop :=
  ∀ q x y : ℝ, 1 < q → q ≤ 7 → 0 < x → x ≤ 1 / 4 →
    3 / 20 ≤ y → y < 1 / 2 →
    secondDepthDividedDifference q x y < powerRatio q (x * y)

/-- RZ-4: small exponents have only the bipyramid minimum on the depth domain. -/
def SmallExponents : Prop :=
  ∀ p x y : ℝ, 0 < p → p ≤ 6 → DepthDomain x y →
    bipyramidEnergy p ≤ planarEnergy p x y ∧
      (planarEnergy p x y = bipyramidEnergy p ↔ x = 0 ∧ y = 1 / 2)

/-- RZ-12: Hermite interpolation with repeated nodes and its real remainder. -/
def HermiteRemainderOn : Prop :=
  ∀ (f : ℝ → ℝ) (U : Set ℝ) (l r : ℝ) (nodes : List ℝ) (order : List ℕ),
    IsOpen U → l < r → Icc l r ⊆ U → ContDiffOn ℝ ∞ f U →
    nodes.Pairwise (· < ·) → order.Pairwise (· ≤ ·) → 0 < order.length →
    (∀ i ∈ order, i < nodes.length ∧ nodes[i]?.getD 0 ∈ Icc l r) →
    let jets := nodes.map fun t => (List.range order.length).map fun j =>
      (deriv^[j] f) t / (j.factorial : ℝ)
    let H := hermite nodes jets order
    H.natDegree < order.length ∧
      (∀ i ∈ order, ∀ j < order.count i,
        ((Polynomial.derivative^[j]) H).eval (nodes[i]?.getD 0) =
          (deriv^[j] f) (nodes[i]?.getD 0)) ∧
      ∀ x ∈ Icc l r, ∃ ξ ∈ Icc l r,
        f x - H.eval x =
          ((deriv^[order.length] f) ξ / (order.length.factorial : ℝ)) *
            (order.map fun i => x - nodes[i]?.getD 0).prod

def criticalReferencePoint (a u : ℝ) : ℝ × ℝ :=
  let (t, _, m) := referenceBasis a
  let r := Real.sqrt (t.eval u) / 4
  (m.eval u - r, m.eval u + r)

def criticalLatitudeNodes (a : ℝ) : List ℝ :=
  [0, 1 - 2 * a, 1]

def criticalLatitudeJets (p a : ℝ) : List (List ℝ) :=
  let b := Real.rpow 2 (-p)
  let U := Real.rpow (2 / 3) p
  let M := Real.rpow (1 - a ^ 2) (-p)
  [latitudeJets p 0 U U,
    latitudeJets p (1 - 2 * a) (M * (2 + b) * a / (1 - a)) (b * M),
    latitudeJets p 1 1 b]

def latitudeInZ (p z : ℝ) : ℝ :=
  latitudeTerm p ((1 - z) / 2)

/-- RZ-13: a legal reference point for every depth difference and the
explicit energy minorant with its endpoint contacts. -/
def CriticalReferenceEnergy : Prop :=
  ∀ p a : ℝ, p ∈ Icc (6 : ℝ) 8 → OptimalDepth p a →
    let t := (referenceBasis a).1
    let V := (criticalPolynomials p a).1
    (∀ i : Fin 3, ∀ j : Fin 5,
      let z := (criticalLatitudeNodes a)[i.val]?.getD 0
      let jet := (criticalLatitudeJets p a)[i.val]?.getD []
      jet[j.val]?.getD 0 = (deriv^[j.val] (latitudeInZ p)) z / (j.val.factorial : ℝ)) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < (deriv^[8] (latitudeInZ p)) z) ∧
    StrictMonoOn t.eval (Icc 0 1) ∧ t.eval 0 = 0 ∧ t.eval 1 = 1 ∧
      (∀ d ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, t.eval u = d) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        let (x, y) := criticalReferencePoint a u
        DepthDomain x y ∧ depthDifference x y = t.eval u ∧
          x * y = a ^ 2 * (1 - t.eval u) ∧ V.eval u ≤ planarEnergy p x y) ∧
      V.natDegree ≤ 7 ∧ V.eval 0 = squareEnergy p a ∧
        V.eval 1 = bipyramidEnergy p ∧ V.derivative.eval 1 = 0

/-- RZ-14: explicit bounds for the normalized mean-direction derivative at
the reference points. -/
def CriticalReferenceGradient : Prop :=
  ∀ p a : ℝ, p ∈ Icc (6 : ℝ) 8 → OptimalDepth p a →
    let (_, Glo, Ghi) := criticalPolynomials p a
    (∀ u ∈ Icc (0 : ℝ) 1,
      let (x, y) := criticalReferencePoint a u
      let G := deriv (fun h => planarEnergy p (x + h) (y + h)) 0 / p
      Glo.eval u ≤ G ∧ G ≤ Ghi.eval u) ∧
    Glo.natDegree ≤ 6 ∧ Ghi.natDegree ≤ 6 ∧
    Glo.eval 0 = 0 ∧ Glo.eval 1 = 0 ∧ Ghi.eval 0 = 0 ∧ Ghi.eval 1 = 0

/-- RZ-5: the explicit Bernstein test implies the critical depth comparison
and the complete equality cases. -/
def CriticalComparison : Prop :=
  ∀ p a : ℝ, p ∈ Icc (6 : ℝ) 8 → OptimalDepth p a →
    (∀ i : Fin 5, 0 < criticalGamma p a i) →
    ∀ x y : ℝ, DepthDomain x y →
      let B := bipyramidEnergy p
      let C := squareEnergy p a
      let t := depthDifference x y
      B + (C - B) * (1 - t) ^ 2 + (p ^ 2 / 4000) * t * (1 - t) ^ 2 ≤
        planarEnergy p x y ∧
      (planarEnergy p x y = min B C ↔
        (x = 0 ∧ y = 1 / 2 ∧ B ≤ C) ∨ (x = a ∧ y = a ∧ C ≤ B))

/-- RZ-6: one certificate task for all five coefficients on the full interval. -/
def CriticalBernsteinPositive : Prop :=
  ∀ p a : ℝ, p ∈ Icc (6 : ℝ) 8 → OptimalDepth p a →
    ∀ i : Fin 5, 0 < criticalGamma p a i

/-- RZ-15: the reference-line depth bound and exclusion of stationary points
in the narrow strip for all large exponents. -/
def LargeStripStationaryExclusion : Prop :=
  ∀ p x y : ℝ, 8 ≤ p → 0 < x → x < y → y < 1 / 2 →
    deriv (fun t => planarEnergy p t y) x = 0 →
    deriv (fun t => planarEnergy p x t) y = 0 →
    let z := (y - x) / (1 + y)
    2 / 9 < z ∧ x < z / (Real.rpow (1 - z) (-p) - 1)

/-- RZ-7: large exponents have only the optimal diagonal minimum. -/
def LargeExponents : Prop :=
  ∀ p a x y : ℝ, 8 ≤ p → OptimalDepth p a → DepthDomain x y →
    squareEnergy p a ≤ planarEnergy p x y ∧
      (planarEnergy p x y = squareEnergy p a ↔ x = a ∧ y = a)

/-- RZ-16: the two certified signs used to locate the transition exponent. -/
def PhaseEndpointSigns : Prop :=
  (∀ a : ℝ, OptimalDepth (158 / 21) a →
    1 / 100000 < squareEnergy (158 / 21) a - bipyramidEnergy (158 / 21)) ∧
  (∀ a : ℝ, OptimalDepth (617 / 82) a →
    squareEnergy (617 / 82) a - bipyramidEnergy (617 / 82) < -1 / 60000)

def PositivePhaseAt (s₀ : ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → s < s₀ → ∀ X : Config,
    IsMinimizer (positivePotential s) X ↔ Valid X ∧ Congruent X tbp) ∧
  (∃ a : ℝ, OptimalDepth (s₀ / 2) a ∧ ¬ Congruent tbp (depthConfig a a) ∧
    ∀ X : Config, IsMinimizer (positivePotential s₀) X ↔
      Valid X ∧ (Congruent X tbp ∨ Congruent X (depthConfig a a))) ∧
  (∀ s : ℝ, s₀ < s → ∃ a : ℝ, OptimalDepth (s / 2) a ∧ ∀ X : Config,
    IsMinimizer (positivePotential s) X ↔ Valid X ∧ Congruent X (depthConfig a a))

/-- RZ-8: the full positive Riesz classification, including coexistence and
uniqueness of the transition exponent. -/
def PositivePhaseTransition : Prop :=
  ∃! s₀ : ℝ, s₀ ∈ Ioo (15 + 1 / 21 : ℝ) (15 + 2 / 41) ∧ PositivePhaseAt s₀

noncomputable def rationalKernel (u t : ℝ) : ℝ :=
  (u - (2 + 2 * t))⁻¹

/-- RZ-17: the rational resolvent kernel has only the bipyramid minimum. -/
def RationalKernelMinimum : Prop :=
  ∀ u : ℝ, 4 ≤ u → ∀ X : Config,
    IsMinimizer (rationalKernel u) X ↔ Valid X ∧ Congruent X tbp

/-- RZ-9: the signed negative Riesz branch via the rational kernel. -/
def NegativePhaseTransition : Prop :=
  ∀ s : ℝ, -2 < s → s < 0 → ∀ X : Config,
    IsMinimizer (negativePotential s) X ↔ Valid X ∧ Congruent X tbp

end
end FivePointMonotone.Riesz


