import FivePointMonotone.TaskStatements.Foundation

namespace FivePointMonotone.Geometry

open Foundation
open scoped BigOperators ContDiff Topology

noncomputable section

abbrev Vertex := Fin 5
abbrev Triple := Fin 3 → Point
abbrev Weights := Vertex → ℝ

def FullSpan (X : Config) : Prop := Submodule.span ℝ (Set.range X) = ⊤

def IsLocalSphereMinimizer (f : ℝ → ℝ) (X : Config) : Prop :=
  Valid X ∧ ∀ᶠ Y in 𝓝 X, Valid Y → energy f X ≤ energy f Y

def SmoothAtEdges (f : ℝ → ℝ) (X : Config) : Prop :=
  ∀ i j, i ≠ j → ContDiffAt ℝ 2 f (ip X i j) ∧ 0 < deriv f (ip X i j)

def force (f : ℝ → ℝ) (X : Config) (i j : Vertex) : ℝ := deriv f (ip X i j)

def weightedSum (X : Config) (w : Weights) : Point := ∑ i, w i • X i

def TangentBalance (f : ℝ → ℝ) (X : Config) : Prop :=
  ∀ i, (∑ j ∈ Finset.univ.erase i, force f X i j • (X j - ip X i j • X i)) = 0

def stress (f : ℝ → ℝ) (X : Config) (i j : Vertex) : ℝ :=
  if i = j then - ∑ k ∈ Finset.univ.erase i, ip X i k * force f X i k
  else force f X i j

def stressQuadratic (f : ℝ → ℝ) (X : Config) (v : Weights) : ℝ :=
  ∑ i, ∑ j, v i * stress f X i j * v j

def stressScale (f : ℝ → ℝ) (X : Config) : ℝ :=
  ∑ i, ∑ j, stress f X i j

structure StressData (f : ℝ → ℝ) (X : Config) where
  θ : Weights
  ξ : Weights
  τ : ℝ
  thetaPos : ∀ i, 0 < θ i
  thetaSum : (∑ i, θ i) = 1
  thetaKernel : weightedSum X θ = 0
  xiNonzero : ξ ≠ 0
  xiSum : (∑ i, ξ i) = 0
  xiKernel : weightedSum X ξ = 0
  tauPos : 0 < τ
  scalePos : 0 < stressScale f X
  thetaFormula : ∀ i, (∑ j, stress f X i j) = stressScale f X * θ i
  decomposition : ∀ i j,
    stress f X i j = stressScale f X * (θ i * θ j - τ * ξ i * ξ j)
  affineLine : ∀ w : Weights, weightedSum X w = 0 → (∑ i, w i) = 0 →
    ∃ k : ℝ, w = k • ξ

/-- G-13. Stationarity on the sphere and the stress-kernel equation. -/
structure SphereStationarity : Prop where
  balance : ∀ f X, IsLocalSphereMinimizer f X → SmoothAtEdges f X → TangentBalance f X
  stressKernel : ∀ f X, OnSphere X → TangentBalance f X →
    ∀ j, weightedSum X (fun i => stress f X i j) = 0

/-- G-1. The simplex comparison gives a negative stress direction and excludes planar minima. -/
structure StationaryRank : Prop where
  negativeStress : ∀ f X, Valid X → StrictAnalytic f → SmoothAtEdges f X →
    TangentBalance f X → ∃ v, stressQuadratic f X v < 0
  rank : ∀ f X, IsLocalSphereMinimizer f X → SmoothAtEdges f X →
    StrictAnalytic f → FullSpan X

/-- G-2. Positive barycenter and the rank-two stress form. -/
structure StressDecomposition : Prop where
  existsData : ∀ f X, StrictAnalytic f → Valid X → FullSpan X →
    SmoothAtEdges f X → TangentBalance f X → Nonempty (StressData f X)
  signs : ∀ f X, StrictAnalytic f → Valid X → FullSpan X →
    SmoothAtEdges f X → TangentBalance f X →
    (∃ v, stressQuadratic f X v > 0) ∧ ∃ v, stressQuadratic f X v < 0

def triangleOpposite (u : Triple) (i : Fin 3) : ℝ :=
  dot (u (i+1)) (u (i+2))

def triangleSigma (u : Triple) : ℝ := ∑ i, triangleOpposite u i

def triangleLength (u : Triple) : ℝ := Real.sqrt (dot (∑ i, u i) (∑ i, u i))

def triangleEdges (f : ℝ → ℝ) (u : Triple) : ℝ := ∑ i, f (triangleOpposite u i)

def triangleReference (b : ℝ) : Triple :=
  ![![1, 0, 0], ![-b, Real.sqrt (1-b^2), 0], ![-b, -Real.sqrt (1-b^2), 0]]

def UnitPlaneTriple (u : Triple) (n : Point) : Prop :=
  dot n n = 1 ∧ Function.Injective u ∧ ∀ i, dot (u i) (u i) = 1 ∧ dot n (u i) = 0

def Barycentric (u : Triple) (bary : Fin 3 → ℝ) : Prop :=
  (∑ i, bary i) = 1 ∧ (∑ i, bary i • u i) = 0

def PosCentered (u : Triple) : Prop := ∃ bary, Barycentric u bary ∧ ∀ i, 0 < bary i

def ClosedCentered (u : Triple) : Prop := ∃ bary, Barycentric u bary ∧ ∀ i, 0 ≤ bary i

def mirrorConfig (u : Triple) (n m : Point) : Config :=
  ![u 0, u 1, u 2,
    m + Real.sqrt (1 - dot m m) • n, m - Real.sqrt (1 - dot m m) • n]

def mirrorEnergy (f : ℝ → ℝ) (u : Triple) (m : Point) : ℝ :=
  triangleEdges f u + 2 * (∑ i, f (dot m (u i))) + f (2 * dot m m - 1)

def mirrorDisk (n : Point) : Set Point := {m | dot n m = 0 ∧ dot m m < 1}

def mirrorMidpoint (n : Point) (X : Config) : Point :=
  let m := (1/2 : ℝ) • (X 3 + X 4)
  m - dot n m • n

def ThreeFixedCenter (X : Config) : Prop :=
  ∃ (u : Triple) (n m : Point), UnitPlaneTriple u n ∧ ClosedCentered u ∧
    m ∈ mirrorDisk n ∧ Congruent X (mirrorConfig u n m)

def cubicQ (C v z : ℝ) : ℝ := z*(z-1/2)^2-v*(1-C*z)

def cubicP (σ p z : ℝ) : ℝ := z^3-σ*z^2+(σ^2-1)/2*z-p*(1+z)

def phi (C z : ℝ) : ℝ := z*(z-1/2)^2/(1-C*z)

def lowerProduct (d : ℝ) : ℝ := phi ((9-d^2)/4) (1/(3-d))

def upperProduct (d : ℝ) : ℝ := phi ((9-d^2)/4) (1/(3+d))

def baryProduct (bary : Fin 3 → ℝ) : ℝ := ∏ i, bary i

def triplePairSum (bary : Fin 3 → ℝ) : ℝ := bary 0 * bary 1 + bary 0 * bary 2 + bary 1 * bary 2

structure TriangleBranches (d : ℝ) where
  root : Fin 3 → ℝ → ℝ
  continuous : ∀ i, ContinuousOn (root i) (Set.Icc (lowerProduct d) (upperProduct d))
  differentiable : ∀ i, DifferentiableOn ℝ (root i) (Set.Ioo (lowerProduct d) (upperProduct d))
  ordered : ∀ v ∈ Set.Ioo (lowerProduct d) (upperProduct d), StrictMono (fun i => root i v)
  rootBounds : ∀ v ∈ Set.Icc (lowerProduct d) (upperProduct d), ∀ i,
    let b := (1-d)/2
    b/(1+b) ≤ root i v ∧ root i v ≤ (1-b)/(2-b)
  factorization : ∀ v ∈ Set.Icc (lowerProduct d) (upperProduct d), ∀ z,
    cubicQ ((9-d^2)/4) v z = ∏ i, (z-root i v)
  lowerValues :
    let b := (1-d)/2
    root 0 (lowerProduct d) = b/(1+b) ∧
      root 1 (lowerProduct d) = 1/(2*(1+b)) ∧ root 2 (lowerProduct d) = 1/(2*(1+b))

/-- G-14. Mirror parametrization, energy and strict midpoint convexity. -/
structure MirrorMidpointAnalysis : Prop where
  energyFormula : ∀ f u n m, UnitPlaneTriple u n → m ∈ mirrorDisk n →
    Valid (mirrorConfig u n m) ∧ energy f (mirrorConfig u n m) = mirrorEnergy f u m
  diskConvex : ∀ f u n, StrictAnalytic f → UnitPlaneTriple u n →
    StrictConvexOn ℝ (mirrorDisk n) (mirrorEnergy f u)
  middleDerivative : ∀ f u n m z, StrictAnalytic f → UnitPlaneTriple u n →
    m ∈ mirrorDisk n → 0 < dot m m → dot n z = 0 →
    HasDerivAt (fun s : ℝ => mirrorEnergy f u (m+s • z))
      (dot (4 * deriv f (2*dot m m-1) • m
          + 2 • (∑ i, deriv f (dot m (u i)) • u i)) z) 0

/-- G-3. Positive barycentric parameters, realization and the cubic identities. -/
structure CenteredTriangleParameters : Prop where
  parameters : ∀ u n, UnitPlaneTriple u n → PosCentered u →
    ∃! bary : Fin 3 → ℝ, Barycentric u bary ∧ ∀ i, 0 < bary i
  realizesWeights : ∀ n bary, dot n n = 1 → (∑ i, bary i) = 1 →
    (∀ i, 0 < bary i ∧ bary i < 1/2) →
    ∃ u, UnitPlaneTriple u n ∧ Barycentric u bary
  cubicIdentities : ∀ u n bary, UnitPlaneTriple u n → Barycentric u bary → (∀ i, 0 < bary i) →
    let σ := triangleSigma u
    let v := baryProduct bary
    let p := ∏ i, triangleOpposite u i
    (∀ i, bary i < 1/2 ∧
       2 * v * (1-triangleOpposite u i) = bary i * (1-2*bary i)) ∧
    σ < -1 ∧ triangleLength u < 1 ∧
    triplePairSum bary = 1/4 + (3-σ)/2*v ∧
    (∀ z, cubicQ ((3-σ)/2) v z = ∏ i, (z-bary i)) ∧
    (∀ z, cubicP σ p z = ∏ i, (z-triangleOpposite u i)) ∧
    p = (σ-1)^2/4+(1+σ)/(8*v)
  oppositeDifference : ∀ u n bary, UnitPlaneTriple u n → Barycentric u bary →
    (∀ i, 0 < bary i) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    2 * baryProduct bary * (triangleOpposite u i - triangleOpposite u j) =
      (bary i - bary j) * (1 - 2 * bary k)

/-- G-15. The full parameter interval and its continuous cubic-root branches. -/
structure CenteredTriangleBranches : Prop where
  productRange : ∀ u n bary, UnitPlaneTriple u n → Barycentric u bary →
    (∀ i, 0 < bary i) → 0 < triangleLength u →
    baryProduct bary ∈ Set.Icc (lowerProduct (triangleLength u)) (upperProduct (triangleLength u))
  branches : ∀ d, 0 < d → d < 1 → Nonempty (TriangleBranches d)

def weightedCubicRootDerivative (P₁ H : ℝ → ℝ) (r : Fin 3 → ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑ i, P₁ (r i v) * deriv H (r i v) /
    (∏ j ∈ Finset.univ.erase i, (r i v-r j v))

/-- G-16. A derivative formula and a convexity criterion for cubic-root sums. -/
structure CubicRootSumComparison : Prop where
  rootDerivative : ∀ (I : Set ℝ) (P₀ P₁ H q : ℝ → ℝ) (r : Fin 3 → ℝ → ℝ),
    IsOpen I → Continuous P₁ → DifferentiableOn ℝ q I →
    (∀ v ∈ I, ∀ i, DifferentiableAt ℝ H (r i v)) →
    (∀ v ∈ I, ∀ z, P₀ z-q v*P₁ z = ∏ i, (z-r i v)) →
    (∀ v ∈ I, Function.Injective (fun i => r i v)) →
    (∀ i, DifferentiableOn ℝ (r i) I) →
    ∀ v ∈ I, HasDerivAt (fun s : ℝ => ∑ i, H (r i s))
      (deriv q v * weightedCubicRootDerivative P₁ H r v) v
  rootSumStrictMono : ∀ (a b : ℝ) (K : Set ℝ) (P₀ P₁ H q : ℝ → ℝ)
    (r : Fin 3 → ℝ → ℝ),
    a < b → Continuous P₁ → DifferentiableOn ℝ q (Set.Ioo a b) →
    (∀ v ∈ Set.Ioo a b, 0 < deriv q v) →
    (∀ v ∈ Set.Ioo a b, ∀ i, DifferentiableAt ℝ H (r i v) ∧ r i v ∈ K) →
    (∀ v ∈ Set.Ioo a b, ∀ z, P₀ z-q v*P₁ z = ∏ i, (z-r i v)) →
    (∀ v ∈ Set.Ioo a b, StrictMono (fun i => r i v)) →
    (∀ i, DifferentiableOn ℝ (r i) (Set.Ioo a b)) →
    ContinuousOn (fun v => ∑ i, H (r i v)) (Set.Icc a b) →
    StrictConvexOn ℝ K (fun z => P₁ z * deriv H z) →
    StrictMonoOn (fun v => ∑ i, H (r i v)) (Set.Icc a b)

/-- G-4. Compare the three fixed-point edges with the isosceles reference. -/
structure TriangleEdgeComparison : Prop where
  comparison : ∀ f u n, StrictAnalytic f → UnitPlaneTriple u n → PosCentered u →
    let b := (1-triangleLength u)/2
    triangleEdges f (triangleReference b) ≤ triangleEdges f u ∧
      (triangleEdges f (triangleReference b) = triangleEdges f u ↔
        ∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 3)),
          OrthogonalMap L ∧ ∀ i, u i = L (triangleReference b (π i)))

def mirrorPairEnergy (f : ℝ → ℝ) (u : Triple) (m : Point) : ℝ :=
  2 * (∑ i, f (dot m (u i))) + f (2 * dot m m - 1)

def referenceMidpoint (a : ℝ) : Point := ![-a, 0, 0]

def midpointEquation (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -deriv f (-a) + 2*b*deriv f (a*b) + 2*a*deriv f (2*a^2-1)

/-- G-17. The seven mirror-pair edges attain the common lower bound at the reference. -/
structure MirrorPairComparison : Prop where
  optimalDepth : ∀ f b, StrictAnalytic f → 0 < b → b < 1/2 →
    ∃! a : ℝ, 0 < a ∧ a < 1/2 ∧ midpointEquation f a b = 0
  lowerBound : ∀ f u n m a, StrictAnalytic f → UnitPlaneTriple u n → PosCentered u →
    m ∈ mirrorDisk n → 0 < triangleLength u →
    let b := (1-triangleLength u)/2
    0 < a → a < 1/2 → midpointEquation f a b = 0 →
    mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) ≤ mirrorPairEnergy f u m

/-- G-5. Compare a three-fixed-point mirror with a centered triangle to the standard family. -/
structure CenteredTriangleReduction : Prop where
  comparison : ∀ f X, StrictAnalytic f → Valid X → ThreeFixedCenter X →
    ∃ a b, DepthDomain a b ∧ energy f (depthConfig a b) ≤ energy f X ∧
      (energy f (depthConfig a b) = energy f X → Congruent X (depthConfig a b))

def MirrorFixedCount (X : Config) (k : ℕ) : Prop :=
  ∃ (n : Point) (π : Equiv.Perm Vertex), dot n n = 1 ∧
    (∀ i, reflect n (X i) = X (π i)) ∧
    (Finset.univ.filter (fun i => π i = i)).card = k

/-- G-6. Re-group the four non-fixed mirror points to obtain a square pyramid. -/
structure OneFixedReduction : Prop where
  momentCompare : ∀ X, Valid X → MirrorFixedCount X 1 → ContactBound X (3/10) →
    ∃ a : ℝ, |a| < 1 ∧
      (∀ n, moment n (depthConfig a a) ≤ moment n X) ∧
      (¬ Congruent X (depthConfig a a) →
        ∀ n : ℕ, 2 ≤ n → moment n (depthConfig a a) < moment n X)
  minimizer : ∀ f c X, SeriesData f c → PositiveAtLeast 2 c → IsMirrorMinimizer f X →
    MirrorFixedCount X 1 → ContactBound X (3/10) →
      ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ Congruent X (depthConfig a a)

def arcNormal : Point := ![0, 0, 1]

def openArcTriple (h x : ℝ) : Triple :=
  ![![Real.cos x, Real.sin x, 0], ![Real.cos h, Real.sin h, 0],
    ![Real.cos h, -Real.sin h, 0]]

/-- G-18. A centered open-arc triple at its minimizing midpoint admits a lower-energy mirror. -/
def CenteredOpenArcDescent : Prop :=
  ∀ f h m, StrictAnalytic f → 0 < h → h < Real.pi/2 → Real.cos h < 3/10 →
    m ∈ mirrorDisk arcNormal →
    (∀ m' ∈ mirrorDisk arcNormal,
      mirrorEnergy f (openArcTriple h 0) m ≤ mirrorEnergy f (openArcTriple h 0) m') →
    ∃ Y, Valid Y ∧ MirrorSymmetric Y ∧ energy f Y < mirrorEnergy f (openArcTriple h 0) m

/-- G-7. Eliminate the exterior three-fixed-point mirror branch. -/
structure OpenSemicircleExclusion : Prop where
  halfCircle : ∀ u n, UnitPlaneTriple u n → ¬ ClosedCentered u →
    ∃ v : Point, dot n v = 0 ∧ ∀ i, 0 < dot v (u i)
  noExteriorMinimum : ∀ f X u n m, StrictAnalytic f → IsMirrorMinimizer f X →
    ContactBound X (3/10) → UnitPlaneTriple u n → m ∈ mirrorDisk n →
    ¬ ClosedCentered u → ¬ Congruent X (mirrorConfig u n m)

/-- G-19. Classify the orthogonal stabilizer and reduce a half-turn by convexity. -/
structure OrthogonalStabilizerReduction : Prop where
  stabilizer : ∀ X, Valid X → HasOrthogonalSymmetry X → MirrorSymmetric X ∨ AxiallySymmetric X
  halfTurn : ∀ f X, StrictAnalytic f → Valid X → AxiallySymmetric X →
    ∃ Y, Valid Y ∧ MirrorSymmetric Y ∧ energy f Y ≤ energy f X ∧
      (energy f Y = energy f X → Congruent X Y)

/-- G-8. The global optimum within the entire orthogonally symmetric class. -/
structure SymmetricClassification : Prop where
  mirror : ∀ f c X, SeriesData f c → PositiveAtLeast 2 c → IsMirrorMinimizer f X →
    ∃ a b, FamilyMinimizer f a b ∧ Congruent X (depthConfig a b)
  symmetric : ∀ f c X a b, SeriesData f c → PositiveAtLeast 2 c → Valid X →
    HasOrthogonalSymmetry X → FamilyMinimizer f a b →
    depthEnergy f a b ≤ energy f X ∧
      (depthEnergy f a b = energy f X ↔
        ∃ x y, FamilyMinimizer f x y ∧ Congruent X (depthConfig x y))
  boundary : ∀ f c a b, SeriesData f c → PositiveAtLeast 2 c → FamilyMinimizer f a b →
    (a = 0 → b = 1/2) ∧ (b = 1/2 → a = 0)

def OutsideMinimum (f : ℝ → ℝ) (X : Config) : Prop :=
  IsMinimizer f X ∧ ¬ InFamily X

def tripleDet (X : Config) (i j k : Vertex) : ℝ :=
  Matrix.det (fun p q : Fin 3 => (![X i, X j, X k] q) p)

def BisectorSides (X : Config) : Prop :=
  ∀ i j, i ≠ j → ∃ k l, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
    ip X j k < ip X i k ∧ ip X i l < ip X j l

/-- G-9. A three-point plane has opposite midpoint height. -/
structure ThreePointPlaneComparison : Prop where
  reflectionComparison : ∀ f X (π : Equiv.Perm Vertex) n h,
    StrictAnalytic f → Valid X → dot n n = 1 →
    (∀ j : Fin 3, dot n (X (π (Fin.castLE (by decide) j))) = h) →
    0 ≤ h * dot n (X (π 3) + X (π 4)) →
    ∃ Y, Valid Y ∧ MirrorSymmetric Y ∧ energy f Y ≤ energy f X ∧
      (energy f Y = energy f X → MirrorSymmetric X)
  determinantNonzero : ∀ f c X, SeriesData f c → PositiveAtLeast 7 c → OutsideMinimum f X →
    ∀ i j k, i < j → j < k → tripleDet X i j k ≠ 0
  planeSign : ∀ f c X (π : Equiv.Perm Vertex) n h,
    SeriesData f c → PositiveAtLeast 7 c → OutsideMinimum f X → dot n n = 1 →
    dot n (X (π 0)) = h → dot n (X (π 1)) = h → dot n (X (π 2)) = h →
    h * dot n (X (π 3) + X (π 4)) < 0

/-- G-20. The other three vertices meet both sides of each bisector. -/
def BisectorSeparation : Prop :=
  ∀ f c X, SeriesData f c → PositiveAtLeast 7 c → OutsideMinimum f X →
    SmoothAtEdges f X → TangentBalance f X → BisectorSides X

def OrderedEdgeComparisons (X : Config) : Prop :=
  ∀ i j lo hi : Vertex, j < i → lo ≠ i → lo ≠ j → hi ≠ i → hi ≠ j →
    (∀ k, k ≠ i → k ≠ j → lo ≤ k ∧ k ≤ hi) →
    ip X j lo < ip X i lo ∧ ip X i hi < ip X j hi

def plucker {f : ℝ → ℝ} {X : Config} (data : StressData f X) (i j : Vertex) : ℝ :=
  data.θ i * data.ξ j - data.ξ i * data.θ j

def galeRatio {f : ℝ → ℝ} {X : Config} (data : StressData f X) (i : Vertex) : ℝ :=
  data.ξ i / data.θ i

def remaining (i j k : Vertex) : List Vertex :=
  (List.finRange 5).filter fun x => x != i && x != j && x != k

structure OrderedGaleData (f : ℝ → ℝ) (X : Config) where
  data : StressData f X
  orderedRatio : StrictMono (galeRatio data)
  orderedXi : StrictMono data.ξ
  positive : ∀ i j, i < j → 0 < plucker data i j
  edgeOrder : OrderedEdgeComparisons X
  gramKernel : ∀ i j, (∑ k, ip X i k * plucker data k j) = 0
  xiFromP : ∀ i, (∑ j, plucker data i j) = -data.ξ i
  complementary : ∃ s : ℝ, s ≠ 0 ∧ ∀ i j k, i < j → j < k →
    tripleDet X i j k =
      s * (-1 : ℝ)^(i.val+j.val+k.val) *
        plucker data ((remaining i j k).getD 0 0) ((remaining i j k).getD 1 0)

/-- G-21. Positive Plücker coordinates and the complementary determinant identity. -/
structure GaleCofactorIdentities : Prop where
  positive : ∀ f X (data : StressData f X), StrictMono (galeRatio data) →
    ∀ i j, i < j → 0 < plucker data i j
  gramKernel : ∀ f X (data : StressData f X) i j,
    (∑ k, ip X i k * plucker data k j) = 0
  xiFromP : ∀ f X (data : StressData f X) i,
    (∑ j, plucker data i j) = -data.ξ i
  complementary : ∀ f X (data : StressData f X), tripleDet X 0 1 2 ≠ 0 →
    ∃ s : ℝ, s ≠ 0 ∧ ∀ i j k, i < j → j < k →
      tripleDet X i j k =
        s * (-1 : ℝ)^(i.val+j.val+k.val) *
          plucker data ((remaining i j k).getD 0 0) ((remaining i j k).getD 1 0)

/-- G-10. Relabel the actual extremum by increasing Gale ratio. -/
def GaleOrdering : Prop :=
  ∀ f c X, SeriesData f c → PositiveAtLeast 7 c → OutsideMinimum f X →
    ∃ π : Equiv.Perm Vertex, Nonempty (OrderedGaleData f (fun i => X (π i)))

def permutationSign (i j k : Vertex) : ℝ :=
  (-1 : ℝ)^((if i > j then 1 else 0) + (if i > k then 1 else 0) + (if j > k then 1 else 0))

def signedComplement {f : ℝ → ℝ} {X : Config} (d : StressData f X) (i j k : Vertex) : ℝ :=
  permutationSign i j k * (-1 : ℝ)^(i.val+j.val+k.val) *
    plucker d ((remaining i j k).getD 0 0) ((remaining i j k).getD 1 0)

/-- G-11. Plane inequality and the outside/inside stress-column equations. -/
structure GaleLinearIdentities : Prop where
  plane : ∀ f c X (d : OrderedGaleData f X), SeriesData f c → PositiveAtLeast 7 c →
    OutsideMinimum f X → ∀ i j k : Vertex, i < j → j < k →
    0 < -(-1 : ℝ)^(i.val+j.val+k.val) *
      ((remaining i j k).map (fun s =>
        signedComplement d.data j k s - signedComplement d.data i k s +
          signedComplement d.data i j s)).sum
  columns : ∀ f X (d : OrderedGaleData f X) i j k s, i < j → j < k →
    plucker d.data j k * stress f X i s - plucker d.data i k * stress f X j s +
      plucker d.data i j * stress f X k s = 0
  products : ∀ f X (_d : OrderedGaleData f X) i j k l, i < j → j < k → k < l →
    force f X i j * force f X k l < force f X i k * force f X j l ∧
      force f X i k * force f X j l < force f X i l * force f X j k

def RealizesRanks (X : Config) (r : Vertex → Vertex → ℕ) : Prop :=
  ∀ i j k l, i ≠ j → k ≠ l →
    (r i j < r k l ↔ ip X i j < ip X k l) ∧ (r i j = r k l ↔ ip X i j = ip X k l)

def gap (r : Vertex → Vertex → ℕ) (a b i : Vertex) : Set ℕ :=
  Set.Ioc (min (r a i) (r b i)) (max (r a i) (r b i))

/-- G-12. The equal-neighbor and Gram symmetry filters used before replay. -/
structure EqualNeighborScreen : Prop where
  twoPairs : ∀ f c X (π : Equiv.Perm Vertex), SeriesData f c → PositiveAtLeast 7 c →
    OutsideMinimum f X → SmoothAtEdges f X → TangentBalance f X →
    ip X (π 0) (π 1) = ip X (π 0) (π 2) →
    ip X (π 0) (π 3) ≠ ip X (π 0) (π 4)
  equalNeighbor : ∀ f c X r (π : Equiv.Perm Vertex), SeriesData f c → PositiveAtLeast 7 c →
    OutsideMinimum f X → SmoothAtEdges f X → TangentBalance f X → RealizesRanks X r →
    ip X (π 0) (π 1) = ip X (π 0) (π 2) →
    let Δi := ip X (π 1) (π 3) - ip X (π 2) (π 3)
    let Δj := ip X (π 1) (π 4) - ip X (π 2) (π 4)
    let I := gap r (π 1) (π 2) (π 3)
    let J := gap r (π 1) (π 2) (π 4)
    Δi * force f X (π 3) (π 0) + Δj * force f X (π 4) (π 0) = 0 ∧
      Δi*Δj < 0 ∧
      (r (π 3) (π 0) < r (π 4) (π 0) → ¬ I ⊆ J) ∧
      (r (π 4) (π 0) < r (π 3) (π 0) → ¬ J ⊆ I) ∧
      (r (π 3) (π 0) = r (π 4) (π 0) → ¬ I ⊂ J ∧ ¬ J ⊂ I)
  trivialGramAutomorphisms : ∀ f c X (π : Equiv.Perm Vertex), SeriesData f c →
    PositiveAtLeast 7 c → OutsideMinimum f X →
    (∀ i j, ip X (π i) (π j) = ip X i j) → π = Equiv.refl Vertex
  reversal : ∀ f X, OrderedGaleData f X → Nonempty (OrderedGaleData f (fun i => X i.rev))

end
end FivePointMonotone.Geometry




