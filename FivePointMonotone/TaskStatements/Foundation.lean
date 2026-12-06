import FivePointMonotone.Problem
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace FivePointMonotone.Foundation

open scoped BigOperators Topology ContDiff

noncomputable section

def physicalInterval : Set ℝ := Set.Ico (-1) 1

def interiorInterval : Set ℝ := Set.Ioo (-1) 1

def WeakAnalytic (f : ℝ → ℝ) : Prop :=
  ContinuousOn f physicalInterval ∧ ContDiffOn ℝ ∞ f interiorInterval ∧
    ∀ (n : ℕ) (t : ℝ), t ∈ interiorInterval → 0 ≤ (deriv^[n]) f t

def StrictAnalytic (f : ℝ → ℝ) : Prop :=
  ContinuousOn f physicalInterval ∧ ContDiffOn ℝ 3 f interiorInterval ∧
    StrictMonoOn f physicalInterval ∧ StrictConvexOn ℝ physicalInterval f ∧
    ∀ t ∈ interiorInterval, 0 < deriv f t ∧ 0 < (deriv^[2]) f t ∧ 0 ≤ (deriv^[3]) f t

def PositiveHalfline (V : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ V (Set.Ioi 0) ∧
    (∀ (n : ℕ) (s : ℝ), 0 < s → 0 ≤ (-1 : ℝ)^n * (deriv^[n]) V s) ∧
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ V s ≠ V t

def SeriesData (f : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  TaylorRepresentation f c ∧ ∀ n, 0 ≤ c n

def PositiveAtLeast (k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∃ n, k ≤ n ∧ 0 < c n

def depthEnergy (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  2 * f (-a) + 2 * f (-b) + 4 * f (a * b) + f (2 * a^2 - 1) + f (2 * b^2 - 1)

def centroidSum (X : Config) : Point := ∑ i, X i

def ContactBound (X : Config) (a : ℝ) : Prop :=
  ∀ i j, i ≠ j → ip X i j < a

def reflect (n x : Point) : Point := x - (2 * dot n x) • n

def halfTurn (n x : Point) : Point := (2 * dot n x) • n - x

def MirrorSymmetric (X : Config) : Prop :=
  ∃ (n : Point) (π : Equiv.Perm (Fin 5)), dot n n = 1 ∧ ∀ i, reflect n (X i) = X (π i)

def AxiallySymmetric (X : Config) : Prop :=
  ∃ (n : Point) (π : Equiv.Perm (Fin 5)), dot n n = 1 ∧ ∀ i, halfTurn n (X i) = X (π i)

def IsMirrorMinimizer (f : ℝ → ℝ) (X : Config) : Prop :=
  Valid X ∧ MirrorSymmetric X ∧
    ∀ Y, Valid Y → MirrorSymmetric Y → energy f X ≤ energy f Y

def FamilyMinimizer (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  DepthDomain a b ∧ ∀ x y, DepthDomain x y → depthEnergy f a b ≤ depthEnergy f x y

def OrthogonalMap (L : Point →ₗ[ℝ] Point) : Prop :=
  ∀ u v, dot (L u) (L v) = dot u v

def HasOrthogonalSymmetry (X : Config) : Prop :=
  ∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 5)),
    OrthogonalMap L ∧ (∃ u, L u ≠ u) ∧ ∀ i, L (X i) = X (π i)

def mixedKernel (q : ℝ) : ℝ := q^4 - 2*q^3 + 5*q^2 + 8*q

def mixedEnergy (X : Config) : ℝ := energy (fun t => mixedKernel (2*(1+t))) X

def MomentBound (n : ℕ) : Prop :=
  ∀ X : Config, OnSphere X →
    moment n tbp ≤ moment n X ∧ (moment n X = moment n tbp ↔ Congruent X tbp)

def MixedKernelBound : Prop :=
  ∀ X : Config, OnSphere X →
    mixedEnergy tbp ≤ mixedEnergy X ∧ (mixedEnergy X = mixedEnergy tbp ↔ Congruent X tbp)

/-- F-1. Basic configuration and two-depth energy identities. -/
structure CoreIdentities : Prop where
  bounds : ∀ X : Config, Valid X → ∀ i j, i ≠ j → ip X i j ∈ physicalInterval
  squaredChord : ∀ X : Config, OnSphere X → ∀ i j,
    dot (X i - X j) (X i - X j) = 2 * (1 - ip X i j)
  depthValid : ∀ a b : ℝ, |a| < 1 → |b| < 1 → Valid (depthConfig a b)
  depthEnergy_eq : ∀ f a b, |a| ≤ 1 → |b| ≤ 1 →
    energy f (depthConfig a b) = depthEnergy f a b
  tbpValid : Valid tbp
  congruentValid : ∀ X Y, Congruent X Y → Valid X → Valid Y
  congruentEnergy : ∀ f X Y, Congruent X Y → energy f X = energy f Y
  momentOne : ∀ X : Config, OnSphere X →
    moment 1 X = (15 + dot (centroidSum X) (centroidSum X)) / 2
  momentT : ∀ n : ℕ, 0 < n → moment n tbp = 6 + 3 / (2 : ℝ)^n

/-- F-2. Strictness and energy comparison from a nonnegative Taylor series. -/
structure TaylorAndComparison : Prop where
  strictness : ∀ f c, SeriesData f c → PositiveAtLeast 2 c → StrictAnalytic f
  energyCompare : ∀ f c X Y, SeriesData f c → Valid X → Valid Y →
    (∀ n : ℕ, moment n Y ≤ moment n X) → energy f Y ≤ energy f X
  energyStrict : ∀ f c X Y, SeriesData f c → Valid X → Valid Y →
    (∀ n : ℕ, moment n Y ≤ moment n X) →
    (∃ n : ℕ, 0 < c n ∧ moment n Y < moment n X) → energy f Y < energy f X

/-- F-3. The shared quadratic, cubic and quartic moment bounds. -/
structure LowMomentBounds : Prop where
  second : MomentBound 2
  third : MomentBound 3
  fourth : MomentBound 4

/-- F-4. The fifth moment with unique equality at the triangular bipyramid. -/
def FifthMomentBound : Prop := MomentBound 5

/-- F-5. The same tangent comparison with two choices of lower moments. -/
structure ContactBounds : Prop where
  weaker : ∀ f c X, SeriesData f c → PositiveAtLeast 5 c → Valid X →
    energy f X ≤ energy f tbp → ContactBound X (3 / 10)
  stronger : MomentBound 5 → MomentBound 6 → ∀ f c X,
    SeriesData f c → PositiveAtLeast 7 c → Valid X →
    energy f X ≤ energy f tbp → ContactBound X (1 / 5)

/-- F-6. Attainment in the family, on the mirror class and on the sphere. -/
structure MinimumAttainment : Prop where
  family : ∀ f, ContinuousOn f physicalInterval → ∃ a b, FamilyMinimizer f a b
  mirror : ∀ f c, SeriesData f c → PositiveAtLeast 5 c → ∃ X, IsMirrorMinimizer f X
  full : MomentBound 5 → MomentBound 6 → ∀ f c, SeriesData f c →
    PositiveAtLeast 7 c → ∃ X, IsMinimizer f X

/-- F-7. Labelled Gram correspondence and its rigidity in full dimension. -/
structure GramCongruence : Prop where
  congruent_iff : ∀ X Y : Config, Congruent X Y ↔
    ∃ π : Equiv.Perm (Fin 5), ∀ i j, ip X i j = ip Y (π i) (π j)
  realizable : ∀ (X Y : Config) (π : Equiv.Perm (Fin 5)),
    (∀ i j, ip X i j = ip Y (π i) (π j)) ↔
      ∃ L : Point →ₗ[ℝ] Point, OrthogonalMap L ∧ ∀ i, X i = L (Y (π i))
  unique : ∀ (X Y : Config) (π : Equiv.Perm (Fin 5)) (L K : Point →ₗ[ℝ] Point),
    Submodule.span ℝ (Set.range Y) = ⊤ →
      (∀ i, X i = L (Y (π i))) → (∀ i, X i = K (Y (π i))) → L = K

/-- F-8. Antipodal minimization and its equality case. -/
def AntipodalMinimum : Prop :=
  ∀ f X, StrictAnalytic f → Valid X → (∃ i j, i ≠ j ∧ X i = - X j) →
    energy f tbp ≤ energy f X ∧ (energy f X = energy f tbp ↔ Congruent X tbp)

/-- F-9. Extrapolation to the left endpoint of the physical interval. -/
structure FiniteTaylorExpansion : Prop where
  fromPhysical : ∀ V, FiniteCM V → WeakAnalytic (pullbackPotential V)
  atCenter : ∀ f, WeakAnalytic f → ∀ a t : ℝ, -1 < a → a ≤ t → t < 1 →
    HasSum (fun n : ℕ => (deriv^[n]) f a / (n.factorial : ℝ) * (t - a)^n) (f t)
  atEndpoint : ∀ f, WeakAnalytic f → ∃ c, SeriesData f c

/-- F-10. Nonconstant completely monotone functions on the positive halfline. -/
structure HalflineStrictTaylor : Prop where
  strictDerivatives : ∀ V, PositiveHalfline V → ∀ (n : ℕ) (s : ℝ),
    0 < n → 0 < s → 0 < (-1 : ℝ)^n * (deriv^[n]) V s
  expansion : ∀ V, PositiveHalfline V →
    ∃ c, SeriesData (pullbackPotential V) c ∧ ∀ n : ℕ, 0 < n → 0 < c n

abbrev GramEntries := Fin 5 → Fin 5 → ℝ
abbrev GramEdge := Fin 5 × Fin 5

/-- Free Gram variables for an identity, before specialization to unit points. -/
def UnitDiagonalSymmetric (g : GramEntries) : Prop :=
  (∀ i, g i i = 1) ∧ ∀ i j, g i j = g j i

def gramOrbitAverage (p : GramEntries → ℝ) (g : GramEntries) : ℝ :=
  (∑ σ : Equiv.Perm (Fin 5), p (fun i j => g (σ i) (σ j))) / 120

def rigiditySquares (g : GramEntries) : ℝ :=
  (∑ j : Fin 5, g 0 j)^2 + (g 0 1 * (g 0 2 - g 1 2))^2

def gramEnergy (J : ℝ → ℝ) (g : GramEntries) : ℝ :=
  ∑ e ∈ pairs, J (2 * (1 + g e.1 e.2))

/-- Factors are indexed by an edge and the sign to use in 1 ± t. -/
def gramWeight (factors : List (GramEdge × Bool)) (g : GramEntries) : ℝ :=
  (factors.map fun (e, plus) => 1 + (if plus then g e.1 e.2 else -g e.1 e.2)).prod

def gramCrossDot (g : GramEntries) (e h : GramEdge) : ℝ :=
  g e.1 h.1 * g e.2 h.2 - g e.1 h.2 * g e.2 h.1

inductive GramSOSTerm where
  | scalar (weight : ℚ) (factors : List (GramEdge × Bool))
      (value : GramEntries → ℝ)
  | cross (weight : ℚ) (factors : List (GramEdge × Bool))
      (coeff : GramEntries → GramEdge → ℝ)
  | minor (weight : ℚ) (rows cols : Fin 4 ↪ Fin 5) (monomial : GramEntries → ℝ)

def GramSOSTerm.hasNonnegativeWeight : GramSOSTerm → Prop
  | .scalar weight _ _ => 0 ≤ weight
  | .cross weight _ _ => 0 ≤ weight
  | .minor _ _ _ _ => True

def GramSOSTerm.eval (g : GramEntries) : GramSOSTerm → ℝ
  | .scalar w factors value => (w : ℝ) * gramWeight factors g * (value g)^2
  | .cross w factors coeff => (w : ℝ) * gramWeight factors g *
      ∑ e ∈ pairs, ∑ h ∈ pairs, coeff g e * coeff g h * gramCrossDot g e h
  | .minor w rows cols monomial => (w : ℝ) * monomial g *
      (Matrix.of fun i j => g (rows i) (cols j)).det

def GramSOSIdentity (J : ℝ → ℝ) (ε : ℚ) (terms : List GramSOSTerm) : Prop :=
  ∀ g, UnitDiagonalSymmetric g →
    gramEnergy J g - (J 0 + 3 * J 1 + 6 * J 2) =
      gramOrbitAverage (fun h => (ε : ℝ) * rigiditySquares h +
        (terms.map (GramSOSTerm.eval h)).sum) g

/-- F-11. A certified identity implies the sharp inequality and equality case. -/
structure GramSOSSoundness : Prop where
  rigidity : ∀ X, OnSphere X → gramOrbitAverage rigiditySquares (ip X) = 0 →
    Congruent X tbp
  certified : ∀ J (ε : ℚ) terms, 0 < ε → (∀ term ∈ terms, term.hasNonnegativeWeight) →
    GramSOSIdentity J ε terms → ∀ X, OnSphere X →
      energy (fun t => J (2 * (1 + t))) tbp ≤ energy (fun t => J (2 * (1 + t))) X ∧
      (energy (fun t => J (2 * (1 + t))) X = energy (fun t => J (2 * (1 + t))) tbp ↔
        Congruent X tbp)

/-- F-13. The sixth moment with unique equality at the triangular bipyramid. -/
def SixthMomentBound : Prop := MomentBound 6

/-- F-14. Five points on a great circle force a pair at small angle. -/
structure GreatCircleContact : Prop where
  nearby : ∀ (X : Config) (n : Point), Valid X → dot n n = 1 →
    (∀ i, dot n (X i) = 0) → ∃ i j, i ≠ j ∧ Real.cos (2 * Real.pi / 5) ≤ ip X i j
  excludes : ∀ X, Valid X → ContactBound X (3 / 10) →
    ¬ ∃ n : Point, dot n n = 1 ∧ ∀ i, dot n (X i) = 0

end
end FivePointMonotone.Foundation
