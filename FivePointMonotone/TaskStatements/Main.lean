import FivePointMonotone.TaskStatements.Foundation

open scoped BigOperators ContDiff
open Set

namespace FivePointMonotone.Main

def Centered (x : Config) : Prop := Foundation.centroidSum x = 0

def ConstantCoefficients (c : ℕ → ℝ) : Prop := ∀ n ≥ 1, c n = 0
def AffineCoefficients (c : ℕ → ℝ) : Prop := 0 < c 1 ∧ ∀ n ≥ 2, c n = 0
def LowNonaffineCoefficients (c : ℕ → ℝ) : Prop :=
  (∀ n ≥ 7, c n = 0) ∧ ∃ n : ℕ, 2 ≤ n ∧ n ≤ 6 ∧ 0 < c n

abbrev DepthMinimizer := Foundation.FamilyMinimizer

def BoundaryShapes (a b : ℝ) : Prop :=
  (a = 0 ∧ b = 1/2) ∨
  (0 < a ∧ a = b ∧ b < 1/2) ∨
  (0 < a ∧ a < b ∧ b < 1/2)

def HighClassification (f : ℝ → ℝ) : Prop :=
  (∃ a b, DepthMinimizer f a b) ∧
  (∀ a b, DepthMinimizer f a b → BoundaryShapes a b) ∧
  ∀ x : Config, Valid x →
    (IsMinimizer f x ↔ ∃ a b, DepthMinimizer f a b ∧ Congruent x (depthConfig a b))

def ClassificationAt (f : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  (ConstantCoefficients c → ∀ x, Valid x → IsMinimizer f x) ∧
  (AffineCoefficients c → ∀ x, Valid x → (IsMinimizer f x ↔ Centered x)) ∧
  (LowNonaffineCoefficients c → ∀ x, Valid x → (IsMinimizer f x ↔ Congruent x tbp)) ∧
  (HighCoefficient c → HighClassification f)

def HighMinimumReduction : Prop :=
  ∀ f c, Foundation.SeriesData f c → HighCoefficient c → HighClassification f

def FiniteIntervalClassification : Prop :=
  ∀ v : ℝ → ℝ, FiniteCM v →
    (∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ TaylorRepresentation (pullbackPotential v) c) ∧
    ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → TaylorRepresentation (pullbackPotential v) c →
      ClassificationAt (pullbackPotential v) c

def PositiveHalfLineClassification : Prop :=
  ∀ v : ℝ → ℝ, Foundation.PositiveHalfline v → HighClassification (pullbackPotential v)

end FivePointMonotone.Main

