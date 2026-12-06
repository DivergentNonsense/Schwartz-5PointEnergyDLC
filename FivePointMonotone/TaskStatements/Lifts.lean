import FivePointMonotone.TaskStatements.Geometry
import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

def Outsider (f : ℝ → ℝ) (x : Config) : Prop :=
  IsMinimizer f x ∧ ¬ InFamily x ∧
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ TaylorRepresentation f c ∧ HighCoefficient c

def orientedConfig (x : Config) (reversed : Bool) : Config :=
  if reversed then fun i => x i.rev else x

def GeometricAdmissibility : Prop :=
  ∀ f x, Outsider f x →
    ∃ (ρ : Equiv.Perm (Fin 5)) (q : RankOrder),
      eligible q = true ∧
      ∀ reversed : Bool,
        let X := orientedConfig (fun i => x (ρ i)) reversed
        Realizes X (oriented ⟨q, reversed⟩) ∧
          Geometry.OutsideMinimum f X ∧ Nonempty (Geometry.OrderedGaleData f X)

/-- N04. Exact increment support and reconstruction of both matrices. -/
structure PrefixData (g : ℝ → ℝ) (X : Config) (q : RankOrder) where
  h : Mask → ℝ
  v : Mask → ℝ
  distanceEmpty : h 0 = 1
  distanceSupport : ∀ c, 0 ≤ h c ∧ (0 < h c ↔ (chain q).contains c = true)
  forceSupport : ∀ c, 0 ≤ v c ∧ (0 < v c ↔ (chain q).contains c = true ∧ c ≠ full)
  forceTotal : ((chain q).toList.map v).sum = 1
  gram : ∀ i j : Fin 5, ip X i j = h 0 -
    (if i = j then 0 else
      (((chain q).toList.filter fun c => hasEdge c (edge i j)).map h).sum)
  force : ∀ i j : Fin 5, i ≠ j →
    g (ip X i j) / g ((List.range 10).foldl (fun t e => max t (edgeInner X e)) (-1)) =
      (((chain q).toList.filter fun c => !hasEdge c (edge i j)).map v).sum

def PrefixExpansion : Prop :=
  ∀ g X q, Valid X → Realizes X q → validRank q = true →
    (∀ e < 10, edgeInner X e ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < g (edgeInner X e)) →
    StrictMonoOn g (Set.Ioo (-1 : ℝ) 1) → Nonempty (PrefixData g X q)

def TwoFactorLift : Prop :=
  ∀ f X q c, Foundation.SeriesData f c → Foundation.PositiveAtLeast 7 c →
    Geometry.OutsideMinimum f X → Geometry.OrderedGaleData f X → Realizes X q →
    PrefixData (deriv f) X q →
    ∀ m, approvedModel m = true → supportedClaim m q = true → m.three = false →
      ∃ y : ℕ → ℝ, Feasible (twoSystem m) q y

def ThreeFactorLift : Prop :=
  ∀ f X q c, Foundation.SeriesData f c → Foundation.PositiveAtLeast 7 c →
    Geometry.OutsideMinimum f X → Geometry.OrderedGaleData f X → Realizes X q →
    PrefixData (deriv f) X q →
    ∀ m, approvedModel m = true → supportedClaim m q = true → m.three = true →
      ∃ y : ℕ → ℝ, Feasible (threeSystem m) q y

end FivePointMonotone.OrderCertificate
