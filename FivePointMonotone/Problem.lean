import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators ContDiff
open Set

namespace FivePointMonotone

abbrev Point := Fin 3 → ℝ
abbrev Config := Fin 5 → Point

def dot (x y : Point) : ℝ := ∑ i, x i * y i
def OnSphere (x : Config) : Prop := ∀ i, dot (x i) (x i) = 1
def Valid (x : Config) : Prop := OnSphere x ∧ Function.Injective x
def ip (x : Config) (i j : Fin 5) : ℝ := dot (x i) (x j)

def chordSq (x : Config) (i j : Fin 5) : ℝ :=
  ∑ k, (x i k - x j k) ^ 2

def pairs : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p => p.1 < p.2

def energy (f : ℝ → ℝ) (x : Config) : ℝ :=
  ∑ p ∈ pairs, f (ip x p.1 p.2)

def Congruent (x y : Config) : Prop :=
  ∃ (q : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 5)),
    q.transpose * q = 1 ∧ ∀ i, x i = q.mulVec (y (σ i))

noncomputable def depthConfig (a b : ℝ) : Config :=
  ![![0, 0, 1],
    ![Real.sqrt (1-a^2), 0, -a], ![-Real.sqrt (1-a^2), 0, -a],
    ![0, Real.sqrt (1-b^2), -b], ![0, -Real.sqrt (1-b^2), -b]]

noncomputable def tbp : Config := depthConfig 0 (1/2)

def DepthDomain (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ b ∧ b ≤ 1/2

def InFamily (x : Config) : Prop :=
  ∃ a b, DepthDomain a b ∧ Congruent x (depthConfig a b)

noncomputable def moment (n : ℕ) (x : Config) : ℝ :=
  ∑ p ∈ pairs, (1 + ip x p.1 p.2) ^ n

def IsMinimizer (f : ℝ → ℝ) (x : Config) : Prop :=
  Valid x ∧ ∀ y : Config, Valid y → energy f x ≤ energy f y

def FiniteCM (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v (Ioo 0 4) ∧ ContinuousWithinAt v (Ioc 0 4) 4 ∧
    ∀ n : ℕ, ∀ t ∈ Ioo (0 : ℝ) 4, 0 ≤ (-1 : ℝ)^n * (deriv^[n]) v t

def pullbackPotential (v : ℝ → ℝ) (t : ℝ) : ℝ := v (2-2*t)

def TaylorRepresentation (f : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ t ∈ Ico (-1 : ℝ) 1, HasSum (fun n : ℕ => c n * (1+t)^n) (f t)

def HighCoefficient (c : ℕ → ℝ) : Prop := ∃ n : ℕ, 7 ≤ n ∧ 0 < c n

end FivePointMonotone


