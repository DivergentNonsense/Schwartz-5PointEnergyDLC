import FivePointMonotone.Problem
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Nat.Choose.Basic

namespace FivePointMonotone.Riesz

open scoped BigOperators

noncomputable section

/-- Riesz pair potentials on the inner-product domain of the shared energy. -/
def positivePotential (s t : ℝ) : ℝ :=
  Real.rpow (2 - 2 * t) (-s / 2)

def negativePotential (s t : ℝ) : ℝ :=
  -positivePotential s t

def normalizedPotential (p t : ℝ) : ℝ :=
  Real.rpow (1 - t) (-p)

def latitudeTerm (p x : ℝ) : ℝ :=
  2 * Real.rpow (1 + x) (-p) + Real.rpow (2 * (1 - x ^ 2)) (-p)

def planarEnergy (p x y : ℝ) : ℝ :=
  latitudeTerm p x + latitudeTerm p y + 4 * Real.rpow (1 - x * y) (-p)

def bipyramidEnergy (p : ℝ) : ℝ :=
  6 + 3 * Real.rpow (2 / 3) p + Real.rpow 2 (-p)

def squareEnergy (p a : ℝ) : ℝ :=
  planarEnergy p a a

def rootResidual (p a : ℝ) : ℝ :=
  Real.rpow (1 - a) (p + 1) - (2 + Real.rpow 2 (-p)) * a

def OptimalDepth (p a : ℝ) : Prop :=
  0 < a ∧ a < 1 / 4 ∧ rootResidual p a = 0

def depthForce (q x : ℝ) : ℝ :=
  Real.rpow (1 + x) (-q) - 2 * x * Real.rpow (2 * (1 - x ^ 2)) (-q)

def depthCurvature (q x : ℝ) : ℝ :=
  q * Real.rpow (1 + x) (-q - 1) +
    2 * Real.rpow (2 * (1 - x ^ 2)) (-q) * (1 + 2 * q * x ^ 2 / (1 - x ^ 2))

/-- The closed form for the smooth divided difference at 1/2 is supplied
by the integral in the RZ-4 proof; this formula only uses the open end. -/
def depthRatio (q x : ℝ) : ℝ :=
  (1 - 2 * x) / depthForce q x

def powerRatio (q k : ℝ) : ℝ :=
  (1 - Real.rpow (1 - k) q) / k

def depthDifference (x y : ℝ) : ℝ :=
  4 * (y - x) ^ 2

private def realAt (xs : List ℝ) (i : ℕ) : ℝ :=
  xs[i]?.getD 0

/-- Taylor coefficients of D⁻ᵖ at D(0) > 0. This recurrence is also used by the
dyadic endpoint certificate in RZ-6. -/
def powerJets (p : ℝ) (d : List ℝ) (base : ℝ) : List ℝ :=
  (List.range 4).foldl (fun xs i =>
    let n : ℕ := i + 1
    xs ++ [-∑ j ∈ Finset.Icc (1 : ℕ) n,
      (1 + (p - 1) * (j : ℝ) / (n : ℝ)) * realAt d j / realAt d 0 *
        realAt xs (n - j)]) [base]

def latitudeJets (p z b₁ b₂ : ℝ) : List ℝ :=
  let j₁ := powerJets p [(3 - z) / 2, -(1 / 2)] b₁
  let j₂ := powerJets p [(3 + 2 * z - z ^ 2) / 2, 1 - z, -(1 / 2)] b₂
  (List.range 5).map fun i => 2 * realAt j₁ i + realAt j₂ i

/-- Hermite interpolation from a fixed expanded list of nodes. A string of
repeated indices uses the corresponding Taylor coefficient rather than division. -/
def hermite (nodes : List ℝ) (jets : List (List ℝ)) (order : List ℕ) :
    Polynomial ℝ := Id.run do
  let mut diff := order.map (fun i => realAt (jets[i]?.getD []) 0)
  let mut leading := [realAt diff 0]
  for k in List.range (order.length - 1) do
    let stage := k + 1
    let col := (List.range (order.length - stage)).map fun i =>
      let l := order[i]?.getD 0
      let r := order[i + stage]?.getD 0
      if l = r then realAt (jets[l]?.getD []) stage
      else (realAt diff (i + 1) - realAt diff i) / (realAt nodes r - realAt nodes l)
    diff := col
    leading := leading ++ [realAt col 0]
  let mut result := Polynomial.C (realAt leading (order.length - 1))
  for i in (List.range (order.length - 1)).reverse do
    result := Polynomial.C (realAt leading i) +
      (Polynomial.X - Polynomial.C (realAt nodes (order[i]?.getD 0))) * result
  return result

def symmetricSum (h center radiusSq : Polynomial ℝ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (h.natDegree + 1),
    ∑ j ∈ Finset.range (n / 2 + 1),
      Polynomial.C (2 * (n.choose (2 * j) : ℝ) * h.coeff n) *
        center ^ (n - 2 * j) * radiusSq ^ j

def referenceBasis (a : ℝ) : Polynomial ℝ × Polynomial ℝ × Polynomial ℝ :=
  let b := (1 / 4 : ℝ) - a
  let t₂ := b / (a + 1 / 4)
  let t := Polynomial.C (1 - t₂) * Polynomial.X + Polynomial.C t₂ * Polynomial.X ^ 2
  let m := Polynomial.C a + Polynomial.C b * Polynomial.X
  (t, Polynomial.C 1 - t, m)

/-- The explicit energy lower polynomial and two normalized mean-gradient
polynomials from R11–R15. The coordinate for the latitude Hermite data is
z = 1 - 2x; the polynomial argument of the final certificates is u. -/
def criticalPolynomials (p a : ℝ) :
    Polynomial ℝ × Polynomial ℝ × Polynomial ℝ := by
  let b := Real.rpow 2 (-p)
  let u := Real.rpow (2 / 3) p
  let k := a ^ 2
  let M := Real.rpow (1 - k) (-p)
  let nodes := [0, 1 - 2 * a, 1]
  let jets := [latitudeJets p 0 u u,
    latitudeJets p (1 - 2 * a) (M * (2 + b) * a / (1 - a)) (b * M),
    latitudeJets p 1 1 b]
  let gradients := jets.map fun data =>
    (List.range 4).map fun i => (-2 : ℝ) * ((i + 1 : ℕ) : ℝ) * realAt data (i + 1) / p
  let HA := hermite nodes jets [0,0,0,0,1,1,2,2]
  let HL := hermite nodes gradients [0,0,0,0,1,1,2]
  let HU := hermite nodes gradients [0,0,0,1,1,2,2]
  let (t, v, m) := referenceBasis a
  let center := Polynomial.C 1 - Polynomial.C 2 * m
  let radiusSq := Polynomial.C (1 / 4) * t
  let cross := (hermite [0,1] [[4, 4 * p * k], [4 * M, 4 * p * k * M / (1 - k)]]
       [0,0,1,1]).comp v
  let V := symmetricSum HA center radiusSq + cross
  let secant := Polynomial.C 4 + Polynomial.C (4 * (M / (1 - k) - 1)) * v
  let err := Polynomial.C (2 * (p + 1) * (p + 2) * M / (1 - k) *
      (k / (1 - k)) ^ 2) * t * v
  let lower := symmetricSum HL center radiusSq + Polynomial.C 2 * m * (secant - err)
  let upper := symmetricSum HU center radiusSq + Polynomial.C 2 * m * secant
  exact (V, lower, upper)

def powToBernstein (c : ℕ → ℝ) (i : Fin 5) : ℝ :=
  ∑ j ∈ Finset.range (i.val + 1), c j * (i.val.choose j : ℝ) / (Nat.choose 4 j : ℝ)

/-- The five Bernstein test values fixed by R15–R17. Division by u and 1-u
is eliminated by coefficient extraction, so endpoints use the same formula. -/
def criticalGamma (p a : ℝ) (i : Fin 5) : ℝ := by
  let (V, Glo, Ghi) := criticalPolynomials p a
  let (_, v, _) := referenceBasis a
  let B := bipyramidEnergy p
  let C := 2 * Real.rpow (1 + a) (1 - p) / a
  let N := V - Polynomial.C B - Polynomial.C (C - B) * v ^ 2
  let t₂ := (1 / 4 - a) / (a + 1 / 4)
  let margin := Polynomial.C (1 - t₂) + Polynomial.C t₂ * Polynomial.X
  let margin := margin * (Polynomial.C 1 + Polynomial.C t₂ * Polynomial.X) ^ 2
  let h := powToBernstein (fun j =>
    (∑ k ∈ Finset.Ico (j + 3) 8, ((k - j - 2 : ℕ) : ℝ) * N.coeff k) / p ^ 2 -
      margin.coeff j / 4000) i
  let normGradient := fun (G : Polynomial ℝ) => powToBernstein
    (fun j => -(∑ k ∈ Finset.Ico (j + 2) 7, G.coeff k)) i
  exact h - ((normGradient Glo) ^ 2 + (normGradient Ghi) ^ 2) / (16 * p)

end
end FivePointMonotone.Riesz




