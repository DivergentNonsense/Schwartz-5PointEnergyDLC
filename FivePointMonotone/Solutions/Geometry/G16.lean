import FivePointMonotone.TaskStatements.Geometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry
open Set
open scoped BigOperators Topology

noncomputable section

/-- Differentiate the factorization in the parameter at the fixed point `z = rᵢ(v)`.
Only the factor vanishing at `z` survives the product rule, which gives the implicit
derivative of the root. -/
private theorem root_derivative_mul (I : Set ℝ) (P₀ P₁ q : ℝ → ℝ) (r : Fin 3 → ℝ → ℝ)
    (hI : IsOpen I) (hq : DifferentiableOn ℝ q I)
    (hfac : ∀ v ∈ I, ∀ z, P₀ z - q v * P₁ z = ∏ i, (z - r i v))
    (hr : ∀ i, DifferentiableOn ℝ (r i) I) {v : ℝ} (hv : v ∈ I) (i : Fin 3) :
    deriv (r i) v * ∏ j ∈ Finset.univ.erase i, (r i v - r j v) = deriv q v * P₁ (r i v) := by
  have hnhds : I ∈ 𝓝 v := hI.mem_nhds hv
  have hqd : HasDerivAt q (deriv q v) v := ((hq v hv).differentiableAt hnhds).hasDerivAt
  have hrd : ∀ k, HasDerivAt (r k) (deriv (r k) v) v := fun k =>
    ((hr k v hv).differentiableAt hnhds).hasDerivAt
  have hφ : HasDerivAt (fun s => P₀ (r i v) - q s * P₁ (r i v)) (-(deriv q v * P₁ (r i v))) v :=
    (hqd.mul_const _).const_sub _
  have hψ : HasDerivAt (fun s => ∏ k, (r i v - r k s))
      (∑ k, (∏ j ∈ Finset.univ.erase k, (r i v - r j v)) • (-deriv (r k) v)) v :=
    HasDerivAt.fun_finsetProd fun k _ => (hrd k).const_sub _
  have heq : (fun s => P₀ (r i v) - q s * P₁ (r i v)) =ᶠ[𝓝 v] fun s => ∏ k, (r i v - r k s) := by
    filter_upwards [hnhds] with s hs
    exact hfac s hs _
  have h := hφ.unique (hψ.congr_of_eventuallyEq heq)
  rw [Finset.sum_eq_single i] at h
  · simp only [smul_eq_mul] at h
    linear_combination h
  · intro k _ hk
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ i⟩) (sub_self _),
      zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The derivative formula on an open parameter set. -/
private theorem root_sum_hasDerivAt (I : Set ℝ) (P₀ P₁ H q : ℝ → ℝ) (r : Fin 3 → ℝ → ℝ)
    (hI : IsOpen I) (hq : DifferentiableOn ℝ q I)
    (hH : ∀ v ∈ I, ∀ i, DifferentiableAt ℝ H (r i v))
    (hfac : ∀ v ∈ I, ∀ z, P₀ z - q v * P₁ z = ∏ i, (z - r i v))
    (hinj : ∀ v ∈ I, Function.Injective (fun i => r i v))
    (hr : ∀ i, DifferentiableOn ℝ (r i) I) (v : ℝ) (hv : v ∈ I) :
    HasDerivAt (fun s : ℝ => ∑ i, H (r i s))
      (deriv q v * weightedCubicRootDerivative P₁ H r v) v := by
  have hnhds : I ∈ 𝓝 v := hI.mem_nhds hv
  have hsum : HasDerivAt (fun s : ℝ => ∑ i, H (r i s))
      (∑ i, deriv H (r i v) * deriv (r i) v) v :=
    HasDerivAt.fun_sum fun i _ =>
      (hH v hv i).hasDerivAt.comp v ((hr i v hv).differentiableAt hnhds).hasDerivAt
  convert hsum using 1
  rw [weightedCubicRootDerivative, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod : ∏ j ∈ Finset.univ.erase i, (r i v - r j v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hinj v hv h).symm
  have key := root_derivative_mul I P₀ P₁ q r hI hq hfac hr hv i
  field_simp
  linear_combination -(deriv H (r i v)) * key

private theorem erase_zero : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide

private theorem erase_one : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide

private theorem erase_two : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide

/-- The symmetric sum is the second divided difference `g[r₀, r₁, r₂]`, which is
positive for a strictly convex `g` at three strictly ordered nodes. -/
private theorem divided_difference_pos (g : ℝ → ℝ) (K : Set ℝ) (hg : StrictConvexOn ℝ K g)
    (r : Fin 3 → ℝ) (hr : StrictMono r) (hK : ∀ i, r i ∈ K) :
    0 < ∑ i, g (r i) / ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  have h01 : r 0 < r 1 := hr (by decide)
  have h12 : r 1 < r 2 := hr (by decide)
  have h02 : r 0 < r 2 := h01.trans h12
  have hslope := hg.slope_strict_mono_adjacent (hK 0) (hK 2) h01 h12
  rw [Fin.sum_univ_three, erase_zero, erase_one, erase_two,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  have e01 : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr h01.ne'
  have e12 : r 2 - r 1 ≠ 0 := sub_ne_zero.mpr h12.ne'
  have e02 : r 2 - r 0 ≠ 0 := sub_ne_zero.mpr h02.ne'
  have e10 : r 0 - r 1 ≠ 0 := sub_ne_zero.mpr h01.ne
  have e21 : r 1 - r 2 ≠ 0 := sub_ne_zero.mpr h12.ne
  have e20 : r 0 - r 2 ≠ 0 := sub_ne_zero.mpr h02.ne
  have identity :
      g (r 0) / ((r 0 - r 1) * (r 0 - r 2)) + g (r 1) / ((r 1 - r 0) * (r 1 - r 2)) +
          g (r 2) / ((r 2 - r 0) * (r 2 - r 1)) =
        ((g (r 2) - g (r 1)) / (r 2 - r 1) - (g (r 1) - g (r 0)) / (r 1 - r 0)) /
          (r 2 - r 0) := by
    field_simp
    ring
  rw [identity]
  exact div_pos (sub_pos.mpr hslope) (sub_pos.mpr h02)

/-- G-16. The cubic-root derivative formula and the convexity criterion for strict growth. -/
theorem g16 : CubicRootSumComparison where
  rootDerivative I P₀ P₁ H q r hI _ hq hH hfac hinj hr v hv :=
    root_sum_hasDerivAt I P₀ P₁ H q r hI hq hH hfac hinj hr v hv
  rootSumStrictMono a b K P₀ P₁ H q r _ _ hq hq' hHK hfac hmono hr hcont hconv := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun v hv => ?_
    rw [interior_Icc] at hv
    rw [(root_sum_hasDerivAt (Ioo a b) P₀ P₁ H q r isOpen_Ioo hq (fun v hv i => (hHK v hv i).1)
      hfac (fun v hv => (hmono v hv).injective) hr v hv).deriv]
    refine mul_pos (hq' v hv) ?_
    exact divided_difference_pos (fun z => P₁ z * deriv H z) K hconv (fun i => r i v)
      (hmono v hv) fun i => (hHK v hv i).2

end

end FivePointMonotone.Solutions.Geometry
