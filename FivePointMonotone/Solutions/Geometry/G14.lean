import FivePointMonotone.TaskStatements.Geometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Foundation FivePointMonotone.Geometry
open Set
open scoped BigOperators

noncomputable section

/-! ### Coordinate identities for `dot` -/

private theorem dot_expand (x y : Point) : dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dot, Fin.sum_univ_three]

private theorem dot_symm (x y : Point) : dot x y = dot y x := by
  simp only [dot_expand]
  ring

/-- Lagrange's identity in three coordinates gives Cauchy–Schwarz. -/
private theorem dot_sq_le (x y : Point) : dot x y ^ 2 ≤ dot x x * dot y y := by
  simp only [dot_expand]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private theorem dot_self_nonneg (x : Point) : 0 ≤ dot x x := by
  simp only [dot_expand]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem dot_self_pos {x : Point} (hx : x ≠ 0) : 0 < dot x x := by
  rcases (dot_self_nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hx
    simp only [dot_expand] at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2

/-- Inner products of a point of the open unit ball with a unit vector are interior. -/
private theorem dot_mem_interior {m w : Point} (hm : dot m m < 1) (hw : dot w w = 1) :
    dot m w ∈ interiorInterval := by
  have h := dot_sq_le m w
  rw [hw, mul_one] at h
  have habs := (sq_lt_one_iff_abs_lt_one (dot m w)).mp (lt_of_le_of_lt h hm)
  exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2⟩

private theorem mix_dot (x y : Point) {a b : ℝ} (hab : a + b = 1) :
    dot (a • x + b • y) (a • x + b • y) =
      a * dot x x + b * dot y y - a * b * dot (x - y) (x - y) := by
  simp only [dot_expand, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  ring

private theorem mix_lt_one {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hX : X < 1) (hY : Y < 1) : a * X + b * Y < 1 := by
  rcases ha.eq_or_lt with h | h
  · subst h
    obtain rfl : b = 1 := by linarith
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hX h, mul_le_mul_of_nonneg_left hY.le hb]

/-! ### The mirror pair -/

private theorem mirror_pair {n m : Point} {h : ℝ} (hn : dot n n = 1) (hnm : dot n m = 0)
    (hsq : h ^ 2 = 1 - dot m m) :
    dot (m + h • n) (m + h • n) = 1 ∧ dot (m - h • n) (m - h • n) = 1 ∧
      dot (m + h • n) (m - h • n) = 2 * dot m m - 1 ∧
      dot n (m + h • n) = h ∧ dot n (m - h • n) = -h := by
  simp only [dot_expand, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn hnm hsq ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h ^ 2 * hn + 2 * h * hnm + hsq
  · linear_combination h ^ 2 * hn - 2 * h * hnm + hsq
  · linear_combination -h ^ 2 * hn - hsq
  · linear_combination hnm + h * hn
  · linear_combination hnm - h * hn

/-- A point of the plane sees both mirror points at the same inner product as the midpoint. -/
private theorem mirror_cross {n m w : Point} (h : ℝ) (hw : dot n w = 0) :
    dot w (m + h • n) = dot m w ∧ dot w (m - h • n) = dot m w := by
  simp only [dot_expand, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw ⊢
  exact ⟨by linear_combination h * hw, by linear_combination -h * hw⟩

private theorem pairs_eq : pairs =
    {((0 : Fin 5), (1 : Fin 5)), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
      (3, 4)} := by
  decide

private theorem mirror_valid {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n)
    (hm : m ∈ mirrorDisk n) : Valid (mirrorConfig u n m) := by
  obtain ⟨hn, hinj, hunit⟩ := hu
  obtain ⟨hnm, hmm⟩ := hm
  have hpos : 0 < 1 - dot m m := by linarith
  have hsq : Real.sqrt (1 - dot m m) ^ 2 = 1 - dot m m := Real.sq_sqrt hpos.le
  have hh : 0 < Real.sqrt (1 - dot m m) := Real.sqrt_pos.mpr hpos
  obtain ⟨p1, p2, -, q1, q2⟩ := mirror_pair hn hnm hsq
  have hu0 := (hunit 0).2
  have hu1 := (hunit 1).2
  have hu2 := (hunit 2).2
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact (hunit 0).1
    · exact (hunit 1).1
    · exact (hunit 2).1
    · exact p1
    · exact p2
  · have hl := congrArg (dot n) hij
    fin_cases i <;> fin_cases j <;> simp [mirrorConfig] at hij hl ⊢ <;>
      first
      | exact absurd (hinj hij) (by decide)
      | linarith

private theorem mirror_energy (f : ℝ → ℝ) {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n)
    (hm : m ∈ mirrorDisk n) : energy f (mirrorConfig u n m) = mirrorEnergy f u m := by
  obtain ⟨hn, -, hunit⟩ := hu
  obtain ⟨hnm, hmm⟩ := hm
  have hpos : 0 < 1 - dot m m := by linarith
  have hsq : Real.sqrt (1 - dot m m) ^ 2 = 1 - dot m m := Real.sq_sqrt hpos.le
  obtain ⟨-, -, p3, -, -⟩ := mirror_pair hn hnm hsq
  obtain ⟨c0, d0⟩ := mirror_cross (m := m) (Real.sqrt (1 - dot m m)) (hunit 0).2
  obtain ⟨c1, d1⟩ := mirror_cross (m := m) (Real.sqrt (1 - dot m m)) (hunit 1).2
  obtain ⟨c2, d2⟩ := mirror_cross (m := m) (Real.sqrt (1 - dot m m)) (hunit 2).2
  rw [energy, pairs_eq]
  simp [ip, mirrorConfig, mirrorEnergy, triangleEdges, triangleOpposite, Fin.sum_univ_three,
    c0, d0, c1, d1, c2, d2, p3, dot_symm (u 2) (u 0)]
  ring

/-! ### Strict convexity on the open disk -/

private theorem convex_mirrorDisk (n : Point) : Convex ℝ (mirrorDisk n) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hnx, hxx⟩ := hx
  obtain ⟨hny, hyy⟩ := hy
  refine ⟨?_, ?_⟩
  · simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnx hny ⊢
    linear_combination a * hnx + b * hny
  · rw [mix_dot x y hab]
    have := mul_nonneg (mul_nonneg ha hb) (dot_self_nonneg (x - y))
    have := mix_lt_one ha hb hab hxx hyy
    linarith

private theorem mirror_strictConvex (f : ℝ → ℝ) (u : Triple) (n : Point) (hf : StrictAnalytic f)
    (hu : UnitPlaneTriple u n) : StrictConvexOn ℝ (mirrorDisk n) (mirrorEnergy f u) := by
  obtain ⟨-, -, hmono, hconv, -⟩ := hf
  obtain ⟨-, -, hunit⟩ := hu
  refine ⟨convex_mirrorDisk n, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hmix : a • x + b • y ∈ mirrorDisk n := convex_mirrorDisk n hx hy ha.le hb.le hab
  obtain ⟨-, hxx⟩ := hx
  obtain ⟨-, hyy⟩ := hy
  obtain ⟨-, hzz⟩ := hmix
  have hlin : ∀ i, f (dot (a • x + b • y) (u i)) ≤
      a * f (dot x (u i)) + b * f (dot y (u i)) := by
    intro i
    have hxi := dot_mem_interior hxx (hunit i).1
    have hyi := dot_mem_interior hyy (hunit i).1
    have e : dot (a • x + b • y) (u i) = a * dot x (u i) + b * dot y (u i) := by
      simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    simpa only [smul_eq_mul] using
      hconv.convexOn.2 (Ioo_subset_Ico_self hxi) (Ioo_subset_Ico_self hyi) ha.le hb.le hab
  have hx0 := dot_self_nonneg x
  have hy0 := dot_self_nonneg y
  have hz0 := dot_self_nonneg (a • x + b • y)
  have hquad : f (2 * dot (a • x + b • y) (a • x + b • y) - 1) <
      a * f (2 * dot x x - 1) + b * f (2 * dot y y - 1) := by
    have hd : 0 < dot (x - y) (x - y) := dot_self_pos (sub_ne_zero.mpr hxy)
    have hlt : 2 * dot (a • x + b • y) (a • x + b • y) - 1 <
        a * (2 * dot x x - 1) + b * (2 * dot y y - 1) := by
      rw [mix_dot x y hab]
      nlinarith [mul_pos (mul_pos ha hb) hd]
    have hcomb := mix_lt_one ha.le hb.le hab hxx hyy
    have hmem : a * (2 * dot x x - 1) + b * (2 * dot y y - 1) ∈ physicalInterval := by
      constructor <;> nlinarith [mul_nonneg ha.le hx0, mul_nonneg hb.le hy0]
    calc f (2 * dot (a • x + b • y) (a • x + b • y) - 1)
        < f (a * (2 * dot x x - 1) + b * (2 * dot y y - 1)) :=
          hmono ⟨by linarith, by linarith⟩ hmem hlt
      _ ≤ a * f (2 * dot x x - 1) + b * f (2 * dot y y - 1) := by
          simpa only [smul_eq_mul] using
            hconv.convexOn.2 (⟨by linarith, by linarith⟩ : 2 * dot x x - 1 ∈ physicalInterval)
              (⟨by linarith, by linarith⟩ : 2 * dot y y - 1 ∈ physicalInterval) ha.le hb.le hab
  have hT : a * triangleEdges f u + b * triangleEdges f u = triangleEdges f u := by
    rw [← add_mul, hab, one_mul]
  simp only [mirrorEnergy, Fin.sum_univ_three, smul_eq_mul]
  linarith [hlin 0, hlin 1, hlin 2]

/-! ### The derivative of the middle point in the mirror plane -/

private theorem mirror_middle_deriv (f : ℝ → ℝ) (u : Triple) (n m z : Point)
    (hf : StrictAnalytic f) (hu : UnitPlaneTriple u n) (hm : m ∈ mirrorDisk n)
    (hm0 : 0 < dot m m) :
    HasDerivAt (fun s : ℝ => mirrorEnergy f u (m + s • z))
      (dot (4 * deriv f (2 * dot m m - 1) • m + 2 • (∑ i, deriv f (dot m (u i)) • u i)) z) 0 := by
  obtain ⟨-, hdiff, -, -, -⟩ := hf
  obtain ⟨-, -, hunit⟩ := hu
  obtain ⟨-, hmm⟩ := hm
  have hdf : ∀ t ∈ interiorInterval, HasDerivAt f (deriv f t) t := fun t ht =>
    ((hdiff.differentiableOn (by norm_num) t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hlin : ∀ i, HasDerivAt (fun s : ℝ => f (dot (m + s • z) (u i)))
      (deriv f (dot m (u i)) * dot z (u i)) 0 := by
    intro i
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => dot m (u i) + s * dot z (u i) := ⟨_, rfl⟩
    have hin : HasDerivAt g (dot z (u i)) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).mul_const (dot z (u i))).const_add (dot m (u i))
      rw [one_mul] at this
      rwa [hg]
    have hg0 : g 0 = dot m (u i) := by
      rw [hg]
      simp
    have hout : HasDerivAt f (deriv f (dot m (u i))) (g 0) := by
      rw [hg0]
      exact hdf _ (dot_mem_interior hmm (hunit i).1)
    refine (hout.comp 0 hin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have hs : dot (m + s • z) (u i) = dot m (u i) + s * dot z (u i) := by
      simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Function.comp_apply, hg, hs]
  have hquad : HasDerivAt (fun s : ℝ => f (2 * dot (m + s • z) (m + s • z) - 1))
      (deriv f (2 * dot m m - 1) * (4 * dot m z)) 0 := by
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
        g = fun s => 2 * (dot m m + 2 * s * dot m z + s * s * dot z z) - 1 := ⟨_, rfl⟩
    have hin : HasDerivAt g (4 * dot m z) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * s * dot m z) (2 * 1 * dot m z) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (dot m z)
      have h2 : HasDerivAt (fun s : ℝ => s * s * dot z z) ((1 * 0 + 0 * 1) * dot z z) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).mul_const (dot z z)
      have h12 : HasDerivAt (fun s : ℝ => dot m m + 2 * s * dot m z + s * s * dot z z)
          (2 * 1 * dot m z + (1 * 0 + 0 * 1) * dot z z) 0 :=
        HasDerivAt.fun_add (HasDerivAt.const_add (dot m m) h1) h2
      have h3 : HasDerivAt (fun s : ℝ => 2 * (dot m m + 2 * s * dot m z + s * s * dot z z) - 1)
          (2 * (2 * 1 * dot m z + (1 * 0 + 0 * 1) * dot z z)) 0 :=
        (h12.const_mul 2).sub_const 1
      rw [hg]
      exact h3.congr_deriv (by ring)
    have hg0 : g 0 = 2 * dot m m - 1 := by
      rw [hg]
      simp
    have hout : HasDerivAt f (deriv f (2 * dot m m - 1)) (g 0) := by
      rw [hg0]
      exact hdf _ ⟨by linarith, by linarith⟩
    refine (hout.comp 0 hin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have hs : dot (m + s • z) (m + s • z) = dot m m + 2 * s * dot m z + s * s * dot z z := by
      simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Function.comp_apply, hg, hs]
  have hsum : HasDerivAt (fun s : ℝ => f (dot (m + s • z) (u 0)) + f (dot (m + s • z) (u 1)) +
      f (dot (m + s • z) (u 2)))
      (deriv f (dot m (u 0)) * dot z (u 0) + deriv f (dot m (u 1)) * dot z (u 1) +
        deriv f (dot m (u 2)) * dot z (u 2)) 0 :=
    HasDerivAt.fun_add (HasDerivAt.fun_add (hlin 0) (hlin 1)) (hlin 2)
  have H : HasDerivAt (fun s : ℝ => triangleEdges f u + 2 * (f (dot (m + s • z) (u 0)) +
      f (dot (m + s • z) (u 1)) + f (dot (m + s • z) (u 2))) +
      f (2 * dot (m + s • z) (m + s • z) - 1))
      (2 * (deriv f (dot m (u 0)) * dot z (u 0) + deriv f (dot m (u 1)) * dot z (u 1) +
        deriv f (dot m (u 2)) * dot z (u 2)) + deriv f (2 * dot m m - 1) * (4 * dot m z)) 0 :=
    HasDerivAt.fun_add (HasDerivAt.const_add (triangleEdges f u) (HasDerivAt.const_mul 2 hsum))
      hquad
  have e : (fun s : ℝ => mirrorEnergy f u (m + s • z)) = fun s : ℝ =>
      triangleEdges f u + 2 * (f (dot (m + s • z) (u 0)) + f (dot (m + s • z) (u 1)) +
        f (dot (m + s • z) (u 2))) + f (2 * dot (m + s • z) (m + s • z) - 1) := by
    funext s
    simp only [mirrorEnergy, Fin.sum_univ_three]
  rw [e]
  refine H.congr_deriv ?_
  simp only [dot_expand, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.ofNat_apply,
    Fin.sum_univ_three, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- G-14. Mirror parametrization, its energy, strict convexity on the open disk and the
derivative of the midpoint energy along the mirror plane. -/
theorem g14 : MirrorMidpointAnalysis where
  energyFormula f _ _ _ hu hm := ⟨mirror_valid hu hm, mirror_energy f hu hm⟩
  diskConvex f u n hf hu := mirror_strictConvex f u n hf hu
  middleDerivative f u n m z hf hu hm hm0 _ := mirror_middle_deriv f u n m z hf hu hm hm0

end

end FivePointMonotone.Solutions.Geometry
