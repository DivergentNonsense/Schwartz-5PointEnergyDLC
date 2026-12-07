import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Geometry.G14
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Foundation FivePointMonotone.Geometry
open Set
open scoped BigOperators Topology

noncomputable section

/-! ### Analytic consequences of `StrictAnalytic` -/

section Analytic

variable {f : ℝ → ℝ}

private theorem sa_hasDerivAt (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt f (deriv f t) t :=
  ((hf.2.1.differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private theorem sa_deriv_pos (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv f t :=
  (hf.2.2.2.2 t ht).1

private theorem sa_deriv_contDiff (hf : StrictAnalytic f) :
    ContDiffOn ℝ 2 (deriv f) (Ioo (-1 : ℝ) 1) :=
  (show ContDiffOn ℝ 3 f (Ioo (-1 : ℝ) 1) from hf.2.1).deriv_of_isOpen isOpen_Ioo (by norm_num)

private theorem sa_deriv2_contDiff (hf : StrictAnalytic f) :
    ContDiffOn ℝ 1 (deriv (deriv f)) (Ioo (-1 : ℝ) 1) :=
  (sa_deriv_contDiff hf).deriv_of_isOpen isOpen_Ioo (by norm_num)

/-- `f''` is monotone on the open interval because `f''' ≥ 0`. -/
private theorem sa_deriv2_mono (hf : StrictAnalytic f) :
    MonotoneOn (deriv (deriv f)) (Ioo (-1 : ℝ) 1) := by
  have h1 := sa_deriv2_contDiff hf
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h1.continuousOn ?_ ?_
  · rw [interior_Ioo]
    exact h1.differentiableOn (by norm_num)
  · rw [interior_Ioo]
    intro t ht
    exact (hf.2.2.2.2 t ht).2.2

/-- `s ↦ f'(y + s) + f'(y - s)` is monotone for `s ≥ 0`. -/
private theorem sa_pair_mono (hf : StrictAnalytic f) {y H : ℝ} (hlo : -1 < y - H)
    (hhi : y + H < 1) :
    MonotoneOn (fun s => deriv f (y + s) + deriv f (y - s)) (Icc 0 H) := by
  have hg := sa_deriv_contDiff hf
  have hmem : ∀ s ∈ Icc (0 : ℝ) H, y + s ∈ Ioo (-1 : ℝ) 1 ∧ y - s ∈ Ioo (-1 : ℝ) 1 :=
    fun s hs => ⟨⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩,
      ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩⟩
  have hgd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ht =>
    ((hg.differentiableOn (by norm_num) t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hderiv : ∀ s ∈ Icc (0 : ℝ) H, HasDerivAt (fun s => deriv f (y + s) + deriv f (y - s))
      (deriv (deriv f) (y + s) - deriv (deriv f) (y - s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => deriv f (y + s)) (deriv (deriv f) (y + s)) s :=
      HasDerivAt.comp_const_add y s (hgd _ (hmem s hs).1)
    have h2 : HasDerivAt (fun s => deriv f (y - s)) (-deriv (deriv f) (y - s)) s :=
      HasDerivAt.comp_const_sub y s (hgd _ (hmem s hs).2)
    exact (HasDerivAt.fun_add h1 h2).congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 H) ?_ ?_ ?_
  · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun s hs => (hderiv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    rw [(hderiv s (Ioo_subset_Icc_self hs)).deriv]
    have hm := hmem s (Ioo_subset_Icc_self hs)
    have := sa_deriv2_mono hf hm.2 hm.1 (by linarith [hs.1])
    linarith

/-- The averaged secant slope over `[y - h, y + h]` is nondecreasing in the half-width. -/
private theorem sa_halfwidth_mono (hf : StrictAnalytic f) {y h₁ h₂ : ℝ} (h₁pos : 0 < h₁)
    (h12 : h₁ < h₂) (hlo : -1 < y - h₂) (hhi : y + h₂ < 1) :
    (f (y + h₁) - f (y - h₁)) / h₁ ≤ (f (y + h₂) - f (y - h₂)) / h₂ := by
  have h₂pos : 0 < h₂ := h₁pos.trans h12
  set φ : ℝ → ℝ := fun s => f (y + s) - f (y - s) with hφ
  have hmem : ∀ s ∈ Icc (0 : ℝ) h₂, y + s ∈ Ioo (-1 : ℝ) 1 ∧ y - s ∈ Ioo (-1 : ℝ) 1 :=
    fun s hs => ⟨⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩,
      ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩⟩
  have hderiv : ∀ s ∈ Icc (0 : ℝ) h₂,
      HasDerivAt φ (deriv f (y + s) + deriv f (y - s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => f (y + s)) (deriv f (y + s)) s :=
      HasDerivAt.comp_const_add y s (sa_hasDerivAt hf (hmem s hs).1)
    have h2 : HasDerivAt (fun s => f (y - s)) (-deriv f (y - s)) s :=
      HasDerivAt.comp_const_sub y s (sa_hasDerivAt hf (hmem s hs).2)
    exact (HasDerivAt.fun_sub h1 h2).congr_deriv (by ring)
  have hconv : ConvexOn ℝ (Icc 0 h₂) φ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 h₂) ?_ ?_ ?_
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun s hs => (hderiv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      refine ((sa_pair_mono hf hlo hhi).mono Ioo_subset_Icc_self).congr fun s hs => ?_
      exact ((hderiv s (Ioo_subset_Icc_self hs)).deriv).symm
  have ht0 : 0 ≤ h₁ / h₂ := (div_pos h₁pos h₂pos).le
  have ht1 : 0 ≤ 1 - h₁ / h₂ := by
    rw [sub_nonneg, div_le_one h₂pos]
    exact h12.le
  have key := hconv.2 (left_mem_Icc.mpr h₂pos.le) (right_mem_Icc.mpr h₂pos.le) ht1 ht0
    (by ring)
  have hpt : (1 - h₁ / h₂) • (0 : ℝ) + (h₁ / h₂) • h₂ = h₁ := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ h₂pos.ne']
  rw [hpt] at key
  simp only [hφ, smul_eq_mul, add_zero, sub_zero, sub_self, mul_zero, zero_add] at key
  rw [div_le_div_iff₀ h₁pos h₂pos]
  have := mul_le_mul_of_nonneg_left key h₂pos.le
  rw [show h₂ * (h₁ / h₂ * (f (y + h₂) - f (y - h₂))) = h₁ * (f (y + h₂) - f (y - h₂)) by
    field_simp] at this
  linarith

private theorem secant_symm (g : ℝ → ℝ) (a b : ℝ) :
    (g a - g b) / (a - b) = (g b - g a) / (b - a) := by
  rw [← neg_sub (g b), ← neg_sub b, neg_div_neg_eq]

/-- The secant over `[y - h, y + h]` strictly increases with the center. -/
private theorem sa_center_strict (hf : StrictAnalytic f) {y₁ y₂ h : ℝ} (hh : 0 < h)
    (hy : y₁ < y₂) (hlo : -1 ≤ y₁ - h) (hhi : y₂ + h < 1) :
    f (y₁ + h) - f (y₁ - h) < f (y₂ + h) - f (y₂ - h) := by
  have hconv : StrictConvexOn ℝ physicalInterval f := hf.2.2.2.1
  have mem : ∀ t, -1 ≤ t → t < 1 → t ∈ physicalInterval := fun t h1 h2 => ⟨h1, h2⟩
  have s1 := hconv.secant_strict_mono (mem (y₁ - h) hlo (by linarith))
    (mem (y₁ + h) (by linarith) (by linarith)) (mem (y₂ + h) (by linarith) hhi)
    (by linarith) (by linarith) (by linarith)
  have s2 := hconv.secant_strict_mono (mem (y₂ + h) (by linarith) hhi)
    (mem (y₁ - h) hlo (by linarith)) (mem (y₂ - h) (by linarith) (by linarith))
    (by linarith) (by linarith) (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at s1
  rw [secant_symm f (y₁ - h), secant_symm f (y₂ - h),
    div_lt_div_iff₀ (by linarith) (by linarith)] at s2
  have hM : 0 < y₂ + h - (y₁ - h) := by linarith
  nlinarith

end Analytic


/-! ### The arc triple and the two-depth candidates -/

private theorem arc_dot (x y : Point) : dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dot, Fin.sum_univ_three]

private theorem arc_point (x : Point) (hx : x 2 = 0) : x = ![x 0, x 1, 0] := by
  funext k
  fin_cases k
  · rfl
  · rfl
  · exact hx

/-- Every two-depth configuration is mirror symmetric in the first coordinate. -/
private theorem depth_mirror (a b : ℝ) : MirrorSymmetric (depthConfig a b) := by
  refine ⟨![1, 0, 0], Equiv.swap 1 2, by simp [dot, Fin.sum_univ_three], fun i => ?_⟩
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [reflect, depthConfig, dot, Fin.sum_univ_three, Equiv.swap_apply_of_ne_of_ne] <;> ring

private theorem depth_candidate (f : ℝ → ℝ) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    Valid (depthConfig a b) ∧ MirrorSymmetric (depthConfig a b) ∧
      energy f (depthConfig a b) = depthEnergy f a b :=
  ⟨FivePointMonotone.Solutions.Foundation.f1.depthValid a b ha hb, depth_mirror a b,
    FivePointMonotone.Solutions.Foundation.f1.depthEnergy_eq f a b ha.le hb.le⟩

private theorem arc_plane {h : ℝ} (hs : Real.sin h ≠ 0) :
    UnitPlaneTriple (openArcTriple h 0) arcNormal := by
  have hcs := Real.cos_sq_add_sin_sq h
  refine ⟨by simp [arcNormal, dot, Fin.sum_univ_three], fun i j hij => ?_, fun i => ?_⟩
  · have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;> simp [openArcTriple] at h1 ⊢ <;>
      first
      | exact hs h1.symm
      | exact hs h1
      | exact hs (by linarith)
  · fin_cases i <;> simp [openArcTriple, arcNormal, dot, Fin.sum_univ_three] <;> nlinarith [hcs]

/-- The mirror energy of the arc triple at a point of the mirror plane. -/
private theorem arc_energy (f : ℝ → ℝ) (h a b : ℝ) :
    mirrorEnergy f (openArcTriple h 0) ![a, b, 0] =
      f (2 * Real.cos h ^ 2 - 1) + 2 * f (Real.cos h) +
        2 * (f a + f (Real.cos h * a + Real.sin h * b) + f (Real.cos h * a - Real.sin h * b)) +
        f (2 * (a ^ 2 + b ^ 2) - 1) := by
  have hcs := Real.cos_sq_add_sin_sq h
  have h12 : dot (openArcTriple h 0 1) (openArcTriple h 0 2) = 2 * Real.cos h ^ 2 - 1 := by
    simp [openArcTriple, arc_dot]
    nlinarith [hcs]
  have h20 : dot (openArcTriple h 0 2) (openArcTriple h 0 0) = Real.cos h := by
    simp [openArcTriple, arc_dot]
  have h01 : dot (openArcTriple h 0 0) (openArcTriple h 0 1) = Real.cos h := by
    simp [openArcTriple, arc_dot]
  have hx0 : dot ![a, b, 0] (openArcTriple h 0 0) = a := by
    simp [openArcTriple, arc_dot]
  have hx1 : dot ![a, b, 0] (openArcTriple h 0 1) = Real.cos h * a + Real.sin h * b := by
    simp [openArcTriple, arc_dot]
    ring
  have hx2 : dot ![a, b, 0] (openArcTriple h 0 2) = Real.cos h * a - Real.sin h * b := by
    simp [openArcTriple, arc_dot]
    ring
  have hxx : dot ![a, b, 0] ![a, b, 0] = a ^ 2 + b ^ 2 := by
    simp [arc_dot]
    ring
  have e01 : ((0 : Fin 3) + 1) = 1 := rfl
  have e02 : ((0 : Fin 3) + 2) = 2 := rfl
  have e11 : ((1 : Fin 3) + 1) = 2 := rfl
  have e12 : ((1 : Fin 3) + 2) = 0 := rfl
  have e21 : ((2 : Fin 3) + 1) = 0 := rfl
  have e22 : ((2 : Fin 3) + 2) = 1 := rfl
  simp only [mirrorEnergy, triangleEdges, triangleOpposite, Fin.sum_univ_three, e01, e02, e11,
    e12, e21, e22]
  rw [h12, h20, h01, hx0, hx1, hx2, hxx]
  ring


/-- The arc energy on the horizontal axis is a signed two-depth energy. -/
private theorem arc_axis_energy (f : ℝ → ℝ) (h r : ℝ) :
    mirrorEnergy f (openArcTriple h 0) ![-r, 0, 0] =
      2 * f (Real.cos h) + 2 * f (-r) + 4 * f (-(Real.cos h * r)) +
        f (2 * Real.cos h ^ 2 - 1) + f (2 * r ^ 2 - 1) := by
  rw [arc_energy, show Real.cos h * -r + Real.sin h * 0 = -(Real.cos h * r) by ring,
    show Real.cos h * -r - Real.sin h * 0 = -(Real.cos h * r) by ring,
    show 2 * ((-r) ^ 2 + 0 ^ 2) - 1 = 2 * r ^ 2 - 1 by ring]
  ring

/-- First-order descent from a convex left secant: `f (-t) ≤ f 0 - t σ` for `t ≤ 1/2`. -/
private theorem sa_left_secant {f : ℝ → ℝ} (hf : StrictAnalytic f) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) : t * (2 * (f 0 - f (-1 / 2))) ≤ f 0 - f (-t) := by
  have hconv : ConvexOn ℝ physicalInterval f := hf.2.2.2.1.convexOn
  have key := hconv.secant_mono (a := 0) (x := -1 / 2) (y := -t) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by linarith)
    (by linarith)
  rw [secant_symm f (-1 / 2), secant_symm f (-t), div_le_div_iff₀ (by norm_num) (by linarith)]
    at key
  nlinarith

/-- The convex chord from `-1` to `0`. -/
private theorem sa_bottom_chord {f : ℝ → ℝ} (hf : StrictAnalytic f) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) : f (-1 + δ) ≤ f (-1) + δ * (f 0 - f (-1)) := by
  have hconv : ConvexOn ℝ physicalInterval f := hf.2.2.2.1.convexOn
  have key := hconv.2 (x := -1) (y := 0) ⟨le_refl _, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (sub_nonneg.mpr hδ1) hδ0 (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - δ) * -1 + δ * 0 = -1 + δ by ring] at key
  linarith

/-- G-18. At its minimizing midpoint, a centered open-arc triple admits a mirror-symmetric
configuration of strictly lower energy. -/
theorem g18 : CenteredOpenArcDescent := by
  intro f h m hf hh0 hhπ hc3 hm hmin
  have hc0 : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhπ⟩
  have hs0 : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh0 (by linarith [Real.pi_pos])
  have hU := arc_plane hs0.ne'
  have hm2 : m 2 = 0 := by
    have := hm.1
    simpa [arcNormal, arc_dot] using this
  have hmeq := arc_point m hm2
  have hEm : mirrorEnergy f (openArcTriple h 0) m =
      mirrorEnergy f (openArcTriple h 0) ![m 0, m 1, 0] := by
    conv_lhs => rw [hmeq]
  have hdisk : ∀ a b : ℝ, a ^ 2 + b ^ 2 < 1 → (![a, b, 0] : Point) ∈ mirrorDisk arcNormal := by
    intro a b hab
    refine ⟨by simp [arcNormal, arc_dot], ?_⟩
    simp [arc_dot]
    nlinarith
  have hmm : m 0 ^ 2 + m 1 ^ 2 < 1 := by
    have := hm.2
    rw [arc_dot, hm2] at this
    nlinarith
  -- Step 1: the reflection `y ↦ -y` and strict convexity put the midpoint on the axis.
  have hm1 : m 1 = 0 := by
    by_contra hne
    have hρ : (![m 0, -m 1, 0] : Point) ∈ mirrorDisk arcNormal := hdisk _ _ (by nlinarith)
    have hEρ : mirrorEnergy f (openArcTriple h 0) ![m 0, -m 1, 0] =
        mirrorEnergy f (openArcTriple h 0) m := by
      rw [hEm, arc_energy, arc_energy,
        show Real.cos h * m 0 + Real.sin h * -m 1 = Real.cos h * m 0 - Real.sin h * m 1 by ring,
        show Real.cos h * m 0 - Real.sin h * -m 1 = Real.cos h * m 0 + Real.sin h * m 1 by ring,
        neg_sq]
      ring
    have hne' : m ≠ ![m 0, -m 1, 0] := by
      intro heq
      have := congrFun heq 1
      simp at this
      exact hne (by linarith)
    have hconv := g14.diskConvex f (openArcTriple h 0) arcNormal hf hU
    have hmid := hconv.1 hm hρ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hlt := hconv.2 hm hρ hne' (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hle := hmin _ hmid
    rw [hEρ] at hlt
    simp only [smul_eq_mul] at hlt
    linarith
  -- Step 2: the center of the disk is not a minimizer.
  have hm0 : m 0 ≠ 0 := by
    intro h0
    have hσ : 0 < f 0 - f (-1 / 2) :=
      sub_pos.mpr (hf.2.2.1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
    have hK : 0 < f 0 - f (-1) :=
      sub_pos.mpr (hf.2.2.1 ⟨le_refl _, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ,
        ε = min (1 / 2) (2 * (f 0 - f (-1 / 2)) / (2 * (f 0 - f (-1)))) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hεdef]; exact lt_min (by norm_num) (by positivity)
    have hε1 : ε ≤ 1 / 2 := by rw [hεdef]; exact min_le_left _ _
    have hεK : 2 * ε * (f 0 - f (-1)) ≤ 2 * (f 0 - f (-1 / 2)) := by
      have h2 : ε ≤ 2 * (f 0 - f (-1 / 2)) / (2 * (f 0 - f (-1))) := by
        rw [hεdef]; exact min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have hc1 : Real.cos h < 1 := by linarith
    have b1 := sa_left_secant hf hε0 hε1
    have b2 := sa_left_secant hf (mul_pos hc0 hε0) (by nlinarith)
    have b3 := sa_bottom_chord hf (δ := 2 * ε ^ 2) (by positivity) (by nlinarith)
    rw [show -1 + 2 * ε ^ 2 = 2 * ε ^ 2 - 1 by ring] at b3
    have hlow := hmin _ (hdisk (-ε) 0 (by nlinarith))
    have hE0 : mirrorEnergy f (openArcTriple h 0) m =
        mirrorEnergy f (openArcTriple h 0) ![-0, 0, 0] := by
      rw [hEm, h0, hm1, neg_zero]
    rw [hE0, arc_axis_energy, arc_axis_energy] at hlow
    rw [neg_zero, mul_zero, neg_zero, show (2 : ℝ) * 0 ^ 2 - 1 = -1 by norm_num] at hlow
    nlinarith [mul_le_mul_of_nonneg_left hεK hε0.le, mul_pos hε0 hσ,
      mul_pos (mul_pos hc0 hε0) hσ]
  -- Step 3: on the positive axis the derivative along the axis would be strictly positive.
  have hm0neg : m 0 < 0 := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · exact hneg
    exfalso
    have hmpos : 0 < dot m m := by
      rw [arc_dot, hm1, hm2]
      positivity
    have hz : dot arcNormal ![1, 0, 0] = 0 := by simp [arcNormal, arc_dot]
    have hD := g14.middleDerivative f (openArcTriple h 0) arcNormal m ![1, 0, 0] hf hU hm hmpos hz
    have hloc : IsLocalMin (fun s : ℝ => mirrorEnergy f (openArcTriple h 0) (m + s • ![1, 0, 0]))
        0 := by
      filter_upwards [Ioo_mem_nhds (show -1 - m 0 < 0 by nlinarith)
        (show (0 : ℝ) < 1 - m 0 by nlinarith)] with s hs
      simp only [zero_smul, add_zero]
      apply hmin
      have hline : m + s • ![1, 0, 0] = ![m 0 + s, 0, 0] := by
        funext k
        fin_cases k <;> simp [hm1, hm2]
      rw [hline]
      exact hdisk _ _ (by nlinarith [hs.1, hs.2])
    have h0 := hloc.hasDerivAt_eq_zero hD
    have hd0 : dot m (openArcTriple h 0 0) = m 0 := by simp [openArcTriple, arc_dot, hm1, hm2]
    have hd1 : dot m (openArcTriple h 0 1) = Real.cos h * m 0 := by
      simp [openArcTriple, arc_dot, hm1, hm2]
      ring
    have hd2 : dot m (openArcTriple h 0 2) = Real.cos h * m 0 := by
      simp [openArcTriple, arc_dot, hm1, hm2]
      ring
    have hdm : dot m m = m 0 ^ 2 := by
      rw [arc_dot, hm1, hm2]
      ring
    simp only [Fin.sum_univ_three, hd0, hd1, hd2, hdm] at h0
    have hm01 : m 0 < 1 := by nlinarith
    have p1 := sa_deriv_pos hf (show 2 * m 0 ^ 2 - 1 ∈ Ioo (-1 : ℝ) 1 by
      constructor <;> nlinarith)
    have p2 := sa_deriv_pos hf (show m 0 ∈ Ioo (-1 : ℝ) 1 by constructor <;> linarith)
    have p3 := sa_deriv_pos hf (show Real.cos h * m 0 ∈ Ioo (-1 : ℝ) 1 by
      constructor <;> nlinarith)
    simp [arc_dot, openArcTriple] at h0
    simp only [Matrix.vecHead, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.ofNat_apply] at h0
    have q1 : 0 < deriv f (2 * m 0 ^ 2 - 1) * (4 * m 0) := mul_pos p1 (by linarith)
    have q3 : 0 < deriv f (Real.cos h * m 0) * Real.cos h := mul_pos p3 hc0
    linarith
  -- Step 4: compare with an explicit two-depth configuration.
  obtain ⟨r, hr⟩ : ∃ r, r = -m 0 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by nlinarith
  have hEr : mirrorEnergy f (openArcTriple h 0) m =
      2 * f (Real.cos h) + 2 * f (-r) + 4 * f (-(Real.cos h * r)) +
        f (2 * Real.cos h ^ 2 - 1) + f (2 * r ^ 2 - 1) := by
    rw [hEm, hm1, show m 0 = -r by linarith, arc_axis_energy]
  rw [hEr]
  clear hEr hEm hmeq hdisk hmin hm hU hmm hm0 hm0neg hr hm1 hm2
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos h := ⟨_, rfl⟩
  rw [← hc]
  rw [← hc] at hc0 hc3
  have hc1 : c < 1 := by linarith
  have hcsq : c ^ 2 < 1 := by nlinarith
  have hcr0 : 0 < c * r := mul_pos hc0 hr0
  have hcr1 : c * r < 1 := by
    calc c * r < 1 * 1 := mul_lt_mul'' hc1 hr1 hc0.le hr0.le
      _ = 1 := one_mul 1
  have hrsq : r ^ 2 < 1 := by nlinarith
  rcases le_or_gt r (1 / 2) with hr2 | hr2
  · -- Pull the first pair up to the equator.
    obtain ⟨hv, hsym, henergy⟩ := depth_candidate f (a := 0) (b := r) (by simp)
      (by rw [abs_lt]; constructor <;> linarith)
    refine ⟨depthConfig 0 r, hv, hsym, ?_⟩
    have hD0 : depthEnergy f 0 r = 2 * f 0 + 2 * f (-r) + 4 * f 0 + f (-1) + f (2 * r ^ 2 - 1) := by
      unfold depthEnergy
      norm_num
    rw [henergy, hD0]
    have hconv : ConvexOn ℝ physicalInterval f := hf.2.2.2.1.convexOn
    have hd := sa_hasDerivAt hf (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
    have t1 := hconv.le_slope_of_hasDerivAt (x := 0) (y := c) ⟨by norm_num, by norm_num⟩
      ⟨by linarith, hc1⟩ hc0 hd
    have t2 := hconv.slope_le_of_hasDerivAt (x := -(c * r)) (y := 0) ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by linarith) hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at t1
    rw [slope_def_field, div_le_iff₀ (by linarith)] at t2
    have hend : f (-1) < f (2 * c ^ 2 - 1) :=
      hf.2.2.1 ⟨le_refl _, by norm_num⟩ ⟨by nlinarith, by linarith⟩ (by nlinarith)
    have hdpos := sa_deriv_pos hf (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
    have hgain : 0 ≤ c * deriv f 0 * (1 - 2 * r) :=
      mul_nonneg (mul_nonneg hc0.le hdpos.le) (by linarith)
    linarith
  · -- Exchange the depths: the two averaged-slope comparisons.
    obtain ⟨hv, hsym, henergy⟩ := depth_candidate f (a := c) (b := 1 - r)
      (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    refine ⟨depthConfig c (1 - r), hv, hsym, ?_⟩
    rw [henergy]
    simp only [depthEnergy]
    have hv0 : 0 < r - 1 / 2 := by linarith
    have hsq1 : 0 < (1 - r) ^ 2 := by positivity
    have hsq2 : 0 < (r - 1 / 2) ^ 2 := by positivity
    have hrr : 0 < r * (1 - r) := mul_pos hr0 (by linarith)
    have i1 := sa_halfwidth_mono hf (y := 0) (h₁ := c / 2) (h₂ := c) (by positivity)
      (by linarith) (by linarith) (by linarith)
    have i2 := sa_center_strict hf (y₁ := c * (1 / 2 - r)) (y₂ := 0) (h := c / 2) (by positivity)
      (mul_neg_of_pos_of_neg hc0 (by linarith))
      (by rw [show c * (1 / 2 - r) - c / 2 = -(c * r) by ring]; linarith) (by linarith)
    have i3 := sa_halfwidth_mono hf (y := 2 * r ^ 2 - 2 * r) (h₁ := r - 1 / 2)
      (h₂ := 2 * r - 1) hv0 (by linarith) (by linarith) (by linarith)
    have i4 := sa_center_strict hf (y₁ := -1 / 2) (y₂ := 2 * r ^ 2 - 2 * r) (h := r - 1 / 2)
      hv0 (by linarith) (by linarith) (by linarith)
    rw [show (0 : ℝ) + c / 2 = c / 2 by ring, show (0 : ℝ) - c / 2 = -(c / 2) by ring,
      show (0 : ℝ) + c = c by ring, show (0 : ℝ) - c = -c by ring,
      div_le_div_iff₀ (by positivity) hc0] at i1
    rw [show c * (1 / 2 - r) + c / 2 = c * (1 - r) by ring,
      show c * (1 / 2 - r) - c / 2 = -(c * r) by ring,
      show (0 : ℝ) + c / 2 = c / 2 by ring, show (0 : ℝ) - c / 2 = -(c / 2) by ring] at i2
    rw [show 2 * r ^ 2 - 2 * r + (2 * r - 1) = 2 * r ^ 2 - 1 by ring,
      show 2 * r ^ 2 - 2 * r - (2 * r - 1) = 2 * (1 - r) ^ 2 - 1 by ring,
      div_le_div_iff₀ hv0 (by linarith)] at i3
    rw [show -1 / 2 + (r - 1 / 2) = -(1 - r) by ring, show -1 / 2 - (r - 1 / 2) = -r by ring] at i4
    have j1 : 2 * (f (c / 2) - f (-(c / 2))) ≤ f c - f (-c) := by
      have : 2 * (f (c / 2) - f (-(c / 2))) * c ≤ (f c - f (-c)) * c := by linarith
      exact le_of_mul_le_mul_right this hc0
    have j3 : 2 * (f (2 * r ^ 2 - 2 * r + (r - 1 / 2)) - f (2 * r ^ 2 - 2 * r - (r - 1 / 2))) ≤
        f (2 * r ^ 2 - 1) - f (2 * (1 - r) ^ 2 - 1) := by
      have : 2 * (f (2 * r ^ 2 - 2 * r + (r - 1 / 2)) - f (2 * r ^ 2 - 2 * r - (r - 1 / 2))) *
          (r - 1 / 2) ≤ (f (2 * r ^ 2 - 1) - f (2 * (1 - r) ^ 2 - 1)) * (r - 1 / 2) := by
        linarith
      exact le_of_mul_le_mul_right this hv0
    linarith

end

end FivePointMonotone.Solutions.Geometry
