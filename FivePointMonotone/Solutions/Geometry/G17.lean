import FivePointMonotone.Solutions.Geometry.G3
import FivePointMonotone.Solutions.Geometry.G15
import FivePointMonotone.Solutions.Geometry.G16
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Foundation FivePointMonotone.Geometry
open Set Filter
open scoped BigOperators Topology

noncomputable section

/-! ### Roots of monic cubics -/


/-- Two monic cubics with the same values have the same roots with multiplicity. -/
private theorem g17_roots_eq {a b : Fin 3 → ℝ} (h : ∀ z, ∏ i, (z - a i) = ∏ i, (z - b i)) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hev : ∀ (c : Fin 3 → ℝ) (z : ℝ),
      ((Multiset.map c Finset.univ.val).map fun x => Polynomial.X - Polynomial.C x).prod.eval z =
        ∏ i, (z - c i) := by
    intro c z
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp [Finset.prod_eq_multiset_prod]
  have hp : ((Multiset.map a Finset.univ.val).map fun x => Polynomial.X - Polynomial.C x).prod =
      ((Multiset.map b Finset.univ.val).map fun x => Polynomial.X - Polynomial.C x).prod :=
    Polynomial.funext fun z => by rw [hev a z, hev b z, h z]
  have := congrArg Polynomial.roots hp
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

private theorem g17_roots_sum {a b : Fin 3 → ℝ} (h : ∀ z, ∏ i, (z - a i) = ∏ i, (z - b i))
    (F : ℝ → ℝ) : ∑ i, F (a i) = ∑ i, F (b i) := by
  have hs := g17_roots_eq h
  have e : ∀ c : Fin 3 → ℝ, ∑ i, F (c i) = ((Multiset.map c Finset.univ.val).map F).sum := by
    intro c
    rw [Multiset.map_map]
    rfl
  rw [e a, e b, hs]

/-- Vieta's formulas for the barycentric cubic `Q(z; v)`. -/
private theorem g17_vieta {C v : ℝ} {r : Fin 3 → ℝ} (h : ∀ z, cubicQ C v z = ∏ i, (z - r i)) :
    r 0 + r 1 + r 2 = 1 ∧ r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 1 / 4 + C * v ∧
      r 0 * r 1 * r 2 = v := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  simp only [cubicQ, Fin.prod_univ_three] at h0 h1 h2
  exact ⟨by linear_combination (1 / 2) * h1 + (1 / 2) * h2 - h0,
    by linear_combination (1 / 2) * h2 - (1 / 2) * h1, by linear_combination h0⟩

/-! ### The endpoints of the parameter interval -/

private theorem g17_lower_eq {d : ℝ} (hd1 : d < 1) :
    lowerProduct d = (1 - d) / (3 - d) ^ 3 := by
  have h3 : (3 - d) ≠ 0 := by linarith
  have h1 : 1 - d ≠ 0 := by linarith
  have hden : 1 - (9 - d ^ 2) / 4 * (1 / (3 - d)) = (1 - d) / 4 := by
    field_simp
    ring
  unfold lowerProduct phi
  rw [hden]
  field_simp
  ring

private theorem g17_upper_eq {d : ℝ} (hd0 : 0 < d) :
    upperProduct d = (1 + d) / (3 + d) ^ 3 := by
  have h3 : (3 + d) ≠ 0 := by linarith
  have h1 : 1 + d ≠ 0 := by linarith
  have hden : 1 - (9 - d ^ 2) / 4 * (1 / (3 + d)) = (1 + d) / 4 := by
    field_simp
    ring
  unfold upperProduct phi
  rw [hden]
  field_simp
  ring

private theorem g17_lower_pos {d : ℝ} (hd1 : d < 1) : 0 < lowerProduct d := by
  rw [g17_lower_eq hd1]
  have : 0 < 3 - d := by linarith
  have : 0 < 1 - d := by linarith
  positivity

private theorem g17_lower_lt_upper {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    lowerProduct d < upperProduct d := by
  have h3m : 0 < 3 - d := by linarith
  have h3p : 0 < 3 + d := by linarith
  rw [g17_lower_eq hd1, g17_upper_eq hd0, div_lt_div_iff₀ (pow_pos h3m 3) (pow_pos h3p 3)]
  nlinarith [pow_pos hd0 3]

/-! ### Gram data of triples -/

private theorem g17_dot_comm (x y : Point) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem g17_opp (u : Triple) :
    triangleOpposite u 0 = dot (u 1) (u 2) ∧ triangleOpposite u 1 = dot (u 2) (u 0) ∧
      triangleOpposite u 2 = dot (u 0) (u 1) :=
  ⟨rfl, rfl, rfl⟩

private theorem g17_length_sq (u : Triple) (hu : ∀ i, dot (u i) (u i) = 1) :
    triangleLength u ^ 2 = 3 + 2 * triangleSigma u := by
  have hnn : 0 ≤ dot (∑ i, u i) (∑ i, u i) := by
    unfold dot
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hexp : dot (∑ i, u i) (∑ i, u i) =
      dot (u 0) (u 0) + dot (u 1) (u 1) + dot (u 2) (u 2) + 2 * triangleSigma u := by
    obtain ⟨o0, o1, o2⟩ := g17_opp u
    simp only [triangleSigma, Fin.sum_univ_three, o0, o1, o2]
    simp only [dot, Fin.sum_univ_three, Pi.add_apply]
    ring
  unfold triangleLength
  rw [Real.sq_sqrt hnn, hexp, hu 0, hu 1, hu 2]
  ring


/-! ### Analytic consequences of `StrictAnalytic` -/

section Analytic

variable {f : ℝ → ℝ}

private theorem g17_hasDerivAt (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt f (deriv f t) t :=
  ((hf.2.1.differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private theorem g17_deriv_contDiff (hf : StrictAnalytic f) :
    ContDiffOn ℝ 2 (deriv f) (Ioo (-1 : ℝ) 1) :=
  (show ContDiffOn ℝ 3 f (Ioo (-1 : ℝ) 1) from hf.2.1).deriv_of_isOpen isOpen_Ioo (by norm_num)

private theorem g17_deriv2_contDiff (hf : StrictAnalytic f) :
    ContDiffOn ℝ 1 (deriv (deriv f)) (Ioo (-1 : ℝ) 1) :=
  (g17_deriv_contDiff hf).deriv_of_isOpen isOpen_Ioo (by norm_num)

private theorem g17_deriv2_mono (hf : StrictAnalytic f) :
    MonotoneOn (deriv (deriv f)) (Ioo (-1 : ℝ) 1) := by
  have h1 := g17_deriv2_contDiff hf
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h1.continuousOn ?_ ?_
  · rw [interior_Ioo]
    exact h1.differentiableOn (by norm_num)
  · rw [interior_Ioo]
    intro t ht
    exact (hf.2.2.2.2 t ht).2.2

private theorem g17_deriv_strictMono (hf : StrictAnalytic f) :
    StrictMonoOn (deriv f) (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (g17_deriv_contDiff hf).continuousOn ?_
  rw [interior_Ioo]
  intro t ht
  exact (hf.2.2.2.2 t ht).2.1

private theorem g17_deriv_pos (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv f t :=
  (hf.2.2.2.2 t ht).1

private theorem g17_deriv2_pos (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv (deriv f) t :=
  (hf.2.2.2.2 t ht).2.1

private theorem g17_deriv_hasDerivAt (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  (((g17_deriv_contDiff hf).differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt

/-- `f' = g` is convex on `(-1, 1)` because `g' = f''` is monotone. -/
private theorem g17_deriv_convex (hf : StrictAnalytic f) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv f) := by
  have h1 := g17_deriv_contDiff hf
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo _ _) h1.continuousOn ?_ ?_
  · rw [interior_Ioo]
    exact h1.differentiableOn (by norm_num)
  · rw [interior_Ioo]
    exact g17_deriv2_mono hf

/-- Tangent-line inequality for a convex function. -/
private theorem g17_tangent {φ : ℝ → ℝ} {S : Set ℝ} (hc : ConvexOn ℝ S φ) {x t φ' : ℝ}
    (hx : x ∈ S) (ht : t ∈ S) (hd : HasDerivAt φ φ' x) : φ x + φ' * (t - x) ≤ φ t := by
  rcases lt_trichotomy x t with h | h | h
  · have := hc.le_slope_of_hasDerivAt hx ht h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h
    simp
  · have := hc.slope_le_of_hasDerivAt ht hx h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-! ### The inverse of `g = f'` on `(-1, 1)` -/

/-- The inverse of `f'` on the open physical interval. -/
private def g17Inv (f : ℝ → ℝ) (s : ℝ) : ℝ := Function.invFunOn (deriv f) (Ioo (-1 : ℝ) 1) s

private theorem g17Inv_left (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    g17Inv f (deriv f t) = t := by
  have h : ∃ x ∈ Ioo (-1 : ℝ) 1, deriv f x = deriv f t := ⟨t, ht, rfl⟩
  exact (g17_deriv_strictMono hf).injOn (Function.invFunOn_mem h) ht (Function.invFunOn_eq h)

/-- Near `f'(t)`, the inverse stays close to `t` and is a right inverse. -/
private theorem g17Inv_local (hf : StrictAnalytic f) {t ε : ℝ} (hε : 0 < ε) (h1 : -1 < t - ε)
    (h2 : t + ε < 1) :
    ∀ s ∈ Ioo (deriv f (t - ε)) (deriv f (t + ε)),
      g17Inv f s ∈ Ioo (t - ε) (t + ε) ∧ deriv f (g17Inv f s) = s := by
  intro s hs
  have hcont : ContinuousOn (deriv f) (Icc (t - ε) (t + ε)) :=
    (g17_deriv_contDiff hf).continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨t', ht', rfl⟩ := intermediate_value_Ioo (by linarith) hcont hs
  have ht'I : t' ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  rw [g17Inv_left hf ht'I]
  exact ⟨ht', rfl⟩

private theorem g17Inv_hasDerivAt (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (g17Inv f) (deriv (deriv f) t)⁻¹ (deriv f t) := by
  have hmono := g17_deriv_strictMono hf
  -- a neighbourhood on which the inverse is controlled
  have key : ∀ ε, 0 < ε → ε ≤ (t + 1) / 2 → ε ≤ (1 - t) / 2 →
      ∀ᶠ s in 𝓝 (deriv f t), g17Inv f s ∈ Ioo (t - ε) (t + ε) ∧ deriv f (g17Inv f s) = s := by
    intro ε hε e1 e2
    have hlo : -1 < t - ε := by linarith [ht.1]
    have hhi : t + ε < 1 := by linarith [ht.2]
    have hg1 : deriv f (t - ε) < deriv f t := hmono ⟨hlo, by linarith⟩ ht (by linarith)
    have hg2 : deriv f t < deriv f (t + ε) := hmono ht ⟨by linarith, hhi⟩ (by linarith)
    filter_upwards [Ioo_mem_nhds hg1 hg2] with s hs
    exact g17Inv_local hf hε hlo hhi s hs
  have hδ : 0 < min ((t + 1) / 2) ((1 - t) / 2) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hcont : ContinuousAt (g17Inv f) (deriv f t) := by
    rw [ContinuousAt, g17Inv_left hf ht, Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < min ε (min ((t + 1) / 2) ((1 - t) / 2)) := lt_min hε hδ
    filter_upwards [key _ hε' ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))] with s hs
    have := min_le_left ε (min ((t + 1) / 2) ((1 - t) / 2))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1.1, hs.1.2]
  refine HasDerivAt.of_local_left_inverse (f := deriv f) hcont ?_ (g17_deriv2_pos hf ht).ne' ?_
  · rw [g17Inv_left hf ht]
    exact g17_deriv_hasDerivAt hf ht
  · filter_upwards [key _ hδ (min_le_left _ _) (min_le_right _ _)] with s hs
    exact hs.2

/-! ### Support-line constants -/

/-- The point where `f' = η + τ l`. -/
private def g17Y (f : ℝ → ℝ) (η τ l : ℝ) : ℝ := g17Inv f (η + τ * l)

/-- The support-line constant `H(l) = f(y) - (η + τ l) y`. -/
private def g17H (f : ℝ → ℝ) (η τ l : ℝ) : ℝ :=
  f (g17Y f η τ l) - (η + τ * l) * g17Y f η τ l

private theorem g17_comp {g h : ℝ → ℝ} {g' h' x : ℝ} (hg : HasDerivAt g g' (h x))
    (hh : HasDerivAt h h' x) : HasDerivAt (fun y => g (h y)) (g' * h') x :=
  hg.comp x hh

private theorem g17Y_eq (hf : StrictAnalytic f) {η τ l t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hw : η + τ * l = deriv f t) : g17Y f η τ l = t := by
  unfold g17Y
  rw [hw]
  exact g17Inv_left hf ht

private theorem g17Y_hasDerivAt (hf : StrictAnalytic f) {η τ l t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hw : η + τ * l = deriv f t) :
    HasDerivAt (g17Y f η τ) ((deriv (deriv f) t)⁻¹ * τ) l := by
  have hinv := g17Inv_hasDerivAt hf ht
  rw [← hw] at hinv
  have haff : HasDerivAt (fun l : ℝ => η + τ * l) τ l := by
    simpa using ((hasDerivAt_id l).const_mul τ).const_add η
  exact g17_comp (h := fun l : ℝ => η + τ * l) hinv haff

/-- `H' = -τ y`. -/
private theorem g17H_hasDerivAt (hf : StrictAnalytic f) {η τ l t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hw : η + τ * l = deriv f t) : HasDerivAt (g17H f η τ) (-τ * t) l := by
  have hY := g17Y_hasDerivAt hf ht hw
  have hY0 := g17Y_eq hf ht hw
  have hfd : HasDerivAt f (deriv f t) (g17Y f η τ l) := by
    rw [hY0]
    exact g17_hasDerivAt hf ht
  have h1 := g17_comp (h := g17Y f η τ) hfd hY
  have haff : HasDerivAt (fun l : ℝ => η + τ * l) τ l := by
    simpa using ((hasDerivAt_id l).const_mul τ).const_add η
  have h2 := haff.mul hY
  have h3 := h1.sub h2
  refine h3.congr_deriv ?_
  rw [hY0, ← hw]
  ring

/-- Support line: `f(s) ≥ (η + τ l) s + H(l)` on the physical interval. -/
private theorem g17_support (hf : StrictAnalytic f) {η τ l t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hw : η + τ * l = deriv f t) {s : ℝ} (hs : s ∈ Ico (-1 : ℝ) 1) :
    (η + τ * l) * s + g17H f η τ l ≤ f s := by
  have hY0 := g17Y_eq hf ht hw
  have hc : ConvexOn ℝ (Ico (-1 : ℝ) 1) f := hf.2.2.2.1.convexOn
  have := g17_tangent hc ⟨ht.1.le, ht.2⟩ hs (g17_hasDerivAt hf ht)
  unfold g17H
  rw [hY0, hw]
  linarith

/-! ### The optimal depth (C06) -/

private theorem g17_K_strictMono (hf : StrictAnalytic f) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    StrictMonoOn (fun a => midpointEquation f a b) (Ioo 0 (1 / 2)) := by
  intro a₁ ha₁ a₂ ha₂ h12
  obtain ⟨h10, h11⟩ := ha₁
  obtain ⟨h20, h21⟩ := ha₂
  have hmono := g17_deriv_strictMono hf
  have e1 : deriv f (-a₂) < deriv f (-a₁) :=
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have e2 : deriv f (a₁ * b) < deriv f (a₂ * b) :=
    hmono ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  have hc1 : 2 * a₁ ^ 2 - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hc2 : 2 * a₂ ^ 2 - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have e3 : deriv f (2 * a₁ ^ 2 - 1) ≤ deriv f (2 * a₂ ^ 2 - 1) :=
    hmono.monotoneOn hc1 hc2 (by nlinarith)
  have p3 : 0 < deriv f (2 * a₁ ^ 2 - 1) := g17_deriv_pos hf hc1
  have q1 := mul_pos hb0 (sub_pos.2 e2)
  have q2 := mul_nonneg (sub_pos.2 h12).le p3.le
  have q3 := mul_nonneg h20.le (sub_nonneg.2 e3)
  simp only [midpointEquation]
  nlinarith

private theorem g17_K_half (b : ℝ) :
    midpointEquation f (1 / 2) b = 2 * b * deriv f (1 / 2 * b) := by
  have : (2 : ℝ) * (1 / 2) ^ 2 - 1 = -(1 / 2) := by norm_num
  simp only [midpointEquation, this]
  ring

private theorem g17_K_neg (hf : StrictAnalytic f) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    ∃ a₀, 0 < a₀ ∧ a₀ < 1 / 2 ∧ midpointEquation f a₀ b < 0 := by
  have hgc : ContinuousAt (deriv f) 0 :=
    (g17_deriv_hasDerivAt hf (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)).continuousAt
  let h : ℝ → ℝ := fun a => -deriv f (-a) + 2 * b * deriv f (a * b) + 2 * a * deriv f (-(1 / 2))
  have hcont : ContinuousAt h 0 := by
    have c1 : ContinuousAt (fun a : ℝ => deriv f (-a)) 0 := by
      refine ContinuousAt.comp (g := deriv f) (f := fun a : ℝ => -a) ?_ (by fun_prop)
      simpa using hgc
    have c2 : ContinuousAt (fun a : ℝ => deriv f (a * b)) 0 := by
      refine ContinuousAt.comp (g := deriv f) (f := fun a : ℝ => a * b) ?_ (by fun_prop)
      simpa using hgc
    exact (c1.neg.add (c2.const_mul _)).add ((continuousAt_id.const_mul 2).mul continuousAt_const)
  have h0 : h 0 < 0 := by
    have := g17_deriv_pos hf (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    simp only [h, neg_zero, zero_mul, mul_zero, add_zero]
    nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds h0))
  have ha0 : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have ha1 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have ha2 : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
  refine ⟨min (ε / 2) (1 / 4), ha0, by linarith, ?_⟩
  have hh : h (min (ε / 2) (1 / 4)) < 0 := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
    linarith
  set a₀ := min (ε / 2) (1 / 4)
  have hc : 2 * a₀ ^ 2 - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hle : deriv f (2 * a₀ ^ 2 - 1) ≤ deriv f (-(1 / 2)) :=
    (g17_deriv_strictMono hf).monotoneOn hc (by norm_num) (by nlinarith)
  have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 2 * a₀)
  simp only [midpointEquation]
  simp only [h] at hh
  linarith

/-- C06: the depth equation of the reference has a unique root in `(0, 1/2)`. -/
private theorem g17_optimalDepth (hf : StrictAnalytic f) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    ∃! a : ℝ, 0 < a ∧ a < 1 / 2 ∧ midpointEquation f a b = 0 := by
  obtain ⟨a₀, ha₀, ha₀1, hK0⟩ := g17_K_neg hf hb0 hb1
  have hK1 : 0 < midpointEquation f (1 / 2) b := by
    rw [g17_K_half]
    have := g17_deriv_pos hf (show 1 / 2 * b ∈ Ioo (-1 : ℝ) 1 from ⟨by nlinarith, by nlinarith⟩)
    positivity
  have hg : ContinuousOn (deriv f) (Ioo (-1 : ℝ) 1) := (g17_deriv_contDiff hf).continuousOn
  have hcont : ContinuousOn (fun a => midpointEquation f a b) (Icc a₀ (1 / 2)) := by
    unfold midpointEquation
    refine ((ContinuousOn.neg ?_).add (continuousOn_const.mul ?_)).add
      (ContinuousOn.mul (continuousOn_const.mul continuousOn_id) ?_)
    · exact hg.comp continuousOn_neg fun a ha => ⟨by linarith [ha.2], by linarith [ha.1]⟩
    · exact hg.comp (continuousOn_id.mul continuousOn_const)
        fun a ha => ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
    · exact hg.comp ((continuousOn_const.mul (continuousOn_id.pow 2)).sub continuousOn_const)
        fun a ha => ⟨by nlinarith [ha.1],
          by nlinarith [mul_le_mul_of_nonneg_left ha.2 (show (0 : ℝ) ≤ a by linarith [ha.1])]⟩
  obtain ⟨a, ha, hKa⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hK0, hK1⟩
  refine ⟨a, ⟨by linarith [ha.1], ha.2, hKa⟩, fun a' h' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h'
  exact (g17_K_strictMono hf hb0 hb1).injOn ⟨h1, h2⟩ ⟨by linarith [ha.1], ha.2⟩
    (h3.trans hKa.symm)

end Analytic

/-! ### The lower bound for the seven mirror-pair edges (C07) -/

private theorem g17_CS (x y : Point) : dot x y ^ 2 ≤ dot x x * dot y y := by
  simp only [dot, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private theorem g17_dot_self_nonneg (x : Point) : 0 ≤ dot x x := by
  unfold dot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- Elementary facts about the reference parameters. -/
private theorem g17_ab_facts {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (hb0 : 0 < b)
    (hb1 : b < 1 / 2) :
    a * b < 3 * a * b / (2 - b) ∧ 3 * a * b / (2 - b) < 1 / 2 ∧ -a < a * b ∧
      -a ∈ Ioo (-1 : ℝ) 1 ∧ a * b ∈ Ioo (-1 : ℝ) 1 ∧ 2 * a ^ 2 - 1 ∈ Ioo (-1 : ℝ) 1 ∧
      (3 * a * b / (2 - b) - a * b) / (a * b - -a) = b / (2 - b) := by
  have hab : 0 < a * b := mul_pos ha0 hb0
  have h2b : 0 < 2 - b := by linarith
  refine ⟨?_, ?_, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, ?_⟩
  · rw [lt_div_iff₀ h2b]
    nlinarith
  · rw [div_lt_iff₀ h2b]
    nlinarith [mul_lt_mul_of_pos_right ha1 hb0]
  · have h1 : a * b - -a ≠ 0 := by nlinarith
    have h2 : (2 - b) ≠ 0 := h2b.ne'
    have h3 : (1 + b) ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]
    field_simp
    ring

/-- Elementary facts about the reference weights `β = b/(1+b)`, `γ = 1/(2(1+b))`,
`Λ = (1-b)/(2-b)`. -/
private theorem g17_weight_facts {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    b / (1 + b) = 2 * b * (1 / (2 * (1 + b))) ∧ 0 < b / (1 + b) ∧
      b / (1 + b) < 1 / (2 * (1 + b)) ∧
      (1 - b) / (2 - b) - 1 / (2 * (1 + b)) =
        b / (2 - b) * (1 / (2 * (1 + b)) - b / (1 + b)) ∧
      1 / (2 * (1 + b)) ≤ (1 - b) / (2 - b) ∧
      (2 - b) * (1 + b) * ((1 - b) / (2 - b)) = 1 - b ^ 2 := by
  have h1 : (1 + b) ≠ 0 := by linarith
  have h2 : (2 - b) ≠ 0 := by linarith
  have hγβ : 1 / (2 * (1 + b)) - b / (1 + b) = (1 - 2 * b) / (2 * (1 + b)) := by
    field_simp
  have hpos : 0 < (1 - 2 * b) / (2 * (1 + b)) := div_pos (by linarith) (by positivity)
  have hΛγ : (1 - b) / (2 - b) - 1 / (2 * (1 + b)) =
      b / (2 - b) * (1 / (2 * (1 + b)) - b / (1 + b)) := by
    rw [hγβ]
    field_simp
    ring
  refine ⟨by field_simp, by positivity, by linarith, hΛγ, ?_, by field_simp; ring⟩
  have : 0 ≤ b / (2 - b) * (1 / (2 * (1 + b)) - b / (1 + b)) :=
    mul_nonneg (div_nonneg hb0.le (by linarith)) (by linarith)
  linarith

private theorem g17_lowerBound (h15 : CenteredTriangleBranches) {f : ℝ → ℝ} {u : Triple}
    {n m : Point} {a b : ℝ} (hf : StrictAnalytic f) (hu : UnitPlaneTriple u n)
    (hpos : PosCentered u) (hm : m ∈ mirrorDisk n) (hd0 : 0 < triangleLength u)
    (hb : b = (1 - triangleLength u) / 2) (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hK : midpointEquation f a b = 0) :
    mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) ≤ mirrorPairEnergy f u m := by
  obtain ⟨lam, hbary, hlpos⟩ := hpos
  have hunit : ∀ i, dot (u i) (u i) = 1 := fun i => (hu.2.2 i).1
  have hid := g3.cubicIdentities u n lam hu hbary hlpos
  dsimp only at hid
  obtain ⟨-, -, hd1, -, hQ, -, -⟩ := hid
  have hdsq := g17_length_sq u hunit
  have hv₀mem := h15.productRange u n lam hu hbary hlpos hd0
  have hSS : dot (∑ i, u i) (∑ i, u i) = triangleLength u ^ 2 := by
    unfold triangleLength
    rw [Real.sq_sqrt (g17_dot_self_nonneg _)]
  -- make the length an opaque variable
  obtain ⟨d, hd_def⟩ : ∃ d, triangleLength u = d := ⟨_, rfl⟩
  rw [hd_def] at hd0 hd1 hdsq hv₀mem hb hSS
  obtain ⟨B⟩ := h15.branches d hd0 hd1
  obtain ⟨C, hC_def⟩ : ∃ C, (9 - d ^ 2) / 4 = C := ⟨_, rfl⟩
  have hC : C = (3 - triangleSigma u) / 2 := by rw [← hC_def, hdsq]; ring
  obtain ⟨lo, hlo_def⟩ : ∃ lo, lowerProduct d = lo := ⟨_, rfl⟩
  obtain ⟨up, hup_def⟩ : ∃ up, upperProduct d = up := ⟨_, rfl⟩
  have hlo : 0 < lo := by rw [← hlo_def]; exact g17_lower_pos hd1
  have hlu : lo < up := by rw [← hlo_def, ← hup_def]; exact g17_lower_lt_upper hd0 hd1
  rw [hlo_def, hup_def] at hv₀mem
  have hfacB : ∀ v ∈ Icc lo up, ∀ z, cubicQ C v z = ∏ i, (z - B.root i v) := by
    rw [← hlo_def, ← hup_def, ← hC_def]
    exact B.factorization
  have hcontB : ∀ i, ContinuousOn (B.root i) (Icc lo up) := by
    rw [← hlo_def, ← hup_def]
    exact B.continuous
  have hdiffB : ∀ i, DifferentiableOn ℝ (B.root i) (Ioo lo up) := by
    rw [← hlo_def, ← hup_def]
    exact B.differentiable
  have hordB : ∀ v ∈ Ioo lo up, StrictMono (fun i => B.root i v) := by
    rw [← hlo_def, ← hup_def]
    exact B.ordered
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb1 : b < 1 / 2 := by rw [hb]; linarith
  have hdb : d = 1 - 2 * b := by rw [hb]; ring
  have hCb : C = (2 - b) * (1 + b) := by rw [← hC_def, hdb]; ring
  -- reference weights
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, b / (1 + b) = β := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, 1 / (2 * (1 + b)) = γ := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (1 - b) / (2 - b) = Λ := ⟨_, rfl⟩
  have hrootB : ∀ v ∈ Icc lo up, ∀ i, β ≤ B.root i v ∧ B.root i v ≤ Λ := by
    rw [← hβ, ← hΛ, ← hlo_def, ← hup_def, hb]
    exact B.rootBounds
  obtain ⟨hr0, hr1, hr2⟩ : B.root 0 lo = β ∧ B.root 1 lo = γ ∧ B.root 2 lo = γ := by
    rw [← hβ, ← hγ, ← hlo_def, hb]
    exact B.lowerValues
  obtain ⟨hβ2, hβ0, hβγ, hΛγ, hγΛ, hCΛ⟩ := g17_weight_facts hb0 hb1
  rw [hβ, hγ] at hβ2 hβγ
  rw [hβ] at hβ0
  rw [hΛ, hγ, hβ] at hΛγ
  rw [hγ, hΛ] at hγΛ
  rw [hΛ, ← hCb] at hCΛ
  have hCpos : 0 < C := by rw [hCb]; nlinarith
  -- values of `g = f'` at the reference inner products
  obtain ⟨hys1, hys2, haab, hmA, hmB, hmC, hk⟩ := g17_ab_facts ha0 ha1 hb0 hb1
  obtain ⟨ys, hys⟩ : ∃ ys : ℝ, 3 * a * b / (2 - b) = ys := ⟨_, rfl⟩
  rw [hys] at hys1 hys2 hk
  have hmS : ys ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hmB.1], by linarith⟩
  have hgAB : deriv f (-a) < deriv f (a * b) := g17_deriv_strictMono hf hmA hmB haab
  have hgC : 0 < deriv f (2 * a ^ 2 - 1) := g17_deriv_pos hf hmC
  have hK' : -deriv f (-a) + 2 * b * deriv f (a * b) + 2 * a * deriv f (2 * a ^ 2 - 1) = 0 := hK
  -- the affine weights `w(l) = η + τ l`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, (deriv f (a * b) - deriv f (-a)) / (γ - β) = τ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, deriv f (-a) - τ * β = η := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [← hτ]; exact div_pos (by linarith) (by linarith)
  have hwβ : η + τ * β = deriv f (-a) := by rw [← hη]; ring
  have hτγβ : τ * (γ - β) = deriv f (a * b) - deriv f (-a) := by
    rw [← hτ, div_mul_cancel₀ _ (by linarith : γ - β ≠ 0)]
  have hwγ : η + τ * γ = deriv f (a * b) := by linear_combination hwβ + hτγβ
  have hηd2 : η * (1 - 2 * b) = deriv f (-a) - 2 * b * deriv f (a * b) := by
    rw [← hwβ, ← hwγ, hβ2]
    ring
  have hηd : η * (1 - 2 * b) = 2 * a * deriv f (2 * a ^ 2 - 1) := by
    rw [hηd2]
    linarith
  have hη0 : 0 < η := by
    have : 0 < η * (1 - 2 * b) := by rw [hηd]; positivity
    exact (pos_iff_pos_of_mul_pos this).2 (by linarith)
  -- the weights stay in `g((-1, 1/2))` (secant convexity of `g`)
  have hwΛ : η + τ * Λ ≤ deriv f ys := by
    have hslope := (g17_deriv_convex hf).slope_mono_adjacent hmA hmS haab hys1
    have h1 : (deriv f (a * b) - deriv f (-a)) / (a * b - -a) * (ys - a * b) ≤
        deriv f ys - deriv f (a * b) := by
      have := mul_le_mul_of_nonneg_right hslope (by linarith : (0 : ℝ) ≤ ys - a * b)
      rwa [div_mul_cancel₀ _ (by linarith : ys - a * b ≠ 0)] at this
    have h2 : (deriv f (a * b) - deriv f (-a)) / (a * b - -a) * (ys - a * b) =
        b / (2 - b) * (deriv f (a * b) - deriv f (-a)) := by
      rw [← hk]
      ring
    have e : η + τ * Λ = deriv f (a * b) + b / (2 - b) * (deriv f (a * b) - deriv f (-a)) := by
      have : η + τ * Λ = (η + τ * γ) + τ * (Λ - γ) := by ring
      rw [this, hwγ, hΛγ, ← hτγβ]
      ring
    linarith
  have hgcont : ContinuousOn (deriv f) (Icc (-a) ys) :=
    (g17_deriv_contDiff hf).continuousOn.mono fun x hx =>
      ⟨by linarith [hx.1, hmA.1], by linarith [hx.2]⟩
  have hgood : ∀ l ∈ Icc β Λ, ∃ t ∈ Ioo (-1 : ℝ) 1, η + τ * l = deriv f t := by
    intro l hl
    have h1 : deriv f (-a) ≤ η + τ * l := by
      have := mul_nonneg hτ0.le (sub_nonneg.2 hl.1)
      linarith
    have h2 : η + τ * l ≤ deriv f ys := by
      have := mul_nonneg hτ0.le (sub_nonneg.2 hl.2)
      linarith
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (by linarith : -a ≤ ys) hgcont ⟨h1, h2⟩
    exact ⟨t, ⟨by linarith [ht.1, hmA.1], by linarith [ht.2]⟩, hteq.symm⟩
  -- the support-line constants along the weights
  have hHd : ∀ l ∈ Icc β Λ, HasDerivAt (g17H f η τ) (-τ * g17Y f η τ l) l := by
    intro l hl
    obtain ⟨t, ht, hw⟩ := hgood l hl
    rw [g17Y_eq hf ht hw]
    exact g17H_hasDerivAt hf ht hw
  have hYd : ∀ l ∈ Icc β Λ,
      HasDerivAt (g17Y f η τ) ((deriv (deriv f) (g17Y f η τ l))⁻¹ * τ) l := by
    intro l hl
    obtain ⟨t, ht, hw⟩ := hgood l hl
    rw [g17Y_eq hf ht hw]
    exact g17Y_hasDerivAt hf ht hw
  have hYmem : ∀ l ∈ Icc β Λ, g17Y f η τ l ∈ Ioo (-1 : ℝ) 1 := by
    intro l hl
    obtain ⟨t, ht, hw⟩ := hgood l hl
    rw [g17Y_eq hf ht hw]
    exact ht
  have hYw : ∀ l ∈ Icc β Λ, deriv f (g17Y f η τ l) = η + τ * l := by
    intro l hl
    obtain ⟨t, ht, hw⟩ := hgood l hl
    rw [g17Y_eq hf ht hw, hw]
  have hYmono : StrictMonoOn (g17Y f η τ) (Icc β Λ) := by
    intro l₁ h1 l₂ h2 h12
    by_contra hcon
    have hle := (g17_deriv_strictMono hf).monotoneOn (hYmem l₂ h2) (hYmem l₁ h1) (not_lt.1 hcon)
    rw [hYw l₁ h1, hYw l₂ h2] at hle
    have := mul_lt_mul_of_pos_left h12 hτ0
    linarith
  -- strict convexity of `(1 - C z) H'(z)` on the weight interval
  have h1C : ∀ z ∈ Icc β Λ, 0 < 1 - C * z := by
    intro z hz
    have := mul_le_mul_of_nonneg_left hz.2 hCpos.le
    have hb2 : 0 < b ^ 2 := by positivity
    linarith
  let M : ℝ → ℝ := fun z => (1 - C * z) * (-τ * g17Y f η τ z)
  have hMd : ∀ z ∈ Icc β Λ, HasDerivAt M
      ((-C) * (-τ * g17Y f η τ z) +
        (1 - C * z) * (-τ * ((deriv (deriv f) (g17Y f η τ z))⁻¹ * τ))) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℝ => 1 - C * z) (-C) z := by
      simpa using ((hasDerivAt_id z).const_mul C).const_sub 1
    have h2 := (hYd z hz).const_mul (-τ)
    exact h1.mul h2
  have hMcont : ContinuousOn M (Icc β Λ) := fun z hz =>
    (hMd z hz).continuousAt.continuousWithinAt
  have hMconv : StrictConvexOn ℝ (Icc β Λ) M := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) hMcont ?_
    rw [interior_Icc]
    intro z₁ hz₁ z₂ hz₂ h12
    have hz₁' := Ioo_subset_Icc_self hz₁
    have hz₂' := Ioo_subset_Icc_self hz₂
    rw [(hMd z₁ hz₁').deriv, (hMd z₂ hz₂').deriv]
    have hy := hYmono hz₁' hz₂' h12
    have hp1 := g17_deriv2_pos hf (hYmem z₁ hz₁')
    have hle := g17_deriv2_mono hf (hYmem z₁ hz₁') (hYmem z₂ hz₂') hy.le
    have hc2 := h1C z₂ hz₂'
    have i1 := inv_anti₀ hp1 hle
    have i2 : 1 - C * z₂ ≤ 1 - C * z₁ := by
      have := mul_lt_mul_of_pos_left h12 hCpos
      linarith
    have hq : (1 - C * z₂) * (deriv (deriv f) (g17Y f η τ z₂))⁻¹ ≤
        (1 - C * z₁) * (deriv (deriv f) (g17Y f η τ z₁))⁻¹ :=
      (mul_le_mul_of_nonneg_left i1 hc2.le).trans
        (mul_le_mul_of_nonneg_right i2 (inv_pos.2 hp1).le)
    have k1 := mul_le_mul_of_nonneg_left hq (mul_pos hτ0 hτ0).le
    have k2 := mul_lt_mul_of_pos_left hy (mul_pos hCpos hτ0)
    linarith
  have hconvH : StrictConvexOn ℝ (Icc β Λ)
      (fun z => (1 - C * z) * deriv (g17H f η τ) z) := by
    refine hMconv.congr fun z hz => ?_
    show (1 - C * z) * (-τ * g17Y f η τ z) = (1 - C * z) * deriv (g17H f η τ) z
    rw [(hHd z hz).deriv]
  -- G-16: the sum of `H` over the weight branches increases with the parameter
  have hHcont : ContinuousOn (g17H f η τ) (Icc β Λ) := fun l hl =>
    (hHd l hl).continuousAt.continuousWithinAt
  have hmonoH : StrictMonoOn (fun v => ∑ i, g17H f η τ (B.root i v)) (Icc lo up) := by
    refine g16.rootSumStrictMono lo up (Icc β Λ) (fun z => z * (z - 1 / 2) ^ 2)
      (fun z => 1 - C * z) (g17H f η τ) (fun v => v) B.root hlu (by fun_prop) (by fun_prop)
      ?_ ?_ ?_ hordB hdiffB ?_ hconvH
    · intro v _
      simp
    · intro v hv i
      have hr := hrootB v (Ioo_subset_Icc_self hv) i
      exact ⟨(hHd _ hr).differentiableAt, hr⟩
    · intro v hv z
      exact hfacB v (Ioo_subset_Icc_self hv) z
    · apply continuousOn_finsetSum
      intro i _
      exact hHcont.comp (hcontB i) fun v hv => hrootB v hv i
  -- the given triangle and the reference endpoint
  have hQ' : ∀ z, ∏ i, (z - lam i) = ∏ i, (z - B.root i (baryProduct lam)) := by
    intro z
    rw [← hQ z, ← hfacB _ hv₀mem z, hC]
  have hsumH : ∑ i, g17H f η τ (lam i) = ∑ i, g17H f η τ (B.root i (baryProduct lam)) :=
    g17_roots_sum hQ' _
  have hlamI : ∀ i, lam i ∈ Icc β Λ := by
    intro i
    have hmem : lam i ∈ Multiset.map lam Finset.univ.val :=
      Multiset.mem_map.2 ⟨i, by simp, rfl⟩
    rw [g17_roots_eq hQ'] at hmem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hmem
    rw [← hj]
    exact hrootB _ hv₀mem j
  have hlomem : lo ∈ Icc lo up := ⟨le_rfl, hlu.le⟩
  have hHle : ∑ i, g17H f η τ (B.root i lo) ≤ ∑ i, g17H f η τ (lam i) := by
    rw [hsumH]
    exact (hmonoH.le_iff_le hlomem hv₀mem).2 hv₀mem.1
  have hHβ : g17H f η τ β = f (-a) + a * deriv f (-a) := by
    unfold g17H
    rw [g17Y_eq hf hmA hwβ, hwβ]
    ring
  have hHγ : g17H f η τ γ = f (a * b) - a * b * deriv f (a * b) := by
    unfold g17H
    rw [g17Y_eq hf hmB hwγ, hwγ]
    ring
  have hHlo : ∑ i, g17H f η τ (B.root i lo) =
      f (-a) + a * deriv f (-a) + 2 * (f (a * b) - a * b * deriv f (a * b)) := by
    rw [Fin.sum_univ_three, hr0, hr1, hr2, hHβ, hHγ]
    ring
  -- Cauchy–Schwarz and the support lines
  have hmm0 := g17_dot_self_nonneg m
  have hmu : ∀ i, dot m (u i) ∈ Ico (-1 : ℝ) 1 := by
    intro i
    have h := g17_CS m (u i)
    rw [hunit i, mul_one] at h
    have h' : dot m (u i) ^ 2 < 1 ^ 2 := by rw [one_pow]; exact lt_of_le_of_lt h hm.2
    have := abs_lt_of_sq_lt_sq' h' zero_le_one
    exact ⟨this.1.le, this.2⟩
  have hsupp : ∀ i, (η + τ * lam i) * dot m (u i) + g17H f η τ (lam i) ≤ f (dot m (u i)) := by
    intro i
    obtain ⟨t, ht, hw⟩ := hgood _ (hlamI i)
    exact g17_support hf ht hw (hmu i)
  have hbar : lam 0 * dot m (u 0) + lam 1 * dot m (u 1) + lam 2 * dot m (u 2) = 0 := by
    have hk : ∀ k, lam 0 * u 0 k + lam 1 * u 1 k + lam 2 * u 2 k = 0 := by
      intro k
      have := congrFun hbary.2 k
      simpa [Fin.sum_univ_three] using this
    simp only [dot, Fin.sum_univ_three]
    linear_combination m 0 * hk 0 + m 1 * hk 1 + m 2 * hk 2
  have hS : dot m (∑ i, u i) = dot m (u 0) + dot m (u 1) + dot m (u 2) := by
    simp only [dot, Fin.sum_univ_three, Finset.sum_apply]
    ring
  obtain ⟨r, hr_def⟩ : ∃ r, Real.sqrt (dot m m) = r := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [← hr_def]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = dot m m := by rw [← hr_def]; exact Real.sq_sqrt hmm0
  have hmS : -(r * d) ≤ dot m (∑ i, u i) := by
    have h := g17_CS m (∑ i, u i)
    rw [hSS, ← hr2] at h
    have h' : dot m (∑ i, u i) ^ 2 ≤ (r * d) ^ 2 := by rw [mul_pow]; exact h
    exact (abs_le_of_sq_le_sq' h' (mul_nonneg hr0 hd0.le)).1
  -- the radius term
  have hrad : f (2 * a ^ 2 - 1) + 2 * a * deriv f (2 * a ^ 2 - 1) * (2 * (r - a)) ≤
      f (2 * dot m m - 1) := by
    have hc : ConvexOn ℝ (Ico (-1 : ℝ) 1) f := hf.2.2.2.1.convexOn
    have hmem : 2 * dot m m - 1 ∈ Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith [hm.2]⟩
    have ht := g17_tangent hc ⟨hmC.1.le, hmC.2⟩ hmem (g17_hasDerivAt hf hmC)
    have hgr : deriv f (2 * a ^ 2 - 1) * dot m m = deriv f (2 * a ^ 2 - 1) * r ^ 2 := by
      rw [hr2]
    linarith [mul_nonneg hgC.le (sq_nonneg (r - a))]
  -- assemble
  have hmain : 2 * (η * dot m (∑ i, u i) + ∑ i, g17H f η τ (lam i)) + f (2 * dot m m - 1) ≤
      mirrorPairEnergy f u m := by
    unfold mirrorPairEnergy
    have e : ∑ i, (η + τ * lam i) * dot m (u i) = η * dot m (∑ i, u i) := by
      rw [hS, Fin.sum_univ_three]
      linear_combination τ * hbar
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsupp i
    rw [Finset.sum_add_distrib, e] at this
    linarith
  have href : mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) =
      2 * (f (-a) + f (a * b) + f (a * b)) + f (2 * a ^ 2 - 1) := by
    have r0 : dot (referenceMidpoint a) (triangleReference b 0) = -a := by
      simp [dot, referenceMidpoint, triangleReference, Fin.sum_univ_three]
    have r1 : dot (referenceMidpoint a) (triangleReference b 1) = a * b := by
      simp [dot, referenceMidpoint, triangleReference, Fin.sum_univ_three]
    have r2 : dot (referenceMidpoint a) (triangleReference b 2) = a * b := by
      simp [dot, referenceMidpoint, triangleReference, Fin.sum_univ_three]
    have rr : dot (referenceMidpoint a) (referenceMidpoint a) = a ^ 2 := by
      simp [dot, referenceMidpoint, Fin.sum_univ_three]
      ring
    unfold mirrorPairEnergy
    rw [Fin.sum_univ_three, r0, r1, r2, rr]
  have hηdd : η * d = 2 * a * deriv f (2 * a ^ 2 - 1) := by rw [hdb]; exact hηd
  have hx : η * d * r = 2 * a * deriv f (2 * a ^ 2 - 1) * r := by rw [hηdd]
  have hy : η * d * a = (deriv f (-a) - 2 * b * deriv f (a * b)) * a := by rw [hdb, hηd2]
  have hz : η * d * a = 2 * a * deriv f (2 * a ^ 2 - 1) * a := by rw [hηdd]
  have hcs := mul_le_mul_of_nonneg_left hmS (by linarith : (0 : ℝ) ≤ 2 * η)
  rw [href]
  linarith [hmain, hcs, hHle, hHlo, hrad, hx, hy, hz]

/-- The comparison, assuming the root branches of G-15. -/
private theorem g17_of (h15 : CenteredTriangleBranches) : MirrorPairComparison where
  optimalDepth f b hf hb0 hb1 := g17_optimalDepth hf hb0 hb1
  lowerBound f u n m a hf hu hpos hm hd0 := by
    intro b ha0 ha1 hK
    exact g17_lowerBound h15 hf hu hpos hm hd0 (b := b) rfl ha0 ha1 hK

/-- G-17. The isosceles reference has a unique optimal depth, and its seven mirror-pair edges
give the common lower bound. -/
theorem g17 : MirrorPairComparison := g17_of g15

end

end FivePointMonotone.Solutions.Geometry
