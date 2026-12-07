import FivePointMonotone.Solutions.Foundation.F7
import FivePointMonotone.Solutions.Geometry.G3
import FivePointMonotone.Solutions.Geometry.G15
import FivePointMonotone.Solutions.Geometry.G16
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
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

/-! ### Roots of monic cubics -/

/-- Two monic cubics with the same values have the same roots with multiplicity. -/
private theorem g4_roots_eq {a b : Fin 3 → ℝ} (h : ∀ z, ∏ i, (z - a i) = ∏ i, (z - b i)) :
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

private theorem g4_roots_sum {a b : Fin 3 → ℝ} (h : ∀ z, ∏ i, (z - a i) = ∏ i, (z - b i))
    (F : ℝ → ℝ) : ∑ i, F (a i) = ∑ i, F (b i) := by
  have hs := g4_roots_eq h
  have e : ∀ c : Fin 3 → ℝ, ∑ i, F (c i) = ((Multiset.map c Finset.univ.val).map F).sum := by
    intro c
    rw [Multiset.map_map]
    rfl
  rw [e a, e b, hs]

/-- Vieta's formulas for the barycentric cubic `Q(z; v)`. -/
private theorem g4_vieta {C v : ℝ} {r : Fin 3 → ℝ} (h : ∀ z, cubicQ C v z = ∏ i, (z - r i)) :
    r 0 + r 1 + r 2 = 1 ∧ r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 1 / 4 + C * v ∧
      r 0 * r 1 * r 2 = v := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  simp only [cubicQ, Fin.prod_univ_three] at h0 h1 h2
  exact ⟨by linear_combination (1 / 2) * h1 + (1 / 2) * h2 - h0,
    by linear_combination (1 / 2) * h2 - (1 / 2) * h1, by linear_combination h0⟩

/-! ### The inner product attached to a barycentric weight -/

/-- `t = 1 - λ (1 - 2λ) / (2v)` from `2 v (1 - t) = λ (1 - 2 λ)`. -/
private def g4T (v l : ℝ) : ℝ := 1 - l * (1 - 2 * l) / (2 * v)

private theorem g4T_mem {v a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : a < 1 / 2)
    (hb' : b < 1 / 2) (hc' : c < 1 / 2) (hs : a + b + c = 1) (hv : a * b * c = v) :
    g4T v a ∈ Ioo (-1 : ℝ) 1 := by
  subst hv
  have hv : 0 < a * b * c := by positivity
  unfold g4T
  constructor
  · rw [show a * (1 - 2 * a) / (2 * (a * b * c)) = (1 - 2 * a) / (2 * (b * c)) by
      field_simp]
    have hbc : 0 < b * c := by positivity
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr (show 2 * b < 1 by linarith))
      (sub_pos.mpr (show 2 * c < 1 by linarith))]
  · have : 0 < a * (1 - 2 * a) / (2 * (a * b * c)) := div_pos (by nlinarith) (by positivity)
    linarith

private theorem g4T_sub {v a b c : ℝ} (hv : v ≠ 0) (hs : a + b + c = 1) :
    g4T v a - g4T v b = (a - b) * (1 - 2 * c) / (2 * v) := by
  unfold g4T
  obtain rfl : c = 1 - a - b := by linarith
  field_simp
  ring

/-- For admissible weights all three inner products lie in the open physical interval. -/
private theorem g4T_mem_all {v : ℝ} {r : Fin 3 → ℝ} (hpos : ∀ i, 0 < r i)
    (hhalf : ∀ i, r i < 1 / 2) (hs : r 0 + r 1 + r 2 = 1) (hv : r 0 * r 1 * r 2 = v) (i : Fin 3) :
    g4T v (r i) ∈ Ioo (-1 : ℝ) 1 := by
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have k0 := hhalf 0
  have k1 := hhalf 1
  have k2 := hhalf 2
  match i with
  | 0 => exact g4T_mem h0 h1 h2 k0 k1 k2 hs hv
  | 1 => exact g4T_mem h1 h0 h2 k1 k0 k2 (by linarith) (by rw [← hv]; ring)
  | 2 => exact g4T_mem h2 h0 h1 k2 k0 k1 (by linarith) (by rw [← hv]; ring)

/-- The inner products have the same strict order as the weights. -/
private theorem g4T_strictMono {v : ℝ} (hv : 0 < v) {r : Fin 3 → ℝ}
    (hhalf : ∀ i, r i < 1 / 2) (hs : r 0 + r 1 + r 2 = 1) (hr : StrictMono r) :
    StrictMono (fun i => g4T v (r i)) := by
  have h01 : r 0 < r 1 := hr (by decide)
  have h12 : r 1 < r 2 := hr (by decide)
  have k0 := hhalf 0
  have k2 := hhalf 2
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  · have e := g4T_sub (v := v) (a := r 1) (b := r 0) (c := r 2) hv.ne' (by linarith)
    have : 0 < (r 1 - r 0) * (1 - 2 * r 2) / (2 * v) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    show g4T v (r 0) < g4T v (r 1)
    linarith
  · have e := g4T_sub (v := v) (a := r 2) (b := r 1) (c := r 0) hv.ne' (by linarith)
    have : 0 < (r 2 - r 1) * (1 - 2 * r 0) / (2 * v) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    show g4T v (r 1) < g4T v (r 2)
    linarith

/-! ### The endpoints of the parameter interval -/

private theorem g4_lower_eq {d : ℝ} (hd1 : d < 1) :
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

private theorem g4_upper_eq {d : ℝ} (hd0 : 0 < d) :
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

private theorem g4_lower_pos {d : ℝ} (hd1 : d < 1) : 0 < lowerProduct d := by
  rw [g4_lower_eq hd1]
  have : 0 < 3 - d := by linarith
  have : 0 < 1 - d := by linarith
  positivity

private theorem g4_lower_lt_upper {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    lowerProduct d < upperProduct d := by
  have h3m : 0 < 3 - d := by linarith
  have h3p : 0 < 3 + d := by linarith
  rw [g4_lower_eq hd1, g4_upper_eq hd0, div_lt_div_iff₀ (pow_pos h3m 3) (pow_pos h3p 3)]
  nlinarith [pow_pos hd0 3]

/-! ### Gram data of triples -/

private theorem g4_dot_comm (x y : Point) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem g4_edges_double (f : ℝ → ℝ) (w : Triple) :
    2 * triangleEdges f w = (∑ i, ∑ j, f (dot (w i) (w j))) - ∑ i, f (dot (w i) (w i)) := by
  simp only [triangleEdges, triangleOpposite, Fin.sum_univ_three]
  rw [g4_dot_comm (w 1) (w 0), g4_dot_comm (w 2) (w 0), g4_dot_comm (w 2) (w 1)]
  norm_num
  rw [g4_dot_comm (w 2) (w 0)]
  ring

/-- The edge energy does not depend on the labelling of the triple. -/
private theorem g4_edges_perm (f : ℝ → ℝ) (w : Triple) (π : Equiv.Perm (Fin 3)) :
    triangleEdges f (fun i => w (π i)) = triangleEdges f w := by
  have h1 := g4_edges_double f (fun i => w (π i))
  have h2 := g4_edges_double f w
  have e1 : (∑ i, ∑ j, f (dot (w (π i)) (w (π j)))) = ∑ i, ∑ j, f (dot (w i) (w j)) := by
    rw [← Equiv.sum_comp π (fun i => ∑ j, f (dot (w i) (w j)))]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp π (fun j => f (dot (w (π i)) (w j)))
  have e2 : (∑ i, f (dot (w (π i)) (w (π i)))) = ∑ i, f (dot (w i) (w i)) :=
    Equiv.sum_comp π (fun i => f (dot (w i) (w i)))
  linarith

private theorem g4_edges_orth (f : ℝ → ℝ) {L : Point →ₗ[ℝ] Point} (hL : OrthogonalMap L)
    (w : Triple) : triangleEdges f (fun i => L (w i)) = triangleEdges f w := by
  simp only [triangleEdges, triangleOpposite]
  exact Finset.sum_congr rfl fun i _ => by rw [hL (w (i + 1)) (w (i + 2))]

/-- Equal labelled Gram matrices give an orthogonal map between the triples (via F-7). -/
private theorem g4_congr (u w : Triple) (h : ∀ i j, dot (u i) (u j) = dot (w i) (w j)) :
    ∃ L : Point →ₗ[ℝ] Point, OrthogonalMap L ∧ ∀ i, u i = L (w i) := by
  let X : Config := ![u 0, u 1, u 2, u 0, u 0]
  let Y : Config := ![w 0, w 1, w 2, w 0, w 0]
  have hXY : ∀ i j, ip X i j = ip Y ((Equiv.refl (Fin 5)) i) ((Equiv.refl (Fin 5)) j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ip, X, Y, h]
  obtain ⟨L, hL, hX⟩ := (FivePointMonotone.Solutions.Foundation.f7.realizable X Y (Equiv.refl _)).1 hXY
  refine ⟨L, hL, fun i => ?_⟩
  fin_cases i
  · simpa [X, Y] using hX 0
  · simpa [X, Y] using hX 1
  · simpa [X, Y] using hX 2

private theorem g4_gram_eq (u w : Triple) (hu : ∀ i, dot (u i) (u i) = 1)
    (hw : ∀ i, dot (w i) (w i) = 1) (h01 : dot (u 0) (u 1) = dot (w 0) (w 1))
    (h02 : dot (u 0) (u 2) = dot (w 0) (w 2)) (h12 : dot (u 1) (u 2) = dot (w 1) (w 2)) :
    ∀ i j, dot (u i) (u j) = dot (w i) (w j) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [hu, hw])
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; assumption)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
       first
        | rw [g4_dot_comm (u 1) (u 0), g4_dot_comm (w 1) (w 0)]; exact h01
        | rw [g4_dot_comm (u 2) (u 0), g4_dot_comm (w 2) (w 0)]; exact h02
        | rw [g4_dot_comm (u 2) (u 1), g4_dot_comm (w 2) (w 1)]; exact h12)

/-- Inner products of the isosceles reference triple. -/
private theorem g4_ref_dot {b : ℝ} (hb : b ^ 2 ≤ 1) :
    (∀ i, dot (triangleReference b i) (triangleReference b i) = 1) ∧
      dot (triangleReference b 0) (triangleReference b 1) = -b ∧
      dot (triangleReference b 0) (triangleReference b 2) = -b ∧
      dot (triangleReference b 1) (triangleReference b 2) = 2 * b ^ 2 - 1 := by
  have hs : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [dot, triangleReference, Fin.sum_univ_three] <;> nlinarith [hs]
  · simp [dot, triangleReference, Fin.sum_univ_three]
  · simp [dot, triangleReference, Fin.sum_univ_three]
  · simp [dot, triangleReference, Fin.sum_univ_three]
    nlinarith [hs]

private theorem g4_ref_edges (f : ℝ → ℝ) {b : ℝ} (hb : b ^ 2 ≤ 1) :
    triangleEdges f (triangleReference b) = f (2 * b ^ 2 - 1) + f (-b) + f (-b) := by
  obtain ⟨-, h01, h02, h12⟩ := g4_ref_dot hb
  simp only [triangleEdges, triangleOpposite, Fin.sum_univ_three]
  norm_num
  rw [h12, g4_dot_comm, h02, h01]

private theorem g4_opp (u : Triple) :
    triangleOpposite u 0 = dot (u 1) (u 2) ∧ triangleOpposite u 1 = dot (u 2) (u 0) ∧
      triangleOpposite u 2 = dot (u 0) (u 1) :=
  ⟨rfl, rfl, rfl⟩

private theorem g4_length_sq (u : Triple) (hu : ∀ i, dot (u i) (u i) = 1) :
    triangleLength u ^ 2 = 3 + 2 * triangleSigma u := by
  have hnn : 0 ≤ dot (∑ i, u i) (∑ i, u i) := by
    unfold dot
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hexp : dot (∑ i, u i) (∑ i, u i) =
      dot (u 0) (u 0) + dot (u 1) (u 1) + dot (u 2) (u 2) + 2 * triangleSigma u := by
    obtain ⟨o0, o1, o2⟩ := g4_opp u
    simp only [triangleSigma, Fin.sum_univ_three, o0, o1, o2]
    simp only [dot, Fin.sum_univ_three, Pi.add_apply]
    ring
  unfold triangleLength
  rw [Real.sq_sqrt hnn, hexp, hu 0, hu 1, hu 2]
  ring

/-- If the three unit vectors sum to zero, all pairwise inner products are `-1/2`. -/
private theorem g4_equilateral (u : Triple) (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : triangleLength u = 0) :
    dot (u 0) (u 1) = -1 / 2 ∧ dot (u 0) (u 2) = -1 / 2 ∧ dot (u 1) (u 2) = -1 / 2 := by
  have hnn : 0 ≤ dot (∑ i, u i) (∑ i, u i) := by
    unfold dot
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hSS : dot (∑ i, u i) (∑ i, u i) = 0 := by
    unfold triangleLength at h0
    exact (Real.sqrt_eq_zero hnn).1 h0
  have hS : ∀ k, u 0 k + u 1 k + u 2 k = 0 := by
    have hk : ∀ k ∈ Finset.univ, (∑ i, u i) k * (∑ i, u i) k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 hSS
    intro k
    have := hk k (Finset.mem_univ _)
    simp only [Finset.sum_apply, Fin.sum_univ_three] at this
    exact mul_self_eq_zero.1 this
  have h0' := hu 0
  have h1' := hu 1
  have h2' := hu 2
  have e0 := hS 0
  have e1 := hS 1
  have e2 := hS 2
  simp only [dot, Fin.sum_univ_three] at h0' h1' h2' ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 2) * h2' - (1 / 2) * h0' - (1 / 2) * h1' -
      (1 / 2) * ((u 2 0 - u 0 0 - u 1 0) * e0 + (u 2 1 - u 0 1 - u 1 1) * e1 +
        (u 2 2 - u 0 2 - u 1 2) * e2)
  · linear_combination (1 / 2) * h1' - (1 / 2) * h0' - (1 / 2) * h2' -
      (1 / 2) * ((u 1 0 - u 0 0 - u 2 0) * e0 + (u 1 1 - u 0 1 - u 2 1) * e1 +
        (u 1 2 - u 0 2 - u 2 2) * e2)
  · linear_combination (1 / 2) * h0' - (1 / 2) * h1' - (1 / 2) * h2' -
      (1 / 2) * ((u 0 0 - u 1 0 - u 2 0) * e0 + (u 0 1 - u 1 1 - u 2 1) * e1 +
        (u 0 2 - u 1 2 - u 2 2) * e2)

private theorem g4T_of {v t l : ℝ} (hv : v ≠ 0) (h : 2 * v * (1 - t) = l * (1 - 2 * l)) :
    t = g4T v l := by
  unfold g4T
  have h2 : (2 * v) ≠ 0 := mul_ne_zero two_ne_zero hv
  rw [← h, mul_div_cancel_left₀ _ h2]
  ring

private theorem g4_pair {x y s : ℝ} (hs : x + y = 2 * s) (hp : x * y = s * s) :
    x = s ∧ y = s := by
  have h : (x - y) ^ 2 = 0 := by linear_combination (x + y + 2 * s) * hs - 4 * hp
  have hxy : x - y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  constructor <;> linarith

/-- Realizing admissible weights gives the inner-product cubic `P(z; p(v))` (via G-3). -/
private theorem g4_branch_cubicP {n : Point} (hn : dot n n = 1) {σ C v : ℝ}
    (hC : C = (3 - σ) / 2) {r : Fin 3 → ℝ} (hpos : ∀ i, 0 < r i) (hhalf : ∀ i, r i < 1 / 2)
    (hfac : ∀ z, cubicQ C v z = ∏ i, (z - r i)) :
    ∀ z, cubicP σ ((σ - 1) ^ 2 / 4 + (1 + σ) / (8 * v)) z = ∏ i, (z - g4T v (r i)) := by
  obtain ⟨hs, hpair, hprod⟩ := g4_vieta hfac
  have hv : 0 < v := by
    rw [← hprod]
    have := hpos 0
    have := hpos 1
    have := hpos 2
    positivity
  obtain ⟨u', hu', hbary'⟩ := g3.realizesWeights n r hn (by simp [Fin.sum_univ_three, hs])
    fun i => ⟨hpos i, hhalf i⟩
  have hid := g3.cubicIdentities u' n r hu' hbary' hpos
  dsimp only at hid
  obtain ⟨hlam, -, -, hpair', -, hP, hp⟩ := hid
  have hbp : baryProduct r = v := by simp [baryProduct, Fin.prod_univ_three, hprod]
  rw [hbp] at hlam hpair' hp
  have hopp : ∀ i, triangleOpposite u' i = g4T v (r i) := fun i => g4T_of hv.ne' (hlam i).2
  have hσ : triangleSigma u' = σ := by
    have e : triplePairSum r = r 0 * r 1 + r 0 * r 2 + r 1 * r 2 := rfl
    rw [e, hpair, hC] at hpair'
    have := mul_right_cancel₀ hv.ne'
      (by linarith : (3 - σ) / 2 * v = (3 - triangleSigma u') / 2 * v)
    linarith
  intro z
  rw [← hσ, ← hp, hP z]
  simp only [hopp]

end

section Analytic

variable {f : ℝ → ℝ}

private theorem g4_hasDerivAt (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt f (deriv f t) t :=
  ((hf.2.1.differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private theorem g4_deriv_contDiff (hf : StrictAnalytic f) :
    ContDiffOn ℝ 2 (deriv f) (Ioo (-1 : ℝ) 1) :=
  (show ContDiffOn ℝ 3 f (Ioo (-1 : ℝ) 1) from hf.2.1).deriv_of_isOpen isOpen_Ioo (by norm_num)

private theorem g4_deriv2_contDiff (hf : StrictAnalytic f) :
    ContDiffOn ℝ 1 (deriv (deriv f)) (Ioo (-1 : ℝ) 1) :=
  (g4_deriv_contDiff hf).deriv_of_isOpen isOpen_Ioo (by norm_num)

private theorem g4_deriv2_mono (hf : StrictAnalytic f) :
    MonotoneOn (deriv (deriv f)) (Ioo (-1 : ℝ) 1) := by
  have h1 := g4_deriv2_contDiff hf
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h1.continuousOn ?_ ?_
  · rw [interior_Ioo]
    exact h1.differentiableOn (by norm_num)
  · rw [interior_Ioo]
    intro t ht
    exact (hf.2.2.2.2 t ht).2.2

private theorem g4_deriv_strictMono (hf : StrictAnalytic f) :
    StrictMonoOn (deriv f) (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (g4_deriv_contDiff hf).continuousOn ?_
  rw [interior_Ioo]
  intro t ht
  exact (hf.2.2.2.2 t ht).2.1

/-- `L(z) = (1 + z) f'(z)` is strictly convex on `(-1, 1)`, since
`L' = f' + (1 + z) f''` is strictly increasing. -/
private theorem g4_L_convex (hf : StrictAnalytic f) :
    StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun z => (1 + z) * deriv f z) := by
  have hd1 := g4_deriv_contDiff hf
  have hD : ∀ z ∈ Ioo (-1 : ℝ) 1,
      deriv (fun z => (1 + z) * deriv f z) z = deriv f z + (1 + z) * deriv (deriv f) z := by
    intro z hz
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      ((hd1.differentiableOn (by norm_num) z hz).differentiableAt
        (isOpen_Ioo.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z := (hasDerivAt_id z).const_add 1
    have h3 : HasDerivAt (fun y => (1 + y) * deriv f y)
        (1 * deriv f z + (1 + z) * deriv (deriv f) z) z := h1.mul h2
    rw [h3.deriv]
    ring
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _) ?_ ?_
  · exact (continuousOn_const.add continuousOn_id).mul hd1.continuousOn
  · rw [interior_Ioo]
    intro x hx y hy hxy
    rw [hD x hx, hD y hy]
    have h1 := g4_deriv_strictMono hf hx hy hxy
    have h2 := g4_deriv2_mono hf hx hy hxy.le
    have h3 : 0 < deriv (deriv f) x := (hf.2.2.2.2 x hx).2.1
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    nlinarith

end Analytic

noncomputable section

/-- Matching labelled Gram data with a relabelled reference triple gives the congruence. -/
private theorem g4_finish {u : Triple} {b : ℝ} (hb : b ^ 2 ≤ 1)
    (hunit : ∀ i, dot (u i) (u i) = 1) (π : Equiv.Perm (Fin 3))
    (h01 : dot (u 0) (u 1) = dot (triangleReference b (π 0)) (triangleReference b (π 1)))
    (h02 : dot (u 0) (u 2) = dot (triangleReference b (π 0)) (triangleReference b (π 2)))
    (h12 : dot (u 1) (u 2) = dot (triangleReference b (π 1)) (triangleReference b (π 2))) :
    ∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 3)),
      OrthogonalMap L ∧ ∀ i, u i = L (triangleReference b (π i)) := by
  obtain ⟨hr1, -, -, -⟩ := g4_ref_dot hb
  obtain ⟨L, hL, hLu⟩ := g4_congr u (fun i => triangleReference b (π i))
    (g4_gram_eq u _ hunit (fun i => hr1 (π i)) h01 h02 h12)
  exact ⟨L, π, hL, hLu⟩

/-- The equilateral case `d = 0`. -/
private theorem g4_zero_case (f : ℝ → ℝ) {u : Triple} (hunit : ∀ i, dot (u i) (u i) = 1)
    (hd : triangleLength u = 0) {b : ℝ} (hb : b = (1 - triangleLength u) / 2) :
    triangleEdges f (triangleReference b) = triangleEdges f u ∧
      ∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 3)),
        OrthogonalMap L ∧ ∀ i, u i = L (triangleReference b (π i)) := by
  rw [hd] at hb
  norm_num at hb
  subst hb
  obtain ⟨d01, d02, d12⟩ := g4_equilateral u hunit hd
  obtain ⟨-, r01, r02, r12⟩ := g4_ref_dot (b := 1 / 2) (by norm_num)
  obtain ⟨o0, o1, o2⟩ := g4_opp u
  refine ⟨?_, g4_finish (by norm_num) hunit (Equiv.refl _) ?_ ?_ ?_⟩
  · rw [g4_ref_edges f (by norm_num)]
    simp only [triangleEdges, Fin.sum_univ_three, o0, o1, o2]
    rw [g4_dot_comm (u 2) (u 0), d01, d02, d12]
    norm_num
  · simp only [Equiv.refl_apply]
    rw [d01, r01]
    norm_num
  · simp only [Equiv.refl_apply]
    rw [d02, r02]
    norm_num
  · simp only [Equiv.refl_apply]
    rw [d12, r12]
    norm_num

/-- The case `0 < d`: monotonicity along the root branches of G-15. -/
private theorem g4_pos_case (h15 : CenteredTriangleBranches) {f : ℝ → ℝ} {u : Triple}
    {n : Point} (hf : StrictAnalytic f) (hu : UnitPlaneTriple u n) (hpos : PosCentered u)
    (hd0 : 0 < triangleLength u) {b : ℝ} (hb : b = (1 - triangleLength u) / 2) :
    triangleEdges f (triangleReference b) ≤ triangleEdges f u ∧
      (triangleEdges f (triangleReference b) = triangleEdges f u →
        ∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 3)),
          OrthogonalMap L ∧ ∀ i, u i = L (triangleReference b (π i))) := by
  obtain ⟨lam, hbary, hlpos⟩ := hpos
  have hunit : ∀ i, dot (u i) (u i) = 1 := fun i => (hu.2.2 i).1
  have hn : dot n n = 1 := hu.1
  have hid := g3.cubicIdentities u n lam hu hbary hlpos
  dsimp only at hid
  obtain ⟨hlam, hσ1, hd1, -, hQ, -, -⟩ := hid
  have hdsq := g4_length_sq u hunit
  have hC : (9 - triangleLength u ^ 2) / 4 = (3 - triangleSigma u) / 2 := by
    rw [hdsq]
    ring
  obtain ⟨B⟩ := h15.branches (triangleLength u) hd0 hd1
  have hv₀mem := h15.productRange u n lam hu hbary hlpos hd0
  have hlo := g4_lower_pos hd1
  have hlu := g4_lower_lt_upper hd0 hd1
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb1 : b < 1 / 2 := by rw [hb]; linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  -- Facts about the weight branches on the closed parameter interval.
  have hroot : ∀ v ∈ Icc (lowerProduct (triangleLength u)) (upperProduct (triangleLength u)),
      (∀ i, 0 < B.root i v) ∧ (∀ i, B.root i v < 1 / 2) ∧
        B.root 0 v + B.root 1 v + B.root 2 v = 1 ∧ B.root 0 v * B.root 1 v * B.root 2 v = v := by
    intro v hv
    obtain ⟨hs, -, hp⟩ := g4_vieta (B.factorization v hv)
    have hbd : ∀ i, b / (1 + b) ≤ B.root i v ∧ B.root i v ≤ (1 - b) / (2 - b) := by
      intro i
      have := B.rootBounds v hv i
      rw [hb]
      exact this
    refine ⟨fun i => ?_, fun i => ?_, hs, hp⟩
    · exact lt_of_lt_of_le (by positivity) (hbd i).1
    · refine lt_of_le_of_lt (hbd i).2 ?_
      rw [div_lt_iff₀ (by linarith)]
      linarith
  have hlo_mem : lowerProduct (triangleLength u) ∈
      Icc (lowerProduct (triangleLength u)) (upperProduct (triangleLength u)) := ⟨le_rfl, hlu.le⟩
  have hv₀pos : 0 < baryProduct lam := lt_of_lt_of_le hlo hv₀mem.1
  -- The edge energy along the branches is strictly increasing (G-16).
  have hmono : StrictMonoOn (fun v => ∑ i, f (g4T v (B.root i v)))
      (Icc (lowerProduct (triangleLength u)) (upperProduct (triangleLength u))) := by
    have hq : ∀ v : ℝ, v ≠ 0 → HasDerivAt
        (fun v : ℝ => (triangleSigma u - 1) ^ 2 / 4 + (1 + triangleSigma u) / 8 * v⁻¹)
        ((1 + triangleSigma u) / 8 * (-(v ^ 2)⁻¹)) v := fun v hv =>
      ((hasDerivAt_inv hv).const_mul ((1 + triangleSigma u) / 8)).const_add _
    refine g16.rootSumStrictMono _ _ (Ioo (-1) 1)
      (fun z => z ^ 3 - triangleSigma u * z ^ 2 + (triangleSigma u ^ 2 - 1) / 2 * z)
      (fun z => 1 + z) f
      (fun v : ℝ => (triangleSigma u - 1) ^ 2 / 4 + (1 + triangleSigma u) / 8 * v⁻¹)
      (fun i v => g4T v (B.root i v)) hlu (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (g4_L_convex hf)
    · intro v hv
      exact (hq v (lt_trans hlo hv.1).ne').differentiableAt.differentiableWithinAt
    · intro v hv
      rw [(hq v (lt_trans hlo hv.1).ne').deriv]
      have : 0 < (v ^ 2)⁻¹ := by
        have := lt_trans hlo hv.1
        positivity
      nlinarith
    · intro v hv i
      obtain ⟨hp, hh, hs, hprod⟩ := hroot v (Ioo_subset_Icc_self hv)
      have hmem := g4T_mem_all hp hh hs hprod i
      exact ⟨(g4_hasDerivAt hf hmem).differentiableAt, hmem⟩
    · intro v hv z
      have hvI := Ioo_subset_Icc_self hv
      obtain ⟨hp, hh, -, -⟩ := hroot v hvI
      have := g4_branch_cubicP hn hC hp hh (B.factorization v hvI) z
      simp only [cubicP] at this
      rw [← this]
      ring
    · intro v hv
      obtain ⟨-, hh, hs, -⟩ := hroot v (Ioo_subset_Icc_self hv)
      exact g4T_strictMono (lt_trans hlo hv.1) hh hs (B.ordered v hv)
    · intro i v hv
      have hv0 : v ≠ 0 := (lt_trans hlo hv.1).ne'
      have hr : DifferentiableAt ℝ (B.root i) v :=
        (B.differentiable i v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
      have h2v : DifferentiableAt ℝ (fun v : ℝ => 2 * v) v := by fun_prop
      have : DifferentiableAt ℝ (fun v => g4T v (B.root i v)) v := by
        unfold g4T
        exact (differentiableAt_const _).sub ((hr.mul ((differentiableAt_const _).sub
          (hr.const_mul 2))).div h2v (mul_ne_zero two_ne_zero hv0))
      exact this.differentiableWithinAt
    · apply continuousOn_finsetSum
      intro i _
      have hfc : ContinuousOn f (Ioo (-1 : ℝ) 1) := hf.2.1.continuousOn
      have hrc := B.continuous i
      have htc : ContinuousOn (fun v => g4T v (B.root i v))
          (Icc (lowerProduct (triangleLength u)) (upperProduct (triangleLength u))) := by
        unfold g4T
        refine continuousOn_const.sub (ContinuousOn.div ?_ ?_ ?_)
        · exact hrc.mul (continuousOn_const.sub (continuousOn_const.mul hrc))
        · exact continuousOn_const.mul continuousOn_id
        · intro v hv
          exact mul_ne_zero two_ne_zero (lt_of_lt_of_le hlo hv.1).ne'
      refine hfc.comp htc fun v hv => ?_
      obtain ⟨hp, hh, hs, hprod⟩ := hroot v hv
      exact g4T_mem_all hp hh hs hprod i
  -- The value at the given triangle.
  have hJu : (∑ i, f (g4T (baryProduct lam) (B.root i (baryProduct lam)))) =
      triangleEdges f u := by
    have hQ' : ∀ z, ∏ i, (z - lam i) = ∏ i, (z - B.root i (baryProduct lam)) := by
      intro z
      rw [← hQ z, ← B.factorization _ hv₀mem z, hC]
    have := g4_roots_sum hQ' (fun x => f (g4T (baryProduct lam) x))
    beta_reduce at this
    rw [← this]
    unfold triangleEdges
    exact Finset.sum_congr rfl fun i _ => by rw [g4T_of hv₀pos.ne' (hlam i).2]
  -- The value at the lower endpoint is the isosceles reference.
  obtain ⟨hr0, hr1, hr2⟩ : B.root 0 (lowerProduct (triangleLength u)) = b / (1 + b) ∧
      B.root 1 (lowerProduct (triangleLength u)) = 1 / (2 * (1 + b)) ∧
      B.root 2 (lowerProduct (triangleLength u)) = 1 / (2 * (1 + b)) := by
    have := B.lowerValues
    rw [hb]
    exact this
  obtain ⟨-, -, hprod⟩ := g4_vieta (B.factorization _ hlo_mem)
  rw [hr0, hr1, hr2] at hprod
  have hb1' : (1 + b) ≠ 0 := by linarith
  have hbne : b ≠ 0 := hb0.ne'
  have e1 : g4T (lowerProduct (triangleLength u)) (b / (1 + b)) = 2 * b ^ 2 - 1 := by
    rw [← hprod]
    unfold g4T
    field_simp
    ring
  have e2 : g4T (lowerProduct (triangleLength u)) (1 / (2 * (1 + b))) = -b := by
    rw [← hprod]
    unfold g4T
    field_simp
    ring
  have hJlo : (∑ i, f (g4T (lowerProduct (triangleLength u))
      (B.root i (lowerProduct (triangleLength u))))) = triangleEdges f (triangleReference b) := by
    rw [Fin.sum_univ_three, hr0, hr1, hr2, e1, e2, g4_ref_edges f hb2]
  refine ⟨?_, fun heq => ?_⟩
  · rw [← hJlo, ← hJu]
    exact (hmono.le_iff_le hlo_mem hv₀mem).2 hv₀mem.1
  -- Equality forces the lower endpoint, hence weights `(β, γ, γ)` up to order.
  rw [← hJlo, ← hJu] at heq
  have hv₀lo : baryProduct lam = lowerProduct (triangleLength u) :=
    hmono.injOn hv₀mem hlo_mem heq.symm
  have hQlo : ∀ z, ∏ i, (z - lam i) =
      (z - b / (1 + b)) * (z - 1 / (2 * (1 + b))) * (z - 1 / (2 * (1 + b))) := by
    intro z
    rw [← hQ z, hv₀lo, ← hC, B.factorization _ hlo_mem z, Fin.prod_univ_three, hr0, hr1, hr2]
  have hz : (b / (1 + b) - lam 0) * (b / (1 + b) - lam 1) * (b / (1 + b) - lam 2) = 0 := by
    have := hQlo (b / (1 + b))
    rw [Fin.prod_univ_three] at this
    rw [this]
    ring
  have hsum : lam 0 + lam 1 + lam 2 = 1 := by
    have := hbary.1
    simpa [Fin.sum_univ_three] using this
  have hprodl : lam 0 * lam 1 * lam 2 =
      b / (1 + b) * (1 / (2 * (1 + b))) * (1 / (2 * (1 + b))) := by
    rw [hprod, ← hv₀lo]
    exact (Fin.prod_univ_three lam).symm
  have hβγ : b / (1 + b) + 2 * (1 / (2 * (1 + b))) = 1 := by
    field_simp
    ring
  have hβpos : 0 < b / (1 + b) := by positivity
  obtain ⟨o0, o1, o2⟩ := g4_opp u
  have hopp : ∀ i, triangleOpposite u i = g4T (lowerProduct (triangleLength u)) (lam i) := by
    intro i
    rw [← hv₀lo]
    exact g4T_of hv₀pos.ne' (hlam i).2
  have d12 : dot (u 1) (u 2) = g4T (lowerProduct (triangleLength u)) (lam 0) := by
    rw [← o0, hopp]
  have d02 : dot (u 0) (u 2) = g4T (lowerProduct (triangleLength u)) (lam 1) := by
    rw [g4_dot_comm, ← o1, hopp]
  have d01 : dot (u 0) (u 1) = g4T (lowerProduct (triangleLength u)) (lam 2) := by
    rw [← o2, hopp]
  obtain ⟨-, r01, r02, r12⟩ := g4_ref_dot hb2
  have s10 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have s11 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have s12 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have s20 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have s21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have s22 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  rcases mul_eq_zero.1 hz with hz' | hz2
  · rcases mul_eq_zero.1 hz' with hz0 | hz1
    · have hl0 : lam 0 = b / (1 + b) := by linarith
      obtain ⟨hl1, hl2⟩ := g4_pair (x := lam 1) (y := lam 2) (s := 1 / (2 * (1 + b)))
        (by linarith) (mul_left_cancel₀ hβpos.ne'
          (by linear_combination hprodl - (lam 1 * lam 2) * hl0))
      refine g4_finish hb2 hunit (Equiv.refl _) ?_ ?_ ?_ <;> simp only [Equiv.refl_apply]
      · rw [d01, hl2, e2, r01]
      · rw [d02, hl1, e2, r02]
      · rw [d12, hl0, e1, r12]
    · have hl1 : lam 1 = b / (1 + b) := by linarith
      obtain ⟨hl0, hl2⟩ := g4_pair (x := lam 0) (y := lam 2) (s := 1 / (2 * (1 + b)))
        (by linarith) (mul_left_cancel₀ hβpos.ne'
          (by linear_combination hprodl - (lam 0 * lam 2) * hl1))
      refine g4_finish hb2 hunit (Equiv.swap 0 1) ?_ ?_ ?_
      · rw [s10, s11, d01, hl2, e2, g4_dot_comm, r01]
      · rw [s10, s12, d02, hl1, e1, r12]
      · rw [s11, s12, d12, hl0, e2, r02]
  · have hl2 : lam 2 = b / (1 + b) := by linarith
    obtain ⟨hl0, hl1⟩ := g4_pair (x := lam 0) (y := lam 1) (s := 1 / (2 * (1 + b)))
      (by linarith) (mul_left_cancel₀ hβpos.ne'
        (by linear_combination hprodl - (lam 0 * lam 1) * hl2))
    refine g4_finish hb2 hunit (Equiv.swap 0 2) ?_ ?_ ?_
    · rw [s20, s21, d01, hl2, e1, g4_dot_comm, r12]
    · rw [s20, s22, d02, hl1, e2, g4_dot_comm, r02]
    · rw [s21, s22, d12, hl0, e2, g4_dot_comm, r01]

/-- The comparison, assuming the root branches of G-15. -/
private theorem g4_of (h15 : CenteredTriangleBranches) : TriangleEdgeComparison where
  comparison f u n hf hu hpos := by
    intro b
    have hunit : ∀ i, dot (u i) (u i) = 1 := fun i => (hu.2.2 i).1
    have hback : (∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 3)),
        OrthogonalMap L ∧ ∀ i, u i = L (triangleReference b (π i))) →
        triangleEdges f (triangleReference b) = triangleEdges f u := by
      rintro ⟨L, π, hL, hLu⟩
      have hu' : u = fun i => L (triangleReference b (π i)) := funext hLu
      rw [hu', g4_edges_orth f hL (fun i => triangleReference b (π i)),
        g4_edges_perm f (triangleReference b) π]
    rcases (show 0 ≤ triangleLength u from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
    · obtain ⟨heq, hcong⟩ := g4_zero_case f hunit h0.symm (b := b) rfl
      exact ⟨heq.le, fun _ => hcong, hback⟩
    · obtain ⟨hle, hfwd⟩ := g4_pos_case h15 hf hu hpos h0 (b := b) rfl
      exact ⟨hle, hfwd, hback⟩

/-- G-4. The three fixed edges are bounded below by the isosceles reference triangle, with
equality exactly for congruent triangles. -/
theorem g4 : TriangleEdgeComparison := g4_of g15

end

end FivePointMonotone.Solutions.Geometry
