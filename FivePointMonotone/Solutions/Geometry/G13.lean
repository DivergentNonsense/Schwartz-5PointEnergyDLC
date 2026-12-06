import FivePointMonotone.TaskStatements.Geometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry Filter Finset
open scoped Topology

noncomputable section

/-- Split the derivative of each unordered edge between its two ends. -/
private lemma ends (g : Vertex → Vertex → ℝ) :
    ∑ e ∈ pairs, (g e.1 e.2 + g e.2 e.1) = ∑ i, ∑ j ∈ univ.erase i, g i j := by
  rw [sum_add_distrib, pairs, sum_filter, sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm (f := fun i j =>
      if i < j then g j i else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← filter_ne, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

private def move (x z : Point) (s : ℝ) : Point :=
  (Real.sqrt (1 + s^2 * (z ⬝ᵥ z)))⁻¹ • (x + s • z)

@[simp] private lemma move_zero (x z : Point) : move x z 0 = x := by simp [move]

private lemma move_unit {x z : Point} (hx : x ⬝ᵥ x = 1) (hz : x ⬝ᵥ z = 0) (s : ℝ) :
    move x z s ⬝ᵥ move x z s = 1 := by
  have hzz : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _
  have hp : 0 < 1 + s^2 * (z ⬝ᵥ z) := by positivity
  have h : (x + s • z) ⬝ᵥ (x + s • z) = 1 + s^2 * (z ⬝ᵥ z) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hx, dotProduct_comm z x, hz]
    ring
  unfold move
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, h,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private lemma move_deriv (x z : Point) : HasDerivAt (move x z) z 0 := by
  have h : HasDerivAt (fun s : ℝ => 1 + s^2 * (z ⬝ᵥ z)) 0 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const (z ⬝ᵥ z)).const_add 1
  have h' := (h.sqrt (by simp)).fun_inv (by simp)
  refine hasDerivAt_pi.mpr fun k => ?_
  have hk := ((hasDerivAt_id' (0 : ℝ)).mul_const (z k)).const_add (x k)
  exact (h'.fun_mul hk).congr_deriv (by simp)

private lemma edge_deriv (x y v w : Point) :
    HasDerivAt (fun s => move x v s ⬝ᵥ move y w s) (v ⬝ᵥ y + w ⬝ᵥ x) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun k _ =>
    ((hasDerivAt_pi.mp (move_deriv x v)) k).fun_mul ((hasDerivAt_pi.mp (move_deriv y w)) k)
  simpa only [move_zero, sum_add_distrib, dotProduct, mul_comm] using h

private def tangent (f : ℝ → ℝ) (X : Config) (i : Vertex) : Point :=
  ∑ j ∈ univ.erase i, force f X i j • (X j - ip X i j • X i)

private lemma tangent_orthogonal (f : ℝ → ℝ) {X : Config} (hX : OnSphere X) (i : Vertex) :
    X i ⬝ᵥ tangent f X i = 0 := by
  have hx : X i ⬝ᵥ X i = 1 := hX i
  simp [tangent, dotProduct_sum, dotProduct_smul, dotProduct_sub, hx,
    show ∀ j, ip X i j = X i ⬝ᵥ X j from fun _ => rfl]

private lemma force_symm (f : ℝ → ℝ) (X : Config) (i j : Vertex) :
    force f X i j = force f X j i :=
  congrArg (deriv f) (dotProduct_comm (X i) (X j))

/-- Vary all five vertices at once, with arbitrary tangential velocities. -/
private lemma first_variation {f : ℝ → ℝ} {X : Config} (hmin : IsLocalSphereMinimizer f X)
    (hf : SmoothAtEdges f X) (v : Config) (hv : ∀ i, X i ⬝ᵥ v i = 0) :
    ∑ i, v i ⬝ᵥ tangent f X i = 0 := by
  let Y := fun s : ℝ => fun i => move (X i) (v i) s
  have h0 : Y 0 = X := by funext i; exact move_zero _ _
  have ht : Tendsto Y (𝓝 0) (𝓝 X) := tendsto_pi_nhds.mpr fun i => by
    simpa only [move_zero] using (move_deriv (X i) (v i)).continuousAt.tendsto
  have hinj : ∀ᶠ Z : Config in 𝓝 X, Function.Injective Z := by
    suffices ∀ᶠ Z : Config in 𝓝 X, ∀ i j, i ≠ j → Z i ≠ Z j from
      this.mono fun _ h _ _ e => by_contra fun ne => h _ _ ne e
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    · exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
        (hmin.1.2.ne h)).mono fun _ hne _ => hne
  have hm : IsLocalMin (fun s => energy f (Y s)) 0 := by
    filter_upwards [ht.eventually hmin.2, ht.eventually hinj] with s hs hi
    change energy f (Y 0) ≤ energy f (Y s)
    rw [h0]
    exact hs ⟨fun i => move_unit (hmin.1.1 i) (hv i) s, hi⟩
  let g := fun i j => force f X i j * (v i ⬝ᵥ X j)
  have hd (e : Vertex × Vertex) (he : e ∈ pairs) :
      HasDerivAt (fun s => f (ip (Y s) e.1 e.2)) (g e.1 e.2 + g e.2 e.1) 0 := by
    obtain ⟨i,j⟩ := e
    have hij : i < j := (mem_filter.mp he).2
    have hi : HasDerivAt (fun s => ip (Y s) i j) (v i ⬝ᵥ X j + v j ⬝ᵥ X i) 0 :=
      edge_deriv _ _ _ _
    have df : HasDerivAt f (force f X i j) (ip (Y 0) i j) := by
      rw [h0]
      exact ((hf i j hij.ne).1.differentiableAt (by norm_num)).hasDerivAt
    have hcomp := HasDerivAt.comp (h := fun s => ip (Y s) i j) (h₂ := f) 0 df hi
    exact hcomp.congr_deriv (by dsimp [g]; rw [force_symm f X j i, mul_add])
  have h := hm.hasDerivAt_eq_zero (HasDerivAt.fun_sum hd)
  rw [ends] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [tangent, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_comm (v i) (X i), hv i]
  simp [g]

private lemma balance (f : ℝ → ℝ) (X : Config) (hmin : IsLocalSphereMinimizer f X)
    (hf : SmoothAtEdges f X) : TangentBalance f X := by
  have h := first_variation hmin hf (tangent f X) (tangent_orthogonal f hmin.1.1)
  have hpos (i : Vertex) (_ : i ∈ univ) : 0 ≤ tangent f X i ⬝ᵥ tangent f X i :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  exact fun i => dotProduct_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hpos).mp h i (mem_univ i))

private lemma stress_column (f : ℝ → ℝ) (X : Config) (j : Vertex) :
    weightedSum X (fun i => stress f X i j) = tangent f X j := by
  have diag : stress f X j j = -∑ k ∈ univ.erase j, ip X j k * force f X j k := by
    simp [stress]
  change (∑ i, stress f X i j • X i) = _
  unfold tangent
  rw [← sum_erase_add _ (fun i => stress f X i j • X i) (mem_univ j), diag, neg_smul,
    ← sub_eq_add_neg, sum_smul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hij := (mem_erase.mp hi).1
  have off : stress f X i j = force f X i j := by simp [stress, hij]
  rw [off, force_symm f X i j, smul_sub, smul_smul, mul_comm]

theorem g13 : SphereStationarity where
  balance := balance
  stressKernel f X _ h j := (stress_column f X j).trans (h j)

end
end FivePointMonotone.Solutions.Geometry
