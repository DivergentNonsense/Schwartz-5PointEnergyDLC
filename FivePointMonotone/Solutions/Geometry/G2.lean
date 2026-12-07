import FivePointMonotone.Solutions.Geometry.G1
import FivePointMonotone.Solutions.Geometry.G13
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry FivePointMonotone.Foundation Finset

noncomputable section

private lemma symmetric (f : ℝ → ℝ) (X : Config) (i j : Vertex) :
    stress f X i j = stress f X j i := by
  by_cases hij : i = j
  · rw [hij]
  · have he : ip X i j = ip X j i := dotProduct_comm (X i) (X j)
    simp [stress, hij, Ne.symm hij, force, he]

private lemma row_pos {f : ℝ → ℝ} {X : Config} (hx : Valid X)
    (hs : SmoothAtEdges f X) (i : Vertex) : 0 < ∑ j, stress f X i j := by
  rw [← sum_erase_add _ (fun j => stress f X i j) (mem_univ i),
    show stress f X i i = _ from ite_eq_left rfl, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_pos (fun j hj => ?_) (by
    rw [← card_pos, card_erase_of_mem (mem_univ i)]
    decide)
  have hij := (mem_erase.mp hj).1.symm
  rw [show stress f X i j = force f X i j from ite_eq_right hij]
  exact sub_pos.mpr (mul_lt_of_lt_one_left (hs i j hij).2 (Foundation.f1.bounds X hx i j hij).2)

private lemma scale_pos {f : ℝ → ℝ} {X : Config} (hx : Valid X) (hs : SmoothAtEdges f X) :
    0 < stressScale f X := sum_pos (fun i _ => row_pos hx hs i) univ_nonempty

private def positions (X : Config) : Weights →ₗ[ℝ] Point where
  toFun := weightedSum X
  map_add' u v := by simp [weightedSum, add_smul, sum_add_distrib]
  map_smul' c u := by simp [weightedSum, smul_sum, smul_smul]

private def total : Weights →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w i
  map_add' u v := by simp [sum_add_distrib]
  map_smul' c u := by simp [mul_sum]

/-- A normalized kernel vector supplies the last coordinate of the augmented map. -/
private lemma affine_line {X : Config} (hspan : FullSpan X) {θ ξ : Weights}
    (ht : positions X θ = 0) (ht1 : total θ = 1) (hξ : positions X ξ = 0)
    (hξ0 : total ξ = 0) (hξne : ξ ≠ 0) (w : Weights) (hw : positions X w = 0)
    (hw0 : total w = 0) : ∃ k : ℝ, w = k • ξ := by
  have hrange : LinearMap.range (positions X) = ⊤ := by
    refine top_unique ?_
    rw [← show Submodule.span ℝ (Set.range X) = ⊤ from hspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    change weightedSum X (fun j => if j = i then 1 else 0) = X i
    simp [weightedSum, ite_smul]
  let A := (positions X).prod total
  have ha : LinearMap.range A = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨x,c⟩
    obtain ⟨u,hu⟩ := LinearMap.range_eq_top.mp hrange x
    refine ⟨u + (c - total u) • θ, Prod.ext ?_ ?_⟩
    · change positions X (u + (c - total u) • θ) = x
      rw [map_add, map_smul, hu, ht, smul_zero, add_zero]
    · change total (u + (c - total u) • θ) = c
      rw [map_add, map_smul, ht1, smul_eq_mul]
      ring
  have hdim : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    have hd := A.finrank_range_add_finrank_ker
    rw [ha, finrank_top, Module.finrank_prod] at hd
    norm_num [Point, Weights, Vertex, Module.finrank_pi] at hd
    omega
  let z : LinearMap.ker A := ⟨ξ, LinearMap.mem_ker.mpr (Prod.ext hξ hξ0)⟩
  let y : LinearMap.ker A := ⟨w, LinearMap.mem_ker.mpr (Prod.ext hw hw0)⟩
  have hz : z ≠ 0 := fun h => hξne (congrArg Subtype.val h)
  obtain ⟨k,hk⟩ := exists_smul_eq_of_finrank_eq_one hdim hz y
  exact ⟨k, congrArg Subtype.val hk.symm⟩

private lemma barycenter {f : ℝ → ℝ} {X : Config} (hx : Valid X)
    (hs : SmoothAtEdges f X) (hb : TangentBalance f X) :
    ∃ θ : Weights, (∀ i, 0 < θ i) ∧ total θ = 1 ∧ positions X θ = 0 ∧
      ∀ i, (∑ j, stress f X i j) = stressScale f X * θ i := by
  have hl := scale_pos hx hs
  let r : Weights := fun i => ∑ j, stress f X i j
  have hr : positions X r = 0 := by
    change ∑ i, (∑ j, stress f X i j) • X i = 0
    simp_rw [sum_smul]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => g13.stressKernel f X hx.1 hb j
  refine ⟨(stressScale f X)⁻¹ • r, fun i => mul_pos (inv_pos.mpr hl) (row_pos hx hs i),
    ?_, by rw [map_smul, hr, smul_zero], fun i => ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hl.ne'
  · exact (mul_inv_cancel_left₀ hl.ne' (r i)).symm

/-- After removing the barycentric term, subtract the two columns singled out
by the negative direction. This gives both the affine relation and its scale. -/
private lemma stress_data {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f) (hx : Valid X)
    (hspan : FullSpan X) (hs : SmoothAtEdges f X) (hb : TangentBalance f X) :
    Nonempty (StressData f X) := by
  obtain ⟨θ,hpos,ht1,ht,hrow⟩ := barycenter hx hs hb
  let L := stressScale f X
  have hl : 0 < L := scale_pos hx hs
  let B := fun i j => stress f X i j - L * θ j * θ i
  have sym (i j) : B i j = B j i := by
    unfold B
    rw [symmetric f X i j]
    ring
  let col := fun j i => B i j
  have split (j) : col j = (fun i => stress f X i j) - (L * θ j) • θ := rfl
  have hker (j) : positions X (col j) = 0 := by
    rw [split, map_sub, map_smul, ht, smul_zero, sub_zero]
    exact g13.stressKernel f X hx.1 hb j
  have hsum (j) : total (col j) = 0 := by
    rw [split, map_sub, map_smul, ht1, smul_eq_mul, mul_one]
    change (∑ i, stress f X i j) - L * θ j = 0
    rw [sum_congr rfl (fun i _ => symmetric f X i j), hrow, sub_self]
  obtain ⟨a,b,hneg⟩ := negativePair hx hf hs
  simp only [stressQuadratic, mul_sub, sub_mul, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at hneg
  let ξ := col a - col b
  let D := ξ a - ξ b
  have hd : D < 0 := by
    have he : D = stress f X a a - stress f X b a - (stress f X a b - stress f X b b) -
        L * (θ a - θ b)^2 := by
      dsimp [D, ξ, col, B]
      ring
    rw [he]
    exact sub_neg.mpr (hneg.trans_le (mul_nonneg hl.le (sq_nonneg _)))
  have hne : ξ ≠ 0 := fun h => hd.ne (by simp [D, h])
  have hξ : positions X ξ = 0 := by rw [show ξ = _ from rfl, map_sub, hker, hker, sub_self]
  have hξ0 : total ξ = 0 := by rw [show ξ = _ from rfl, map_sub, hsum, hsum, sub_self]
  have line := affine_line hspan ht ht1 hξ hξ0 hne
  have factor (i j) : D * B i j = ξ i * ξ j := by
    obtain ⟨k,hk⟩ := line (col j) (hker j) (hsum j)
    have hcol (p) : B p j = k * ξ p := congrFun hk p
    have hj : ξ j = k * D := by
      change B j a - B j b = k * (ξ a - ξ b)
      rw [sym j a, sym j b, hcol, hcol, mul_sub]
    rw [hcol, hj]
    ring
  refine ⟨⟨θ, ξ, (-D)⁻¹ / L, hpos, ht1, ht, hne, hξ0, hξ,
    div_pos (inv_pos.mpr (neg_pos.mpr hd)) hl, hl, hrow, ?_, line⟩⟩
  intro i j
  change stress f X i j = L * _
  have he := factor i j
  unfold B at he
  field_simp [hd.ne, hl.ne']
  linarith only [he]

theorem g2 : StressDecomposition where
  existsData _ _ := stress_data
  signs f X hf hx _ hs hb := by
    refine ⟨⟨fun _ => 1, ?_⟩, g1.negativeStress f X hx hf hs hb⟩
    simpa only [stressQuadratic, stressScale, one_mul, mul_one] using scale_pos hx hs

end
end FivePointMonotone.Solutions.Geometry
