import FivePointMonotone.Solutions.Foundation.F7
import FivePointMonotone.Solutions.Geometry.G20
import FivePointMonotone.Solutions.Geometry.G21
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Fin.Rev

namespace FivePointMonotone.Solutions.Geometry
open FivePointMonotone.Foundation FivePointMonotone.Geometry Finset Equiv
open scoped Matrix
noncomputable section

namespace Neighbors

/-- An orthogonal stabilizer is already detected by the labelled Gram matrix. -/
theorem trivial {X : Config} (hx : Valid X) (ha : ¬ HasOrthogonalSymmetry X)
    (π : Perm Vertex) (hπ : ∀ i j, ip X (π i) (π j) = ip X i j) : π = Equiv.refl _ := by
  obtain ⟨L,hL,h⟩ := (Foundation.f7.realizable (X ∘ π) X (Equiv.refl _)).mp hπ
  apply Equiv.ext
  intro i
  apply hx.2
  change X (π i) = X i
  have he : X (π i) = L (X i) := h i
  by_contra hn
  exact ha ⟨L,π,hL,⟨X i,he.symm.trans_ne hn⟩,fun j => (h j).symm⟩

lemma forbidden {X : Config} (hx : Valid X) (ha : ¬ HasOrthogonalSymmetry X)
    (π τ : Perm Vertex) (hτ : τ 1 = 2)
    (h : ∀ i j, ip X (π (τ i)) (π (τ j)) = ip X (π i) (π j)) : False := by
  have e := trivial hx ha (π.symm.trans (τ.trans π)) (by
    intro i j
    simpa using h (π.symm i) (π.symm j))
  have hh := DFunLike.congr_fun e (π 1)
  simp [hτ] at hh

lemma sym (X : Config) (i j) : ip X i j = ip X j i := dotProduct_comm _ _

/-- Project the center's stress equation onto the chord of two
equidistant neighbors. The two corresponding forces cancel. -/
lemma balance {f : ℝ → ℝ} {X : Config} (hx : Valid X) (hb : TangentBalance f X)
    (π : Perm Vertex) (he : ip X (π 0) (π 1) = ip X (π 0) (π 2)) :
    (ip X (π 1) (π 3) - ip X (π 2) (π 3)) * force f X (π 3) (π 0) +
    (ip X (π 1) (π 4) - ip X (π 2) (π 4)) * force f X (π 4) (π 0) = 0 := by
  let d := X (π 1) - X (π 2)
  have ed (i) : d ⬝ᵥ X i = ip X (π 1) i - ip X (π 2) i := sub_dotProduct _ _ _
  have h := congrArg (fun v => d ⬝ᵥ v) (g13.stressKernel _ _ hx.1 hb (π 0))
  unfold weightedSum at h
  rw [← Equiv.sum_comp π] at h
  have hn (i : Vertex) (hi : i ≠ 0) : stress f X (π i) (π 0) = force f X (π i) (π 0) :=
    ite_eq_right (π.injective.ne hi)
  have hs : force f X (π 1) (π 0) = force f X (π 2) (π 0) := by
    unfold force
    rw [sym X (π 1),sym X (π 2),he]
  have diag (i) : ip X i i = 1 := hx.1 i
  simp only [Fin.sum_univ_succ, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ed, dotProduct_zero] at h
  norm_num [hn 1 (by decide), hn 2 (by decide), hn 3 (by decide), hn 4 (by decide),
    sym X (π 1) (π 0), sym X (π 2) (π 0), sym X (π 2) (π 1), diag, he, hs] at h
  linarith only [h]

/-- Two equal pairs would make the cross block of the Gram matrix
have equal row sums and equal column sums. Its opposite entries then
agree, and the simultaneous transposition preserves the whole matrix. -/
theorem twoPairs {f : ℝ → ℝ} {X : Config} (hx : Valid X) (ha : ¬ HasOrthogonalSymmetry X)
    (hs : SmoothAtEdges f X) (hb : TangentBalance f X) (π : Perm Vertex)
    (h₁ : ip X (π 0) (π 1) = ip X (π 0) (π 2)) (h₂ : ip X (π 0) (π 3) = ip X (π 0) (π 4)) :
    False := by
  have rows (p : Perm Vertex) (he : ip X (p 0) (p 1) = ip X (p 0) (p 2))
      (he' : ip X (p 0) (p 3) = ip X (p 0) (p 4)) :
      ip X (p 1) (p 3) - ip X (p 2) (p 3) + (ip X (p 1) (p 4) - ip X (p 2) (p 4)) = 0 := by
    have hw : force f X (p 3) (p 0) = force f X (p 4) (p 0) := by
      unfold force
      rw [sym X (p 3), sym X (p 4), he']
    have h := balance hx hb p he
    rw [hw, ← add_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (hs _ _ (p.injective.ne (by decide : (4 : Vertex) ≠ 0))).2.ne'
  have hr := rows π h₁ h₂
  have hc : ip X (π 3) (π 1) - ip X (π 4) (π 1) + (ip X (π 3) (π 2) - ip X (π 4) (π 2)) = 0 :=
    rows (((swap 1 3).trans (swap 2 4)).trans π) h₂ h₁
  rw [sym X (π 3) (π 1), sym X (π 4) (π 1), sym X (π 3) (π 2), sym X (π 4) (π 2)] at hc
  have e₁ : ip X (π 1) (π 3) = ip X (π 2) (π 4) := by linarith only [hr,hc]
  have e₂ : ip X (π 1) (π 4) = ip X (π 2) (π 3) := by linarith only [hr,hc]
  have diag (i) : ip X i i = 1 := hx.1 i
  apply forbidden hx ha π ((swap 1 2).trans (swap 3 4)) (by decide)
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swap_apply_def,diag,sym X,h₁,h₂,e₁,e₂] <;> exact h₁.symm.trans (sym X _ _)

/-- Ranks need not be consecutive. Inclusion compares both endpoints,
which is enough to compare the lengths in the original metric. -/
lemma gap_le {X : Config} {r : Vertex → Vertex → ℕ} (hr : RealizesRanks X r)
    {a b i j : Vertex} (hai : a ≠ i) (hbi : b ≠ i) (haj : a ≠ j) (hbj : b ≠ j)
    (hneg : (ip X a i - ip X b i) * (ip X a j - ip X b j) < 0)
    (h : gap r a b i ⊆ gap r a b j) :
    |ip X a i - ip X b i| ≤ |ip X a j - ip X b j| := by
  have le {u v w z : Vertex} (hu : u ≠ v) (hw : w ≠ z) (hle : r u v ≤ r w z) :
      ip X u v ≤ ip X w z := le_of_not_gt fun e => hle.not_gt ((hr _ _ _ _ hw hu).1.mpr e)
  unfold gap at h
  rcases mul_neg_iff.mp hneg with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · have ri := (hr _ _ _ _ hbi hai).1.mpr (sub_pos.mp hi)
    have rj := (hr _ _ _ _ haj hbj).1.mpr (sub_neg.mp hj)
    rw [min_eq_right ri.le, max_eq_left ri.le, min_eq_left rj.le, max_eq_right rj.le] at h
    obtain ⟨hu,hl⟩ := (Set.Ioc_subset_Ioc_iff ri).mp h
    rw [abs_of_pos hi, abs_of_neg hj, neg_sub]
    exact sub_le_sub (le hai hbj hu) (le haj hbi hl)
  · have ri := (hr _ _ _ _ hai hbi).1.mpr (sub_neg.mp hi)
    have rj := (hr _ _ _ _ hbj haj).1.mpr (sub_pos.mp hj)
    rw [min_eq_left ri.le, max_eq_right ri.le, min_eq_right rj.le, max_eq_left rj.le] at h
    obtain ⟨hu,hl⟩ := (Set.Ioc_subset_Ioc_iff ri).mp h
    rw [abs_of_neg hi, abs_of_pos hj, neg_sub]
    exact sub_le_sub (le hbi haj hu) (le hbj hai hl)

lemma force_increasing {f : ℝ → ℝ} (hf : StrictAnalytic f) :
    StrictMonoOn (deriv f) interiorInterval := by
  have hc : ContDiffOn ℝ 2 (deriv f) (Set.Ioo (-1 : ℝ) 1) :=
    (show ContDiffOn ℝ 3 f (Set.Ioo (-1 : ℝ) 1) from hf.2.1).deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc.continuousOn ?_
  rw [interior_Ioo]
  exact fun t ht => (hf.2.2.2.2 t ht).2.1

lemma shorter {x y u v : ℝ} (hx : 0 < u) (hy : 0 < v) (h : x*u + y*v = 0)
    (hneg : x*y < 0) (hu : u < v) : |y| < |x| := by
  have e := congrArg abs (eq_neg_of_add_eq_zero_left h)
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hy] at e
  have hp : 0 < |y| := abs_pos.mpr (right_ne_zero_of_mul hneg.ne)
  exact lt_of_mul_lt_mul_right (by rw [e]; exact mul_lt_mul_of_pos_left hu hp) hx.le

lemma perm_stress (f : ℝ → ℝ) (X : Config) (π : Perm Vertex) (i j) :
    stress f (X ∘ π) i j = stress f X (π i) (π j) := by
  by_cases h : i = j
  · subst j
    simp only [stress, ↓reduceIte, ← filter_ne, sum_filter]
    rw [← Equiv.sum_comp π (fun k => if π i ≠ k then ip X (π i) k * force f X (π i) k else 0)]
    simp [ip, force]
  · simp [stress,h,ip,force]

/-- A permutation and a change of orientation commute with the
stress decomposition, including its uniqueness clause. -/
def relabel {f : ℝ → ℝ} {X : Config} (d : StressData f X) (π : Perm Vertex)
    (σ : ℝ) (hσ : σ * σ = 1) : StressData f (X ∘ π) := by
  have scale : stressScale f (X ∘ π) = stressScale f X := by
    unfold stressScale
    simp_rw [perm_stress]
    rw [← Equiv.sum_comp π (fun i => ∑ j, stress f X i j)]
    exact sum_congr rfl fun i _ => Equiv.sum_comp π (stress f X (π i))
  have e : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  refine {
    θ := fun i => d.θ (π i)
    ξ := fun i => σ * d.ξ (π i)
    τ := d.τ
    thetaPos := fun i => d.thetaPos _
    thetaSum := (Equiv.sum_comp π d.θ).trans d.thetaSum
    thetaKernel := (Equiv.sum_comp π (fun i => d.θ i • X i)).trans d.thetaKernel
    xiNonzero := ?_
    xiSum := ?_
    xiKernel := ?_
    tauPos := d.tauPos
    scalePos := scale.symm ▸ d.scalePos
    thetaFormula := ?_
    decomposition := ?_
    affineLine := ?_ }
  · intro h
    apply d.xiNonzero
    funext i
    simpa [e] using congrFun h (π.symm i)
  · rw [← mul_sum, Equiv.sum_comp π d.ξ, d.xiSum, mul_zero]
  · unfold weightedSum
    simp only [mul_smul, Function.comp_apply]
    rw [← smul_sum, Equiv.sum_comp π (fun i => d.ξ i • X i),
      show (∑ i, d.ξ i • X i) = 0 from d.xiKernel, smul_zero]
  · intro i
    simp_rw [perm_stress,scale]
    exact (Equiv.sum_comp π (stress f X (π i))).trans (d.thetaFormula _)
  · intro i j
    rw [perm_stress,scale,d.decomposition]
    have a : d.τ * (σ * d.ξ (π i)) * (σ * d.ξ (π j)) =
        (σ * σ) * (d.τ * d.ξ (π i) * d.ξ (π j)) := by ring
    rw [a,hσ,one_mul]
  · intro w hw hz
    obtain ⟨k,hk⟩ := d.affineLine (w ∘ π.symm) (by
      unfold weightedSum
      rw [← Equiv.sum_comp π]
      simpa [weightedSum] using hw) ((Equiv.sum_comp π.symm w).trans hz)
    refine ⟨k / σ,?_⟩
    funext i
    simpa [Pi.smul_apply,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ e] using congrFun hk (π i)

lemma opposite {X : Config} (hs : BisectorSides X) (π : Perm Vertex)
    (he : ip X (π 0) (π 1) = ip X (π 0) (π 2)) :
    (ip X (π 1) (π 3) - ip X (π 2) (π 3)) * (ip X (π 1) (π 4) - ip X (π 2) (π 4)) < 0 := by
  obtain ⟨k,l,hk,hk',hl,hl',hu,hv⟩ := hs (π 1) (π 2) (π.injective.ne (by decide))
  have aux (t : Vertex) (ha : t ≠ π 1) (hb : t ≠ π 2) (hc : ip X (π 1) t ≠ ip X (π 2) t) :
      t = π 3 ∨ t = π 4 := by
    obtain ⟨i,rfl⟩ := π.surjective t
    have hz : i ≠ 0 := by
      rintro rfl
      exact hc ((sym X _ _).trans (he.trans (sym X _ _)))
    have cases : ∀ i : Vertex, i ≠ 0 → i ≠ 1 → i ≠ 2 → i = 3 ∨ i = 4 := by decide
    exact (cases i hz (fun e => ha (congrArg π e)) (fun e => hb (congrArg π e))).imp
      (congrArg π) (congrArg π)
  rcases aux k hk hk' hu.ne' with rfl | rfl <;> rcases aux l hl hl' hv.ne with rfl | rfl
  · exact (hu.not_ge hv.le).elim
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hu) (sub_neg.mpr hv)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hv) (sub_pos.mpr hu)
  · exact (hu.not_ge hv.le).elim

/-- Reverse vertex order and negate the affine relation. This reverses
each comparison twice, and restores the positive Plücker orientation. -/
theorem reversal {f : ℝ → ℝ} {X : Config} (d : OrderedGaleData f X) :
    Nonempty (OrderedGaleData f (fun i => X i.rev)) := by
  let e := relabel d.data Fin.revPerm (-1) (by norm_num)
  have ord : StrictMono (galeRatio e) := by
    intro i j hij
    change (-1 * d.data.ξ i.rev) / d.data.θ i.rev < (-1 * d.data.ξ j.rev) / d.data.θ j.rev
    rw [neg_one_mul,neg_one_mul,neg_div,neg_div,neg_lt_neg_iff]
    exact d.orderedRatio (Fin.rev_lt_rev.mpr hij)
  have det : tripleDet (fun i => X i.rev) 0 1 2 ≠ 0 := by
    obtain ⟨s,hs,hd⟩ := d.complementary
    have h : tripleDet X 2 3 4 = s * (-1 : ℝ)^(2+3+4 : ℕ) * plucker d.data 0 1 :=
      hd 2 3 4 (by decide) (by decide)
    have eq : tripleDet (fun i => X i.rev) 0 1 2 = -tripleDet X 2 3 4 := by
      change tripleDet X 4 3 2 = _
      unfold tripleDet
      refine (Matrix.det_fin_three _).trans (Eq.trans ?_ (congrArg Neg.neg (Matrix.det_fin_three _).symm))
      simp
      ring
    rw [eq,h]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs (by norm_num)) (d.positive 0 1 (by decide)).ne')
  refine ⟨⟨e,ord,?_,g21.positive _ _ e ord,?_,g21.gramKernel _ _ e,
    g21.xiFromP _ _ e,g21.complementary _ _ e det⟩⟩
  · intro i j hij
    change -1 * d.data.ξ i.rev < -1 * d.data.ξ j.rev
    simpa using neg_lt_neg (d.orderedXi (Fin.rev_lt_rev.mpr hij))
  · intro i j lo hi hji hli hlj hhi hhj h
    have a := d.edgeOrder j.rev i.rev hi.rev lo.rev (Fin.rev_lt_rev.mpr hji)
      (Fin.rev_injective.ne hhj) (Fin.rev_injective.ne hhi)
      (Fin.rev_injective.ne hlj) (Fin.rev_injective.ne hli) (by
        intro k hk hk'
        obtain ⟨l,rfl⟩ := Fin.rev_surjective k
        have z := h l (fun e => hk' (congrArg Fin.rev e)) (fun e => hk (congrArg Fin.rev e))
        exact ⟨Fin.rev_le_rev.mpr z.2,Fin.rev_le_rev.mpr z.1⟩)
    exact a.symm

end Neighbors

open Neighbors in
theorem g12 : EqualNeighborScreen where
  twoPairs := by
    rintro f c X π hf ⟨n,hn,hp⟩ hm hs hb he
    exact twoPairs hm.1.1 (Bisect.asymmetric hf ⟨n,by omega,hp⟩ hm) hs hb π he
  equalNeighbor := by
    rintro f c X r π hf ⟨n,hn,hp⟩ hm hs hb hr he
    have hp' : PositiveAtLeast 2 c := ⟨n,by omega,hp⟩
    have hd := Foundation.f2.strictness _ _ hf hp'
    have ne {i j : Vertex} (h : i ≠ j) := π.injective.ne h
    have h₃ := ne (by decide : (3 : Vertex) ≠ 0)
    have h₄ := ne (by decide : (4 : Vertex) ≠ 0)
    have hu : 0 < force f X (π 3) (π 0) := (hs _ _ h₃).2
    have hv : 0 < force f X (π 4) (π 0) := (hs _ _ h₄).2
    have hz := balance hm.1.1 hb π he
    have ht := opposite (Bisect.sides hf hp' hm hs hb) π he
    refine ⟨hz,ht,?_,?_,?_⟩
    · intro h hsub
      have lt := force_increasing hd (Bisect.interior hd hm h₃) (Bisect.interior hd hm h₄)
        ((hr _ _ _ _ h₃ h₄).1.mp h)
      exact (shorter hu hv hz ht lt).not_ge (gap_le hr (a := π 1) (b := π 2)
        (i := π 3) (j := π 4) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) ht hsub)
    · intro h hsub
      have lt := force_increasing hd (Bisect.interior hd hm h₄) (Bisect.interior hd hm h₃)
        ((hr _ _ _ _ h₄ h₃).1.mp h)
      rw [add_comm] at hz
      rw [mul_comm] at ht
      exact (shorter hv hu hz ht lt).not_ge (gap_le hr (a := π 1) (b := π 2)
        (i := π 4) (j := π 3) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) ht hsub)
    · intro h
      have e := (hr _ _ _ _ h₃ h₄).2.mp h
      rw [Neighbors.sym X (π 3), Neighbors.sym X (π 4)] at e
      exact (twoPairs hm.1.1 (Bisect.asymmetric hf hp' hm) hs hb π he e).elim
  trivialGramAutomorphisms := by
    rintro f c X π hf ⟨n,hn,hp⟩ hm
    exact trivial hm.1.1 (Bisect.asymmetric hf ⟨n,by omega,hp⟩ hm) π
  reversal := fun _ _ => reversal

end
end FivePointMonotone.Solutions.Geometry
