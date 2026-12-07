import FivePointMonotone.Solutions.Geometry.G2
import FivePointMonotone.Solutions.Geometry.G12
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace FivePointMonotone.Solutions.Geometry
open FivePointMonotone.Geometry FivePointMonotone.Foundation Finset Equiv
open scoped Matrix
noncomputable section

namespace GaleOrder
variable {f : ℝ → ℝ} {X : Config}

/-- For every ordered pair there is a third column where the first
row wins. The reverse pair supplies a column where it loses. -/
def Crosses (f : ℝ → ℝ) (X : Config) : Prop :=
  ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < stress f X j k ∧ stress f X j k < stress f X i k

/-- A crossing gives a nonzero two-by-two minor, so neither pair
of Gale vectors can be proportional. No plane comparison is needed. -/
theorem distinct (d : StressData f X) (h : Crosses f X) : Function.Injective (galeRatio d) := by
  intro i j he
  by_contra hij
  obtain ⟨k,_,_,ha,hk⟩ := h i j hij
  obtain ⟨l,_,_,hb,hl⟩ := h j i (Ne.symm hij)
  have hlt : stress f X i l * stress f X j k < stress f X i k * stress f X j l := by
    rw [mul_comm (stress f X i k)]
    exact mul_lt_mul hl hk.le ha (hb.trans hl).le
  unfold galeRatio at he
  rw [div_eq_div_iff (d.thetaPos i).ne' (d.thetaPos j).ne'] at he
  have eq (t) : stress f X i t * d.θ j = stress f X j t * d.θ i := by
    rw [d.decomposition,d.decomposition]
    linear_combination -stressScale f X * d.τ * d.ξ t * he
  have z : stress f X i l * stress f X j k * d.θ j = stress f X i k * stress f X j l * d.θ j := by
    linear_combination stress f X j k * eq l - stress f X j l * eq k
  exact (mul_lt_mul_of_pos_right hlt (d.thetaPos j)).ne z

/-- Eliminate the column's affine coordinate. For either sign of ξⱼ
one of the two crossing columns gives the right strict comparison. -/
lemma xi_order (d : StressData f X) (h : Crosses f X) (ord : StrictMono (galeRatio d))
    {i j : Vertex} (hji : j < i) : d.ξ j < d.ξ i := by
  have hp : 0 < d.θ j * d.ξ i - d.ξ j * d.θ i := by
    have hlt := ord hji
    unfold galeRatio at hlt
    rw [div_lt_div_iff₀ (d.thetaPos j) (d.thetaPos i)] at hlt
    rwa [sub_pos, mul_comm (d.θ j)]
  have key (k) : stress f X i k * d.ξ j < stress f X j k * d.ξ i := by
    have hk := mul_pos (mul_pos d.scalePos (d.thetaPos k)) hp
    rw [d.decomposition,d.decomposition]
    linarith only [hk]
  rcases le_total 0 (d.ξ j) with hj | hj
  · obtain ⟨k,_,_,hw,hk⟩ := h i j hji.ne'
    exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hk.le hj).trans_lt (key k)) hw.le
  · obtain ⟨k,_,_,hw,hk⟩ := h j i hji.ne
    exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonpos_right hk.le hj).trans_lt (key k))
      (hw.trans hk).le

/-- Every relation is a linear combination of θ and ξ. Vanishing at
two different ratios forces both coefficients to vanish. -/
lemma supported (d : StressData f X) (ord : StrictMono (galeRatio d)) (w : Weights)
    (hw : weightedSum X w = 0) (h₃ : w 3 = 0) (h₄ : w 4 = 0) : w = 0 := by
  let t := ∑ i, w i
  obtain ⟨k,hk⟩ := d.affineLine (w - t • d.θ) (by
    simp only [weightedSum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      sum_sub_distrib, ← smul_sum]
    change weightedSum X w - t • weightedSum X d.θ = 0
    rw [hw,d.thetaKernel,smul_zero,sub_zero]) (by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, d.thetaSum,
      mul_one,t,sub_self])
  have z (i) (hi : w i = 0) : k * galeRatio d i = -t := by
    have e := congrFun hk i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi,zero_sub] at e
    rw [galeRatio, ← mul_div_assoc, div_eq_iff (d.thetaPos i).ne', neg_mul, e]
  have hzero := mul_eq_zero.mp (show k * (galeRatio d 3 - galeRatio d 4) = 0 by
    rw [mul_sub,z 3 h₃,z 4 h₄,sub_self])
  have hk0 := hzero.resolve_right (sub_ne_zero.mpr (ord (by decide : (3:Vertex) < 4)).ne)
  have ht : t = 0 := by simpa [hk0] using (z 3 h₃).symm
  simpa [hk0,ht] using hk

theorem first_triple (d : StressData f X) (ord : StrictMono (galeRatio d)) :
    tripleDet X 0 1 2 ≠ 0 := by
  intro hz
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun p q => (![X 0, X 1, X 2] q) p
  obtain ⟨v,hv,he⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hz
  let w : Weights := ![v 0, v 1, v 2, 0, 0]
  have hw : weightedSum X w = 0 := by
    funext p
    have e := congrFun he p
    simp [weightedSum,w,Fin.sum_univ_five,Matrix.mulVec,dotProduct,M,Fin.sum_univ_three] at e ⊢
    linarith only [e]
  have eq := supported d ord w hw rfl rfl
  apply hv
  funext i
  fin_cases i
  · exact congrFun eq 0
  · exact congrFun eq 1
  · exact congrFun eq 2

/-- Once the two orders agree, a row difference divided by the
positive column weight is a strictly decreasing affine function of
the Gale ratio. This holds at the diagonal columns too. -/
theorem anti_difference (d : StressData f X) (ord : StrictMono (galeRatio d))
    (xi : StrictMono d.ξ) {i j : Vertex} (hji : j < i) :
    StrictAnti fun k => (stress f X i k - stress f X j k) / d.θ k := by
  have line (k) : (stress f X i k - stress f X j k) / d.θ k =
      stressScale f X * ((d.θ i - d.θ j) - d.τ * (d.ξ i - d.ξ j) * galeRatio d k) := by
    rw [d.decomposition,d.decomposition,galeRatio]
    have h := (d.thetaPos k).ne'
    field_simp
    ring
  intro k l hkl
  dsimp only
  rw [line,line]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left (ord hkl)
    (mul_pos d.tauPos (sub_pos.mpr (xi hji)))) _) d.scalePos

def ReflectsOrder (f : ℝ → ℝ) (X : Config) : Prop :=
  ∀ i j k, k ≠ i → k ≠ j → (ip X i k < ip X j k ↔ stress f X i k < stress f X j k)

theorem endpoints (d : StressData f X) (ord : StrictMono (galeRatio d))
    (cross : Crosses f X) (hr : ReflectsOrder f X) : OrderedEdgeComparisons X := by
  intro i j lo hi hji hli hlj hhi hhj h
  have hm := (anti_difference d ord (fun _ _ hij => xi_order d cross ord hij) hji).antitone
  obtain ⟨k,hki,hkj,_,hk⟩ := cross i j hji.ne'
  obtain ⟨l,hlj',hli',_,hl⟩ := cross j i hji.ne
  refine ⟨(hr j i lo hlj hli).mpr ?_, (hr i j hi hhi hhj).mpr ?_⟩
  · have hp := (div_pos (sub_pos.mpr hk) (d.thetaPos k)).trans_le (hm (h k hki hkj).1)
    exact sub_pos.mp ((div_pos_iff_of_pos_right (d.thetaPos lo)).mp hp)
  · have hn := (hm (h l hli' hlj').2).trans_lt
      (div_neg_of_neg_of_pos (sub_neg.mpr hl) (d.thetaPos l))
    apply sub_neg.mp
    simpa only [zero_mul] using (div_lt_iff₀ (d.thetaPos hi)).mp hn

/-- Second route. All ordered minors have the same sign, even when
the chosen rows and columns meet. -/
theorem minor (d : StressData f X) (ord : StrictMono (galeRatio d))
    {i j k l : Vertex} (hji : j < i) (hkl : k < l) :
    stress f X i l * stress f X j k < stress f X i k * stress f X j l := by
  have pos := g21.positive _ _ d ord
  have h := mul_pos (mul_pos (mul_pos (sq_pos_of_pos d.scalePos) d.tauPos)
    (pos j i hji)) (pos k l hkl)
  unfold plucker at h
  simp only [d.decomposition]
  linarith only [h]

lemma xi_minor (d : StressData f X) (ord : StrictMono (galeRatio d)) (cross : Crosses f X) :
    StrictMono d.ξ := by
  intro j i hji
  obtain ⟨k,_,_,ha,hk⟩ := cross i j hji.ne'
  obtain ⟨l,_,_,hb,hl⟩ := cross j i hji.ne
  have hkl : k < l := by
    rcases lt_trichotomy k l with h | rfl | h
    · exact h
    · exact (hk.not_ge hl.le).elim
    · apply False.elim
      apply (minor d ord hji h).not_ge
      rw [mul_comm (stress f X i k)]
      exact (mul_lt_mul hl hk.le ha (hb.trans hl).le).le
  have h := add_pos (mul_pos (sub_pos.mpr hk) (d.thetaPos l))
    (mul_pos (sub_pos.mpr hl) (d.thetaPos k))
  have hp := mul_pos (mul_pos d.scalePos d.tauPos) (g21.positive _ _ d ord k l hkl)
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold plucker
  simp only [d.decomposition] at h
  linarith only [h]

/-- Compare a crossing column to each extreme by a single minor.
This proof does not use monotonicity of ξ. -/
lemma endpoints_minor (d : StressData f X) (ord : StrictMono (galeRatio d))
    (cross : Crosses f X) (hr : ReflectsOrder f X)
    (hp : ∀ i k, i ≠ k → 0 < stress f X i k) : OrderedEdgeComparisons X := by
  intro i j lo hi hji hli hlj hhi hhj h
  obtain ⟨k,hki,hkj,hk0,hk⟩ := cross i j hji.ne'
  obtain ⟨l,hlj',hli',hl0,hl⟩ := cross j i hji.ne
  refine ⟨(hr j i lo hlj hli).mpr ?_, (hr i j hi hhi hhj).mpr ?_⟩
  · rcases (h k hki hkj).1.eq_or_lt with rfl | e
    · exact hk
    by_contra! bad
    apply (minor d ord hji e).not_ge
    rw [mul_comm (stress f X i k)]
    exact mul_le_mul bad hk.le hk0.le (hp j lo hlj.symm).le
  · rcases (h l hli' hlj').2.eq_or_lt with rfl | e
    · exact hl
    by_contra! bad
    apply (minor d ord hji e).not_ge
    rw [mul_comm (stress f X i hi)]
    exact mul_le_mul hl.le bad (hp j hi hhj.symm).le (hl0.trans hl).le

def OrderedRows : Prop :=
  ∀ {f X} (d : StressData f X), StrictMono (galeRatio d) → Crosses f X → ReflectsOrder f X →
    (∀ i k, i ≠ k → 0 < stress f X i k) → StrictMono d.ξ ∧ OrderedEdgeComparisons X

theorem by_affine : OrderedRows :=
  fun d ord hc hr _ => ⟨fun _ _ h => xi_order d hc ord h, endpoints d ord hc hr⟩

theorem by_minors : OrderedRows :=
  fun d ord hc hr hp => ⟨xi_minor d ord hc, endpoints_minor d ord hc hr hp⟩

/-- An algebraic sorting theorem. Beyond the rank-two decomposition
we use only positive off-diagonal entries, crossing of every pair
of rows and compatibility of comparisons. -/
theorem sort (rows : OrderedRows) (d : StressData f X) (cross : Crosses f X) (hr : ReflectsOrder f X)
    (pos : ∀ i k, i ≠ k → 0 < stress f X i k) :
    ∃ π : Perm Vertex, Nonempty (OrderedGaleData f (fun i => X (π i))) := by
  let π := Tuple.sort (galeRatio d)
  let e := Neighbors.relabel d π 1 (by norm_num)
  have ord : StrictMono (galeRatio e) := by
    have he : galeRatio e = galeRatio d ∘ π := by
      funext i
      change (1 * d.ξ (π i)) / d.θ (π i) = d.ξ (π i) / d.θ (π i)
      rw [one_mul]
    rw [he]
    exact (Tuple.monotone_sort _).strictMono_of_injective ((distinct d cross).comp π.injective)
  have hc : Crosses f (X ∘ π) := by
    intro i j hij
    obtain ⟨k,hki,hkj,hp,hk⟩ := cross (π i) (π j) (π.injective.ne hij)
    obtain ⟨l,rfl⟩ := π.surjective k
    refine ⟨l,fun a => hki (congrArg π a),fun a => hkj (congrArg π a),?_⟩
    rw [Neighbors.perm_stress,Neighbors.perm_stress]
    exact ⟨hp,hk⟩
  have ho : ReflectsOrder f (X ∘ π) := by
    intro i j k hki hkj
    rw [Neighbors.perm_stress,Neighbors.perm_stress]
    exact hr _ _ _ (π.injective.ne hki) (π.injective.ne hkj)
  obtain ⟨hξ,hedges⟩ := rows e ord hc ho (by
    intro i k hik
    rw [Neighbors.perm_stress]
    exact pos _ _ (π.injective.ne hik))
  exact ⟨π,⟨⟨e,ord,hξ,g21.positive _ _ e ord,hedges,g21.gramKernel _ _ e,g21.xiFromP _ _ e,
    g21.complementary _ _ e (first_triple e ord)⟩⟩⟩

end GaleOrder

open GaleOrder in
theorem outside_order (rows : OrderedRows) {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) (hm : OutsideMinimum f X) :
    ∃ π : Perm Vertex, Nonempty (OrderedGaleData f (fun i => X (π i))) := by
  have hd := Foundation.f2.strictness _ _ hf hp
  obtain ⟨hs,hb⟩ := Bisect.stationary hd hm
  have hspan := g1.rank f X ⟨hm.1.1,Filter.Eventually.of_forall hm.1.2⟩ hs hd
  obtain ⟨d⟩ := g2.existsData f X hd hm.1.1 hspan hs hb
  have hr : ReflectsOrder f X := by
    intro i j k hki hkj
    rw [stress,stress,ite_eq_right hki.symm,ite_eq_right hkj.symm]
    exact ((Neighbors.force_increasing hd).lt_iff_lt (Bisect.interior hd hm hki.symm)
      (Bisect.interior hd hm hkj.symm)).symm
  apply GaleOrder.sort rows d _ hr (by
    intro i k hik
    rw [stress,ite_eq_right hik]
    exact (hs _ _ hik).2)
  intro i j hij
  obtain ⟨k,_,hki,hkj,_,_,hk,_⟩ := Bisect.sides hf hp hm hs hb i j hij
  refine ⟨k,hki,hkj,?_,(hr j i k hkj hki).mp hk⟩
  rw [stress,ite_eq_right hkj.symm]
  exact (hs _ _ hkj.symm).2

theorem g10 : GaleOrdering := by
  rintro f c X hf ⟨n,hn,hp⟩ hm
  exact outside_order GaleOrder.by_affine hf ⟨n,by omega,hp⟩ hm

theorem g10_minors : GaleOrdering := by
  rintro f c X hf ⟨n,hn,hp⟩ hm
  exact outside_order GaleOrder.by_minors hf ⟨n,by omega,hp⟩ hm

end
end FivePointMonotone.Solutions.Geometry
