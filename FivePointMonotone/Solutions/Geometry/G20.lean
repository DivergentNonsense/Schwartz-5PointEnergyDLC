import FivePointMonotone.Solutions.Geometry.G8
import FivePointMonotone.Solutions.Geometry.G13

namespace FivePointMonotone.Solutions.Geometry
open FivePointMonotone.Foundation FivePointMonotone.Geometry Finset Equiv
open scoped Matrix
noncomputable section

namespace Bisect

/-- A global minimum outside the family has no nontrivial orthogonal symmetry. -/
lemma asymmetric {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) (hm : OutsideMinimum f X) : ¬ HasOrthogonalSymmetry X := by
  intro hs
  obtain ⟨a,b,h⟩ := Foundation.f6.family f (Foundation.f2.strictness _ _ hf hp).1
  obtain ⟨hl,he⟩ := g8.symmetric _ _ _ _ _ hf hp hm.1.1 hs h
  have hu := hm.1.2 _ (MirrorClass.valid h.1)
  rw [MirrorClass.eval f h.1] at hu
  obtain ⟨x,y,hd,hc⟩ := he.mp (le_antisymm hl hu)
  exact hm.2 ⟨x,y,hd.1,hc⟩

/-- Changing one vertex only changes its row of the energy sum. -/
lemma row (f : ℝ → ℝ) {X Y : Config} (hx : OnSphere X) (hy : OnSphere Y)
    {k : Vertex} (he : ∀ l, l ≠ k → Y l = X l) :
    energy f Y - energy f X = (∑ l, f (ip Y k l)) - ∑ l, f (ip X k l) := by
  let g := fun i j => if i = k then f (ip Y k j) - f (ip X k j) else 0
  have eq (i j : Vertex) : f (ip Y i j) - f (ip X i j) = g i j + g j i := by
    by_cases hi : i = k
    · subst i
      by_cases hj : j = k
      · subst j
        simp [g, ip, hx k, hy k]
      · simp [g, hj]
    · by_cases hj : j = k
      · subst j
        rw [show ip Y i k = ip Y k i from dotProduct_comm _ _,
          show ip X i k = ip X k i from dotProduct_comm _ _]
        simp [g,hi]
      · simp [g,hi,hj,ip,he i hi,he j hj]
  have hdiag (i) : g i i = 0 := by
    by_cases h : i = k
    · subst i
      simp [g,ip,hx k,hy k]
    · simp [g,h]
  have split : (∑ e ∈ pairs, (g e.1 e.2 + g e.2 e.1)) = ∑ i, ∑ j, g i j := by
    rw [sum_add_distrib, pairs, sum_filter, sum_filter,
      Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm (f := fun i j =>
        if i < j then g j i else 0), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h,h.not_gt]
    · simp [hdiag]
    · simp [h,h.not_gt]
  unfold energy
  rw [← sum_sub_distrib]
  simp_rw [eq]
  rw [split, sum_comm]
  simp [g, sum_sub_distrib]

def ht (X : Config) (i j k : Vertex) := ip X i k - ip X j k

def rest (i j : Vertex) := (univ.erase i).erase j

lemma mem {i j k : Vertex} : k ∈ rest i j ↔ k ≠ i ∧ k ≠ j := by
  simp [rest, and_comm]

/-- Use the unnormalized normal Xᵢ−Xⱼ. Its squared length is twice
the common denominator of the reflection formula. -/
lemma flip {X : Config} (hx : Valid X) {i j : Vertex} (hij : i ≠ j) :
    ∃ (L : Point →ₗ[ℝ] Point) (r : ℝ), OrthogonalMap L ∧ 0 < r ∧
      L (X i) = X j ∧ L (X j) = X i ∧
      (∀ k, L (X k) = X k - (ht X i j k / r) • (X i - X j)) := by
  let d := X i - X j
  let r := 1 - ip X i j
  have hr : 0 < r := sub_pos.mpr (Foundation.f1.bounds X hx i j hij).2
  have hh (k) : d ⬝ᵥ X k = ht X i j k := sub_dotProduct _ _ _
  have hi : d ⬝ᵥ X i = r := by
    rw [hh, ht, show ip X i i = 1 from hx.1 i, show ip X j i = ip X i j from dotProduct_comm _ _]
  have hj : d ⬝ᵥ X j = -r := by
    rw [hh, ht, show ip X j j = 1 from hx.1 j]
    exact (neg_sub _ _).symm
  have hd : d ⬝ᵥ d = 2*r := by
    change d ⬝ᵥ (X i - X j) = _
    rw [dotProduct_sub,hi,hj]
    ring
  let H : Point →ₗ[ℝ] ℝ :=
    { toFun := fun x => d ⬝ᵥ x / r
      map_add' := fun x y => by rw [dotProduct_add,add_div]
      map_smul' := fun c x => by simp [dotProduct_smul, mul_div_assoc] }
  let L : Point →ₗ[ℝ] Point := LinearMap.id - H.smulRight d
  have h (x) : L x = x - (d ⬝ᵥ x / r) • d := rfl
  refine ⟨L,r,?_,hr,?_,?_,fun k => by rw [h,hh]⟩
  · intro u v
    change L u ⬝ᵥ L v = u ⬝ᵥ v
    simp only [h, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hd, dotProduct_comm u d]
    field_simp
    ring
  · rw [h,hi,div_self hr.ne',one_smul]
    exact sub_sub_cancel _ _
  · rw [h,hj,neg_div,div_self hr.ne',neg_one_smul,sub_neg_eq_add]
    unfold d
    rw [add_comm, sub_add_cancel]

/-- If a third vertex lies on the bisector, take its stress column
against the normal. The two endpoint contributions cancel. -/
lemma on_wall {f : ℝ → ℝ} {X : Config} (hx : Valid X)
    (hs : SmoothAtEdges f X) (hb : TangentBalance f X) {i j : Vertex} (hij : i ≠ j)
    (hn : ∀ l ∈ rest i j, 0 ≤ ht X i j l)
    {k : Vertex} (hk : k ∈ rest i j) (hz : ht X i j k = 0) :
    ∀ l ∈ rest i j, ht X i j l = 0 := by
  let d := X i - X j
  let g := fun l => stress f X l k * ht X i j l
  have he (l) : d ⬝ᵥ X l = ht X i j l := sub_dotProduct _ _ _
  have sum : ∑ l, g l = 0 := by
    have h := congrArg (fun v => d ⬝ᵥ v) (g13.stressKernel f X hx.1 hb k)
    unfold weightedSum at h
    simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,he,dotProduct_zero] using h
  obtain ⟨hi,hj⟩ := mem.mp hk
  have hc : g i + g j = 0 := by
    have eq : ip X i k = ip X j k := sub_eq_zero.mp hz
    simp only [g,stress,ite_eq_right hi.symm,ite_eq_right hj.symm,force,ht,eq,
      show ip X i i = 1 from hx.1 i, show ip X j j = 1 from hx.1 j,
      show ip X j i = ip X i j from dotProduct_comm _ _]
    ring
  have htotal : ∑ l ∈ rest i j, g l = 0 := by
    have h₁ := sum_erase_add _ g (mem_univ i)
    have h₂ := sum_erase_add _ g (show j ∈ univ.erase i from
      mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
    unfold rest
    linarith only [h₁,h₂,hc,sum]
  have hpos (l) (hl : l ≠ k) : 0 < stress f X l k := by
    rw [stress, ite_eq_right hl]
    exact (hs l k hl).2
  have hnon (l) (hl : l ∈ rest i j) : 0 ≤ g l := by
    by_cases h : l = k
    · simp [g,h,hz]
    · exact mul_nonneg (hpos _ h).le (hn l hl)
  intro l hl
  by_cases h : l = k
  · exact h.symm ▸ hz
  have hle := (single_le_sum hnon hl).trans_eq htotal
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (hpos l h)) (hn l hl)

/-- Reflect just k. Its two endpoint energies are interchanged, and
every other off-diagonal entry in its row strictly decreases. -/
lemma descent {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f) (hm : IsMinimizer f X)
    {i j : Vertex} (hij : i ≠ j) (hp : ∀ l ∈ rest i j, 0 < ht X i j l) : False := by
  obtain ⟨L,r,hL,hr,hi,hj,hform⟩ := flip hm.1 hij
  have hc : (rest i j).card = 3 := by
    rw [rest,card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (rest i j).card by omega)
  obtain ⟨t,ht'⟩ := card_pos.mp (show 0 < ((rest i j).erase k).card by
    rw [card_erase_of_mem hk,hc]; decide)
  obtain ⟨htk,htm⟩ := mem_erase.mp ht'
  let Y := Function.update X k (L (X k))
  let π : Perm Vertex := Equiv.swap i j
  have yk : Y k = L (X k) := Function.update_self _ _ _
  have yl (l : Vertex) (h : l ≠ k) : Y l = X l := Function.update_of_ne h _ _
  have hy : OnSphere Y := by
    intro l
    by_cases h : l = k
    · rw [h,yk,hL,hm.1.1 k]
    · rw [yl l h,hm.1.1 l]
  have pk : π k = k := swap_apply_of_ne_of_ne (mem.mp hk).1 (mem.mp hk).2
  have better (l) (hl : l ≠ k) (hl' : l ∈ rest i j) :
      ip Y k l < ip X k (π l) := by
    have pl : π l = l := swap_apply_of_ne_of_ne (mem.mp hl').1 (mem.mp hl').2
    rw [pl,ip,yk,yl l hl,hform]
    change (X k - (ht X i j k / r) • (X i - X j)) ⬝ᵥ X l < X k ⬝ᵥ X l
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    rw [sub_dotProduct]
    exact sub_lt_self _ (mul_pos (div_pos (hp _ hk) hr) (hp l hl'))
  have comp (l) (hl : l ≠ k) : ip Y k l ≤ ip X k (π l) := by
    by_cases h : l = i
    · subst l
      rw [ip,yk,yl _ hl,← hj,hL,show π i = j from swap_apply_left _ _]
      exact le_rfl
    by_cases h' : l = j
    · subst l
      rw [ip,yk,yl _ hl,← hi,hL,show π j = i from swap_apply_right _ _]
      exact le_rfl
    exact (better _ hl (mem.mpr ⟨h,h'⟩)).le
  have sep (l) (hl : l ≠ k) : Y l ≠ Y k := by
    have ne : π l ≠ k := by simpa only [pk] using π.injective.ne hl
    have hlt := (comp l hl).trans_lt (Foundation.f1.bounds X hm.1 _ _ ne.symm).2
    intro he
    rw [ip,he,hy k] at hlt
    exact lt_irrefl _ hlt
  have hv : Valid Y := by
    refine ⟨hy,fun l m he => ?_⟩
    by_cases hl : l = k
    · subst l
      exact Classical.byContradiction fun h => sep m (Ne.symm h) he.symm
    by_cases h : m = k
    · subst m
      exact False.elim (sep l hl he)
    rw [yl l hl, yl m h] at he
    exact hm.1.2 he
  have strict : (∑ l, f (ip Y k l)) < ∑ l, f (ip X k (π l)) := by
    apply sum_lt_sum
    · intro l _
      by_cases hl : l = k
      · subst l
        rw [pk,ip,ip,hy k,hm.1.1 k]
      have ne : π l ≠ k := by simpa only [pk] using π.injective.ne hl
      exact hf.2.2.1.monotoneOn (Foundation.f1.bounds _ hv _ _ (Ne.symm hl))
        (Foundation.f1.bounds _ hm.1 _ _ ne.symm) (comp l hl)
    · have ne : π t ≠ k := by simpa only [pk] using π.injective.ne htk
      exact ⟨t,mem_univ _,hf.2.2.1 (Foundation.f1.bounds _ hv _ _ htk.symm)
        (Foundation.f1.bounds _ hm.1 _ _ ne.symm) (better t htk htm)⟩
  rw [Equiv.sum_comp π (fun l => f (ip X k l))] at strict
  exact (hm.2 _ hv).not_gt (sub_neg.mp ((row f hm.1.1 hy yl).trans_lt (sub_neg.mpr strict)))

theorem side {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}
    (hf : SeriesData f c) (hp : PositiveAtLeast 2 c) (hm : OutsideMinimum f X)
    (hs : SmoothAtEdges f X) (hb : TangentBalance f X) {i j : Vertex} (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ip X i k < ip X j k := by
  by_contra! h
  have hn (l) (hl : l ∈ rest i j) : 0 ≤ ht X i j l :=
    sub_nonneg.mpr (h l (mem.mp hl).1 (mem.mp hl).2)
  by_cases hall : ∀ l ∈ rest i j, 0 < ht X i j l
  · exact descent (Foundation.f2.strictness _ _ hf hp) hm.1 hij hall
  push Not at hall
  obtain ⟨k,hk,hz⟩ := hall
  have hzero := on_wall hm.1.1 hs hb hij hn hk (le_antisymm hz (hn k hk))
  obtain ⟨L,r,hL,_,hi,hj,hform⟩ := flip hm.1.1 hij
  apply asymmetric hf hp hm
  refine ⟨L,Equiv.swap i j,hL,⟨X i,hi.trans_ne (hm.1.1.2.ne hij.symm)⟩,fun l => ?_⟩
  by_cases hl : l = i
  · subst l
    rwa [swap_apply_left]
  by_cases hl' : l = j
  · subst l
    rwa [swap_apply_right]
  rw [swap_apply_of_ne_of_ne hl hl', hform, hzero l (mem.mpr ⟨hl,hl'⟩)]
  simp

theorem sides {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}
    (hf : SeriesData f c) (hp : PositiveAtLeast 2 c) (hm : OutsideMinimum f X)
    (hs : SmoothAtEdges f X) (hb : TangentBalance f X) : BisectorSides X := by
  intro i j hij
  obtain ⟨k,hkj,hki,hk⟩ := side hf hp hm hs hb hij.symm
  obtain ⟨l,hli,hlj,hl⟩ := side hf hp hm hs hb hij
  exact ⟨k,l,hki,hkj,hli,hlj,hk,hl⟩

/-- A minimum outside the family cannot have an antipodal pair, so
even the force at the left endpoint of the interval is never needed. -/
theorem interior {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f) (hm : OutsideMinimum f X)
    {i j : Vertex} (hij : i ≠ j) : ip X i j ∈ interiorInterval := by
  obtain ⟨hl,hu⟩ := Foundation.f1.bounds X hm.1.1 i j hij
  refine ⟨lt_of_le_of_ne hl fun h => ?_,hu⟩
  have hzero : X i + X j = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (X j) (X i),
      show X i ⬝ᵥ X i = 1 from hm.1.1.1 i, show X j ⬝ᵥ X j = 1 from hm.1.1.1 j,
      show X i ⬝ᵥ X j = -1 from h.symm]
    norm_num
  have ha : X i = -X j := by
    calc
      X i = X i + X j - X j := (add_sub_cancel_right _ _).symm
      _ = -X j := by rw [hzero,zero_sub]
  obtain ⟨hle,he⟩ := Foundation.f8 f X hf hm.1.1 ⟨i,j,hij,ha⟩
  have hc := he.mp (le_antisymm (hm.1.2 _ Foundation.f1.tbpValid) hle)
  exact hm.2 ⟨0,1/2,by unfold DepthDomain; norm_num,hc⟩

theorem stationary {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f)
    (hm : OutsideMinimum f X) : SmoothAtEdges f X ∧ TangentBalance f X := by
  have hs : SmoothAtEdges f X := by
    intro i j hij
    have ht := interior hf hm hij
    exact ⟨((hf.2.1 _ ht).contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num),
      (hf.2.2.2.2 _ ht).1⟩
  exact ⟨hs,g13.balance f X ⟨hm.1.1,Filter.Eventually.of_forall hm.1.2⟩ hs⟩

end Bisect

theorem outside_bisectors {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) (hm : OutsideMinimum f X) : BisectorSides X := by
  obtain ⟨hs,hb⟩ := Bisect.stationary (Foundation.f2.strictness _ _ hf hp) hm
  exact Bisect.sides hf hp hm hs hb

theorem g20 : BisectorSeparation := by
  rintro f c X hf ⟨n,hn,hp⟩ hm hs hb
  exact Bisect.sides hf ⟨n,by omega,hp⟩ hm hs hb

end
end FivePointMonotone.Solutions.Geometry
