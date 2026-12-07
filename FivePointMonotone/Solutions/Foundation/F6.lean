import FivePointMonotone.Solutions.Foundation.F2
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone FivePointMonotone.Foundation Set
noncomputable section

namespace Attain

/-! To get compactness we only need to stay away from collisions.
One large edge pays for every moment of order at least three by itself.
At order two, keep its square in the variance about 1/2. -/

lemma first {X : Config} (hX : OnSphere X) : 15/2 ≤ moment 1 X := by
  rw [f1.momentOne X hX]
  have h : 0 ≤ dot (centroidSum X) (centroidSum X) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith

lemma large_edge {X : Config} (hX : Valid X) {e : Fin 5 × Fin 5} (he : e ∈ pairs)
    (hu : 9/10 ≤ ip X e.1 e.2) :
    ∀ n : ℕ, 2 ≤ n → moment n tbp < moment n X := by
  let u := fun p : Fin 5 × Fin 5 => 1 + ip X p.1 p.2
  have hu' : 19/10 ≤ u e := by unfold u; linarith
  intro n hn
  rw [f1.momentT n (by omega)]
  rcases hn.eq_or_lt with rfl | hn
  · have h := Finset.single_le_sum (f := fun p => (u p-1/2)^2)
      (fun p _ => sq_nonneg _) he
    have hv : (∑ p ∈ pairs, (u p-1/2)^2) = moment 2 X - moment 1 X + 10/4 := by
      have hc : pairs.card = 10 := by decide
      simp_rw [show ∀ p, (u p-1/2)^2 = (u p)^2 - u p + 1/4 from fun p => by ring]
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,hc]
      simp [moment,u,div_eq_mul_inv]
    nlinarith only [h,hv,first hX.1,hu']
  · have he' : u e ^ n ≤ moment n X := by
      apply Finset.single_le_sum (f := fun p => u p ^ n) _ he
      intro p hp
      have hb := (f1.bounds X hX _ _ (Finset.mem_filter.mp hp).2.ne).1
      exact pow_nonneg (by unfold u; linarith) _
    have ht : (19/10 : ℝ)^3 ≤ u e^n :=
      (pow_le_pow_left₀ (by norm_num) hu' _).trans (pow_le_pow_right₀ (by linarith) hn)
    have hd : (2:ℝ)^3 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
    have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num) hd
    linarith only [he',ht,hq]

lemma compare {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c)
    {X : Config} (hX : Valid X) {e : Fin 5 × Fin 5} (he : e ∈ pairs)
    (hu : 9/10 ≤ ip X e.1 e.2) : energy f tbp ≤ energy f X := by
  apply f2.energyCompare _ _ _ _ hf hX f1.tbpValid
  intro n
  match n with
  | 0 => simp [moment]
  | 1 => rw [f1.momentT 1 (by decide)]; linarith [first hX.1]
  | n+2 => exact (large_edge hX he hu _ (by omega)).le

/-- Add one quadratic coefficient to invoke F-2 even for affine potentials. -/
lemma continuous {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c) :
    ContinuousOn f physicalInterval := by
  let g := fun t : ℝ => f t + (1+t)^2
  let d := fun n : ℕ => c n + if n = 2 then 1 else 0
  have hd : SeriesData g d := by
    constructor
    · intro t ht
      have h := (hf.1 t ht).add (hasSum_ite_eq (2:ℕ) ((1+t)^2))
      convert h using 1
      funext n
      by_cases hn : n = 2 <;> simp [d,hn,add_mul]
    · intro n
      exact add_nonneg (hf.2 n) (by split <;> norm_num)
  have h2 : PositiveAtLeast 2 d := ⟨2,le_rfl,by simp [d]; linarith [hf.2 2]⟩
  have h := (f2.strictness g d hd h2).1.sub
    (show ContinuousOn (fun t : ℝ => (1+t)^2) physicalInterval by fun_prop)
  simpa [g,Pi.sub_def] using h

lemma box {x : Point} (h : dot x x = 1) :
    x ∈ Icc (fun _ => (-1:ℝ)) (fun _ => (1:ℝ)) := by
  have hb (k : Fin 3) : (x k)^2 ≤ 1 := by
    rw [sq,← h]
    exact Finset.single_le_sum (f := fun j => x j * x j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
  exact ⟨fun k => show -1 ≤ x k by nlinarith [hb k],
    fun k => show x k ≤ 1 by nlinarith [hb k]⟩

def separated : Set Config := {X | OnSphere X ∧ ∀ e ∈ pairs, ip X e.1 e.2 ≤ 9/10}

lemma ip_cont (i j : Fin 5) : Continuous (fun X : Config => ip X i j) := by
  unfold ip dot
  fun_prop

lemma compact : IsCompact separated := by
  have hc : IsClosed separated := by
    simp only [separated,OnSphere,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => ?_)
      (isClosed_iInter fun e => isClosed_iInter fun _ => ?_)
    · exact isClosed_eq (ip_cont i i) continuous_const
    · exact isClosed_le (ip_cont e.1 e.2) continuous_const
  apply (isCompact_Icc (a := fun (_ : Fin 5) (_ : Fin 3) => (-1:ℝ))
    (b := fun _ _ => (1:ℝ))).of_isClosed_subset hc
  intro X hX
  exact ⟨fun i => (box (hX.1 i)).1,fun i => (box (hX.1 i)).2⟩

lemma valid {X : Config} (hx : X ∈ separated) : Valid X := by
  have h (i j : Fin 5) (hij : i < j) : X i ≠ X j := by
    intro he
    have hh : ip X i j ≤ 9/10 := hx.2 (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    rw [ip,he,hx.1 j] at hh
    norm_num at hh
  refine ⟨hx.1,fun i j he => ?_⟩
  exact le_antisymm (le_of_not_gt fun h' => h j i h' he.symm) (le_of_not_gt fun h' => h i j h' he)

/-- A single compact set works for every nonnegative power series
and every closed class of configurations containing the bipyramid. -/
theorem minimum {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c)
    {S : Set Config} (hc : IsClosed S) (ht : tbp ∈ S) :
    ∃ X ∈ S, Valid X ∧ ∀ Y ∈ S, Valid Y → energy f X ≤ energy f Y := by
  have hb : tbp ∈ separated ∩ S := by
    refine ⟨⟨f1.tbpValid.1,fun e he => ?_⟩,ht⟩
    exact le_of_not_gt fun hu => (large_edge f1.tbpValid he hu.le 2 le_rfl).false
  have hcont : ContinuousOn (energy f) separated := by
    apply continuousOn_finsetSum
    intro e he
    refine (continuous hf).comp (ip_cont e.1 e.2).continuousOn ?_
    exact fun X hX => f1.bounds X (valid hX) _ _ (Finset.mem_filter.mp he).2.ne
  obtain ⟨X,hX,hm⟩ := (compact.inter_right hc).exists_isMinOn ⟨_,hb⟩
    (hcont.mono inter_subset_left)
  refine ⟨X,hX.2,valid hX.1,fun Y hY hV => ?_⟩
  by_cases h : ∀ e ∈ pairs, ip Y e.1 e.2 ≤ 9/10
  · exact hm (a := Y) ⟨⟨hV.1,h⟩,hY⟩
  push Not at h
  obtain ⟨e,he,hu⟩ := h
  exact (hm hb).trans (compare hf hV he hu.le)

/-- Keep the normal as a compact variable. This avoids choosing a
rotation continuously, even when the configuration has several mirrors. -/
theorem closed_mirror : IsClosed {X : Config | MirrorSymmetric X} := by
  let N := {n : Point | dot n n = 1}
  have hk : IsCompact N := by
    have hc : IsClosed N :=
      isClosed_eq (show Continuous (fun n : Point => dot n n) by unfold dot; fun_prop)
        continuous_const
    exact isCompact_Icc.of_isClosed_subset hc (fun _ h => box h)
  let : CompactSpace N := isCompact_iff_compactSpace.mp hk
  let T (π : Equiv.Perm (Fin 5)) :=
    {z : Config × N | ∀ i, reflect z.2.val (z.1 i) = z.1 (π i)}
  have eq : {X : Config | MirrorSymmetric X} = ⋃ π, Prod.fst '' T π := by
    ext X
    constructor
    · rintro ⟨n,π,hn,h⟩
      exact Set.mem_iUnion.mpr ⟨π,(X,⟨n,hn⟩),h,rfl⟩
    · intro h
      obtain ⟨π,⟨Y,n⟩,hy,rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨n.val,π,n.property,hy⟩
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro π
  apply isClosedMap_fst_of_compactSpace
  simp only [T,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq
  · apply continuous_pi
    intro k
    simp only [reflect,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have hv (j : Fin 3) : Continuous (fun z : Config × N => z.2.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    have hw (j : Fin 3) : Continuous (fun z : Config × N => z.1 i j) := by fun_prop
    exact (hw k).sub ((continuous_const.mul (continuous_finsetSum _
      (fun j _ => (hv j).mul (hw j)))).mul (hv k))
  · fun_prop

theorem depth_mirror (a b : ℝ) : MirrorSymmetric (depthConfig a b) := by
  refine ⟨![1,0,0],Equiv.swap 1 2,by norm_num [dot,Fin.sum_univ_succ],?_⟩
  intro i
  funext k
  fin_cases i <;> fin_cases k <;>
    norm_num [reflect,depthConfig,dot,Fin.sum_univ_succ,
      show Equiv.swap (1:Fin 5) 2 0 = 0 by decide,
      show Equiv.swap (1:Fin 5) 2 3 = 3 by decide,
      show Equiv.swap (1:Fin 5) 2 4 = 4 by decide] <;> ring

lemma family {f : ℝ → ℝ} (hf : ContinuousOn f physicalInterval) :
    ∃ a b, FamilyMinimizer f a b := by
  let T := {z : ℝ × ℝ | DepthDomain z.1 z.2}
  have hc : IsClosed T := by
    have a : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} := isClosed_le continuous_const continuous_fst
    have b : IsClosed {z : ℝ × ℝ | z.1 ≤ z.2} := isClosed_le continuous_fst continuous_snd
    have c : IsClosed {z : ℝ × ℝ | z.2 ≤ 1/2} := isClosed_le continuous_snd continuous_const
    exact a.inter (b.inter c)
  have hk : IsCompact T := by
    apply ((isCompact_Icc (a := (0:ℝ)) (b := 1/2)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1/2))).of_isClosed_subset hc
    rintro ⟨x,y⟩ ⟨hx,hxy,hy⟩
    exact ⟨⟨hx,hxy.trans hy⟩,hx.trans hxy,hy⟩
  have hn : T.Nonempty := ⟨(0,0),le_rfl,le_rfl,by norm_num⟩
  have hd : ContinuousOn (fun z : ℝ × ℝ => depthEnergy f z.1 z.2) T := by
    let X := fun z : ℝ × ℝ => depthConfig z.1 z.2
    have hX : Continuous X := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro k
      fin_cases i <;> fin_cases k <;> simp [X,depthConfig] <;> fun_prop
    have h (z : ℝ × ℝ) (hz : z ∈ T) : |z.1| < 1 ∧ |z.2| < 1 := by
      obtain ⟨hx,hxy,hy⟩ := hz
      rw [abs_lt,abs_lt]
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    have he : ContinuousOn (fun z => energy f (X z)) T := by
      apply continuousOn_finsetSum
      intro e hmem
      apply hf.comp ((ip_cont e.1 e.2).comp hX).continuousOn
      intro z hz
      exact f1.bounds _ (f1.depthValid _ _ (h z hz).1 (h z hz).2) _ _
        (Finset.mem_filter.mp hmem).2.ne
    exact he.congr fun z hz => (f1.depthEnergy_eq _ _ _ (h z hz).1.le (h z hz).2.le).symm
  obtain ⟨⟨a,b⟩,hab,hm⟩ := hk.exists_isMinOn hn hd
  exact ⟨a,b,hab,fun x y h => hm (a := (x,y)) h⟩

end Attain

/-- Attainment needs neither a positive high coefficient nor sharp
moment bounds. This includes the affine and constant cases. -/
theorem seriesMinima {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c) :
    (∃ X, IsMirrorMinimizer f X) ∧ ∃ X, IsMinimizer f X := by
  constructor
  · obtain ⟨X,hM,hX,hm⟩ := Attain.minimum hf Attain.closed_mirror
      (show MirrorSymmetric tbp from Attain.depth_mirror _ _)
    exact ⟨X,hX,hM,fun Y hY h => hm Y h hY⟩
  · obtain ⟨X,_,hX,hm⟩ := Attain.minimum hf isClosed_univ (mem_univ tbp)
    exact ⟨X,hX,fun Y hY => hm Y (mem_univ _) hY⟩

theorem f6 : MinimumAttainment where
  family _ hf := Attain.family hf
  mirror _ _ hf _ := (seriesMinima hf).1
  full _ _ _ _ hf _ := (seriesMinima hf).2

end
end FivePointMonotone.Solutions.Foundation
