import FivePointMonotone.Solutions.Geometry.G13
import FivePointMonotone.Solutions.Foundation.F1
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry FivePointMonotone.Foundation Finset Filter
open scoped Topology

noncomputable section

private lemma ip_symm (X : Config) (i j : Vertex) : ip X i j = ip X j i :=
  dotProduct_comm (X i) (X j)

/-- Pairing with the differences from the last vertex detects each coefficient. -/
private lemma not_simplex {X : Config} (hx : OnSphere X) {t : ℝ} (ht : t < 1) :
    ∃ i j, i ≠ j ∧ ip X i j ≠ t := by
  by_contra! h
  have hi : LinearIndependent ℝ (fun i : Fin 4 => X i.castSucc) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc k => ?_
    let y := X k.castSucc - X (Fin.last 4)
    have he (i : Fin 4) : X i.castSucc ⬝ᵥ y = if i = k then 1 - t else 0 := by
      unfold y
      rw [dotProduct_sub]
      change ip X i.castSucc k.castSucc - ip X i.castSucc (Fin.last 4) = _
      rw [h _ _ (Fin.castSucc_ne_last i)]
      by_cases hik : i = k
      · subst i
        rw [ite_eq_left rfl, show ip X k.castSucc k.castSucc = 1 from hx _]
      · rw [ite_eq_right hik, h _ _ (by simpa using hik), sub_self]
    have hh := congrArg (fun z : Point => z ⬝ᵥ y) hc
    simp [sum_dotProduct, smul_dotProduct, he, (sub_pos.mpr ht).ne'] at hh
    exact hh
  have hd := hi.fintype_card_le_finrank
  norm_num [Point, Module.finrank_pi] at hd

private lemma edge_strict {f : ℝ → ℝ} (hf : StrictAnalytic f)
    {t : ℝ} (ht : t ∈ physicalInterval) (hd : DifferentiableAt ℝ f t) (hne : t ≠ -1 / 4) :
    0 < (1 + 4*t) * (deriv f t - deriv f (-1 / 4)) := by
  have hc := hf.2.2.2.1
  have ha : (-1 / 4 : ℝ) ∈ physicalInterval := by norm_num [physicalInterval]
  have da : DifferentiableAt ℝ f (-1 / 4) :=
    (hf.2.1.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds (by norm_num [interiorInterval] : (-1 / 4 : ℝ) ∈ interiorInterval))
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (by linarith)
      (sub_neg.mpr ((hc.deriv_lt_slope ht ha h hd).trans (hc.slope_lt_deriv ht ha h da)))
  · exact mul_pos (by linarith)
      (sub_pos.mpr ((hc.deriv_lt_slope ha ht h da).trans (hc.slope_lt_deriv ha ht h hd)))

/-- Compare each edge force with the force at the regular simplex. -/
private lemma positive_sum {f : ℝ → ℝ} {X : Config} (hx : Valid X)
    (hf : StrictAnalytic f) (hs : SmoothAtEdges f X) :
    0 < ∑ i, ∑ j ∈ univ.erase i, (1 + 4 * ip X i j) * force f X i j := by
  let d := deriv f (-1 / 4)
  have hd : 0 < d := (hf.2.2.2.2 _ (by norm_num [interiorInterval] :
    (-1 / 4 : ℝ) ∈ interiorInterval)).1
  let g := fun i j => (1 + 4 * ip X i j) * (force f X i j - d)
  have hpos (i j : Vertex) (hij : i ≠ j) (ht : ip X i j ≠ -1 / 4) : 0 < g i j :=
    edge_strict hf (Foundation.f1.bounds X hx i j hij)
      ((hs i j hij).1.differentiableAt (by norm_num)) ht
  have hnn (i j : Vertex) (hj : j ∈ univ.erase i) : 0 ≤ g i j := by
    by_cases ht : ip X i j = -1 / 4
    · norm_num [g, ht]
    · exact (hpos i j (mem_erase.mp hj).1.symm ht).le
  have hg : 0 < ∑ i, ∑ j ∈ univ.erase i, g i j := by
    obtain ⟨i,j,hij,ht⟩ := not_simplex hx.1 (by norm_num : (-1 / 4 : ℝ) < 1)
    exact sum_pos' (fun k _ => sum_nonneg (hnn k))
      ⟨i, mem_univ _, sum_pos' (hnn i) ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ _⟩,
        hpos i j hij ht⟩⟩
  have row (i : Vertex) :
      ∑ j ∈ univ.erase i, (1 + 4 * ip X i j) = 4 * (X i ⬝ᵥ ∑ j, X j) := by
    rw [sum_erase_eq_sub (mem_univ i), sum_add_distrib, ← mul_sum, dotProduct_sum,
      show ip X i i = 1 from hx.1 i]
    norm_num [Vertex, ip, dot, dotProduct]
  have hsum : 0 ≤ (∑ i, ∑ j ∈ univ.erase i, (1 + 4 * ip X i j)) * d := by
    simp_rw [row]
    rw [← mul_sum, ← sum_dotProduct]
    exact mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _)) hd.le
  simp only [g, mul_sub, sum_sub_distrib, ← sum_mul] at hg
  exact hsum.trans_lt (sub_pos.mp hg)

private lemma difference (f : ℝ → ℝ) (X : Config) (i j : Vertex) :
    stressQuadratic f X (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)) =
      stress f X i i - stress f X j i - (stress f X i j - stress f X j j) := by
  simp [stressQuadratic, mul_sub, sub_mul, ite_mul, mul_ite, sum_sub_distrib]

/-- In fact some difference of two coordinate vectors is a negative direction. -/
theorem negativePair {f : ℝ → ℝ} {X : Config} (hx : Valid X)
    (hf : StrictAnalytic f) (hs : SmoothAtEdges f X) :
    ∃ i j : Vertex, stressQuadratic f X (fun k =>
      (if k = i then 1 else 0) - (if k = j then 1 else 0)) < 0 := by
  by_contra! h
  have hpair (i j : Vertex) : 2 * stress f X i j ≤ stress f X i i + stress f X j j := by
    have hh := h i j
    rw [difference] at hh
    have sym : stress f X j i = stress f X i j := by
      by_cases hij : i = j
      · rw [hij]
      · simp [stress, hij, Ne.symm hij, force, ip_symm X j i]
    linarith
  have htotal := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hpair i j
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, Nat.cast_ofNat] at htotal
  have row (i : Vertex) : ∑ j ∈ univ.erase i, (1 + 4 * ip X i j) * force f X i j =
      (∑ j, stress f X i j) - 5 * stress f X i i := by
    rw [← sum_erase_add _ (fun j => stress f X i j) (mem_univ i)]
    have hoff : ∑ j ∈ univ.erase i, stress f X i j = ∑ j ∈ univ.erase i, force f X i j :=
      sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1.symm
    rw [hoff, show stress f X i i = _ from ite_eq_left rfl]
    simp only [add_mul, one_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    ring
  have hp := positive_sum hx hf hs
  simp_rw [row] at hp
  rw [sum_sub_distrib, ← mul_sum] at hp
  linarith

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

private lemma normal {X : Config} (hx : ¬ FullSpan X) :
    ∃ n : Point, 0 < n ⬝ᵥ n ∧ ∀ i, X i ⬝ᵥ n = 0 := by
  obtain ⟨L, hL, hker⟩ := (Submodule.span ℝ (Set.range X)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hx)
  let n : Point := fun k => L (Pi.single k 1)
  have repr (x : Point) : x ⬝ᵥ n = L x := by
    have decomp : ∑ k, x k • (Pi.single k 1 : Point) = x := by
      simp_rw [← Pi.single_smul', smul_eq_mul, mul_one]
      exact univ_sum_single x
    conv => rhs; rw [← decomp, map_sum]
    simp [dotProduct, n]
  have hn : n ≠ 0 := by
    intro h
    apply hL
    apply LinearMap.ext
    intro x
    rw [← repr, h, dotProduct_zero]
    rfl
  refine ⟨n, ?_, fun i => (repr _).trans (LinearMap.mem_ker.mp
    (hker (Submodule.subset_span (Set.mem_range_self i))))⟩
  exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hn))

private def halfEdge (f : ℝ → ℝ) (X : Config) (v : Weights) (i j : Vertex) : ℝ :=
  force f X i j * (v i * v j - ip X i j * (v i)^2)

private lemma sum_halfEdge (f : ℝ → ℝ) (X : Config) (v : Weights) :
    ∑ i, ∑ j ∈ univ.erase i, halfEdge f X v i j = stressQuadratic f X v := by
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_erase_add _ (fun j => v i * stress f X i j * v j) (mem_univ i)]
  rw [show stress f X i i = _ from ite_eq_left rfl, mul_neg, neg_mul, mul_sum, sum_mul,
    ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [show stress f X i j = force f X i j from ite_eq_right (mem_erase.mp hj).1.symm]
  unfold halfEdge
  ring

/-- Use squared height as parameter. The points need only be continuous at zero,
whereas their pairwise inner products have smooth extensions across zero. -/
private def scale (q u s : ℝ) := Real.sqrt (1 - s * (q * u^2))

private def edge (t q u v s : ℝ) := scale q u s * scale q v s * t + s * (q * u * v)

private lemma scale_deriv (q u : ℝ) : HasDerivAt (scale q u) (-(q * u^2) / 2) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (q * u^2)).const_sub 1
  exact (h.sqrt (by simp)).congr_deriv (by simp)

private lemma energy_deriv {f : ℝ → ℝ} {X : Config} (hf : SmoothAtEdges f X)
    (v : Weights) (q : ℝ) :
    HasDerivAt (fun s => ∑ e ∈ pairs, f (edge (ip X e.1 e.2) q (v e.1) (v e.2) s))
      (q / 2 * stressQuadratic f X v) 0 := by
  rw [← sum_halfEdge, ← ends, mul_sum]
  refine HasDerivAt.fun_sum fun e he => ?_
  obtain ⟨i,j⟩ := e
  have hij : i < j := (mem_filter.mp he).2
  have hi := (((scale_deriv q (v i)).fun_mul (scale_deriv q (v j))).mul_const (ip X i j)).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (q * v i * v j))
  have df : HasDerivAt f (force f X i j) (edge (ip X i j) q (v i) (v j) 0) := by
    simp only [edge, scale, zero_mul, sub_zero, Real.sqrt_one, one_mul, add_zero]
    exact ((hf i j hij.ne).1.differentiableAt (by norm_num)).hasDerivAt
  refine (HasDerivAt.comp (h := edge (ip X i j) q (v i) (v j)) (h₂ := f) 0 df hi).congr_deriv ?_
  simp only [halfEdge, scale, force, ip_symm X j i, zero_mul, sub_zero, Real.sqrt_one]
  ring

private lemma full_span {f : ℝ → ℝ} {X : Config} (hm : IsLocalSphereMinimizer f X)
    (hs : SmoothAtEdges f X) {v : Weights} (hv : stressQuadratic f X v < 0) : FullSpan X := by
  by_contra h
  obtain ⟨n, hq, hn⟩ := normal h
  let q := n ⬝ᵥ n
  let Y : ℝ → Config := fun s i => scale q (v i) s • X i + (Real.sqrt s * v i) • n
  let E := fun s => ∑ e ∈ pairs, f (edge (ip X e.1 e.2) q (v e.1) (v e.2) s)
  have h0 : Y 0 = X := by ext i k; simp [Y, scale]
  have ht : Tendsto Y (𝓝[>] 0) (𝓝 X) := by
    have hc : Continuous Y := by unfold Y scale; fun_prop
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hip (s : ℝ) (hs0 : 0 ≤ s) (i j : Vertex) :
      ip (Y s) i j = edge (ip X i j) q (v i) (v j) s := by
    change Y s i ⬝ᵥ Y s j = _
    simp only [Y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hn, dotProduct_comm n (X j), edge, show ip X i j = X i ⬝ᵥ X j from rfl, q]
    ring_nf
    rw [Real.sq_sqrt hs0]
    ring
  have he (s : ℝ) (hs0 : 0 ≤ s) : E s = energy f (Y s) :=
    sum_congr rfl fun e _ => congrArg f (hip s hs0 e.1 e.2).symm
  have hvalid : ∀ᶠ s in 𝓝[>] (0 : ℝ), OnSphere (Y s) := by
    refine eventually_all.mpr fun i => ?_
    have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < 1 - s * (q * v i ^ 2) :=
      (show Continuous (fun s : ℝ => 1 - s * (q * v i ^ 2)) by fun_prop).continuousWithinAt
        |>.eventually (lt_mem_nhds (by simp))
    filter_upwards [hp, self_mem_nhdsWithin] with s hs0 hs
    change ip (Y s) i i = 1
    rw [hip s (le_of_lt hs), show ip X i i = 1 from hm.1.1 i, edge, ← sq, scale,
      Real.sq_sqrt hs0.le]
    ring
  have hinj : ∀ᶠ Z : Config in 𝓝 X, Function.Injective Z := by
    suffices ∀ᶠ Z : Config in 𝓝 X, ∀ i j, i ≠ j → Z i ≠ Z j from
      this.mono fun _ h _ _ e => by_contra fun ne => h _ _ ne e
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    · exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
        (hm.1.2.ne h)).mono fun _ hne _ => hne
  have hd : 0 ≤ q / 2 * stressQuadratic f X v := by
    refine ge_of_tendsto (energy_deriv hs v q).tendsto_slope_zero_right ?_
    filter_upwards [ht.eventually hm.2, hvalid, ht.eventually hinj, self_mem_nhdsWithin]
      with s hmin hunit hi hs0
    change 0 ≤ s⁻¹ * (E (0 + s) - E 0)
    rw [zero_add, he s (le_of_lt hs0), he 0 le_rfl, h0]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hs0)) (sub_nonneg.mpr (hmin ⟨hunit,hi⟩))
  exact (mul_neg_of_pos_of_neg (div_pos hq (by norm_num : (0 : ℝ) < 2)) hv).not_ge hd

theorem g1 : StationaryRank where
  negativeStress _ _ hx hf hs _ := by
    obtain ⟨i,j,hij⟩ := negativePair hx hf hs
    exact ⟨_, hij⟩
  rank _ _ hm hs hf := by
    obtain ⟨_,_,hv⟩ := negativePair hm.1 hf hs
    exact full_span hm hs hv

/-- At a stationary configuration *every* coordinate difference is nonpositive.
Equality means the two vertices see each other vertex at the same distance. -/
theorem stationaryPair {f : ℝ → ℝ} {X : Config} (hx : Valid X)
    (hc : StrictConvexOn ℝ physicalInterval f)
    (hs : ∀ i j, i ≠ j → DifferentiableAt ℝ f (ip X i j)) (hb : TangentBalance f X)
    (i k : Vertex) (hik : i ≠ k) :
    let v : Weights := fun j => (if j = i then 1 else 0) - (if j = k then 1 else 0)
    stressQuadratic f X v ≤ 0 ∧ (stressQuadratic f X v = 0 ↔
      ∀ j, j ≠ i → j ≠ k → ip X j i = ip X j k) := by
  dsimp only
  rw [difference]
  let g := fun j => (stress f X j i - stress f X j k) * (ip X j i - ip X j k)
  let S := (univ.erase i).erase k
  have hg : ∑ j, g j = 0 := by
    have h (a : Vertex) : ∑ j, stress f X j a * (ip X j i - ip X j k) = 0 := by
      have hcol := g13.stressKernel f X hx.1 hb a
      have hdot := congrArg (fun z : Point => z ⬝ᵥ (X i - X k)) hcol
      simp only [weightedSum, sum_dotProduct, smul_dotProduct, zero_dotProduct] at hdot
      simp only [dotProduct_sub] at hdot
      exact hdot
    simp only [g, sub_mul, sum_sub_distrib, h]
    ring
  have key : (1 - ip X i k) *
      (stress f X i i - stress f X k i - (stress f X i k - stress f X k k)) =
      -(∑ j ∈ S, g j) := by
    rw [← sum_erase_add _ g (mem_univ i),
      ← sum_erase_add _ g (mem_erase.mpr ⟨hik.symm,mem_univ k⟩)] at hg
    have h' : (∑ j ∈ S, g j) + g k + g i = 0 := hg
    have hii : ip X i i = 1 := hx.1 i
    have hkk : ip X k k = 1 := hx.1 k
    rw [eq_neg_iff_add_eq_zero]
    calc
      _ = (∑ j ∈ S, g j) + g k + g i := by
        conv => rhs; arg 1; arg 2; unfold g
        conv => rhs; arg 2; unfold g
        rw [hii,hkk,ip_symm X k i]
        ring
      _ = 0 := h'
  have pos (j : Vertex) (hj : j ∈ S) (hne : ip X j i ≠ ip X j k) : 0 < g j := by
    obtain ⟨hjk,hji⟩ := mem_erase.mp hj
    have hi := (mem_erase.mp hji).1
    have a := Foundation.f1.bounds X hx j i hi
    have b := Foundation.f1.bounds X hx j k hjk
    have da := hs j i hi
    have db := hs j k hjk
    simp only [g, stress, hi, hjk, ↓reduceIte, force]
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr ((hc.deriv_lt_slope a b h da).trans (hc.slope_lt_deriv a b h db)))
        (sub_neg.mpr h)
    · exact mul_pos
        (sub_pos.mpr ((hc.deriv_lt_slope b a h db).trans (hc.slope_lt_deriv b a h da)))
        (sub_pos.mpr h)
  have nn (j) (hj : j ∈ S) : 0 ≤ g j := by
    by_cases he : ip X j i = ip X j k
    · simp [g,he]
    · exact (pos j hj he).le
  have hp := sub_pos.mpr (Foundation.f1.bounds X hx i k hik).2
  refine ⟨nonpos_of_mul_nonpos_right (key.trans_le (neg_nonpos.mpr (sum_nonneg nn))) hp, ?_⟩
  rw [← mul_eq_zero_iff_left hp.ne', key, neg_eq_zero, sum_eq_zero_iff_of_nonneg nn]
  simp only [S, mem_erase, mem_univ, and_true]
  constructor
  · intro h j hji hjk
    exact by_contra fun he => (pos j (mem_erase.mpr ⟨hjk,mem_erase.mpr ⟨hji,mem_univ _⟩⟩)
      he).ne (h j ⟨hjk,hji⟩).symm
  · rintro h j ⟨hjk,hji⟩
    simp [g,h j hji hjk]

private lemma negative_balanced {f : ℝ → ℝ} {X : Config} (hx : Valid X)
    (hf : StrictAnalytic f) (hs : SmoothAtEdges f X) (hb : TangentBalance f X) :
    ∃ v, stressQuadratic f X v < 0 := by
  by_contra! hn
  have same (j i k : Vertex) (hji : j ≠ i) (hjk : j ≠ k) : ip X j i = ip X j k := by
    by_cases hik : i = k
    · rw [hik]
    obtain ⟨h,e⟩ := stationaryPair hx hf.2.2.2.1
      (fun a b h => (hs a b h).1.differentiableAt (by norm_num)) hb i k hik
    exact e.mp (le_antisymm h (hn _)) j hji hjk
  obtain ⟨i,j,hij,hne⟩ := not_simplex hx.1 (Foundation.f1.bounds X hx 0 1 (by decide)).2
  apply hne
  by_cases hi : i = 0
  · subst i
    exact same 0 j 1 hij (by decide)
  rw [same i j 0 hij hi, ip_symm X i 0, same 0 i 1 (Ne.symm hi) (by decide)]

theorem g1_balance : StationaryRank where
  negativeStress _ _ := negative_balanced
  rank f X hm hs hf := by
    obtain ⟨_,hv⟩ := negative_balanced hm.1 hf hs (g13.balance f X hm hs)
    exact full_span hm hs hv

end
end FivePointMonotone.Solutions.Geometry
