import FivePointMonotone.Solutions.Geometry.G2
import FivePointMonotone.TaskStatements.Riesz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone.Riesz FivePointMonotone.Foundation FivePointMonotone.Geometry
open Set Finset Filter
open scoped Topology Matrix

noncomputable section

/-! Write d = 1-t and w = f'(t). The comparison uses only strict
monotonicity of d w in t, without taking fractional powers of ratios. -/

private lemma riesz_deriv (p : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (normalizedPotential p) (p * (1-t)^(-p-1)) t := by
  have h : 0 < 1-t := sub_pos.mpr ht
  have e := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := -p) (Or.inl h.ne')
  rw [neg_mul_neg,one_mul] at e
  exact e

private lemma riesz_smooth (p : ℝ) (k : ℕ) {t : ℝ} (ht : t < 1) :
    ContDiffAt ℝ k (normalizedPotential p) t :=
  (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_ne_zero.mpr ht.ne')

private lemma riesz_strict {p : ℝ} (hp : 0 < p) : StrictAnalytic (normalizedPotential p) := by
  have d1 (t : ℝ) (ht : t < 1) :
      deriv (normalizedPotential p) t = p * normalizedPotential (p+1) t := by
    rw [(riesz_deriv p ht).deriv,show -p-1 = -(p+1) by ring]
    rfl
  have d2 (t : ℝ) (ht : t < 1) :
      deriv (deriv (normalizedPotential p)) t =
        p * ((p+1) * normalizedPotential (p+1+1) t) := by
    have he : deriv (normalizedPotential p) =ᶠ[𝓝 t]
        (fun x => p * normalizedPotential (p+1) x) :=
      (gt_mem_nhds ht).mono fun x h => d1 x h
    rw [he.deriv_eq,((riesz_deriv (p+1) ht).const_mul p).deriv,
      show -(p+1)-1 = -(p+1+1) by ring]
    rfl
  have d3 (t : ℝ) (ht : t < 1) : 0 ≤ deriv (deriv (deriv (normalizedPotential p))) t := by
    have he : deriv (deriv (normalizedPotential p)) =ᶠ[𝓝 t]
        (fun x => p * ((p+1)*normalizedPotential (p+1+1) x)) :=
      (gt_mem_nhds ht).mono fun x h => d2 x h
    rw [he.deriv_eq,(((riesz_deriv (p+1+1) ht).const_mul (p+1)).const_mul p).deriv]
    have := sub_pos.mpr ht
    positivity
  have h1 (t : ℝ) (ht : t < 1) : 0 < deriv (normalizedPotential p) t := by
    rw [d1 t ht,normalizedPotential]
    exact mul_pos hp (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)
  have h2 (t : ℝ) (ht : t < 1) : 0 < deriv (deriv (normalizedPotential p)) t := by
    rw [d2 t ht,normalizedPotential]
    exact mul_pos hp (mul_pos (by linarith) (Real.rpow_pos_of_pos (sub_pos.mpr ht) _))
  have he : ContinuousOn (normalizedPotential p) physicalInterval :=
    fun _ ht => (riesz_deriv p ht.2).continuousAt.continuousWithinAt
  refine ⟨he,fun _ ht => (riesz_smooth p 3 ht.2).contDiffWithinAt,?_,?_,
    fun t ht => ⟨h1 t ht.2,h2 t ht.2,d3 t ht.2⟩⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ico (-1) 1) he fun x hx => ?_
    rw [interior_Ico] at hx
    exact h1 x hx.2
  · refine strictConvexOn_of_deriv2_pos (convex_Ico (-1) 1) he fun x hx => ?_
    rw [interior_Ico] at hx
    exact h2 x hx.2

private lemma scaled_mono {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun t => (1-t)*deriv (normalizedPotential p) t) physicalInterval := by
  have scale (t : ℝ) (h : t < 1) :
      (1-t)*deriv (normalizedPotential p) t = p*(1-t)^(-p) := by
    have h0 := (sub_pos.mpr h).ne'
    rw [(riesz_deriv p h).deriv,Real.rpow_sub_one h0]
    field_simp
  intro t ht u hu h
  dsimp only
  rw [scale t ht.2,scale u hu.2]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (sub_pos.mpr hu.2) (by linarith) (neg_neg_of_pos hp)) hp

private def gap (X : Config) (i j : Vertex) := 1 - ip X i j

private lemma gap_symm (X : Config) (i j : Vertex) : gap X i j = gap X j i :=
  congrArg (1 - ·) (dotProduct_comm (X i) (X j))

private lemma gap_zero {X : Config} (hx : OnSphere X) (i : Vertex) : gap X i i = 0 :=
  sub_eq_zero.mpr (hx i).symm

private lemma gap_pos {X : Config} (hx : Valid X) {i j : Vertex} (h : i ≠ j) :
    0 < gap X i j := sub_pos.mpr (Foundation.f1.bounds X hx _ _ h).2

private lemma affine_gap {X : Config} {w : Weights} (hw : (∑ i, w i) = 0)
    (hv : weightedSum X w = 0) (i : Vertex) :
    ∑ j, w j * gap X i j = 0 := by
  have h := congrArg (fun z : Point => X i ⬝ᵥ z) hv
  simp only [weightedSum,dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] at h
  simp only [gap,mul_sub,mul_one,sum_sub_distrib,hw]
  exact sub_eq_zero.mpr h.symm

private lemma row_gap {X : Config} {f : ℝ → ℝ} (hx : OnSphere X)
    (D : StressData f X) (i : Vertex) :
    ∑ j, gap X i j * force f X i j = stressScale f X * D.θ i := by
  rw [← D.thetaFormula,← sum_erase_add _ (fun j => stress f X i j) (mem_univ i),
    show stress f X i i = _ from ite_eq_left rfl,← sub_eq_add_neg,← sum_sub_distrib,
    ← sum_erase_add _ (fun j => gap X i j * force f X i j) (mem_univ i),
    gap_zero hx,zero_mul,add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [show stress f X i j = force f X i j from ite_eq_right (mem_erase.mp hj).1.symm,gap]
  ring

private def positive (w : Weights) := univ.filter fun i => 0 < w i

private lemma two_positive {X : Config} (hx : Valid X) {w : Weights}
    (hne : w ≠ 0) (hw : (∑ i, w i) = 0) (hv : weightedSum X w = 0) :
    2 ≤ (positive w).card := by
  have pos : ∃ i, 0 < w i := by
    by_contra! h
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp hw i (mem_univ i))
  obtain ⟨i,hi⟩ := pos
  have other : ∃ j, j ≠ i ∧ 0 < w j := by
    by_contra! h
    have nn (j) (_ : j ∈ Finset.univ) : w j * gap X i j ≤ 0 := by
      by_cases he : j = i
      · simp [he,gap_zero hx.1]
      · exact mul_nonpos_of_nonpos_of_nonneg (h j he) (gap_pos hx (Ne.symm he)).le
    have hz := (sum_eq_zero_iff_of_nonpos nn).mp (affine_gap hw hv i)
    have hh (j) (hj : j ∈ Finset.univ) (he : j ≠ i) : w j = 0 :=
      (mul_eq_zero.mp (hz j hj)).resolve_right (gap_pos hx (Ne.symm he)).ne'
    rw [sum_eq_single_of_mem i (mem_univ i) hh] at hw
    exact hi.ne' hw
  obtain ⟨j,hj,hj'⟩ := other
  have hsub : ({i,j} : Finset Vertex) ⊆ positive w := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_filter.mpr ⟨mem_univ _,hi⟩
    · obtain rfl := mem_singleton.mp hz
      exact mem_filter.mpr ⟨mem_univ _,hj'⟩
  exact (show 2 = ({i,j} : Finset Vertex).card by simp [Ne.symm hj]).trans_le (card_le_card hsub)

/-- Orient the affine dependence so that its positive side has exactly two
vertices. A zero coefficient on the other side is allowed. -/
private lemma orient {X : Config} {f : ℝ → ℝ} (hx : Valid X) (D : StressData f X) :
    ∃ w : Weights, (∑ i, w i) = 0 ∧ weightedSum X w = 0 ∧
      (∀ i j, D.ξ i * D.ξ j = w i * w j) ∧ (positive w).card = 2 := by
  have hp := two_positive hx D.xiNonzero D.xiSum D.xiKernel
  by_cases h : (positive D.ξ).card = 2
  · exact ⟨D.ξ,D.xiSum,D.xiKernel,fun _ _ => rfl,h⟩
  have hs : (∑ i, (-D.ξ) i) = 0 := by simp [D.xiSum]
  have hk : weightedSum X (-D.ξ) = 0 := by
    simpa [weightedSum] using congrArg Neg.neg D.xiKernel
  have hn := two_positive hx (neg_ne_zero.mpr D.xiNonzero) hs hk
  have hd : Disjoint (positive D.ξ) (positive (-D.ξ)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    simp [positive] at hi hi'
    linarith
  have hle := card_le_univ (positive D.ξ ∪ positive (-D.ξ))
  rw [card_union_of_disjoint hd,Fintype.card_fin] at hle
  exact ⟨-D.ξ,hs,hk,fun i j => by simp,by omega⟩

/-- If a force ratio is bounded by R > 1, both the ratio of scaled
forces and the *opposite* ratio of gaps are strictly smaller than R. -/
private lemma contract {f : ℝ → ℝ} {X : Config} (hx : Valid X) (hs : SmoothAtEdges f X)
    (hm : StrictMonoOn (fun t => (1-t)*deriv f t) physicalInterval)
    {a b j : Vertex} (ha : a ≠ j) (hb : b ≠ j)
    {R : ℝ} (hr : 1 < R) (hw : force f X a j ≤ R * force f X b j) :
    gap X a j * force f X a j < R * (gap X b j * force f X b j) ∧
    gap X b j < R * gap X a j := by
  have da := gap_pos hx ha
  have db := gap_pos hx hb
  have wb : 0 < force f X b j := (hs b j hb).2
  rcases lt_or_ge (ip X b j) (ip X a j) with h | h
  · have hlt : gap X b j * force f X b j < gap X a j * force f X a j :=
      hm (Foundation.f1.bounds X hx _ _ hb) (Foundation.f1.bounds X hx _ _ ha) h
    have hgap : gap X a j < gap X b j := sub_lt_sub_left h 1
    constructor
    · calc
        _ ≤ gap X a j * (R * force f X b j) := mul_le_mul_of_nonneg_left hw da.le
        _ < gap X b j * (R * force f X b j) :=
          mul_lt_mul_of_pos_right hgap (mul_pos (by linarith) wb)
        _ = _ := by ring
    · apply lt_of_mul_lt_mul_right _ wb.le
      exact hlt.trans_le (by linarith only [mul_le_mul_of_nonneg_left hw da.le])
  · have he : gap X a j * force f X a j ≤ gap X b j * force f X b j :=
      hm.monotoneOn (Foundation.f1.bounds X hx _ _ ha) (Foundation.f1.bounds X hx _ _ hb) h
    exact ⟨he.trans_lt (lt_mul_of_one_lt_left (mul_pos db wb) hr),
      (show gap X b j ≤ gap X a j from sub_le_sub_left h 1).trans_lt
        (lt_mul_of_one_lt_left da hr)⟩

private def rest (a b : Vertex) := (univ.erase a).erase b

private lemma mem_rest {a b j : Vertex} : j ∈ rest a b ↔ j ≠ a ∧ j ≠ b := by
  simp [rest,and_comm]

private lemma split_sum {A : Type} [AddCommMonoid A] {a b : Vertex} (h : a ≠ b)
    (g : Vertex → A) : ∑ i, g i = g a + g b + ∑ j ∈ rest a b, g j := by
  rw [← add_sum_erase _ g (mem_univ a),← add_sum_erase _ g
    (show b ∈ univ.erase a from mem_erase.mpr ⟨h.symm,mem_univ _⟩),← add_assoc]
  rfl

private lemma one_way {f : ℝ → ℝ} {X : Config} (hx : Valid X) (hs : SmoothAtEdges f X)
    (hm : StrictMonoOn (fun t => (1-t)*deriv f t) physicalInterval)
    (D : StressData f X) {w : Weights} (hw : (∑ i, w i) = 0) (hv : weightedSum X w = 0)
    (hmul : ∀ i j, D.ξ i * D.ξ j = w i * w j)
    {a b : Vertex} (hab : a ≠ b) (hb : 0 < w b)
    (hn : ∀ j ∈ rest a b, w j ≤ 0) : D.θ a ≤ D.θ b ∧ w a ≤ w b := by
  let R := max (D.θ a / D.θ b) (w a / w b)
  have ht : D.θ a ≤ R * D.θ b := (div_le_iff₀ (D.thetaPos b)).mp (le_max_left _ _)
  have hw' : w a ≤ R * w b := (div_le_iff₀ hb).mp (le_max_right _ _)
  by_cases h : R ≤ 1
  · exact ⟨ht.trans (mul_le_of_le_one_left (D.thetaPos b).le h),
      hw'.trans (mul_le_of_le_one_left hb.le h)⟩
  have hr := lt_of_not_ge h
  have cross (j) (hj : j ∈ rest a b) :
      gap X a j * force f X a j < R * (gap X b j * force f X b j) ∧
      gap X b j < R * gap X a j := by
    obtain ⟨hja,hjb⟩ := mem_rest.mp hj
    apply contract hx hs hm hja.symm hjb.symm hr
    rw [← show stress f X a j = force f X a j from ite_eq_right hja.symm,
      ← show stress f X b j = force f X b j from ite_eq_right hjb.symm,
      D.decomposition,D.decomposition,mul_left_comm R (stressScale f X)]
    apply mul_le_mul_of_nonneg_left _ D.scalePos.le
    rw [mul_assoc D.τ, mul_assoc D.τ,hmul,hmul]
    linarith only [mul_le_mul_of_nonneg_right ht (D.thetaPos j).le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right hw' (hn j hj)) D.tauPos.le]
  have dab := gap_pos hx hab
  have hθ : D.θ a / D.θ b < R := by
    apply (div_lt_iff₀ (D.thetaPos b)).mpr
    apply lt_of_mul_lt_mul_left _ D.scalePos.le
    rw [← row_gap hx.1 D a,mul_left_comm,← row_gap hx.1 D b,split_sum hab,split_sum hab,
      gap_zero hx.1,gap_zero hx.1,zero_mul,zero_mul,zero_add,add_zero,
      gap_symm X b a,show force f X b a = force f X a b from
        congrArg (deriv f) (dotProduct_comm (X b) (X a)),mul_add,mul_sum]
    exact add_lt_add_of_lt_of_le (lt_mul_of_one_lt_left (mul_pos dab (hs _ _ hab).2) hr)
      (sum_le_sum fun j hj => (cross j hj).1.le)
  have hξ : w a / w b < R := by
    have ea := affine_gap hw hv a
    have eb := affine_gap hw hv b
    rw [split_sum hab,gap_zero hx.1,mul_zero,zero_add] at ea
    rw [split_sum hab,gap_zero hx.1,mul_zero,add_zero,gap_symm X b a] at eb
    have pos : ∃ j ∈ rest a b, w j < 0 := by
      by_contra! h
      have hs0 := sum_nonneg (s := rest a b) (fun j hj => mul_nonneg (h j hj)
        (gap_pos hx (mem_rest.mp hj).1.symm).le)
      linarith only [ea,hs0,mul_pos hb dab]
    have lt : R * (∑ j ∈ rest a b, w j * gap X a j) < ∑ j ∈ rest a b, w j * gap X b j := by
      rw [mul_sum]
      apply sum_lt_sum
      · intro j hj
        rw [mul_left_comm]
        exact mul_le_mul_of_nonpos_left (cross j hj).2.le (hn j hj)
      · obtain ⟨j,hj,hj'⟩ := pos
        exact ⟨j,hj,by rw [mul_left_comm]; exact mul_lt_mul_of_neg_left (cross j hj).2 hj'⟩
    apply (div_lt_iff₀ hb).mpr
    apply lt_of_mul_lt_mul_right _ dab.le
    linarith only [lt,eb,congrArg (R * ·) ea]
  exact ((max_lt hθ hξ).false).elim

private lemma label_two {a b : Vertex} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm Vertex, σ 0 = a ∧ σ 1 = b := by
  let π := Equiv.swap 0 a
  have hp : π 0 = a := Equiv.swap_apply_left _ _
  have h0 : (0 : Vertex) ≠ π.symm b := fun h => hab
    (hp.symm.trans ((congrArg π h).trans (π.apply_symm_apply b)))
  refine ⟨(Equiv.swap 1 (π.symm b)).trans π,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) h0,hp]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]

private lemma sum_five {A : Type} [AddCommMonoid A] (σ : Equiv.Perm Vertex) (g : Vertex → A) :
    ∑ i, g i = g (σ 0) + g (σ 1) + ∑ j : Fin 3, g (σ (Fin.natAdd 2 j)) := by
  rw [← Equiv.sum_comp σ g,Fin.sum_univ_add (a := 2) (b := 3),Fin.sum_univ_two]
  rfl

private lemma mirror_of_weights {X : Config} {w : Weights} (hw : (∑ i, w i) = 0)
    (hv : weightedSum X w = 0) {a b : Vertex} (hab : a ≠ b)
    (ha : 0 < w a) (he : w a = w b) (hn : ∀ j ∈ rest a b, w j ≤ 0)
    (hip : ∀ j ∈ rest a b, ip X a j = ip X b j) : HasRieszMirror X := by
  obtain ⟨σ,h0,h1⟩ := label_two hab
  let z := fun j : Fin 3 => σ (Fin.natAdd 2 j)
  have hz (j : Fin 3) : z j ∈ rest a b := by
    rw [mem_rest,← h0,← h1]
    exact ⟨σ.injective.ne (by fin_cases j <;> decide),σ.injective.ne (by fin_cases j <;> decide)⟩
  have hpos : 0 < 2*w a := by positivity
  refine ⟨σ,fun j => (2*w a)⁻¹ * (-w (z j)),?_⟩
  dsimp only
  rw [h0,h1]
  refine ⟨fun j => hip _ (hz j),fun j => mul_nonneg (inv_pos.mpr hpos).le
    (neg_nonneg.mpr (hn _ (hz j))),?_,?_⟩
  · rw [sum_five σ w,h0,h1,← he] at hw
    rw [← mul_sum,sum_neg_distrib,show -(∑ j, w (z j)) = 2*w a by
      unfold z; linarith only [hw],inv_mul_cancel₀ hpos.ne']
  · rw [weightedSum,sum_five σ,h0,h1,← he] at hv
    have hsum : ∑ j, (-w (z j)) • X (z j) = w a • (X a + X b) := by
      simp only [neg_smul,sum_neg_distrib,smul_add]
      exact (eq_neg_of_add_eq_zero_left hv).symm
    intro k
    have h := congrFun hsum k
    simp only [Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul,Pi.add_apply] at h
    change (X a k + X b k)/2 = ∑ j, ((2*w a)⁻¹ * -w (z j)) * X (z j) k
    simp_rw [mul_assoc]
    rw [← mul_sum]
    simp only [Fin.sum_univ_three]
    rw [h]
    field_simp

/-- A stronger mirror criterion: the two-point side is symmetric whenever
the force times the gap is strictly increasing in the inner product. -/
theorem scaledForceMirror {f : ℝ → ℝ} {X : Config} (hx : Valid X) (hs : SmoothAtEdges f X)
    (hm : StrictMonoOn (fun t => (1-t)*deriv f t) physicalInterval)
    (D : StressData f X) : HasRieszMirror X := by
  obtain ⟨w,hw,hv,hmul,hcount⟩ := orient hx D
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hcount
  have ha : 0 < w a := (mem_filter.mp (show a ∈ positive w by rw [he]; simp)).2
  have hb : 0 < w b := (mem_filter.mp (show b ∈ positive w by rw [he]; simp)).2
  have hn (j) (hj : j ∈ rest a b) : w j ≤ 0 := by
    by_contra! h
    have hj' : j ∈ positive w := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [he,Finset.mem_insert,Finset.mem_singleton] at hj'
    exact hj'.elim (mem_rest.mp hj).1 (mem_rest.mp hj).2
  have h₁ := one_way hx hs hm D hw hv hmul hab hb hn
  have h₂ := one_way hx hs hm D hw hv hmul hab.symm ha
    (fun j hj => hn _ (mem_rest.mpr (mem_rest.mp hj).symm))
  have hθ := le_antisymm h₁.1 h₂.1
  have hξ := le_antisymm h₁.2 h₂.2
  refine mirror_of_weights hw hv hab ha hξ hn fun j hj => ?_
  obtain ⟨hja,hjb⟩ := mem_rest.mp hj
  have hforce : deriv f (ip X a j) = deriv f (ip X b j) := by
    change force f X a j = force f X b j
    rw [← show stress f X a j = force f X a j from ite_eq_right hja.symm,
      ← show stress f X b j = force f X b j from ite_eq_right hjb.symm,
      D.decomposition,D.decomposition,mul_assoc D.τ,mul_assoc D.τ,hmul,hmul,hθ,hξ]
  have hA := Foundation.f1.bounds X hx a j hja.symm
  have hB := Foundation.f1.bounds X hx b j hjb.symm
  have hw' := (hs b j hjb.symm).2
  rcases lt_trichotomy (ip X a j) (ip X b j) with h | h | h
  · have hlt := hm hA hB h
    dsimp only at hlt
    rw [hforce] at hlt
    exact ((mul_lt_mul_of_pos_right (sub_lt_sub_left h 1) hw').not_ge hlt.le).elim
  · exact h
  · have hlt := hm hB hA h
    dsimp only at hlt
    rw [hforce] at hlt
    exact ((mul_lt_mul_of_pos_right (sub_lt_sub_left h 1) hw').not_ge hlt.le).elim

/-- The comparison works already at a local spherical minimum. -/
theorem localMirror {f : ℝ → ℝ} {X : Config} (hl : IsLocalSphereMinimizer f X)
    (hf : StrictAnalytic f) (hs : SmoothAtEdges f X)
    (hm : StrictMonoOn (fun t => (1-t)*deriv f t) physicalInterval) : HasRieszMirror X := by
  have hr := Geometry.g1.rank _ _ hl hs hf
  have hb := Geometry.g13.balance _ _ hl hs
  obtain ⟨D⟩ := Geometry.g2.existsData _ _ hf hl.1 hr hs hb
  exact scaledForceMirror hl.1 hs hm D

/-- Regularity used both for the mirror argument and for the centered
triangle comparison, including configurations with an antipodal pair. -/
theorem rieszRegularity {p : ℝ} (hp : 0 < p) :
    StrictAnalytic (normalizedPotential p) ∧
      ∀ X : Config, Valid X → SmoothAtEdges (normalizedPotential p) X := by
  refine ⟨riesz_strict hp,?_⟩
  intro X hX i j hij
  have ht := (Foundation.f1.bounds X hX i j hij).2
  refine ⟨riesz_smooth p 2 ht,?_⟩
  rw [(riesz_deriv p ht).deriv]
  exact mul_pos hp (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)

theorem rz1 : MirrorReduction := by
  intro p hp X hmin
  have hl : IsLocalSphereMinimizer (normalizedPotential p) X :=
    ⟨hmin.1,Eventually.of_forall hmin.2⟩
  obtain ⟨hf,hs⟩ := rieszRegularity hp
  exact localMirror hl hf (hs X hmin.1) (scaled_mono hp)

end
end FivePointMonotone.Solutions.Riesz
