import FivePointMonotone.Solutions.Riesz.RZ3
import FivePointMonotone.Solutions.Riesz.RZ10
import FivePointMonotone.Solutions.Riesz.RZ11
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone FivePointMonotone.Riesz Set Filter
open scoped Topology

noncomputable section

/-! We compare *all* levels of the gap y-x. On a closed band the energy
tilted by -ε(y-x) can only achieve its minimum at the largest gap.
An arbitrarily small tilt deals with the diagonal using first derivatives. -/

private def interaction (p x y : ℝ) := (1-x*y)^(-(p+1))

private lemma force_anti {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (depthForce (p+1)) (Icc 0 (1/2)) := by
  have hd := rz10.2.1 p
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun t ht => (hd t hp ht).1.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨h,h'⟩ := hd t hp (interior_subset ht)
    rw [h.deriv]
    exact neg_neg_of_pos h'

private lemma force_half (q : ℝ) : depthForce q (1/2) = 0 := by
  unfold depthForce
  norm_num

private lemma force_pos {p t : ℝ} (hp : 0 < p) (ht : t ∈ Ico (0:ℝ) (1/2)) :
    0 < depthForce (p+1) t := by
  rw [← force_half (p+1)]
  exact force_anti hp ⟨ht.1,ht.2.le⟩ ⟨by norm_num,le_rfl⟩ ht.2

private lemma at_root {p a : ℝ} (ha : OptimalDepth p a) :
    depthForce (p+1) a = 2*a*interaction p a a := by
  obtain ⟨ha₀,ha₁,he⟩ := ha
  have h₀ : 0 < 1-a := by linarith
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < 1-a^2 := by nlinarith
  simp only [rootResidual,Real.rpow_eq_pow,sub_eq_zero] at he
  have hf : (1+a)^(-(p+1)) = (1-a)^(p+1)*(1-a^2)^(-(p+1)) := by
    rw [show 1-a^2 = (1-a)*(1+a) by ring,Real.mul_rpow h₀.le h₁.le,
      ← mul_assoc,← Real.rpow_add h₀,add_neg_cancel,Real.rpow_zero,one_mul]
  have hg : (2:ℝ)^(-(p+1)) = 2^(-p)/2 := by
    rw [show -(p+1) = -p-1 by ring,Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  simp only [depthForce,interaction,Real.rpow_eq_pow,← sq a]
  rw [hf,he,Real.mul_rpow (by norm_num) h₂.le,hg]
  ring

private lemma straddle {p x y a : ℝ} (hp : 0 < p) (ha : OptimalDepth p a)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1/2)
    (hl : 2*y*interaction p x y ≤ depthForce (p+1) x)
    (hr : depthForce (p+1) y ≤ 2*x*interaction p x y) :
    x < a ∧ a < y := by
  have ha₀ := ha.1
  have ha₁ := ha.2.1
  have ha' : a ∈ Icc (0:ℝ) (1/2) := ⟨ha₀.le,by linarith⟩
  have h₀ : 0 < 1-x*y := by nlinarith
  have h₁ : 0 < 1-a*a := by nlinarith
  have hw : 0 < interaction p x y := Real.rpow_pos_of_pos h₀ _
  have hw' : 0 < interaction p a a := Real.rpow_pos_of_pos h₁ _
  have hq : -(p+1) ≤ 0 := by linarith
  constructor
  · by_contra! h
    have hd := (force_anti hp).antitoneOn ha' ⟨hx,by linarith⟩ h
    rw [at_root ha] at hd
    have hk : interaction p a a ≤ interaction p x y :=
      Real.rpow_le_rpow_of_nonpos h₀
        (sub_le_sub_left (mul_le_mul h (by linarith) ha₀.le hx) _) hq
    exact (not_lt_of_ge (hl.trans hd)) (mul_lt_mul_of_pos_right (by linarith) hw' |>.trans_le
      (mul_le_mul_of_nonneg_left hk (by linarith)))
  · by_contra! h
    have hd := (force_anti hp).antitoneOn ⟨by linarith,hy⟩ ha' h
    rw [at_root ha] at hd
    have hk : interaction p x y ≤ interaction p a a :=
      Real.rpow_le_rpow_of_nonpos h₁
        (sub_le_sub_left (mul_le_mul (by linarith) h (by linarith) ha₀.le) _) hq
    exact (not_lt_of_ge (hd.trans hr)) ((mul_le_mul_of_nonneg_left hk (by linarith)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) hw'))

/-- A strict comparison of the two scaled partial derivatives rules out
even the weak signs that would prevent both outward coordinate moves. -/
private lemma outward {p x y : ℝ} (hp : 0 < p) (hp' : p ≤ 6)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1/2)
    (hl : 2*y*interaction p x y ≤ depthForce (p+1) x)
    (hr : depthForce (p+1) y ≤ 2*x*interaction p x y) : False := by
  obtain ⟨a,_,_,_,ha⟩ := rz3
  obtain ⟨ha₀,_,ha₁,_⟩ := ha p hp
  obtain ⟨hxa,hay⟩ := straddle hp ha₀ hx.le hxy hy.le hl hr
  have hy₀ := hx.trans hxy
  have hb (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
      0 < depthRatio (p+1) t ∧ depthForce (p+1) t * depthRatio (p+1) t = 1-2*t := by
    have hf := force_pos hp ⟨ht.1.le,ht.2⟩
    exact ⟨div_pos (by linarith [ht.2]) hf,mul_div_cancel₀ _ hf.ne'⟩
  obtain ⟨hbx,hex⟩ := hb x ⟨hx,hxy.trans hy⟩
  obtain ⟨hby,hey⟩ := hb y ⟨hy₀,hy⟩
  have h₀ := mul_le_mul_of_nonneg_right hl hbx.le
  have h₁ := mul_le_mul_of_nonneg_right hr hby.le
  rw [hex] at h₀
  rw [hey] at h₁
  have hd := rz11 (p+1) x y (by linarith) (by linarith) hx (hxa.trans ha₀.2.1).le
    ((ha₁ hp').trans hay).le hy
  simp only [secondDepthDividedDifference,ite_eq_right hxy.ne,powerRatio,Real.rpow_eq_pow] at hd
  rw [div_lt_div_iff₀ (sub_pos.mpr hxy) (mul_pos hx hy₀)] at hd
  have hk : (1-x*y)^(p+1)*(y-x) < y*depthRatio (p+1) x-x*depthRatio (p+1) y := by
    rw [sub_mul,show (depthRatio (p+1) y-1)/y*(x*y) = (depthRatio (p+1) y-1)*x by field_simp,
      show (depthRatio (p+1) x-1)/x*(x*y) = (depthRatio (p+1) x-1)*y by field_simp] at hd
    linarith only [hd]
  have hi : 0 < 1-x*y := by nlinarith
  have hw : 0 < interaction p x y := Real.rpow_pos_of_pos hi _
  have he : interaction p x y * (1-x*y)^(p+1) = 1 := by
    unfold interaction
    rw [← Real.rpow_add hi,neg_add_cancel,Real.rpow_zero]
  have ht := mul_lt_mul_of_pos_left hk hw
  rw [← mul_assoc,he,one_mul] at ht
  linarith only [h₀,h₁,ht]

private lemma no_barrier {p x y ε : ℝ} (hp : 0 < p) (hp' : p ≤ 6)
    (hd : DepthDomain x y) (hg : y-x < 1/2) (hε : 0 ≤ ε) (hne : 0 < ε ∨ x < y)
    (hl : 0 < x → 2*p*(2*y*interaction p x y-depthForce (p+1) x) + ε ≤ 0)
    (hr : y < 1/2 → 0 ≤ 2*p*(2*x*interaction p x y-depthForce (p+1) y) - ε) : False := by
  obtain ⟨hx,hxy,hy⟩ := hd
  have hp₂ : 0 < 2*p := by positivity
  have h₀ (h : 0 < x) : 2*y*interaction p x y ≤ depthForce (p+1) x := by
    apply le_of_mul_le_mul_left _ hp₂
    linarith only [hl h,hε]
  have h₁ (h : y < 1/2) : depthForce (p+1) y ≤ 2*x*interaction p x y := by
    apply le_of_mul_le_mul_left _ hp₂
    linarith only [hr h,hε]
  rcases hx.eq_or_lt with h | h
  · subst x
    have hy' : y < 1/2 := by linarith
    linarith only [h₁ hy',force_pos hp ⟨hxy,hy'⟩]
  rcases hy.eq_or_lt with he | he
  · subst y
    have hd' := force_anti hp (show (0:ℝ) ∈ Icc 0 (1/2) by norm_num) ⟨hx,hxy⟩ h
    have hw : 1 ≤ interaction p x (1/2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
    rw [show depthForce (p+1) 0 = 1 by simp [depthForce]] at hd'
    linarith only [hw,hd',h₀ h]
  rcases hxy.eq_or_lt with heq | hlt
  · subst y
    have := hne.resolve_right (lt_irrefl _)
    linarith only [this,hl h,hr he]
  exact outward hp hp' h hlt he (h₀ h) (h₁ he)

private def band (l d : ℝ) : Set (ℝ × ℝ) :=
  {z | DepthDomain z.1 z.2 ∧ l ≤ z.2-z.1 ∧ z.2-z.1 ≤ d}

private def tilted (p ε : ℝ) (z : ℝ × ℝ) := planarEnergy p z.1 z.2 - ε*(z.2-z.1)

private lemma band_compact (l d : ℝ) : IsCompact (band l d) := by
  have hc : IsClosed (band l d) := by
    have a : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} := isClosed_le continuous_const continuous_fst
    have b : IsClosed {z : ℝ × ℝ | z.1 ≤ z.2} := isClosed_le continuous_fst continuous_snd
    have c : IsClosed {z : ℝ × ℝ | z.2 ≤ 1/2} := isClosed_le continuous_snd continuous_const
    have u : IsClosed {z : ℝ × ℝ | l ≤ z.2-z.1} :=
      isClosed_le continuous_const (continuous_snd.sub continuous_fst)
    have w : IsClosed {z : ℝ × ℝ | z.2-z.1 ≤ d} :=
      isClosed_le (continuous_snd.sub continuous_fst) continuous_const
    exact (a.inter (b.inter c)).inter (u.inter w)
  apply ((isCompact_Icc (a := (0:ℝ)) (b := 1/2)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1/2))).of_isClosed_subset hc
  rintro ⟨x,y⟩ ⟨⟨hx,hxy,hy⟩,_⟩
  exact ⟨⟨hx,hxy.trans hy⟩,hx.trans hxy,hy⟩

private lemma band_min {l d : ℝ} (p ε : ℝ) (hl : 0 ≤ l) (hld : l ≤ d) (hd : d ≤ 1/2) :
    ∃ z ∈ band l d, IsMinOn (tilted p ε) (band l d) z := by
  apply (band_compact l d).exists_isMinOn
  · exact ⟨(0,d),⟨le_rfl,hl.trans hld,hd⟩,by simpa using hld,by simp⟩
  rintro ⟨x,y⟩ ⟨⟨hx,hxy,hy⟩,_⟩
  change 0 ≤ x at hx
  change x ≤ y at hxy
  change y ≤ 1/2 at hy
  have hx₁ : 0 < 1+x := by linarith
  have hy₁ : 0 < 1+y := by linarith
  have hx₂ : 0 < 2*(1-x^2) := by nlinarith
  have hy₂ : 0 < 2*(1-y^2) := by nlinarith
  have hk : 0 < 1-x*y := by nlinarith
  apply ContinuousAt.continuousWithinAt
  unfold tilted planarEnergy latitudeTerm
  simp only [Real.rpow_eq_pow]
  fun_prop (disch := left; first | exact hx₁.ne' | exact hy₁.ne' | exact hx₂.ne' | exact hy₂.ne' | exact hk.ne')

private lemma upper_edge {p ε l d x y : ℝ} (hp : 0 < p) (hp' : p ≤ 6)
    (hε : 0 ≤ ε) (hne : 0 < ε ∨ 0 < l) (hd : d ≤ 1/2)
    (hz : (x,y) ∈ band l d) (hmin : IsMinOn (tilted p ε) (band l d) (x,y)) :
    y-x = d := by
  change DepthDomain x y ∧ l ≤ y-x ∧ y-x ≤ d at hz
  obtain ⟨hdm,hl,hu⟩ := hz
  obtain ⟨hx,hxy,hy⟩ := hdm
  by_contra hne'
  have hgap := hu.lt_of_ne hne'
  obtain ⟨dx,dy⟩ := rz10.1 p x y hp ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩
  apply no_barrier hp hp' ⟨hx,hxy,hy⟩ (hgap.trans_le hd) hε
    (hne.imp_right (fun h => by linarith))
  · intro hx'
    have h : HasDerivAt (fun t => tilted p ε (t,y))
        (2*p*(2*y*interaction p x y-depthForce (p+1) x)+ε) x := by
      convert dx.sub (((hasDerivAt_id' x).const_sub y).const_mul ε) using 1
      · rfl
      unfold interaction
      simp only [Real.rpow_eq_pow]
      ring
    apply le_of_tendsto h.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show max (-x) (y-x-d) < 0 by simp; constructor <;> linarith))] with t ht ht'
    have ht₀ : t < 0 := ht
    obtain ⟨ha,hb⟩ := max_lt_iff.mp (show max (-x) (y-x-d) < t from ht')
    have he : (x+t,y) ∈ band l d :=
      ⟨⟨by change 0 ≤ x+t; linarith,by change x+t ≤ y; linarith,hy⟩,
        by change l ≤ y-(x+t); linarith,by change y-(x+t) ≤ d; linarith⟩
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht₀.le) (sub_nonneg.mpr (hmin he))
  · intro hy'
    have h : HasDerivAt (fun t => tilted p ε (x,t))
        (2*p*(2*x*interaction p x y-depthForce (p+1) y)-ε) y := by
      convert dy.sub (((hasDerivAt_id' y).sub_const x).const_mul ε) using 1
      · rfl
      unfold interaction
      simp only [Real.rpow_eq_pow,mul_one]
    apply ge_of_tendsto h.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show 0 < min (1/2-y) (d-(y-x)) by simp; constructor <;> linarith))] with t ht ht'
    have ht₀ : 0 < t := ht
    obtain ⟨ha,hb⟩ := lt_min_iff.mp (show t < min (1/2-y) (d-(y-x)) from ht')
    have he : (x,y+t) ∈ band l d :=
      ⟨⟨hx,by change x ≤ y+t; linarith,by change y+t ≤ 1/2; linarith⟩,
        by change l ≤ y+t-x; linarith,by change y+t-x ≤ d; linarith⟩
    exact mul_nonneg (inv_nonneg.mpr ht₀.le) (sub_nonneg.mpr (hmin he))

/-- On any prescribed larger gap we can match the starting energy.
If the minimum on the target slice were higher by ε, tilting by ε would
recover at most ε/2, contradicting the location of the tilted minimum. -/
private lemma match_gap {p x y d : ℝ} (hp : 0 < p) (hp' : p ≤ 6)
    (hxy : DepthDomain x y) (hgd : y-x ≤ d) (hd : d ≤ 1/2) :
    ∃ u v, DepthDomain u v ∧ v-u = d ∧ planarEnergy p u v ≤ planarEnergy p x y := by
  have hg := sub_nonneg.mpr hxy.2.1
  obtain ⟨⟨u,v⟩,hu,hm⟩ := band_min p 0 (hg.trans hgd) le_rfl hd
  change DepthDomain u v ∧ d ≤ v-u ∧ v-u ≤ d at hu
  refine ⟨u,v,hu.1,le_antisymm hu.2.2 hu.2.1,?_⟩
  by_contra! h
  let ε := planarEnergy p u v - planarEnergy p x y
  have hε : 0 < ε := sub_pos.mpr h
  obtain ⟨⟨a,b⟩,ha,hb⟩ := band_min p ε le_rfl (hg.trans hgd) hd
  have he := upper_edge hp hp' hε.le (Or.inl hε) hd ha hb
  have h₁ : tilted p 0 (u,v) ≤ tilted p 0 (a,b) := hm (show (a,b) ∈ band d d from ⟨ha.1,he.ge,he.le⟩)
  have h₂ : tilted p ε (a,b) ≤ tilted p ε (x,y) := hb (show (x,y) ∈ band 0 d from ⟨hxy,hg,hgd⟩)
  simp only [tilted,zero_mul,sub_zero,he] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left hd hε.le
  have h₄ := mul_nonneg hε.le hg
  have h₅ : ε = planarEnergy p u v - planarEnergy p x y := rfl
  linarith only [h₁,h₂,h₃,h₄,h₅,hε]

/-- Every strictly larger admissible gap admits a strictly better pair.
Equivalently, the minimum energy on a fixed-gap slice is strictly decreasing. -/
theorem lowerAtLargerGap {p x y d : ℝ} (hp : 0 < p) (hp' : p ≤ 6)
    (hxy : DepthDomain x y) (hgd : y-x < d) (hd : d ≤ 1/2) :
    ∃ u v, DepthDomain u v ∧ v-u = d ∧ planarEnergy p u v < planarEnergy p x y := by
  let e := (y-x+d)/2
  have hg := sub_nonneg.mpr hxy.2.1
  have h₀ : 0 < e := by unfold e; linarith
  have h₁ : y-x ≤ e := by unfold e; linarith
  have h₂ : e < d := by unfold e; linarith
  obtain ⟨a,b,ha,he,hb⟩ := match_gap hp hp' hxy h₁ (h₂.le.trans hd)
  obtain ⟨⟨u,v⟩,hu,hm⟩ := band_min p 0 h₀.le h₂.le hd
  have ht := upper_edge hp hp' le_rfl (Or.inr h₀) hd hu hm
  refine ⟨u,v,hu.1,ht,lt_of_lt_of_le ?_ hb⟩
  by_contra! h
  have hmin : IsMinOn (tilted p 0) (band e d) (a,b) := by
    intro z hz
    exact le_trans (by simpa [tilted] using h : tilted p 0 (a,b) ≤ tilted p 0 (u,v)) (hm hz)
  have he' := upper_edge hp hp' le_rfl (Or.inr h₀) hd
    (show (a,b) ∈ band e d from ⟨ha,he.ge,he.le.trans h₂.le⟩) hmin
  exact h₂.ne (he.symm.trans he')

private lemma at_bipyramid (p : ℝ) : planarEnergy p 0 (1/2) = bipyramidEnergy p := by
  have he : (3/2:ℝ)^(-p) = (2/3:ℝ)^p := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2), ← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num
  simp only [planarEnergy,latitudeTerm,bipyramidEnergy,Real.rpow_eq_pow]
  norm_num
  rw [he]
  ring

/-- RZ-4. The largest gap has exactly one admissible pair. -/
theorem rz4 : SmallExponents := by
  intro p x y hp hp' hxy
  obtain ⟨hx,hxy',hy⟩ := hxy
  by_cases he : x = 0 ∧ y = 1/2
  · rw [he.1,he.2,at_bipyramid]
    simp
  have hg : y-x < 1/2 := by by_contra! h; exact he ⟨by linarith,by linarith⟩
  obtain ⟨u,v,⟨hu,_,hv⟩,he',hlt⟩ := lowerAtLargerGap hp hp' ⟨hx,hxy',hy⟩ hg le_rfl
  rw [show u = 0 by linarith,show v = 1/2 by linarith,at_bipyramid] at hlt
  exact ⟨hlt.le,iff_of_false hlt.ne' he⟩

end

end FivePointMonotone.Solutions.Riesz
