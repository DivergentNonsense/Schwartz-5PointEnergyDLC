import FivePointMonotone.TaskStatements.Riesz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone.Riesz Set
open scoped Topology

noncomputable section

/-! The three elementary primitives below replace differentiation under the
integral sign. At t = 1 they give D and its first two v-derivatives, while
their t-derivatives encode the three moments we need. -/

private def mass (q v t : ℝ) := 1 + ((1+t*v)^q - 1)/v
private def moment (q v t : ℝ) := (q*t*(1+t*v)^(q-1) - (mass q v t-1))/v
private def second (q v t : ℝ) := (q*(q-1)*t^2*(1+t*v)^(q-2) - 2*moment q v t)/v
private def weight (q v t : ℝ) := q*(1+t*v)^(q-1)
private def node (v t : ℝ) := t/(1+t*v)
private def meanZ (q v : ℝ) := moment q v 1 / ((q-1)*mass q v 1)

private lemma primitive_derivs (q : ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    HasDerivAt (mass q v) (weight q v t) t ∧
    HasDerivAt (moment q v) ((q-1)*node v t*weight q v t) t ∧
    HasDerivAt (second q v) ((q-1)*(q-2)*node v t^2*weight q v t) t := by
  have hu : 0 < 1+t*v := by positivity
  have du := ((hasDerivAt_id' t).mul_const v).const_add 1
  have dp (s : ℝ) := du.rpow_const (p := s) (Or.inl hu.ne')
  have h₀ : HasDerivAt (mass q v) (weight q v t) t := by
    unfold mass weight
    convert (((dp q).sub_const 1).div_const v).const_add 1 using 1
    field_simp
  have h₁ : HasDerivAt (moment q v) ((q-1)*node v t*weight q v t) t := by
    unfold moment
    convert ((((hasDerivAt_id' t).const_mul q).mul (dp (q-1))).sub
      (h₀.sub_const 1)).div_const v using 1
    unfold node weight
    rw [Real.rpow_sub_one hu.ne' (q-1)]
    field_simp
    ring
  refine ⟨h₀,h₁,?_⟩
  unfold second
  convert ((((hasDerivAt_pow 2 t).const_mul (q*(q-1))).mul (dp (q-2))).sub
    (h₁.const_mul 2)).div_const v using 1
  unfold node weight
  rw [Real.rpow_sub_one hu.ne' (q-2),show q-2 = q-1-1 by ring,Real.rpow_sub_one hu.ne' (q-1)]
  norm_num
  field_simp
  ring

private lemma mass_derivs (q : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => mass q u 1) (moment q v 1) v ∧
    HasDerivAt (fun u => moment q u 1) (second q v 1) v := by
  have hu : 0 < 1+1*v := by positivity
  have du := ((hasDerivAt_id' v).const_mul 1).const_add 1
  have dp (s : ℝ) := du.rpow_const (p := s) (Or.inl hu.ne')
  have h₀ : HasDerivAt (fun u => mass q u 1) (moment q v 1) v := by
    unfold moment mass
    convert (((dp q).sub_const 1).div (hasDerivAt_id' v) hv.ne').const_add 1 using 1
    field_simp
    ring
  refine ⟨h₀,?_⟩
  unfold second
  have h₁ := ((((dp (q-1)).const_mul (q*1)).sub (h₀.sub_const 1)).div (hasDerivAt_id' v) hv.ne')
  convert h₁ using 1
  · rfl
  simp only [Pi.sub_apply]
  rw [show q-2 = q-1-1 by ring]
  unfold moment
  field_simp
  ring

private lemma mass_pos {q v : ℝ} (hq : 1 < q) (hv : 0 < v) : 0 < mass q v 1 := by
  have hh := Real.one_le_rpow (by linarith : 1 ≤ 1+1*v) (by linarith : 0 ≤ q)
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr hh) hv.le)

private lemma mean_eq {q v : ℝ} (hq : 1 < q) (hv : 0 < v) :
    moment q v 1 = (q-1)*mass q v 1*meanZ q v := by
  unfold meanZ
  exact (mul_div_cancel₀ _ (mul_pos (sub_pos.mpr hq) (mass_pos hq hv)).ne').symm

private lemma node_bounds {v t : ℝ} (hv : 0 < v) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ node v t ∧ node v t ≤ 1/(1+v) := by
  obtain ⟨h0,h1⟩ := ht
  unfold node
  refine ⟨by positivity,?_⟩
  field_simp
  linarith

private lemma nonneg_at_one {f : ℝ → ℝ} (h₀ : 0 ≤ f 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : 0 ≤ f 1 := by
  have hmono : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨d,h,_⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d,h,_⟩ := hd t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,h,hd'⟩ := hd t (interior_subset ht)
      exact h.deriv.symm ▸ hd'
  exact h₀.trans (hmono ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)

/-- Test any nonnegative quadratic against the three primitives. This
includes the mass one at zero. There is no division by q-2 at q=2. -/
private lemma quadratic {q v : ℝ} (hq : 1 < q) (hv : 0 < v) (a b c : ℝ)
    (htest : ∀ z ∈ Icc (0:ℝ) (1/(1+v)), 0 ≤ a + b*z + c*(q-2)*z^2) :
    0 ≤ a + b*meanZ q v + c*(second q v 1 / ((q-1)*mass q v 1)) := by
  have hm := mass_pos hq hv
  have hq' := sub_pos.mpr hq
  have h : 0 ≤ a*(q-1)*mass q v 1 + b*moment q v 1 + c*second q v 1 := by
    apply nonneg_at_one (f := fun t => a*(q-1)*mass q v t + b*moment q v t + c*second q v t)
    · have ha := htest 0 ⟨le_rfl,by positivity⟩
      simp [mass,moment,second] at ha ⊢
      exact mul_nonneg ha hq'.le
    · intro t ht
      obtain ⟨h₀,h₁,h₂⟩ := primitive_derivs q hv ht.1
      refine ⟨_,((h₀.const_mul (a*(q-1))).add (h₁.const_mul b)).add (h₂.const_mul c),?_⟩
      have hw : 0 < weight q v t := by
        unfold weight
        have := ht.1
        have : 0 < q := by linarith
        positivity
      have hn := mul_nonneg (htest _ (node_bounds hv ht)) (mul_pos hq' hw).le
      linarith only [hn]
  rw [mean_eq hq hv] at h
  field_simp
  linarith only [h]

private lemma mean_bounds {q v : ℝ} (hq : 1 < q) (hv : 0 < v) :
    meanZ q v ∈ Icc (0:ℝ) (1/(1+v)) := by
  constructor
  · simpa using quadratic hq hv 0 1 0 (fun z hz => by simpa using hz.1)
  · have h := quadratic hq hv (1/(1+v)) (-1) 0 (fun z hz => by linarith [hz.2])
    linarith

/-- Increasing q reweights the density by an increasing function. Compare
that multiplier just once, at the point where the node meets the old mean. -/
private lemma mean_mono {q p v : ℝ} (hq : 1 < q) (hp : q ≤ p) (hv : 0 < v) :
    meanZ q v ≤ meanZ p v := by
  have hq0 : 0 < q := by linarith
  have hp' := hq.trans_le hp
  have hq1 := sub_pos.mpr hq
  have hp1 := sub_pos.mpr hp'
  let m := meanZ q v
  have hm : m ∈ Icc (0:ℝ) (1/(1+v)) := mean_bounds hq hv
  have hc : ContinuousOn (node v) (Icc 0 1) := by
    unfold node
    exact continuousOn_id.div (g := fun t : ℝ => 1+t*v)
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      (fun t ht => (show 0 < 1+t*v by have := ht.1; positivity).ne')
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hc
    (show m ∈ Icc (node v 0) (node v 1) by simpa [node] using hm)
  let scale := fun t : ℝ => p/q * (1+t*v)^(p-q)
  have scale_mono : MonotoneOn scale (Icc (0:ℝ) 1) := by
    intro a ha b _ hab
    have := ha.1
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by nlinarith) (sub_nonneg.mpr hp))
      (div_nonneg (hq0.le.trans hp) hq0.le)
  have hu0 := hu.1
  have hscale : 1 ≤ scale u :=
    one_le_mul_of_one_le_of_one_le ((one_le_div hq0).mpr hp)
      (Real.one_le_rpow (by nlinarith) (sub_nonneg.mpr hp))
  have hnode : MonotoneOn (node v) (Icc (0:ℝ) 1) := by
    intro a ha b hb hab
    have := ha.1
    have := hb.1
    unfold node
    field_simp
    linarith
  have centered (r : ℝ) (hr : 1 < r) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => moment r v s/(r-1) - m*mass r v s)
        ((node v t-m)*weight r v t) t := by
    obtain ⟨hd,hd',_⟩ := primitive_derivs r hv ht
    convert (hd'.div_const (r-1)).sub (hd.const_mul m) using 1
    have hr' := sub_pos.mpr hr
    field_simp
  have hh : 0 ≤ (moment p v 1/(p-1)-m*mass p v 1) -
      scale u*(moment q v 1/(q-1)-m*mass q v 1) := by
    apply nonneg_at_one (f := fun t => (moment p v t/(p-1)-m*mass p v t) -
      scale u*(moment q v t/(q-1)-m*mass q v t))
    · simp [mass,moment]
      nlinarith [hm.1]
    · intro t ht
      refine ⟨_,(centered p hp' t ht.1).sub ((centered q hq t ht.1).const_mul (scale u)),?_⟩
      have ht0 := ht.1
      have ht1 : 0 < 1+t*v := by positivity
      have hw : weight p v t = scale t*weight q v t := by
        unfold scale weight
        rw [show p-1 = (p-q)+(q-1) by ring, Real.rpow_add ht1]
        field_simp
      have hsign : 0 ≤ (node v t-m)*(scale t-scale u) := by
        rw [← he]
        rcases le_total u t with h | h
        · exact mul_nonneg (sub_nonneg.mpr (hnode hu ht h)) (sub_nonneg.mpr (scale_mono hu ht h))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hnode ht hu h))
            (sub_nonpos.mpr (scale_mono ht hu h))
      have hw' : 0 < weight q v t := by unfold weight; positivity
      rw [hw]
      linarith only [mul_nonneg hsign hw'.le]
  have hex (r : ℝ) (hr : 1 < r) : moment r v 1/(r-1) = meanZ r v * mass r v 1 := by
    rw [mean_eq hr hv,div_eq_iff (sub_pos.mpr hr).ne']
    ring
  rw [hex p hp',hex q hq,show meanZ q v = m from rfl,sub_self,mul_zero,sub_zero] at hh
  exact le_of_mul_le_mul_right (sub_nonneg.mp hh) (mass_pos hp' hv)

private lemma mean_two {v : ℝ} (hv : 0 < v) : meanZ 2 v = 1/(3+v) := by
  have hd : mass 2 v 1 = 3+v := by
    unfold mass
    rw [Real.rpow_ofNat]
    field_simp
    ring
  unfold meanZ moment
  rw [hd,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one]
  field_simp
  ring

private lemma mean_seven {v : ℝ} (hv : 0 < v) (hu : v ≤ 1) :
    meanZ 7 v ≤ 107/256 + 3*(1-v)/20 := by
  have hm := mass_pos (by norm_num : (1:ℝ) < 7) hv
  have h2 : v^2 ≤ 1 := pow_le_one₀ hv.le hu
  have h3 : v^3 ≤ 1 := pow_le_one₀ hv.le hu
  have h : 0 ≤ 167/160 + 401/3840*v - 2/3*v^2 - 29/768*v^3 +
      129/160*v^4 + 809/1280*v^5 + 3/20*v^6 := by
    have : 0 ≤ 167/160 - 2/3*v^2 - 29/768*v^3 := by linarith
    linarith only [this,hv,pow_pos hv 4,pow_pos hv 5,pow_pos hv 6]
  unfold meanZ
  rw [div_le_iff₀ (by positivity : 0 < ((7:ℝ)-1)*mass 7 v 1)]
  have he : (107/256 + 3*(1-v)/20)*((7-1)*mass 7 v 1) - moment 7 v 1 =
      6*(1-v)*(167/160 + 401/3840*v - 2/3*v^2 - 29/768*v^3 +
        129/160*v^4 + 809/1280*v^5 + 3/20*v^6) := by
    unfold moment mass
    rw [show (7:ℝ)-1 = 6 by norm_num,Real.rpow_ofNat,Real.rpow_ofNat]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)) h

private def baseL (v : ℝ) := (3-v)*(1+v)/2
private def tilt (v : ℝ) := (1-v)/baseL v
private def profile (q v : ℝ) := baseL v ^ q / mass q v 1
private def moment₂ (q v : ℝ) := second q v 1 / ((q-1)*mass q v 1)
private def curvature (q v : ℝ) :=
  -1/baseL v + (q-1)*((tilt v-meanZ q v)^2 + ((q-2)*meanZ q v^2-moment₂ q v)/q)

private lemma base_bounds {v : ℝ} (hv : 0 < v) (hu : v ≤ 1) :
    (3+v)/2 ≤ baseL v ∧ baseL v ≤ 2 := by
  unfold baseL
  constructor <;> nlinarith

private lemma base_deriv (v : ℝ) : HasDerivAt baseL (1-v) v := by
  have d := hasDerivAt_id' v
  unfold baseL
  convert (((d.const_sub 3).mul (d.const_add 1)).div_const 2) using 1
  ring

private def logSlope (q v : ℝ) := q*tilt v - moment q v 1 / mass q v 1

private lemma profile_deriv {q v : ℝ} (hq : 1 < q) (hv : 0 < v) (hl : 0 < baseL v) :
    HasDerivAt (profile q) (profile q v * logSlope q v) v := by
  have hm := mass_pos hq hv
  have h := ((base_deriv v).rpow_const (p := q) (Or.inl hl.ne')).div
    (mass_derivs q hv).1 hm.ne'
  unfold profile logSlope tilt
  convert h using 1
  rw [Real.rpow_sub_one hl.ne']
  field_simp

private lemma profile_second {q v : ℝ} (hq : 1 < q) (hv : 0 < v) (hl : 0 < baseL v) :
    HasDerivAt (fun u => profile q u * logSlope q u)
      (q*profile q v*curvature q v) v := by
  have hm := mass_pos hq hv
  have ht : HasDerivAt tilt (-1/baseL v - tilt v^2) v := by
    unfold tilt
    convert ((hasDerivAt_id' v).const_sub 1).div (base_deriv v) hl.ne' using 1
    field_simp
  obtain ⟨hd,hd'⟩ := mass_derivs q hv
  have hlog : HasDerivAt (logSlope q)
      (q*(-1/baseL v - tilt v^2) -
        ((q-1)*moment₂ q v - ((q-1)*meanZ q v)^2)) v := by
    unfold logSlope
    convert (ht.const_mul q).sub (hd'.div hd hm.ne') using 1
    unfold meanZ moment₂
    have := sub_pos.mpr hq
    field_simp
  have he : logSlope q v = q*tilt v - (q-1)*meanZ q v := by
    unfold logSlope meanZ
    have := sub_pos.mpr hq
    field_simp
  convert (profile_deriv hq hv hl).mul hlog using 1
  rw [he]
  unfold curvature
  have : 0 < q := by linarith
  field_simp
  ring

/-- Completing the square before applying the quadratic test also works
below exponent two, where the variance term would have the wrong sign. -/
private lemma curvature_small {q v : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hv : 0 < v) (hu : v ≤ 1) : curvature q v ≤ 0 := by
  have hl := (base_bounds hv hu).1
  have hl0 : 0 < baseL v := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 := sub_pos.mpr hq
  have ht (z : ℝ) (hz : z ∈ Icc (0:ℝ) (1/(1+v))) :
      (tilt v - z)^2 ≤ (1/baseL v)^2 := by
    have hz' : z*baseL v ≤ (3-v)/2 := by
      apply (mul_le_mul_of_nonneg_right hz.2 hl0.le).trans
      unfold baseL
      field_simp
      exact le_rfl
    have hz0 := mul_nonneg hz.1 hl0.le
    have he : tilt v * baseL v = 1-v := div_mul_cancel₀ _ hl0.ne'
    have ha : -(1/baseL v) ≤ tilt v-z := by
      rw [neg_le,le_div_iff₀ hl0]
      linarith
    have hb : tilt v-z ≤ 1/baseL v := by
      rw [le_div_iff₀ hl0]
      linarith
    exact sq_le_sq' ha hb
  have h := quadratic hq hv
    (q*((1/baseL v)^2-tilt v^2)+2*(q-1)*meanZ q v^2)
    (2*q*tilt v-4*(q-1)*meanZ q v) 1 (by
      intro z hz
      have h₀ := mul_nonneg hq0.le (sub_nonneg.mpr (ht z hz))
      have h₁ := mul_nonneg hq1.le (sq_nonneg (z-meanZ q v))
      linarith only [h₀,h₁])
  have h' : (tilt v-meanZ q v)^2 + ((q-2)*meanZ q v^2-moment₂ q v)/q ≤
      (1/baseL v)^2 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hq0]
    unfold moment₂
    linarith only [h]
  have hb : (q-1)*(1/baseL v)^2 ≤ 1/baseL v := by
    field_simp
    linarith
  unfold curvature
  rw [neg_div]
  linarith only [(mul_le_mul_of_nonneg_left h' hq1.le).trans hb]

private lemma curvature_large {q v : ℝ} (hq : 2 ≤ q) (hv : 0 < v) :
    curvature q v ≤ -1/baseL v + (q-1)*(tilt v-meanZ q v)^2 := by
  have h := quadratic (by linarith : 1 < q) hv ((q-2)*meanZ q v^2)
    (-2*(q-2)*meanZ q v) 1 (by
      intro z _
      linarith only [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (z-meanZ q v))])
  have h' : (q-2)*meanZ q v^2 - moment₂ q v ≤ 0 := by unfold moment₂; linarith only [h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h' (by linarith))) (by linarith))

private lemma curvature_left {q v : ℝ} (hq : 2 ≤ q) (hq' : q ≤ 7) (hv : 0 < v) (hu : v ≤ 1)
    (h : meanZ q v ≤ tilt v) : curvature q v ≤ 0 := by
  have hl := (base_bounds hv hu).1
  have hl0 : 0 < baseL v := by linarith
  have hm := mean_mono (by norm_num : (1:ℝ) < 2) hq hv
  rw [mean_two hv] at hm
  have hm' : 1/2 ≤ meanZ q v * baseL v := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hm hl0.le)
    field_simp
    linarith
  have he : tilt v * baseL v = 1-v := div_mul_cancel₀ _ hl0.ne'
  have ht : tilt v-meanZ q v ≤ 1/(2*baseL v) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hn := mul_le_mul (show q-1 ≤ 6 by linarith)
    (pow_le_pow_left₀ (sub_nonneg.mpr h) ht 2) (sq_nonneg _) (by norm_num)
  have hr : 6*(1/(2*baseL v))^2 ≤ 1/baseL v := by
    field_simp
    linarith
  apply (curvature_large hq hv).trans
  rw [neg_div]
  linarith only [hn.trans hr]

/-- In the part where positive curvature is possible we only need two
tangents for the fifth power. Keep the seventh power unexpanded. -/
private lemma profile_bound {q x : ℝ} (hq : 1 < q) (hq' : q ≤ 7) (hx : 0 ≤ x) (hx' : x ≤ 1/5) :
    profile q (1-2*x) ≤ (1+x)^7 / (1+31*x/16) := by
  let v := 1-2*x
  let K := (1+v)^q
  have hv : 0 < v := by unfold v; linarith
  have hu : 0 < 1+x := by linarith
  have hq0 : 0 < q := by linarith
  have hk : 1 ≤ K := Real.one_le_rpow (by linarith) hq0.le
  have hd : 0 < K-2*x := by linarith
  have h₀ : mass q v 1 = (K-2*x)/v := by
    unfold mass K
    rw [one_mul]
    field_simp
    unfold v
    ring
  have he : profile q v = (1+x)^q * (v*K)/(K-2*x) := by
    unfold profile
    rw [h₀,show baseL v = (1+x)*(1+v) by unfold baseL v; ring, Real.mul_rpow hu.le (by linarith)]
    unfold K
    field_simp
  rw [he,div_le_div_iff₀ hd (by positivity)]
  rcases le_total q 5 with h5 | h5
  · have ht : (1+x)^q ≤ (1+x)^5 := by
      rw [← Real.rpow_ofNat (1+x) 5]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) h5
    have hc : v*K ≤ K-2*x := by unfold v; nlinarith
    have hb : (1+x)^q * (v*K) ≤ (1+x)^5*(K-2*x) :=
      mul_le_mul ht hc (mul_nonneg hv.le (by linarith)) (by positivity)
    have ha : 1+31*x/16 ≤ (1+x)^2 := by nlinarith
    apply (mul_le_mul hb ha (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  · have ht : (1+x)^q ≤ (1+x)^7 := by
      rw [← Real.rpow_ofNat (1+x) 7]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hq'
    have h5' : (1+v)^5 ≤ K := by
      rw [← Real.rpow_ofNat (1+v) 5]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) h5
    have h4 : 4 ≤ K := by
      have : (8/5:ℝ)^5 ≤ (1+v)^5 :=
        pow_le_pow_left₀ (by norm_num) (by unfold v; linarith) 5
      linarith only [this.trans h5']
    have h32 : 32*(1-5*x) ≤ K := by
      have hb := one_add_mul_le_pow (show -2 ≤ -x by linarith) 5
      norm_num at hb
      have he' : (1+v)^5 = 32*(1 + -x)^5 := by unfold v; ring
      linarith only [hb,he',h5']
    have hb : v*K*(1+31*x/16) ≤ K-2*x := by
      have ha : 32 ≤ K+62*x*K := by nlinarith only [h32,mul_le_mul_of_nonneg_left h4 hx,hx]
      unfold v
      linarith only [mul_le_mul_of_nonneg_left ha hx]
    rw [mul_assoc]
    have hk0 : 0 < K := by linarith
    exact mul_le_mul ht hb (by positivity) (by positivity)

private lemma polynomial_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/5) :
    (1+x)^7 * (12*(107/256-7*x/10)^2-1) ≤ 10/9*(1-2*x)*(1+31*x/16) := by
  have h (n : ℕ) (hn : 6 ≤ n) : x^n ≤ x^3/8 := by
    have h₆ := pow_le_pow_of_le_one hx (by linarith : x ≤ 1) hn
    have h₃ := pow_le_pow_left₀ hx (by linarith : x ≤ 1/2) 3
    linarith only [h₆,mul_le_mul_of_nonneg_left h₃ (pow_nonneg hx 3)]
  linarith only [sq_nonneg (x-1/40),hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4,
    pow_nonneg hx 5,h 6 le_rfl,h 7 (by decide),h 8 (by decide),h 9 (by decide)]

private lemma curvature_bound {q x : ℝ} (hq : 1 < q) (hq' : q ≤ 7)
    (hx : 0 ≤ x) (hx' : x < 1/2) :
    2*profile q (1-2*x)*curvature q (1-2*x) ≤ 10/9*(1-2*x) := by
  let v := 1-2*x
  have hv : 0 < v := by unfold v; linarith
  have hu : v ≤ 1 := by unfold v; linarith
  obtain ⟨hl,hl'⟩ := base_bounds hv hu
  have hl0 : 0 < baseL v := by linarith
  have hb : 0 < profile q v := div_pos (Real.rpow_pos_of_pos hl0 _) (mass_pos hq hv)
  change 2*profile q v*curvature q v ≤ 10/9*v
  by_cases hc : curvature q v ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc).trans (by positivity)
  have hq2 : 2 ≤ q := le_of_not_ge (fun h => hc (curvature_small hq h hv hu))
  have ht : tilt v ≤ meanZ q v := le_of_not_ge
    (fun h => hc (curvature_left hq2 hq' hv hu h))
  have hm := mean_mono hq hq' hv
  have hm' := hm.trans (mean_seven hv hu)
  have hxL : x ≤ tilt v := by
    unfold tilt
    rw [le_div_iff₀ hl0]
    have he : 1-v = 2*x := by unfold v; ring
    nlinarith
  have he : v = 1-2*x := rfl
  have hm₀ : 0 ≤ meanZ q v-tilt v := sub_nonneg.mpr ht
  have hm₁ : meanZ q v-tilt v ≤ 107/256-7*x/10 := by linarith
  have hs := mul_le_mul (show q-1 ≤ 6 by linarith)
    (pow_le_pow_left₀ hm₀ hm₁ 2) (sq_nonneg _) (by norm_num)
  have hi : 1/2 ≤ 1/baseL v := (one_div_le_one_div_of_le hl0 hl')
  have hcurv : 2*curvature q v ≤ 12*(107/256-7*x/10)^2-1 := by
    have h := curvature_large hq2 hv
    rw [neg_div,sub_sq_comm] at h
    linarith only [h,hi,hs]
  have hbr : 0 < 12*(107/256-7*x/10)^2-1 := by linarith
  have hx₅ : x ≤ 1/5 := by
    by_contra! hx₅
    have he' : (107/256-7*x/10)^2 ≤ (107/256-7/50)^2 :=
      pow_le_pow_left₀ (hm₀.trans hm₁) (by linarith) 2
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hcurv hb.le
  have h₂ := mul_le_mul_of_nonneg_right (profile_bound hq hq' hx hx₅) hbr.le
  rw [div_mul_eq_mul_div] at h₂
  have h₃ := (div_le_iff₀ (by positivity : 0 < 1+31*x/16)).mpr (polynomial_bound hx hx₅)
  rw [mul_comm 2,mul_assoc]
  exact h₁.trans (h₂.trans h₃)

/-! A second proof of the curvature estimate. Isolate the real power
W=(1+v)^q. The sign test is quadratic in W, and becomes convex in
1/W after division by W². -/

private def qa (q v : ℝ) := q*(1+v)^2*((q+1)*v-6)
private def qb (q v : ℝ) := q^2*(3*v^4+3*v^3-19*v^2+13*v) +
  q*(3*v^4-23*v^3+3*v^2+55*v-6) - 2*(3-v)^2*(1+v)^2
private def qc (q v : ℝ) := 2*(3-v)^2*(1+v)^2 + 2*q*(1-v)^2*(6-v-v^3) + 4*q^2*v*(1-v)^4
private def testQ (q v w : ℝ) := qa q v*w^2 + qb q v*w + qc q v
private def anchor (q v : ℝ) := (1+v)^3*(1+(q-3)*v)

private lemma in_box {a b t : ℝ} (hab : a < b) (ha : a ≤ t) (hb : t ≤ b) :
    ∃ u w : ℝ, 0 ≤ u ∧ 0 ≤ w ∧ 0 < u+w ∧ t = (a*u+b*w)/(u+w) := by
  refine ⟨b-t,t-a,by linarith,by linarith,by linarith,?_⟩
  rw [eq_div_iff (by linarith)]
  ring

set_option maxHeartbeats 2400000 in
private lemma trial_box {q v : ℝ} (hq : 4 ≤ q) (hu : q ≤ 7) (hv : 3/5 ≤ v) (hv' : v ≤ 1) :
    0 ≤ 5*q*(1+v)^2*v*(anchor q v-1+v)^3-9/128*(3-v)^5*testQ q v (anchor q v)*anchor q v := by
  obtain ⟨x,y,hx,hy,hs,rfl⟩ := in_box (by norm_num) hq hu
  obtain ⟨z,t,hz,ht,hr,rfl⟩ := in_box (by norm_num) hv hv'
  unfold testQ qa qb qc anchor
  field_simp
  ring_nf
  positivity

private def bin2 (q v : ℝ) := 1+q*v+q*(q-1)*v^2/2
private def bin3 (q v : ℝ) := bin2 q v+q*(q-1)*(q-2)*v^3/6

set_option maxHeartbeats 900000 in
private lemma box₁ {q v : ℝ} (hq : 1 ≤ q) (hu : q ≤ 2) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    testQ q v (bin2 (q+1) v/(1+v)) ≤ 0 := by
  obtain ⟨x,y,hx,hy,hs,rfl⟩ := in_box (by norm_num) hq hu
  obtain ⟨z,t,hz,ht,hr,rfl⟩ := in_box (by norm_num) hv hv'
  apply neg_nonneg.mp
  unfold testQ qa qb qc bin2
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
private lemma box₂ {q v : ℝ} (hq : 2 ≤ q) (hu : q ≤ 4) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    testQ q v (bin2 q v) ≤ 0 := by
  obtain ⟨x,y,hx,hy,hs,rfl⟩ := in_box (by norm_num) hq hu
  obtain ⟨z,t,hz,ht,hr,rfl⟩ := in_box (by norm_num) hv hv'
  apply neg_nonneg.mp
  unfold testQ qa qb qc bin2
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
private lemma box₃ {q v : ℝ} (hq : 4 ≤ q) (hu : q ≤ 7) (hv : 0 ≤ v) (hv' : v ≤ 3/5) :
    testQ q v (bin3 q v) ≤ 0 := by
  obtain ⟨x,y,hx,hy,hs,rfl⟩ := in_box (by norm_num) hq hu
  obtain ⟨z,t,hz,ht,hr,rfl⟩ := in_box (by norm_num) hv hv'
  apply neg_nonneg.mp
  unfold testQ qa qb qc bin3 bin2
  field_simp
  ring_nf
  positivity

private lemma qb_nonneg {q v : ℝ} (hq : 4 ≤ q) (hu : q ≤ 7) (hv : 3/5 ≤ v) (hv' : v ≤ 1) :
    0 ≤ qb q v := by
  obtain ⟨x,y,hx,hy,hs,rfl⟩ := in_box (by norm_num) hq hu
  obtain ⟨z,t,hz,ht,hr,rfl⟩ := in_box (by norm_num) hv hv'
  unfold qb
  field_simp
  ring_nf
  positivity

/-- Integrating a binomial lower bound once raises its order by one. -/
private lemma lift_bin {q v : ℝ} {f : ℝ → ℝ} (hv : 0 ≤ v) (h₀ : f 0 = 1)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ d, HasDerivAt f d t ∧ d ≤ q*(1+t)^(q-1)) :
    f v ≤ (1+v)^q := by
  let g := fun t : ℝ => (1+t*v)^q-f (t*v)
  have hh : 0 ≤ g 1 := by
    apply nonneg_at_one (by simp [g,h₀])
    intro t ht
    have htv := mul_nonneg ht.1 hv
    obtain ⟨d,hd,hle⟩ := h (t*v) htv
    have hh := (hasDerivAt_id' t).mul_const v
    have hr := (hh.const_add 1).rpow_const (p := q) (Or.inl (by linarith))
    refine ⟨_,hr.sub (hd.comp t hh),?_⟩
    linarith only [mul_le_mul_of_nonneg_right hle hv]
  simpa only [g,one_mul,sub_nonneg] using hh

private lemma lower_two {q v : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v) : bin2 q v ≤ (1+v)^q := by
  apply lift_bin (f := bin2 q) hv (by simp [bin2])
  intro t ht
  have h := ((hasDerivAt_id' t).const_mul q).const_add 1
  refine ⟨_,h.add (((hasDerivAt_pow 2 t).const_mul (q*(q-1))).div_const 2),?_⟩
  have hb := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ t) (by linarith : 1 ≤ q-1)
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ q by linarith)]

private lemma lower_three {q v : ℝ} (hq : 3 ≤ q) (hv : 0 ≤ v) : bin3 q v ≤ (1+v)^q := by
  apply lift_bin (f := bin3 q) hv (by simp [bin3,bin2])
  intro t ht
  have h := ((hasDerivAt_id' t).const_mul q).const_add 1
  have h' := h.add (((hasDerivAt_pow 2 t).const_mul (q*(q-1))).div_const 2)
  refine ⟨_,h'.add (((hasDerivAt_pow 3 t).const_mul (q*(q-1)*(q-2))).div_const 6),?_⟩
  have hb := lower_two (by linarith : 2 ≤ q-1) ht
  unfold bin2 at hb
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ q by linarith)]

private lemma qc_pos {q v : ℝ} (hq : 1 < q) (hv : 0 < v) (hu : v ≤ 1) :
    0 < qc q v := by
  have hq₀ : 0 < q := by linarith
  have h₀ : 0 < 3-v := by linarith
  have h₁ : 0 < 6-v-v^3 := by linarith [show v^3 ≤ (1:ℝ)^3 by gcongr]
  unfold qc
  positivity

private lemma concave_test {q v w t : ℝ} (ha : qa q v ≤ 0) (hc : 0 < qc q v)
    (ht : 0 < t) (hw : t ≤ w) (he : testQ q v t ≤ 0) :
    testQ q v w ≤ 0 := by
  have hw₀ := ht.trans_le hw
  apply le_of_mul_le_mul_left _ ht
  unfold testQ at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he hw₀.le,
    mul_nonpos_of_nonpos_of_nonneg ha (show 0 ≤ t*w*(w-t) from
      mul_nonneg (mul_nonneg ht.le hw₀.le) (sub_nonneg.mpr hw)),
    mul_le_mul_of_nonneg_left hw hc.le]

private lemma bin_pos {q v : ℝ} (hq : 1 ≤ q) (hv : 0 ≤ v) : 0 < bin2 q v := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 ≤ q-1 := by linarith
  unfold bin2
  positivity

private lemma concave_range {q v : ℝ} (hq : 1 < q) (hu : q ≤ 7) (hv : 0 < v) (hv' : v ≤ 1)
    (hc : q ≤ 4 ∨ v ≤ 3/5) : testQ q v ((1+v)^q) ≤ 0 := by
  have ha : qa q v ≤ 0 := by
    have hq₀ : 0 < q := by linarith
    unfold qa
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rcases hc with h | h <;> nlinarith
  have hz := qc_pos hq hv hv'
  rcases le_total q 2 with h | h
  · have hp : 0 < 1+v := by positivity
    refine concave_test ha hz (div_pos (bin_pos (by linarith : 1 ≤ q+1) hv.le) hp) ?_
      (box₁ hq.le h hv.le hv')
    rw [div_le_iff₀ hp,← Real.rpow_add_one hp.ne']
    exact lower_two (by linarith) hv.le
  rcases le_or_gt q 4 with h' | h'
  · exact concave_test ha hz (bin_pos hq.le hv.le) (lower_two h hv.le) (box₂ h h' hv.le hv')
  have ht : 0 < bin3 q v := by
    have h₀ : 0 < q := by linarith
    have h₁ : 0 < q-1 := by linarith
    have h₂ : 0 < q-2 := by linarith
    exact add_pos (bin_pos hq.le hv.le) (by positivity)
  exact concave_test ha hz ht (lower_three (by linarith) hv.le)
    (box₃ h'.le hu hv.le (hc.resolve_left h'.not_ge))

/- Clear the positive denominators of F''/F. All the nonintegral
powers in the curvature now occur through just one variable. -/
set_option maxHeartbeats 1000000 in
private lemma curvature_eq {q v : ℝ} (hq : 1 < q) (hv : 0 < v) (hu : v ≤ 1) :
    testQ q v ((1+v)^q) =
      q*curvature q v*v*(3-v)^2*(1+v)^2*((1+v)^q-1+v)^2 := by
  have h₀ : 0 < 1+v := by positivity
  have h₁ : 0 < 3-v := by linarith
  have h₂ : 0 < q := by linarith
  have h₃ : 0 < q-1 := by linarith
  have h₄ := Real.one_le_rpow (show 1 ≤ 1+v by linarith) h₂.le
  have h₅ : 0 < (1+v)^q-1+v := by linarith
  have hm : mass q v 1 = ((1+v)^q-1+v)/v := by
    unfold mass
    rw [one_mul]
    field_simp
    ring
  unfold curvature tilt meanZ moment₂ second moment
  simp only [hm,one_mul,one_pow,mul_one,Real.rpow_sub_one h₀.ne',
    Real.rpow_sub h₀ q 2,Real.rpow_ofNat]
  unfold baseL testQ qa qb qc
  field_simp
  ring

private lemma from_anchor {q v w u : ℝ} (hb : 0 ≤ qb q v) (hc : 0 < qc q v)
    (hu : 0 < u) (hw : u ≤ w) :
    testQ q v w * u^2 ≤ testQ q v u * w^2 := by
  have hw₀ := hu.trans_le hw
  have h₁ : 0 ≤ qb q v * (u*w*(w-u)) :=
    mul_nonneg hb (mul_nonneg (by positivity) (sub_nonneg.mpr hw))
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hw 2) hc.le
  unfold testQ
  linarith only [h₁,h₂]

private lemma anchor_le {q v : ℝ} (hq : 4 ≤ q) (hv : 0 < v) :
    1 ≤ anchor q v ∧ anchor q v ≤ (1+v)^q := by
  have hq₀ : 0 ≤ q-3 := by linarith
  have h := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ v)
    (by linarith : 1 ≤ q-3)
  unfold anchor
  constructor
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (le_add_of_nonneg_right (by positivity))
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ (1+v)^3 by positivity)).trans_eq
  rw [← Real.rpow_ofNat (1+v) 3,← Real.rpow_add (by positivity),show (3:ℝ)+(q-3) = q by ring]

private lemma propagate {q v u w a b c : ℝ} (hv : 0 < v) (hu : 1 ≤ u) (hw : u ≤ w) (hv' : v ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hs : testQ q v w*u^2 ≤ testQ q v u*w^2)
    (ht : b*testQ q v u*u ≤ c*(u-1+v)^3) :
    a*testQ q v w*w ≤ c*(w-1+v)^3 := by
  have hu₀ : 0 < u := by linarith
  have hw₀ : 0 < w := by linarith
  have hv₀ : 0 < w-1+v := by linarith
  rcases le_total (testQ q v w) 0 with h | h
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha h) hw₀.le) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ b*u*w from
    mul_nonneg (mul_nonneg (ha.trans hab) hu₀.le) hw₀.le)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ w^3 by positivity)
  have he : (u-1+v)*w ≤ (w-1+v)*u := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hv')]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by linarith) hw₀.le) he 3) hc
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab h) hw₀.le)
  apply le_of_mul_le_mul_left _ (show 0 < u^3 by positivity)
  linarith only [h₁,h₂,h₃]

private lemma power_test {q v : ℝ} (hq : 1 < q) (hu : q ≤ 7) (hv : 0 < v) (hv' : v ≤ 1) :
    9*((3-v)/2)^q*testQ q v ((1+v)^q)*(1+v)^q ≤
      5*q*(3-v)^2*(1+v)^2*v*((1+v)^q-1+v)^3 := by
  have hq₀ : 0 < q := by linarith
  have h₀ : 0 < 3-v := by linarith
  have h₁ := Real.one_le_rpow (show 1 ≤ 1+v by linarith) hq₀.le
  have h₂ : 0 < (1+v)^q-1+v := by linarith
  by_cases h : q ≤ 4 ∨ v ≤ 3/5
  · have ht := concave_range hq hu hv hv' h
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht) (by positivity)) (by positivity)
  push Not at h
  obtain ⟨h₃,h₄⟩ := anchor_le h.1.le hv
  have hab := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (3-v)/2) hu
  rw [Real.rpow_ofNat] at hab
  have hs := from_anchor (qb_nonneg h.1.le hu h.2.le hv') (qc_pos hq hv hv')
    (zero_lt_one.trans_le h₃) h₄
  apply propagate hv h₃ h₄ hv' (by positivity)
    (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℝ) ≤ 9)) (by positivity) hs
  linarith only [mul_nonneg (sq_nonneg (3-v)) (trial_box h.1.le hu h.2.le hv')]

private lemma curvature_algebraic {q x : ℝ} (hq : 1 < q) (hq' : q ≤ 7)
    (hx : 0 ≤ x) (hx' : x < 1/2) :
    2*profile q (1-2*x)*curvature q (1-2*x) ≤ 10/9*(1-2*x) := by
  let v := 1-2*x
  have hv : 0 < v := by unfold v; linarith
  have hu : v ≤ 1 := by unfold v; linarith
  have hq₀ : 0 < q := by linarith
  have h₀ : 0 < 3-v := by linarith
  have h₁ := Real.one_le_rpow (show 1 ≤ 1+v by linarith) hq₀.le
  have h₂ : 0 < (1+v)^q-1+v := by linarith
  have ht := power_test hq hq' hv hu
  rw [curvature_eq hq hv hu] at ht
  have hm : profile q v = ((3-v)/2)^q*(1+v)^q*v/((1+v)^q-1+v) := by
    unfold profile mass
    rw [one_mul,show baseL v = (3-v)/2*(1+v) by unfold baseL; ring,
      Real.mul_rpow (by positivity) (by positivity)]
    have h₃ : 0 < 1+((1+v)^q-1)/v :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr h₁) hv.le)
    field_simp
    ring
  change 2*profile q v*curvature q v ≤ 10/9*v
  rw [hm,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ h₂]
  apply le_of_mul_le_mul_left _ (show 0 < q*(3-v)^2*(1+v)^2*((1+v)^q-1+v)^2 by positivity)
  linarith only [ht]

private def CurvatureEstimate (q : ℝ) : Prop :=
  ∀ {x : ℝ}, 0 ≤ x → x < 1/2 →
    2*profile q (1-2*x)*curvature q (1-2*x) ≤ 10/9*(1-2*x)

private def depthB (q t : ℝ) := profile q (1-2*t)
private def depthB' (q t : ℝ) := -2*(profile q (1-2*t)*logSlope q (1-2*t))
private def coeff (q : ℝ) := 10*q/9

private lemma depthB_eq {q t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/2) :
    depthB q t = depthRatio q t := by
  have h₀ : 0 < 1-2*t := by linarith
  have h₁ : 0 < 1+t := by linarith
  have h₂ : 0 < 1+(1-2*t) := by linarith
  have hL : baseL (1-2*t) = (1+t)*(1+(1-2*t)) := by unfold baseL; ring
  have hs : 2*(1-t^2) = (1+t)*(1+(1-2*t)) := by ring
  unfold depthB profile mass depthRatio depthForce
  change _ = (1-2*t)/((1+t)^(-q)-2*t*(2*(1-t^2))^(-q))
  rw [hL,hs,one_mul,Real.mul_rpow h₁.le h₂.le,Real.mul_rpow h₁.le h₂.le,
    Real.rpow_neg h₁.le,Real.rpow_neg h₂.le]
  have ha := Real.rpow_pos_of_pos h₁ q
  have hb := Real.rpow_pos_of_pos h₂ q
  have inv_sub (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a⁻¹-c*(a⁻¹*b⁻¹) = (b-c)/(a*b) := by field_simp
  rw [show 1 + ((1+(1-2*t))^q-1)/(1-2*t) =
      ((1+(1-2*t))^q-2*t)/(1-2*t) by field_simp; ring,
    show ((1+t)^q)⁻¹-2*t*(((1+t)^q)⁻¹*(((1+(1-2*t))^q)⁻¹)) =
      ((1+(1-2*t))^q-2*t)/((1+t)^q*(1+(1-2*t))^q) from inv_sub _ _ _ ha hb]
  rw [div_div_eq_mul_div,div_div_eq_mul_div,mul_comm]

private lemma depthB_derivs {q t : ℝ} (hq : 1 < q) (hcurv : CurvatureEstimate q) (ht : 0 ≤ t) (ht' : t < 1/2) :
    HasDerivAt (depthB q) (depthB' q t) t ∧
    ∃ d, HasDerivAt (depthB' q) d t ∧ d ≤ 2*coeff q*(1-2*t) := by
  have hv : 0 < 1-2*t := by linarith
  have hl : 0 < baseL (1-2*t) := by
    linarith [(base_bounds hv (by linarith)).1]
  have du := ((hasDerivAt_id' t).const_mul 2).const_sub 1
  constructor
  · unfold depthB depthB'
    convert (profile_deriv hq hv hl).comp t du using 1
    · rfl
    ring
  · have h := ((profile_second hq hv hl).comp t du).const_mul (-2)
    refine ⟨_,h,?_⟩
    unfold coeff
    linarith only [mul_le_mul_of_nonneg_left (hcurv ht ht') (show 0 ≤ q by linarith)]

/-- After subtracting the cubic, the numerator of the derivative of the
first divided difference has derivative t times the corrected curvature. -/
private def remainder (q t : ℝ) :=
  t*depthB' q t - (depthB q t-1) - coeff q*t^2*(1-4*t/3)

private lemma remainder_nonpos {q x : ℝ} (hq : 1 < q) (hcurv : CurvatureEstimate q) (hx : 0 < x) (hx' : x < 1/2) :
    remainder q x ≤ 0 := by
  have hd (t : ℝ) (ht : t ∈ Ico (0:ℝ) (1/2)) :
      ∃ d, HasDerivAt (remainder q) d t ∧ d ≤ 0 := by
    obtain ⟨hb,d,hd',hle⟩ := depthB_derivs hq hcurv ht.1 ht.2
    have di := hasDerivAt_id' t
    have dc := ((hasDerivAt_pow 2 t).const_mul (coeff q)).mul
      (((di.const_mul 4).div_const 3).const_sub 1)
    refine ⟨_,((di.mul hd').sub (hb.sub_const 1)).sub dc,?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hle ht.1]
  have ha : AntitoneOn (remainder q) (Ico (0:ℝ) (1/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro t ht
      obtain ⟨_,h,_⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,h,_⟩ := hd t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,h,hh⟩ := hd t (interior_subset ht)
      rwa [h.deriv]
  have h₀ : depthB q 0 = 1 := by
    rw [depthB_eq le_rfl (by norm_num)]
    simp [depthRatio,depthForce]
  have he : remainder q 0 = 0 := by simp [remainder,h₀]
  exact (ha ⟨le_rfl,by norm_num⟩ ⟨hx.le,hx'⟩ hx.le).trans_eq he

private def divided (q t : ℝ) := (depthRatio q t - 1)/t
private def corrected (q t : ℝ) := divided q t - coeff q*(t-2*t^2/3)

private lemma divided_deriv {q x : ℝ} (hq : 1 < q) (hcurv : CurvatureEstimate q) (hx : 0 < x) (hx' : x < 1/2) :
    HasDerivAt (divided q) (remainder q x/x^2 + coeff q*(1-4*x/3)) x := by
  have hb := (depthB_derivs hq hcurv hx.le hx').1
  have hd := (hb.sub_const 1).div (hasDerivAt_id' x) hx.ne'
  have he : divided q =ᶠ[𝓝 x] (fun t => (depthB q t - 1)/t) := by
    filter_upwards [Ioo_mem_nhds hx hx'] with t ht
    unfold divided
    rw [depthB_eq ht.1.le ht.2]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  unfold remainder
  field_simp
  ring

private lemma corrected_anti {q : ℝ} (hq : 1 < q) (hcurv : CurvatureEstimate q) :
    AntitoneOn (corrected q) (Ioo (0:ℝ) (1/2)) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) (1/2)) :
      HasDerivAt (corrected q) (remainder q x / x^2) x := by
    have dc := ((hasDerivAt_id' x).sub
      (((hasDerivAt_pow 2 x).const_mul 2).div_const 3)).const_mul (coeff q)
    unfold corrected
    convert (divided_deriv hq hcurv hx.1 hx.2).sub dc using 1
    norm_num
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have ht := interior_subset hx
    rw [(hd x ht).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (remainder_nonpos hq hcurv ht.1 ht.2) (sq_nonneg _)

/-- A symmetric estimate valid on the entire open depth square.
It does not require an ordering or a separation of the two nodes. -/
private lemma divided_of_curvature {q x y : ℝ} (hq : 1 < q) (hcurv : CurvatureEstimate q)
    (hx : x ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Ioo (0:ℝ) (1/2)) :
    secondDepthDividedDifference q x y ≤ (10*q/9)*(1-2*(x+y)/3) := by
  change (if x = y then deriv (divided q) x else (divided q y-divided q x)/(y-x)) ≤
    coeff q*(1-2*(x+y)/3)
  split
  · subst y
    rw [(divided_deriv hq hcurv hx.1 hx.2).deriv]
    have hn := div_nonpos_of_nonpos_of_nonneg (remainder_nonpos hq hcurv hx.1 hx.2) (sq_nonneg x)
    linarith only [hn]
  · rename_i h
    rcases lt_or_gt_of_ne h with h' | h'
    · have ha := corrected_anti hq hcurv hx hy h'.le
      unfold corrected at ha
      rw [div_le_iff₀ (sub_pos.mpr h')]
      linarith only [ha]
    · have ha := corrected_anti hq hcurv hy hx h'.le
      unfold corrected at ha
      rw [div_le_iff_of_neg (sub_neg.mpr h')]
      linarith only [ha]

/-- A symmetric estimate valid on the entire open depth square.
It does not require an ordering or a separation of the two nodes. -/
theorem depthDividedBound {q x y : ℝ} (hq : 1 < q) (hq' : q ≤ 7)
    (hx : x ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Ioo (0:ℝ) (1/2)) :
    secondDepthDividedDifference q x y ≤ (10*q/9)*(1-2*(x+y)/3) :=
  divided_of_curvature hq (curvature_bound hq hq') hx hy

private lemma power_bound {q k : ℝ} (hq : 1 < q) (hq' : q ≤ 7) (hk : 0 < k) (hk' : k < 1) :
    q*(1-3*k) ≤ powerRatio q k := by
  let f := fun t : ℝ => 1-(1-t)^q-q*(t-3*t^2)
  have hd (t : ℝ) (ht : t ∈ Icc 0 k) : ∃ d, HasDerivAt f d t ∧ 0 ≤ d := by
    have h₀ := ht.1
    have h₁ : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hk')
    have h₂ : (1-t)^6 ≤ (1-t)^(q-1) := by
      rw [← Real.rpow_ofNat (1-t) 6]
      exact Real.rpow_le_rpow_of_exponent_ge h₁ (by linarith) (by linarith)
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ -t) 6
    rw [← sub_eq_add_neg] at hb
    norm_num at hb
    have di := hasDerivAt_id' t
    have dp := ((di.const_sub 1).rpow_const (p := q) (Or.inl h₁.ne')).const_sub 1
    refine ⟨_,dp.sub ((di.sub ((hasDerivAt_pow 2 t).const_mul 3)).const_mul q),?_⟩
    norm_num
    have hh : 1-6*t ≤ (1-t)^(q-1) := by linarith only [hb,h₂]
    linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ q)]
  have hmono : MonotoneOn f (Icc 0 k) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,h,_⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,h,_⟩ := hd t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,h,hh⟩ := hd t (interior_subset ht)
      rwa [h.deriv]
  have h := hmono ⟨le_rfl,hk.le⟩ ⟨hk.le,le_rfl⟩ hk.le
  rw [show f 0 = 0 by simp [f]] at h
  change q*(1-3*k) ≤ (1-(1-k)^q)/k
  rw [le_div_iff₀ hk]
  unfold f at h
  linarith only [h]

private lemma small_of_curvature
    (hc : ∀ {q : ℝ}, 1 < q → q ≤ 7 → CurvatureEstimate q) : SmallDividedDifference := by
  intro q x y hq hq' hx hx' hy hy'
  have hy₀ : 0 < y := by linarith
  have hk : 0 < x*y := mul_pos hx hy₀
  have hk' : x*y < 1 := by nlinarith
  refine lt_of_lt_of_le ?_ (power_bound hq hq' hk hk')
  apply lt_of_le_of_lt (divided_of_curvature hq (hc hq hq') ⟨hx,by linarith⟩ ⟨hy₀,hy'⟩)
  have hb : 0 < 20*(x+y)-81*x*y-3 := by
    have h₁ := mul_nonneg (by linarith : 0 ≤ 1-4*x) (by linarith : 0 ≤ 20*y-3)
    have h₂ := mul_pos hx (by linarith : 0 < 8-y)
    linarith only [h₁,h₂]
  linarith only [mul_pos (by linarith : 0 < q) hb]

/-- RZ-11 by a quadratic moment inequality and a single crossing. -/
theorem rz11 : SmallDividedDifference := small_of_curvature (fun h u => curvature_bound h u)

/-- RZ-11 by polynomial comparison in the single power (1+v)^q. -/
theorem rz11_algebraic : SmallDividedDifference :=
  small_of_curvature (fun h u => curvature_algebraic h u)

/-- The polynomial proof gives the stronger sign on two overlapping strips. -/
theorem depthRatio_second_nonpos {q t : ℝ} (hq : 1 < q) (hu : q ≤ 7)
    (ht : 0 < t) (ht' : t < 1/2) (hs : q ≤ 4 ∨ 1/5 ≤ t) :
    deriv (deriv (depthRatio q)) t ≤ 0 := by
  have he : deriv (depthRatio q) =ᶠ[𝓝 t] depthB' q := by
    filter_upwards [Ioo_mem_nhds ht ht'] with x hx
    have h : depthRatio q =ᶠ[𝓝 x] depthB q := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
      exact (depthB_eq hu.1.le hu.2).symm
    exact h.deriv_eq.trans (depthB_derivs hq (curvature_algebraic hq hu) hx.1.le hx.2).1.deriv
  have hv : 0 < 1-2*t := by linarith
  have hv' : 1-2*t ≤ 1 := by linarith
  have hl : 0 < baseL (1-2*t) := by linarith [(base_bounds hv hv').1]
  have hc := concave_range hq hu hv hv' (hs.imp_right (by intro h; linarith))
  rw [curvature_eq hq hv hv'] at hc
  have hq₀ : 0 < q := by linarith
  have h₁ := Real.one_le_rpow (show 1 ≤ 1+(1-2*t) by linarith) hq₀.le
  have h₂ : 0 < (1+(1-2*t))^q-1+(1-2*t) := by linarith
  have h₃ : 0 < 3-(1-2*t) := by linarith
  have h₄ : curvature q (1-2*t) ≤ 0 := by
    by_contra! h
    exact hc.not_gt (by positivity)
  have hd := ((profile_second hq hv hl).comp t (((hasDerivAt_id' t).const_mul 2).const_sub 1)).const_mul (-2)
  rw [he.deriv_eq,show deriv (depthB' q) t = _ from hd.deriv]
  have hp : 0 < profile q (1-2*t) := div_pos (Real.rpow_pos_of_pos hl _) (mass_pos hq hv)
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_pos hq₀ hp).le h₄]


end

end FivePointMonotone.Solutions.Riesz
