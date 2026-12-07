import FivePointMonotone.Solutions.Riesz.RZ10
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone.Riesz Set

noncomputable section

/-! Two applications of Bernoulli reduce the whole strip to exponent eight.
Write Sₖ = 1 + r + ... + r^(k-1). The only function whose monotonicity
we need to check by differentiation is r S₇^9 / S₈^8. -/

private def seven (r : ℝ) := 1+r+r^2+r^3+r^4+r^5+r^6
private def eight (r : ℝ) := seven r + r^7
private def seven' (r : ℝ) := 1+2*r+3*r^2+4*r^3+5*r^4+6*r^5
private def eight' (r : ℝ) := seven' r + 7*r^6
private def ratio (r : ℝ) := r * seven r ^ 9 / eight r ^ 8

private lemma seven_pos {r : ℝ} (hr : 0 < r) : 0 < seven r := by
  unfold seven
  positivity

private lemma eight_pos {r : ℝ} (hr : 0 < r) : 0 < eight r :=
  add_pos (seven_pos hr) (by positivity)

private lemma seven_deriv (r : ℝ) : HasDerivAt seven (seven' r) r := by
  have h := (hasDerivAt_id' r).const_add 1
  have h₂ := h.add (hasDerivAt_pow 2 r)
  have h₃ := h₂.add (hasDerivAt_pow 3 r)
  have h₄ := h₃.add (hasDerivAt_pow 4 r)
  have h₅ := h₄.add (hasDerivAt_pow 5 r)
  have hd := h₅.add (hasDerivAt_pow 6 r)
  norm_num at hd
  exact hd

private lemma eight_deriv (r : ℝ) : HasDerivAt eight (eight' r) r := by
  have hd := (seven_deriv r).add (hasDerivAt_pow 7 r)
  norm_num at hd
  exact hd

/-- After removing positive factors from the derivative, the coefficients
are 1,3,6,...,28 followed by their negatives in reverse order. -/
private def numerator (r : ℝ) :=
  seven r * eight r + 9*r*seven' r*eight r - 8*r*seven r*eight' r

private lemma numerator_nonneg {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) : 0 ≤ numerator r := by
  have h : numerator r = (1-r)*(1+4*r+10*r^2+20*r^3+35*r^4+56*r^5+84*r^6+
      56*r^7+35*r^8+20*r^9+10*r^10+4*r^11+r^12) := by
    unfold numerator eight eight' seven seven'
    ring
  rw [h]
  exact mul_nonneg (sub_nonneg.mpr hu) (by positivity)

private lemma ratio_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt ratio
    (seven r ^ 8 * eight r ^ 7 * numerator r / (eight r ^ 8)^2) r := by
  have h8 := eight_pos hr
  have hd := ((hasDerivAt_id' r).mul ((seven_deriv r).pow 9)).div
    ((eight_deriv r).pow 8) (pow_ne_zero 8 h8.ne')
  unfold ratio
  convert hd using 1
  unfold numerator
  norm_num
  ring

private lemma corner {r : ℝ} (hl : 7/9 ≤ r) (hu : r ≤ 1) :
    2/(r*eight r) < (seven r/eight r)^9 * (199/200) := by
  have pos (t : ℝ) (ht : t ∈ Icc (7/9 : ℝ) 1) : 0 < t := by linarith [ht.1]
  have hmono : MonotoneOn ratio (Icc (7/9) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (ratio_deriv (pos t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (ratio_deriv (pos t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have h := pos t (interior_subset ht)
      have h' := numerator_nonneg h (interior_subset ht : t ∈ Icc (7/9 : ℝ) 1).2
      have h7 := seven_pos h
      have h8 := eight_pos h
      rw [(ratio_deriv h).deriv]
      positivity
  have h0 : 400/199 < ratio (7/9) := by norm_num [ratio,eight,seven]
  have h := h0.trans_le (hmono ⟨le_rfl,by norm_num⟩ ⟨hl,hu⟩ hl)
  have hr := pos r ⟨hl,hu⟩
  have h8 := eight_pos hr
  unfold ratio at h
  rw [div_pow]
  field_simp at h ⊢
  linarith


/-- Bernoulli at exponent p/8 transfers the stationary upper bound to a
geometric sum. Keeping p/8 here is essential for the second application. -/
private lemma transfer {p r x : ℝ} (hp : 8 ≤ p) (hr : 0 < r) (hu : r < 1)
    (hx : 0 < x) (hb : x * (r^(-p) - 1) < 1-r) :
    (p/8*x) * eight r < r^8 := by
  have h8 : 0 < r^8 := by positivity
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ (r^8)⁻¹-1 by have := inv_pos.mpr h8; linarith) (show 1 ≤ p/8 by linarith)
  have he : ((r^8)⁻¹)^(p/8) = r^(-p) := by
    rw [← Real.rpow_ofNat r 8,← Real.rpow_neg hr.le,← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [add_sub_cancel,he] at h
  have ht : x*(p/8*((r^8)⁻¹-1)) < 1-r :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [h]) hx.le) hb
  have hg : (1-r)*eight r = 1-r^8 := by unfold eight seven; ring
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hu.le)
  rw [← mul_assoc,mul_right_comm (1-r),hg]
  have hh := mul_lt_mul_of_pos_right ht h8
  rw [mul_assoc,mul_assoc (p/8),sub_mul,inv_mul_cancel₀ h8.ne',one_mul] at hh
  linarith only [hh]

private lemma eight_bound {r : ℝ} (hr : 0 < r) (hu : r < 1) : 8*r^7 ≤ eight r := by
  have h (i : ℕ) (hi : i ≤ 7) : r^7 ≤ r^i :=
    pow_le_pow_of_le_one hr.le hu.le hi
  unfold eight seven
  linarith only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide)]

private lemma depth_bounds {p r x y : ℝ} (hp : 8 ≤ p) (hr : 0 < r) (hu : r < 1)
    (hx : 0 < x) (hy : r*y = x+(1-r)) (hb : (p/8*x)*eight r < r^8) :
    x < 1/8 ∧ y < 1/(r*eight r) := by
  have h8 := eight_pos hr
  have he : x * eight r < r^8 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hx.le (by linarith : 1 ≤ p/8)) h8.le) hb
  have hxr : x < r/8 := by
    have ht := (mul_le_mul_of_nonneg_left (eight_bound hr hu) hx.le).trans_lt he
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ r^7)
    linarith only [ht]
  refine ⟨by linarith,(lt_div_iff₀ (mul_pos hr h8)).mpr ?_⟩
  have hg : (1-r)*eight r = 1-r^8 := by unfold eight seven; ring
  rw [← mul_assoc,mul_comm y,hy,add_mul,hg]
  linarith

/-- Bernoulli at (p+1)/9 turns the loss x/r into the same geometric sum.
Thus the real power is bounded below by a ninth power. -/
private lemma ninth_power {p r x : ℝ} (hp : 8 ≤ p) (hr : 0 < r)
    (hx : 0 < x) (hxr : x < r) (hb : (p/8*x)*eight r < r^8) :
    (seven r / eight r)^9 ≤ (1-x/r)^(p+1) := by
  have h8 := eight_pos hr
  have h0 : 0 < 1-x/r := sub_pos.mpr ((div_lt_one hr).mpr hxr)
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ -(x/r) by linarith)
    (show 1 ≤ (p+1)/9 by linarith)
  rw [← sub_eq_add_neg] at h
  have hq : (p+1)/9*x*eight r < r^8 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (p+1)/9 ≤ p/8) hx.le) h8.le) hb
  have he : seven r / eight r ≤ 1 + (p+1)/9 * -(x/r) := by
    have h7 : seven r = eight r - r^7 := by unfold eight; ring
    rw [h7]
    field_simp
    linarith only [hq]
  have ht := pow_le_pow_left₀ (div_nonneg (seven_pos hr).le h8.le) (he.trans h) 9
  rw [← Real.rpow_mul_natCast h0.le,show (p+1)/9 * ((9:ℕ):ℝ) = p+1 by norm_num] at ht
  exact ht


private def correction (q t : ℝ) := 1 - 2*t*(2*(1-t))^(-q)

private lemma factor_force (q t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1/2)) :
    depthForce q t = (1+t)^(-q) * correction q t := by
  obtain ⟨h0,h1⟩ := ht
  change (1+t)^(-q) - 2*t*(2*(1-t^2))^(-q) = _
  unfold correction
  rw [show 2*(1-t^2) = (1+t)*(2*(1-t)) by ring,
    Real.mul_rpow (by linarith : 0 ≤ 1+t) (by linarith : 0 ≤ 2*(1-t))]
  ring

private lemma correction_bound {q x : ℝ} (hq : 9 ≤ q) (hx : 0 < x) (hx' : x < 1/8) :
    199/200 ≤ correction q x := by
  have h : (2*(1-x))^(-q) ≤ (7/4 : ℝ)^(-(9:ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 7/4)
      (by linarith : 7/4 ≤ 2*(1-x)) (by linarith : -q ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have ht := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*x)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 7/4),Real.rpow_ofNat] at ht
  unfold correction
  linarith only [ht,hx']

/-- Cancel the common interaction in the two stationary equations. The
correction to the leading force is strictly decreasing in the depth. -/
private lemma stationary {p r x y : ℝ} (hp : 8 ≤ p) (hr : 0 < r)
    (hy : r*y = x+(1-r)) (hx : 0 < x) (hxy : x < y) (hy' : y < 1/2)
    (hdx : deriv (fun t => planarEnergy p t y) x = 0)
    (hdy : deriv (fun t => planarEnergy p x t) y = 0) :
    x*(r^(-p)-1) < 1-r ∧ 2*y = (1-x/r)^(p+1)*correction (p+1) x := by
  have hp' : 0 < p := by linarith
  have hy0 := hx.trans hxy
  have hk : 0 < 1-x*y := by nlinarith
  have hx1 : 0 < 1+x := by linarith
  have hy1 : 0 < 1+y := by linarith
  have hrel : 1+x = r*(1+y) := by linarith
  obtain ⟨dx,dy⟩ := rz10.1 p x y hp' ⟨hx.le,by linarith⟩ ⟨hy0.le,hy'.le⟩
  have hxF := sub_eq_zero.mp ((mul_eq_zero.mp (dx.deriv.symm.trans hdx)).resolve_left
    (by positivity))
  have hyF := sub_eq_zero.mp ((mul_eq_zero.mp (dy.deriv.symm.trans hdy)).resolve_left
    (by positivity))
  rw [factor_force _ x ⟨hx,hxy.trans hy'⟩] at hxF
  rw [factor_force _ y ⟨hy0,hy'⟩] at hyF
  have hcx : 0 < correction (p+1) x := by
    apply pos_of_mul_pos_right _ (Real.rpow_pos_of_pos hx1 (-(p+1))).le
    rw [← hxF]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hk _)
  have hc : correction (p+1) y < correction (p+1) x := by
    have hb : 0 < 2*(1-y) := by linarith
    unfold correction
    exact sub_lt_sub_left (mul_lt_mul_of_pos
      (by linarith : 2*x < 2*y)
      (Real.rpow_lt_rpow_of_neg hb (by linarith) (by linarith : -(p+1) < 0))
      (by positivity) (by positivity)) _
  constructor
  · have he : x*r^(-(p+1))*correction (p+1) x = y*correction (p+1) y := by
      apply mul_left_cancel₀ (Real.rpow_pos_of_pos hy1 (-(p+1))).ne'
      rw [hrel,Real.mul_rpow hr.le hy1.le] at hxF
      linear_combination y * hyF - x * hxF
    have ht : x*r^(-(p+1)) < y :=
      lt_of_mul_lt_mul_right (he.trans_lt (mul_lt_mul_of_pos_left hc hy0)) hcx.le
    rw [show -(p+1) = -p-1 by ring,Real.rpow_sub_one hr.ne',← mul_div_assoc] at ht
    have hh := (div_lt_iff₀ hr).mp ht
    linarith only [hh,hy]
  · have he : 1-x/r = (1-x*y)/(1+x) := by
      field_simp
      linear_combination x * hy
    rw [he,Real.div_rpow hk.le hx1.le]
    change 2*y*(1-x*y)^(-(p+1)) = _ at hxF
    rw [Real.rpow_neg hk.le,Real.rpow_neg hx1.le] at hxF
    have hk' := Real.rpow_pos_of_pos hk (p+1)
    have hx' := Real.rpow_pos_of_pos hx1 (p+1)
    rw [← div_eq_mul_inv, mul_comm _ (correction _ _), ← div_eq_mul_inv,
      div_eq_div_iff hk'.ne' hx'.ne'] at hxF
    rw [div_mul_eq_mul_div,eq_div_iff hx'.ne']
    exact hxF.trans (mul_comm _ _)


/-- RZ-15. The two stationary equations already contradict the corner
estimate in the narrow strip, without varying the energy along a line. -/
theorem rz15 : LargeStripStationaryExclusion := by
  intro p x y hp hx hxy hy hdx hdy z
  let r := 1-z
  have hy1 : 0 < 1+y := by linarith
  have hz : 0 < z := div_pos (sub_pos.mpr hxy) hy1
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hy1).mpr (by linarith))
  have hu : r < 1 := sub_lt_self _ hz
  have hrel : r*y = x+(1-r) := by
    have he : z*(1+y) = y-x := div_mul_cancel₀ _ hy1.ne'
    unfold r
    linarith only [he]
  obtain ⟨hb,he⟩ := stationary hp hr hrel hx hxy hy hdx hdy
  have hden := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hu (by linarith : -p < 0)
  refine ⟨?_,(lt_div_iff₀ (sub_pos.mpr hden)).mpr (by simpa [r] using hb)⟩
  by_contra! hz'
  have hl : 7/9 ≤ r := by unfold r; linarith
  have ht := transfer hp hr hu hx hb
  obtain ⟨hx',hy'⟩ := depth_bounds hp hr hu hx hrel ht
  have h9 := ninth_power hp hr hx (by linarith) ht
  have hc := correction_bound (by linarith : 9 ≤ p+1) hx hx'
  have hk := corner hl hu.le
  have h7 := seven_pos hr
  have h8 := eight_pos hr
  have hu' := mul_le_mul h9 hc (by norm_num) ((by positivity :
    0 ≤ (seven r / eight r)^9).trans h9)
  have h2 := mul_lt_mul_of_pos_left hy' (by norm_num : (0:ℝ) < 2)
  rw [← mul_div_assoc,mul_one] at h2
  exact (not_lt_of_ge (hu'.trans_eq he.symm)) (h2.trans hk)

end

end FivePointMonotone.Solutions.Riesz
