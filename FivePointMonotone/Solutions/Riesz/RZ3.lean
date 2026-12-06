import FivePointMonotone.TaskStatements.Riesz
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone.Riesz Real Set Filter
open scoped Topology

noncomputable section

private lemma res_anti {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (rootResidual p) (Icc 0 (1 / 2)) := by
  intro x hx y hy h
  simp only [rootResidual, Real.rpow_eq_pow]
  exact sub_lt_sub (Real.rpow_lt_rpow (by linarith [hy.2]) (by linarith) (by linarith))
    (mul_lt_mul_of_pos_left h (by positivity))

private lemma res_quarter {p : ℝ} (hp : 0 < p) : rootResidual p (1/4) < 0 := by
  have h := (strictConvexOn_rpow (show 1 < p+1 by linarith)).2
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (2 : ℝ)⁻¹ ∈ Ici 0 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1/2 by norm_num) (show (0 : ℝ) < 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [show (1:ℝ)/2*1+1/2*2⁻¹ = 1-1/4 by norm_num, neg_add,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one] at h
  simp only [rootResidual, Real.rpow_eq_pow]
  linarith only [h]

private lemma root {p : ℝ} (hp : 0 < p) : ∃ a, OptimalDepth p a := by
  have hc : ContinuousOn (rootResidual p) (Icc 0 (1/4)) := by
    unfold rootResidual
    simp only [Real.rpow_eq_pow]
    have : 0 < p + 1 := by linarith
    fun_prop (disch := positivity)
  have h0 : 0 < rootResidual p 0 := by simp [rootResidual]
  have h1 := res_quarter hp
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1/4) hc
    (show 0 ∈ Icc _ _ from ⟨h1.le,h0.le⟩)
  exact ⟨a,lt_of_le_of_ne ha.1 (fun h => h0.ne (h ▸ he.symm)),
    lt_of_le_of_ne ha.2 (fun h => h1.ne (h ▸ he)),he⟩

private lemma depth_mem {p a : ℝ} (ha : OptimalDepth p a) : a ∈ Icc (0 : ℝ) (1/2) :=
  ⟨ha.1.le, by linarith [ha.2.1]⟩

private lemma lower {p a : ℝ} (hp : 0 < p) (ha : OptimalDepth p a) (h6 : p ≤ 6) :
    3/20 < a := by
  apply ((res_anti hp).lt_iff_gt (depth_mem ha) (by norm_num : (3/20 : ℝ) ∈ Icc 0 (1/2))).mp
  rw [ha.2.2, rootResidual, show (1:ℝ)-3/20 = 17/20 by norm_num]
  simp only [Real.rpow_eq_pow]
  rcases le_total p 3 with h | h
  · have hl := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 17/20)
      (by norm_num) (show p+1 ≤ (4:ℕ) by push_cast; linarith)
    have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (neg_nonpos.mpr hp.le)
    rw [Real.rpow_natCast] at hl
    rw [Real.rpow_zero] at hu
    linarith
  · have hl := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 17/20)
      (by norm_num) (show p+1 ≤ (7:ℕ) by push_cast; linarith)
    have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -p ≤ -((3:ℕ):ℝ) by push_cast; linarith)
    rw [Real.rpow_natCast] at hl
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (↑(3:ℕ)), Real.rpow_natCast] at hu
    linarith

private lemma res_cont (x : ℝ) (hx : x < 1) : Continuous (fun p => rootResidual p x) := by
  have : 0 < 1 - x := by linarith
  simp only [rootResidual, Real.rpow_eq_pow]
  fun_prop (disch := positivity)

variable {a : ℝ → ℝ}

private lemma depth_cont (ha : ∀ p, 0 < p → OptimalDepth p (a p)) {p : ℝ} (hp : 0 < p) :
    ContinuousAt a p := by
  have h := ha p hp
  refine tendsto_order.mpr ⟨fun l hl => ?_,fun u hu => ?_⟩
  · by_cases h0 : l < 0
    · exact (eventually_gt_nhds hp).mono fun q hq => h0.trans (ha q hq).1
    have hl1 := hl.trans h.2.1
    have hlm : l ∈ Icc (0 : ℝ) (1/2) := ⟨not_lt.mp h0, by linarith⟩
    have hpos := res_anti hp hlm (depth_mem h) hl
    rw [h.2.2] at hpos
    filter_upwards [eventually_gt_nhds hp,
      (res_cont l (by linarith)).continuousAt.eventually (lt_mem_nhds hpos)] with q hq he
    exact ((res_anti hq).lt_iff_gt (depth_mem (ha q hq)) hlm).mp
      (by rw [(ha q hq).2.2]; exact he)
  · by_cases h1 : 1/4 < u
    · exact (eventually_gt_nhds hp).mono fun q hq => (ha q hq).2.1.trans h1
    have hum : u ∈ Icc (0 : ℝ) (1/2) := ⟨(h.1.trans hu).le, by linarith⟩
    have hneg := res_anti hp (depth_mem h) hum hu
    rw [h.2.2] at hneg
    filter_upwards [eventually_gt_nhds hp,
      (res_cont u (by linarith)).continuousAt.eventually (gt_mem_nhds hneg)] with q hq he
    exact ((res_anti hq).lt_iff_gt hum (depth_mem (ha q hq))).mp
      (by rw [(ha q hq).2.2]; exact he)

private lemma vanishing_factor {g : ℝ → ℝ} {p : ℝ} (hg : ContinuousAt g p) :
    HasDerivAt (fun q => (q-p) * g q) (g p) p := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht : Tendsto (fun t => p+t) (𝓝[≠] (0:ℝ)) (𝓝 p) := by
    have h := (show Continuous (fun t : ℝ => p+t) by fun_prop).tendsto 0
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (hg.tendsto.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ht
  simp [smul_eq_mul, inv_mul_cancel_left₀ hne]

private def rate (p x : ℝ) :=
  (log (1-x) + 2^(-p) / (2+2^(-p)) * log 2) / ((p+1)/(1-x) + 1/x)

/-- Freeze p in the left side of the logarithmic equation. The remaining
occurrence of the moving depth has a vanishing factor, so continuity suffices. -/
private lemma depth_deriv (ha : ∀ p, 0 < p → OptimalDepth p (a p)) {p : ℝ} (hp : 0 < p) :
    HasDerivAt a (rate p (a p)) p := by
  have hx := (ha p hp).1
  have hy : 0 < 1 - a p := by linarith [(ha p hp).2.1]
  have hc := depth_cont ha hp
  have hd := hasDerivAt_id' (a p)
  have hf : HasDerivAt (fun x : ℝ => log x - (p+1)*log (1-x))
      ((p+1)/(1-a p) + 1/a p) (a p) := by
    refine ((hd.log hx.ne').sub (((hd.const_sub 1).log hy.ne').const_mul (p+1))).congr_deriv ?_
    ring
  have hlog : ContinuousAt (fun q => log (1-a q)) p :=
    (continuousAt_const.sub hc).log hy.ne'
  have hb := (((hasDerivAt_id' p).neg.const_rpow (by norm_num : (0:ℝ) < 2)).const_add 2).log
    (by simp; positivity)
  have hh : HasDerivAt (fun q => (q-p) * log (1-a q) - log (2 + 2^(-q)))
      (log (1-a p) + 2^(-p) / (2+2^(-p)) * log 2) p := by
    refine ((vanishing_factor hlog).sub hb).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  refine HasDerivAt.of_comp_left hc hf hh (by positivity) ?_
  filter_upwards [eventually_gt_nhds hp] with q hq
  obtain ⟨h₁,h₂,h₃⟩ := ha q hq
  have hyq : 0 < 1-a q := by linarith
  have he := congrArg log (sub_eq_zero.mp h₃)
  simp only [Real.rpow_eq_pow, Real.log_rpow hyq, Real.log_mul (by positivity :
    (2 + (2:ℝ)^(-q)) ≠ 0) h₁.ne'] at he
  simp only [Function.comp_apply]
  linarith only [he]

private lemma pa_strict (ha : ∀ p, 0 < p → OptimalDepth p (a p)) :
    StrictMonoOn (fun p => p * a p) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (continuousOn_id.mul fun _ hp => (depth_cont ha hp).continuousWithinAt)
  intro p hp
  have hp' : 0 < p := interior_subset hp
  have hx := (ha p hp').1
  have hy : 0 < 1-a p := by linarith [(ha p hp').2.1]
  change 0 < deriv (fun q => q * a q) p
  rw [((hasDerivAt_id' p).fun_mul (depth_deriv ha hp')).deriv, one_mul, rate, ← mul_div_assoc]
  have hd : 0 < (p+1)/(1-a p) + 1/a p := by positivity
  rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hd]
  have hlog := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hy) hp'.le
  have hpos : 0 < p * (2^(-p) / (2+2^(-p)) * log 2) :=
    mul_pos hp' (mul_pos (by positivity) (Real.log_pos (by norm_num)))
  have he : -a p * ((p+1)/(1-a p) + 1/a p) = p * (1-(1-a p)⁻¹) - 1/(1-a p) := by
    field_simp
    ring
  rw [he]
  linarith only [hlog,hpos,one_div_pos.mpr hy]

private lemma energy_formula (p x : ℝ) (hx : 0 < 1-x^2) :
    squareEnergy p x = 4 * (1+x)^(-p) + 2 * (2+2^(-p)) * (1-x^2)^(-p) := by
  simp only [squareEnergy, planarEnergy, latitudeTerm, Real.rpow_eq_pow,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le, ← sq]
  ring

private lemma cancel_power (q x : ℝ) (h₁ : 0 < 1+x) (h₂ : 0 < 1-x) :
    (1-x^2)^(-q) * (1-x)^q = (1+x)^(-q) := by
  rw [show 1-x^2 = (1+x)*(1-x) by ring, Real.mul_rpow h₁.le h₂.le,
    mul_assoc, Real.rpow_neg h₂.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos h₂ q).ne', mul_one]

private lemma energy_deriv (p : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    HasDerivAt (squareEnergy p)
      (-(4*p * (1-x^2)^(-(p+1))) * rootResidual p x) x := by
  have h₁ : 0 < 1+x := by linarith [hx.1]
  have h₂ : 0 < 1-x := by linarith [hx.2]
  have h₃ : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hd := (((hasDerivAt_id' x).const_add 1).rpow_const (p := -p) (Or.inl h₁.ne')).const_mul 4
  have he := (((hasDerivAt_pow 2 x).const_sub 1).rpow_const (p := -p) (Or.inl h₃.ne')).const_mul
    (2*(2+2^(-p)))
  refine ((hd.fun_add he).congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hc : Continuous (fun y : ℝ => 1-y^2) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds h₃)).mono fun y hy => energy_formula p y hy
  · simp only [rootResidual, Real.rpow_eq_pow, show -p-1 = -(p+1) by ring,
      ← cancel_power (p+1) x h₁ h₂]
    norm_num
    ring

private lemma energy_value {p x : ℝ} (hx : OptimalDepth p x) :
    squareEnergy p x = 2 * (1+x)^(1-p) / x := by
  have h₁ : 0 < 1+x := by linarith [hx.1]
  have h₂ : 0 < 1-x := by linarith [hx.2.1]
  have h₃ : 0 < 1-x^2 := by nlinarith [hx.1,hx.2.1]
  have he := sub_eq_zero.mp hx.2.2
  simp only [Real.rpow_eq_pow] at he
  rw [energy_formula p x h₃, eq_div_iff hx.1.ne', show 1-p = -p+1 by ring,
    Real.rpow_add_one h₁.ne']
  calc
    _ = 4 * (1+x)^(-p) * x + 2 * (1-x^2)^(-p) * ((2 + 2^(-p))*x) := by ring
    _ = _ := by rw [← he, Real.rpow_add_one h₂.ne', ← mul_assoc, mul_assoc 2,
      cancel_power p x h₁ h₂]; ring

private lemma energy_min {p z : ℝ} (hp : 0 < p) (hz : OptimalDepth p z)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    squareEnergy p z ≤ squareEnergy p x ∧ (squareEnergy p x = squareEnergy p z ↔ x = z) := by
  have hz' := depth_mem hz
  have hc : ContinuousOn (squareEnergy p) (Icc 0 (1/2)) :=
    fun _ h => (energy_deriv p h).continuousAt.continuousWithinAt
  have hpos (y : ℝ) (hy : y ∈ Icc (0:ℝ) (1/2)) : 0 < 4*p * (1-y^2)^(-(p+1)) := by
    have : 0 < 1-y^2 := by nlinarith [hy.1,hy.2]
    positivity
  have strict : x ≠ z → squareEnergy p z < squareEnergy p x := by
    intro h
    rcases lt_or_gt_of_ne h with h | h
    · have hsub : Icc x z ⊆ Icc (0:ℝ) (1/2) := Icc_subset_Icc hx.1 hz'.2
      have hanti : StrictAntiOn (squareEnergy p) (Icc x z) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono hsub) ?_
        rw [interior_Icc]
        intro y hy
        have hm := hsub (Ioo_subset_Icc_self hy)
        have hr := res_anti hp hm hz' hy.2
        rw [hz.2.2] at hr
        rw [(energy_deriv p hm).deriv]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hpos _ hm)) hr
      exact hanti (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    · have hsub : Icc z x ⊆ Icc (0:ℝ) (1/2) := Icc_subset_Icc hz'.1 hx.2
      have hmono : StrictMonoOn (squareEnergy p) (Icc z x) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono hsub) ?_
        rw [interior_Icc]
        intro y hy
        have hm := hsub (Ioo_subset_Icc_self hy)
        have hr := res_anti hp hz' hm hy.1
        rw [hz.2.2] at hr
        rw [(energy_deriv p hm).deriv]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hpos _ hm)) hr
      exact hmono (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  by_cases h : x = z
  · simp [h]
  · exact ⟨(strict h).le, iff_of_false (strict h).ne' h⟩

private lemma log_energy_deriv (ha : ∀ p, 0 < p → OptimalDepth p (a p)) {p : ℝ} (hp : 0 < p) :
    -deriv (fun q => log (squareEnergy q (a q))) p =
      ((1 + a p) * log (1 + a p) + (1 - a p) * log (1 - a p)) / (1 + a p) +
      (1 - a p) / (1 + a p) * 2^(-p) / (2 + 2^(-p)) * log 2 := by
  have hx := (ha p hp).1
  have hy : 0 < 1 - a p := by linarith [(ha p hp).2.1]
  have hz : 0 < 1 + a p := by positivity
  have hd := depth_deriv ha hp
  have h := ((((hasDerivAt_id' p).const_sub 1).fun_mul
    ((hd.const_add 1).log hz.ne')).const_add (log 2)).sub (hd.log hx.ne')
  have he : (fun q => log (squareEnergy q (a q))) =ᶠ[𝓝 p]
      fun q => log 2 + (1-q) * log (1+a q) - log (a q) := by
    filter_upwards [eventually_gt_nhds hp] with q hq
    have hxq := (ha q hq).1
    rw [energy_value (ha q hq), Real.log_div (by positivity) hxq.ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)]
  rw [he.deriv_eq]
  have h' : HasDerivAt (fun q => log 2 + (1-q) * log (1+a q) - log (a q))
      (-1 * log (1+a p) + (1-p) * (rate p (a p)/(1+a p)) - rate p (a p)/a p) p := h
  rw [h'.deriv, rate]
  have hd' : 0 < (p+1)/(1-a p) + 1/a p := by positivity
  field_simp
  ring

theorem rz3 : OptimalDiagonal := by
  choose! a ha using fun p (hp : 0 < p) => root hp
  refine ⟨a, fun p hp => (depth_cont ha hp).continuousWithinAt,
    fun p hp => (depth_deriv ha hp).differentiableAt.differentiableWithinAt, pa_strict ha, ?_⟩
  intro p hp
  have hx := ha p hp
  refine ⟨hx, fun b hb => ?_, lower hp hx, energy_value hx, energy_min hp hx,
    log_energy_deriv ha hp⟩
  exact (res_anti hp).injOn (depth_mem hb) (depth_mem hx) (hb.2.2.trans hx.2.2.symm)

end
end FivePointMonotone.Solutions.Riesz
