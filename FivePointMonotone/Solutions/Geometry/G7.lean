import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F7
import FivePointMonotone.Solutions.Geometry.G14
import FivePointMonotone.Solutions.Geometry.G18
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Foundation FivePointMonotone.Geometry
open Set
open scoped BigOperators Topology

noncomputable section

/-! ### The edge force `g = f'` of a strictly analytic potential -/

section Force

variable {f : ℝ → ℝ}

private theorem g7_hasDerivAt (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt f (deriv f t) t :=
  ((hf.2.1.differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private theorem g7_force_pos (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv f t :=
  (hf.2.2.2.2 t ht).1

private theorem g7_force_contDiff (hf : StrictAnalytic f) :
    ContDiffOn ℝ 2 (deriv f) (Ioo (-1 : ℝ) 1) :=
  (show ContDiffOn ℝ 3 f (Ioo (-1 : ℝ) 1) from hf.2.1).deriv_of_isOpen isOpen_Ioo (by norm_num)

private theorem g7_force_hasDerivAt (hf : StrictAnalytic f) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  (((g7_force_contDiff hf).differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt

/-- The force is strictly increasing because `f'' > 0`. -/
private theorem g7_force_strictMono (hf : StrictAnalytic f) :
    StrictMonoOn (deriv f) (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (g7_force_contDiff hf).continuousOn ?_
  rw [interior_Ioo]
  intro t ht
  rw [(g7_force_hasDerivAt hf ht).deriv]
  exact (hf.2.2.2.2 t ht).2.1

/-- The force is convex because `f''' ≥ 0`. -/
private theorem g7_force_convex (hf : StrictAnalytic f) : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv f) := by
  have h1 : ContDiffOn ℝ 1 (deriv (deriv f)) (Ioo (-1 : ℝ) 1) :=
    (g7_force_contDiff hf).deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo _ _) (g7_force_contDiff hf).continuousOn ?_ ?_
  · rw [interior_Ioo]
    exact (g7_force_contDiff hf).differentiableOn (by norm_num)
  · rw [interior_Ioo]
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h1.continuousOn ?_ ?_
    · rw [interior_Ioo]
      exact h1.differentiableOn (by norm_num)
    · rw [interior_Ioo]
      intro t ht
      exact (hf.2.2.2.2 t ht).2.2

end Force

/-! ### The off-midpoint exclusion (M05) as an inequality between real numbers

Coordinates: `u₀ = (C, S)`, `u± = (c, ±s)`, midpoint `m = (a, b)`. The two midpoint
stationarity equations, the angle stationarity equation and the contact bound are
incompatible. -/

private theorem secant_g7 (g : ℝ → ℝ) (a b : ℝ) :
    (g a - g b) / (a - b) = (g b - g a) / (b - a) := by
  rw [← neg_sub (g b), ← neg_sub b, neg_div_neg_eq]

private theorem g7_mul_force_ge {g : ℝ → ℝ} (hmono : StrictMonoOn g (Ioo (-1 : ℝ) 1))
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : z * g 0 ≤ z * g z := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases le_or_gt 0 z with hz0 | hz0
  · exact mul_le_mul_of_nonneg_left (hmono.monotoneOn h0 hz hz0) hz0
  · exact mul_le_mul_of_nonpos_left (hmono.monotoneOn hz h0 hz0.le) hz0.le

/-- Cauchy–Schwarz for the midpoint against `u₀ + 2 c e₁`. -/
private theorem g7_cs {a b c C S : ℝ} (hCS : C ^ 2 + S ^ 2 = 1) (hc : 0 < c) :
    (a * (C + 2 * c) + b * S) ^ 2 ≤ (a ^ 2 + b ^ 2) * (1 + 2 * c) ^ 2 := by
  have hC1 : C ≤ 1 := by nlinarith [sq_nonneg S, sq_nonneg (C - 1)]
  have h1 : (a * (C + 2 * c) + b * S) ^ 2 ≤ (a ^ 2 + b ^ 2) * ((C + 2 * c) ^ 2 + S ^ 2) := by
    nlinarith [sq_nonneg (a * S - b * (C + 2 * c))]
  have h2 : (C + 2 * c) ^ 2 + S ^ 2 ≤ (1 + 2 * c) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)]

/-- M05, depth step: the mirror pair cannot be as high as `t₊ ≥ c`. -/
private theorem g7_depth_core {r2 L d c Gd Gz : ℝ} (hr2 : 0 < r2) (hGz : 0 < Gz)
    (hGd : Gz ≤ Gd) (hdot : 2 * r2 * Gd ≤ L * Gz) (hCS : L ^ 2 ≤ r2 * (1 + 2 * c) ^ 2)
    (hd : 4 * r2 = 2 * (d + 1)) (hdc : c ≤ d) (hc : 0 < c) (hc3 : c < 3 / 10) : False := by
  have h1 : 2 * r2 * Gz ≤ L * Gz := le_trans (mul_le_mul_of_nonneg_left hGd (by positivity)) hdot
  have h2 : 2 * r2 ≤ L := le_of_mul_le_mul_right h1 hGz
  have h3 : (2 * r2) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : 4 * r2 ≤ (1 + 2 * c) ^ 2 := by
    have : r2 * (4 * r2) ≤ r2 * (1 + 2 * c) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hr2
  nlinarith

/-- M05, closing step: `Q (s sin(h - x)) < 2 c (1 + t₊) Q` contradicts the trigonometric bounds. -/
private theorem g7_close {Q s sp c tp Km : ℝ} (hQ : 0 < Q) (hQK : Q * (s * sp) < c * Km)
    (hKm : Km ≤ 2 * (1 + tp) * Q) (hc : 0 < c) (hc3 : c < 3 / 10) (htp3 : tp < 3 / 10)
    (hssp : 91 / 100 < s * sp) : False := by
  have h1 : Q * (s * sp) < Q * (2 * c * (1 + tp)) := by
    calc Q * (s * sp) < c * Km := hQK
      _ ≤ c * (2 * (1 + tp) * Q) := mul_le_mul_of_nonneg_left hKm hc.le
      _ = Q * (2 * c * (1 + tp)) := by ring
  have h2 : s * sp < 2 * c * (1 + tp) := lt_of_mul_lt_mul_left h1 hQ.le
  nlinarith

/-- M05, elimination step: the angle equation forces `K₋ > 0` and `Q (s sp) < c K₋`. -/
private theorem g7_K_step {Gp Gm G0 G1 G2 Gd sp sm c S s tp tm : ℝ} (hGd : 0 < Gd)
    (hG0 : 0 < G0) (hG12 : G1 < G2) (hGpm : Gm < Gp) (hsp : 0 < sp) (hc : 0 < c) (hS : 0 < S)
    (hs : 0 < s) (hsm : sm - sp = 2 * c * S) (htpm : tp - tm = 2 * s * S)
    (hK : (Gp - G0 * G1 / Gd) * sp = (Gm - G0 * G2 / Gd) * sm) :
    0 < Gm - G0 * G2 / Gd ∧
      (Gp - Gm) / (tp - tm) * (s * sp) < c * (Gm - G0 * G2 / Gd) := by
  have htt : 0 < tp - tm := by rw [htpm]; positivity
  have hfrac : G0 * G1 / Gd < G0 * G2 / Gd :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hG12 hG0) hGd
  set Kp := Gp - G0 * G1 / Gd with hKp
  set Km := Gm - G0 * G2 / Gd with hKm
  have hdiff : Gp - Gm < Kp - Km := by rw [hKp, hKm]; linarith
  have h1 : (Kp - Km) * sp = Km * (2 * c * S) := by rw [← hsm]; linear_combination hK
  have hKm_pos : 0 < Km := by
    have h2 : 0 < (Kp - Km) * sp := mul_pos (by linarith) hsp
    have h3 : 0 < 2 * c * S := by positivity
    rw [h1] at h2
    exact pos_of_mul_pos_left h2 h3.le
  refine ⟨hKm_pos, ?_⟩
  have hQe : (Gp - Gm) / (tp - tm) * (s * sp) = (Gp - Gm) * sp / (2 * S) := by
    rw [htpm]
    field_simp
  rw [hQe, div_lt_iff₀ (mul_pos two_pos hS)]
  nlinarith [mul_lt_mul_of_pos_right hdiff hsp]

/-- M05, secant step: convexity of the force bounds `K₋ ≤ 2 (1 + t₊) Q`. -/
private theorem g7_Km_bound {g : ℝ → ℝ} (hpos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < g t)
    (hmono : StrictMonoOn g (Ioo (-1 : ℝ) 1)) (hconv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) g)
    {z0 z2 tp tm d : ℝ} (hz0 : z0 ∈ Ioo (-1 : ℝ) 1) (hz2 : z2 ∈ Ioo (-1 : ℝ) 1)
    (htp : tp ∈ Ioo (-1 : ℝ) 1) (htm : tm ∈ Ioo (-1 : ℝ) 1) (hd : d ∈ Ioo (-1 : ℝ) 1)
    (htptm : tm < tp) (hdtp : d < tp) :
    g tm - g z0 * g z2 / g d ≤ 2 * (1 + tp) * ((g tp - g tm) / (tp - tm)) := by
  set α := min (min z0 z2) tm with hα
  have hαmem : α ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_min (lt_min hz0.1 hz2.1) htm.1, lt_of_le_of_lt (min_le_right _ _) htm.2⟩
  have hαtm : α ≤ tm := min_le_right _ _
  have hα0 : g α ≤ g z0 :=
    hmono.monotoneOn hαmem hz0 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hα2 : g α ≤ g z2 :=
    hmono.monotoneOn hαmem hz2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have gα := hpos α hαmem
  have gtp := hpos tp htp
  have gd := hpos d hd
  have g0 := hpos z0 hz0
  have hgt : 0 < g tp - g tm := by linarith [hmono htm htp htptm]
  have hsec : g tp - g α ≤ (1 + tp) * ((g tp - g tm) / (tp - tm)) := by
    have hQe : (1 + tp) * ((g tp - g tm) / (tp - tm)) = (1 + tp) * (g tp - g tm) / (tp - tm) := by
      ring
    rw [hQe, le_div_iff₀ (by linarith)]
    rcases hαtm.lt_or_eq with hlt | heq
    · have key := hconv.secant_mono (a := tp) (x := α) (y := tm) htp hαmem htm
        (by linarith) (by linarith) hlt.le
      rw [secant_g7 g α tp, secant_g7 g tm tp, div_le_div_iff₀ (by linarith) (by linarith)]
        at key
      nlinarith [hαmem.1]
    · rw [heq]
      nlinarith [htm.1]
  have hprod : g α * g α ≤ g z0 * g z2 := mul_le_mul hα0 hα2 gα.le g0.le
  have hgdtp : g d < g tp := hmono hd htp hdtp
  have hfrac : g α * g α / g tp ≤ g z0 * g z2 / g d := by
    rw [div_le_div_iff₀ gtp gd]
    nlinarith [mul_le_mul hprod hgdtp.le gd.le (mul_pos g0 (hpos z2 hz2)).le]
  have hgtm : g tm ≤ g tp := (hmono htm htp htptm).le
  have hsq : g tp - g α * g α / g tp ≤ 2 * (g tp - g α) := by
    have : g α * g α / g tp ≥ 2 * g α - g tp := by
      rw [ge_iff_le, le_div_iff₀ gtp]
      nlinarith [sq_nonneg (g tp - g α)]
    linarith
  linarith

/-- M05: the off-midpoint stationary configuration is impossible. -/
private theorem g7_m05 {g : ℝ → ℝ} (hpos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < g t)
    (hmono : StrictMonoOn g (Ioo (-1 : ℝ) 1)) (hconv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) g)
    {c s C S a b : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hCS : C ^ 2 + S ^ 2 = 1) (hc : 0 < c)
    (hs : 0 < s) (hS : 0 < S) (hc3 : c < 3 / 10)
    (htp3 : c * C + s * S < 3 / 10) (hctp : c ≤ c * C + s * S)
    (hsp : 0 < s * C - c * S)
    (hd : 2 * (a ^ 2 + b ^ 2) - 1 ∈ Ioo (-1 : ℝ) 1)
    (hz0 : a * C + b * S ∈ Ioo (-1 : ℝ) 1) (hz1 : a * c + b * s ∈ Ioo (-1 : ℝ) 1)
    (hz2 : a * c - b * s ∈ Ioo (-1 : ℝ) 1)
    (htp : c * C + s * S ∈ Ioo (-1 : ℝ) 1) (htm : c * C - s * S ∈ Ioo (-1 : ℝ) 1)
    (hR9x : 2 * g (2 * (a ^ 2 + b ^ 2) - 1) * a + g (a * C + b * S) * C +
      g (a * c + b * s) * c + g (a * c - b * s) * c = 0)
    (hR9y : 2 * g (2 * (a ^ 2 + b ^ 2) - 1) * b + g (a * C + b * S) * S +
      g (a * c + b * s) * s - g (a * c - b * s) * s = 0)
    (hAng : g (c * C + s * S) * (s * C - c * S) - g (c * C - s * S) * (s * C + c * S) +
      2 * g (a * C + b * S) * (-(a * S) + b * C) = 0) : False := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have gd := hpos _ hd
  have g0 := hpos _ hz0
  have gzero := hpos 0 h0
  -- The vertical midpoint coordinate is negative.
  have hb : b < 0 := by
    refine lt_of_not_ge fun hb => ?_
    have h12 : g (a * c - b * s) ≤ g (a * c + b * s) :=
      hmono.monotoneOn hz2 hz1 (by have := mul_nonneg hb hs.le; linarith)
    nlinarith [mul_nonneg gd.le hb, mul_pos g0 hS, mul_nonneg hs.le (sub_nonneg.mpr h12)]
  have hz12 : a * c + b * s < a * c - b * s := by
    have := mul_neg_of_neg_of_pos hb hs
    linarith
  have hg12 := hmono hz1 hz2 hz12
  -- The depth of the mirror pair stays below `t₊`.
  have hdtp : 2 * (a ^ 2 + b ^ 2) - 1 < c * C + s * S := by
    refine lt_of_not_ge fun hge => ?_
    have hgd0 : g 0 ≤ g (2 * (a ^ 2 + b ^ 2) - 1) :=
      hmono.monotoneOn h0 hd (le_trans hc.le (le_trans hctp hge))
    have e0 := g7_mul_force_ge hmono hz0
    have e1 := g7_mul_force_ge hmono hz1
    have e2 := g7_mul_force_ge hmono hz2
    have hdot : 2 * (a ^ 2 + b ^ 2) * g (2 * (a ^ 2 + b ^ 2) - 1) ≤
        -(a * (C + 2 * c) + b * S) * g 0 := by
      have hlin : 2 * (a ^ 2 + b ^ 2) * g (2 * (a ^ 2 + b ^ 2) - 1) +
          (a * C + b * S) * g (a * C + b * S) + (a * c + b * s) * g (a * c + b * s) +
          (a * c - b * s) * g (a * c - b * s) = 0 := by
        linear_combination a * hR9x + b * hR9y
      linarith
    have hr2 : 0 < a ^ 2 + b ^ 2 := by
      have h1 := mul_pos_of_neg_of_neg hb hb
      have h2 := sq_nonneg a
      linarith
    have hcs' : (-(a * (C + 2 * c) + b * S)) ^ 2 ≤ (a ^ 2 + b ^ 2) * (1 + 2 * c) ^ 2 := by
      rw [neg_sq]
      exact g7_cs hCS hc
    exact g7_depth_core (r2 := a ^ 2 + b ^ 2) hr2 gzero hgd0 hdot hcs'
      (by ring) (le_trans hctp hge) hc hc3
  -- Eliminate the midpoint variation from the angle equation.
  have hw : 2 * g (2 * (a ^ 2 + b ^ 2) - 1) * (-(a * S) + b * C) +
      g (a * c + b * s) * (s * C - c * S) - g (a * c - b * s) * (s * C + c * S) = 0 := by
    linear_combination -S * hR9x + C * hR9y
  have hK : (g (c * C + s * S) - g (a * C + b * S) * g (a * c + b * s) /
        g (2 * (a ^ 2 + b ^ 2) - 1)) * (s * C - c * S) =
      (g (c * C - s * S) - g (a * C + b * S) * g (a * c - b * s) /
        g (2 * (a ^ 2 + b ^ 2) - 1)) * (s * C + c * S) := by
    have e2 : g (2 * (a ^ 2 + b ^ 2) - 1) *
        (g (c * C + s * S) * (s * C - c * S) - g (c * C - s * S) * (s * C + c * S)) =
        g (a * C + b * S) *
          (g (a * c + b * s) * (s * C - c * S) - g (a * c - b * s) * (s * C + c * S)) := by
      linear_combination g (2 * (a ^ 2 + b ^ 2) - 1) * hAng - g (a * C + b * S) * hw
    have e3 : g (c * C + s * S) * (s * C - c * S) - g (c * C - s * S) * (s * C + c * S) =
        g (a * C + b * S) *
          (g (a * c + b * s) * (s * C - c * S) - g (a * c - b * s) * (s * C + c * S)) /
          g (2 * (a ^ 2 + b ^ 2) - 1) := by
      rw [eq_div_iff gd.ne']
      linear_combination e2
    linear_combination e3
  have htptm : c * C - s * S < c * C + s * S := by
    have := mul_pos hs hS
    linarith
  obtain ⟨-, hQK⟩ := g7_K_step (sm := s * C + c * S) (tp := c * C + s * S)
    (tm := c * C - s * S) gd g0 hg12 (hmono htm htp htptm) hsp hc hS hs (by ring) (by ring) hK
  have hKm := g7_Km_bound hpos hmono hconv hz0 hz2 htp htm hd htptm hdtp
  have hQ : 0 < (g (c * C + s * S) - g (c * C - s * S)) / (c * C + s * S - (c * C - s * S)) :=
    div_pos (by linarith [hmono htm htp htptm]) (by linarith)
  have hsp2 : 91 / 100 < (s * C - c * S) ^ 2 := by
    have : (s * C - c * S) ^ 2 + (c * C + s * S) ^ 2 = 1 := by
      linear_combination (C ^ 2 + S ^ 2) * hcs + hCS
    have htp2 : (c * C + s * S) ^ 2 < (3 / 10) ^ 2 :=
      pow_lt_pow_left₀ htp3 (lt_of_lt_of_le hc hctp).le two_ne_zero
    linarith
  have hs2 : 91 / 100 < s ^ 2 := by
    have hc2 : c ^ 2 < (3 / 10) ^ 2 := pow_lt_pow_left₀ hc3 hc.le two_ne_zero
    linarith
  have hssp : 91 / 100 < s * (s * C - c * S) := by
    refine lt_of_not_ge fun hle => ?_
    have h1 : (s * (s * C - c * S)) ^ 2 ≤ (91 / 100) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hs hsp).le hle 2
    have h2 : 91 / 100 * (91 / 100) < s ^ 2 * (s * C - c * S) ^ 2 :=
      mul_lt_mul'' hs2 hsp2 (by norm_num) (by norm_num)
    have h3 : (s * (s * C - c * S)) ^ 2 = s ^ 2 * (s * C - c * S) ^ 2 := by ring
    linarith
  exact g7_close hQ hQK hKm hc hc3 htp3 hssp

/-! ### The open arc in standard coordinates -/

private theorem g7_dot (x y : Point) : dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dot, Fin.sum_univ_three]

private theorem g7_point (x : Point) (hx : x 2 = 0) : x = ![x 0, x 1, 0] := by
  funext k
  fin_cases k
  · rfl
  · rfl
  · exact hx

private theorem g7_arc_energy (f : ℝ → ℝ) (h x a b : ℝ) :
    mirrorEnergy f (openArcTriple h x) ![a, b, 0] =
      f (Real.cos h ^ 2 - Real.sin h ^ 2) +
        f (Real.cos h * Real.cos x - Real.sin h * Real.sin x) +
        f (Real.cos h * Real.cos x + Real.sin h * Real.sin x) +
        2 * (f (a * Real.cos x + b * Real.sin x) + f (a * Real.cos h + b * Real.sin h) +
          f (a * Real.cos h - b * Real.sin h)) + f (2 * (a ^ 2 + b ^ 2) - 1) := by
  have e01 : ((0 : Fin 3) + 1) = 1 := rfl
  have e02 : ((0 : Fin 3) + 2) = 2 := rfl
  have e11 : ((1 : Fin 3) + 1) = 2 := rfl
  have e12 : ((1 : Fin 3) + 2) = 0 := rfl
  have e21 : ((2 : Fin 3) + 1) = 0 := rfl
  have e22 : ((2 : Fin 3) + 2) = 1 := rfl
  have h12 : dot (openArcTriple h x 1) (openArcTriple h x 2) =
      Real.cos h ^ 2 - Real.sin h ^ 2 := by
    simp [openArcTriple, g7_dot]
    ring
  have h20 : dot (openArcTriple h x 2) (openArcTriple h x 0) =
      Real.cos h * Real.cos x - Real.sin h * Real.sin x := by
    simp [openArcTriple, g7_dot]
    ring
  have h01 : dot (openArcTriple h x 0) (openArcTriple h x 1) =
      Real.cos h * Real.cos x + Real.sin h * Real.sin x := by
    simp [openArcTriple, g7_dot]
    ring
  have hx0 : dot ![a, b, 0] (openArcTriple h x 0) = a * Real.cos x + b * Real.sin x := by
    simp [openArcTriple, g7_dot]
  have hx1 : dot ![a, b, 0] (openArcTriple h x 1) = a * Real.cos h + b * Real.sin h := by
    simp [openArcTriple, g7_dot]
  have hx2 : dot ![a, b, 0] (openArcTriple h x 2) = a * Real.cos h - b * Real.sin h := by
    simp [openArcTriple, g7_dot]
    ring
  have hxx : dot ![a, b, 0] ![a, b, 0] = a ^ 2 + b ^ 2 := by
    simp [g7_dot]
    ring
  simp only [mirrorEnergy, triangleEdges, triangleOpposite, Fin.sum_univ_three, e01, e02, e11,
    e12, e21, e22]
  rw [h12, h20, h01, hx0, hx1, hx2, hxx]

private theorem g7_sin_lt {h x : ℝ} (hh2 : h < Real.pi / 2) (hx : |x| < h) :
    Real.sin x < Real.sin h ∧ -Real.sin h < Real.sin x := by
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hh2.le hx2
  have h2 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hx1
  rw [Real.sin_neg] at h2
  exact ⟨h1, h2⟩

private theorem g7_arc_plane {h x : ℝ} (hh : 0 < h) (hh2 : h < Real.pi / 2) (hx : |x| < h) :
    UnitPlaneTriple (openArcTriple h x) arcNormal := by
  have hsh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh (by linarith [Real.pi_pos])
  obtain ⟨hlt, hgt⟩ := g7_sin_lt hh2 hx
  refine ⟨by simp [arcNormal, dot, Fin.sum_univ_three], fun i j hij => ?_, fun i => ?_⟩
  · have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;> simp [openArcTriple] at h1 ⊢ <;> linarith
  · fin_cases i <;> simp [openArcTriple, arcNormal, dot, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq h, Real.cos_sq_add_sin_sq x]

private theorem g7_dot_pair {n m : Point} (t : ℝ) (hn : dot n n = 1) (hnm : dot n m = 0) :
    dot n (m + t • n) = t ∧ dot n (m - t • n) = -t := by
  rw [g7_dot] at hn hnm
  simp only [g7_dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by linear_combination hnm + t * hn, by linear_combination hnm - t * hn⟩

private theorem g7_mirror_symm {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n)
    (hm : m ∈ mirrorDisk n) : MirrorSymmetric (mirrorConfig u n m) := by
  obtain ⟨hn, -, hunit⟩ := hu
  obtain ⟨hnm, -⟩ := hm
  obtain ⟨hpl, hmi⟩ := g7_dot_pair (Real.sqrt (1 - dot m m)) hn hnm
  refine ⟨n, Equiv.swap 3 4, hn, fun i => ?_⟩
  fin_cases i
  · simp [mirrorConfig, reflect, (hunit 0).2, Equiv.swap_apply_of_ne_of_ne]
  · simp [mirrorConfig, reflect, (hunit 1).2, Equiv.swap_apply_of_ne_of_ne]
  · simp [mirrorConfig, reflect, (hunit 2).2, Equiv.swap_apply_of_ne_of_ne]
  · simp only [mirrorConfig, reflect]
    funext k
    simp [hpl]
    ring
  · simp only [mirrorConfig, reflect]
    funext k
    simp [hmi]
    ring

private theorem g7_candidate (f : ℝ → ℝ) {h x : ℝ} {m : Point} (hh : 0 < h) (hh2 : h < Real.pi / 2)
    (hx : |x| < h) (hm : m ∈ mirrorDisk arcNormal) :
    Valid (mirrorConfig (openArcTriple h x) arcNormal m) ∧
      MirrorSymmetric (mirrorConfig (openArcTriple h x) arcNormal m) ∧
      energy f (mirrorConfig (openArcTriple h x) arcNormal m) =
        mirrorEnergy f (openArcTriple h x) m := by
  have hU := g7_arc_plane hh hh2 hx
  obtain ⟨hv, he⟩ := g14.energyFormula f _ _ m hU hm
  exact ⟨hv, g7_mirror_symm hU hm, he⟩

/-! ### Stationarity at an interior minimizer -/

private theorem g7_mem_of_cs {a b p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (hab : a ^ 2 + b ^ 2 < 1) :
    a * p + b * q ∈ Ioo (-1 : ℝ) 1 := by
  have h : (a * p + b * q) ^ 2 < 1 := by nlinarith [sq_nonneg (a * q - b * p)]
  have habs := (sq_lt_one_iff_abs_lt_one _).mp h
  exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2⟩

private theorem g7_left_secant {f : ℝ → ℝ} (hf : StrictAnalytic f) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 1 / 2) : t * (2 * (f 0 - f (-1 / 2))) ≤ f 0 - f (-t) := by
  have hconv : ConvexOn ℝ physicalInterval f := hf.2.2.2.1.convexOn
  have key := hconv.secant_mono (a := 0) (x := -1 / 2) (y := -t) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by linarith)
    (by linarith)
  rw [secant_g7 f (-1 / 2), secant_g7 f (-t), div_le_div_iff₀ (by norm_num) (by linarith)]
    at key
  nlinarith

private theorem g7_bottom_chord {f : ℝ → ℝ} (hf : StrictAnalytic f) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) : f (-1 + δ) ≤ f (-1) + δ * (f 0 - f (-1)) := by
  have hconv : ConvexOn ℝ physicalInterval f := hf.2.2.2.1.convexOn
  have key := hconv.2 (x := -1) (y := 0) ⟨le_refl _, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (sub_nonneg.mpr hδ1) hδ0 (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - δ) * -1 + δ * 0 = -1 + δ by ring] at key
  linarith

/-- The center of the mirror disk is never a minimizer: moving against the arc lowers the
six cross edges at first order and raises the pair edge only at second order. -/
private theorem g7_center_descent {f : ℝ → ℝ} (hf : StrictAnalytic f) (h x : ℝ)
    (hC0 : 0 < Real.cos x) (hc0 : 0 < Real.cos h) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      mirrorEnergy f (openArcTriple h x) ![-ε, 0, 0] <
        mirrorEnergy f (openArcTriple h x) ![0, 0, 0] := by
  have hσ : 0 < f 0 - f (-1 / 2) :=
    sub_pos.mpr (hf.2.2.1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
  have hK : 0 < f 0 - f (-1) :=
    sub_pos.mpr (hf.2.2.1 ⟨le_refl _, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
  have hC1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hc1 : Real.cos h ≤ 1 := Real.cos_le_one h
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (1 / 2)
      (2 * (f 0 - f (-1 / 2)) * (Real.cos x + 2 * Real.cos h) / (2 * (f 0 - f (-1)))) :=
    ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := by rw [hεdef]; exact min_le_left _ _
  have hεK : 2 * ε * (f 0 - f (-1)) ≤ 2 * (f 0 - f (-1 / 2)) * (Real.cos x + 2 * Real.cos h) := by
    have h2 : ε ≤ 2 * (f 0 - f (-1 / 2)) * (Real.cos x + 2 * Real.cos h) / (2 * (f 0 - f (-1))) := by
      rw [hεdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨ε, hε0, hε1, ?_⟩
  have b1 := g7_left_secant hf (mul_pos hε0 hC0) (by nlinarith)
  have b2 := g7_left_secant hf (mul_pos hε0 hc0) (by nlinarith)
  have b3 := g7_bottom_chord hf (δ := 2 * ε ^ 2) (by positivity) (by nlinarith)
  rw [g7_arc_energy, g7_arc_energy]
  rw [show -ε * Real.cos x + 0 * Real.sin x = -(ε * Real.cos x) by ring,
    show -ε * Real.cos h + 0 * Real.sin h = -(ε * Real.cos h) by ring,
    show -ε * Real.cos h - 0 * Real.sin h = -(ε * Real.cos h) by ring,
    show 2 * ((-ε) ^ 2 + 0 ^ 2) - 1 = -1 + 2 * ε ^ 2 by ring,
    show (0 : ℝ) * Real.cos x + 0 * Real.sin x = 0 by ring,
    show (0 : ℝ) * Real.cos h + 0 * Real.sin h = 0 by ring,
    show (0 : ℝ) * Real.cos h - 0 * Real.sin h = 0 by ring,
    show (2 : ℝ) * (0 ^ 2 + 0 ^ 2) - 1 = -1 by ring]
  nlinarith [mul_le_mul_of_nonneg_left hεK hε0.le, mul_pos hε0 hσ,
    mul_pos (mul_pos hε0 hσ) (add_pos hC0 (mul_pos two_pos hc0))]

/-- Midpoint stationarity (R9) at an interior minimizer away from the center. -/
private theorem g7_grad {f : ℝ → ℝ} (hf : StrictAnalytic f) {h x a b : ℝ} (hh : 0 < h)
    (hh2 : h < Real.pi / 2) (hx : |x| < h) (hab0 : 0 < a ^ 2 + b ^ 2)
    (hab1 : a ^ 2 + b ^ 2 < 1)
    (hmin : ∀ m' ∈ mirrorDisk arcNormal,
      mirrorEnergy f (openArcTriple h x) ![a, b, 0] ≤ mirrorEnergy f (openArcTriple h x) m') :
    2 * deriv f (2 * (a ^ 2 + b ^ 2) - 1) * a +
        deriv f (a * Real.cos x + b * Real.sin x) * Real.cos x +
        deriv f (a * Real.cos h + b * Real.sin h) * Real.cos h +
        deriv f (a * Real.cos h - b * Real.sin h) * Real.cos h = 0 ∧
      2 * deriv f (2 * (a ^ 2 + b ^ 2) - 1) * b +
        deriv f (a * Real.cos x + b * Real.sin x) * Real.sin x +
        deriv f (a * Real.cos h + b * Real.sin h) * Real.sin h -
        deriv f (a * Real.cos h - b * Real.sin h) * Real.sin h = 0 := by
  have hU := g7_arc_plane hh hh2 hx
  have hm : (![a, b, 0] : Point) ∈ mirrorDisk arcNormal := by
    refine ⟨by simp [arcNormal, g7_dot], ?_⟩
    simp [g7_dot]
    nlinarith
  have hmm : dot ![a, b, 0] ![a, b, 0] = a ^ 2 + b ^ 2 := by simp [g7_dot]; ring
  have hmpos : 0 < dot ![a, b, 0] ![a, b, 0] := by rw [hmm]; exact hab0
  have hd0 : dot ![a, b, 0] (openArcTriple h x 0) = a * Real.cos x + b * Real.sin x := by
    simp [openArcTriple, g7_dot]
  have hd1 : dot ![a, b, 0] (openArcTriple h x 1) = a * Real.cos h + b * Real.sin h := by
    simp [openArcTriple, g7_dot]
  have hd2 : dot ![a, b, 0] (openArcTriple h x 2) = a * Real.cos h - b * Real.sin h := by
    simp [openArcTriple, g7_dot]
    ring
  have hzero : ∀ z : Point, dot arcNormal z = 0 → z 2 = 0 →
      dot (4 * deriv f (2 * dot ![a, b, 0] ![a, b, 0] - 1) • ![a, b, 0] +
        2 • (∑ i, deriv f (dot ![a, b, 0] (openArcTriple h x i)) • openArcTriple h x i)) z = 0 := by
    intro z hz hz2
    have hD := g14.middleDerivative f (openArcTriple h x) arcNormal ![a, b, 0] z hf hU hm hmpos hz
    refine (IsLocalMin.hasDerivAt_eq_zero ?_ hD)
    have hopen : IsOpen {t : ℝ | (a + t * z 0) ^ 2 + (b + t * z 1) ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h0mem : (0 : ℝ) ∈ {t : ℝ | (a + t * z 0) ^ 2 + (b + t * z 1) ^ 2 < 1} := by
      simp only [Set.mem_ofPred_eq, zero_mul, add_zero]
      exact hab1
    filter_upwards [hopen.mem_nhds h0mem] with t ht
    simp only [zero_smul, add_zero]
    apply hmin
    have hline : (![a, b, 0] : Point) + t • z = ![a + t * z 0, b + t * z 1, 0] := by
      funext k
      fin_cases k <;> simp [hz2]
    rw [hline]
    refine ⟨by simp [arcNormal, g7_dot], ?_⟩
    simp [g7_dot]
    nlinarith [ht]
  have hx' := hzero ![1, 0, 0] (by simp [arcNormal, g7_dot]) (by simp)
  have hy' := hzero ![0, 1, 0] (by simp [arcNormal, g7_dot]) (by simp)
  simp only [Fin.sum_univ_three, hd0, hd1, hd2, hmm] at hx' hy'
  simp [g7_dot, openArcTriple] at hx' hy'
  simp only [Matrix.vecHead, Matrix.vecTail, Pi.mul_apply, Pi.ofNat_apply] at hx' hy'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Pi.mul_apply,
    Pi.ofNat_apply, Fin.succ_zero_eq_one] at hx' hy'
  constructor
  · linear_combination (1 / 2 : ℝ) * hx'
  · linear_combination (1 / 2 : ℝ) * hy'

/-- The chain rule with the inner function given explicitly, avoiding higher-order unification
of the composition point. -/
private theorem g7_comp {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' (g x))
    (hg : HasDerivAt g g' x) : HasDerivAt (fun y => f (g y)) (f' * g') x :=
  hf.comp x hg

/-- Angle stationarity of the middle point at an interior minimizer. -/
private theorem g7_angle {f : ℝ → ℝ} (hf : StrictAnalytic f) {h x a b : ℝ} (hx : |x| < h)
    (htm : Real.cos h * Real.cos x - Real.sin h * Real.sin x ∈ Ioo (-1 : ℝ) 1)
    (htp : Real.cos h * Real.cos x + Real.sin h * Real.sin x ∈ Ioo (-1 : ℝ) 1)
    (hz0 : a * Real.cos x + b * Real.sin x ∈ Ioo (-1 : ℝ) 1)
    (hmin : ∀ x', |x'| < h → mirrorEnergy f (openArcTriple h x) ![a, b, 0] ≤
      mirrorEnergy f (openArcTriple h x') ![a, b, 0]) :
    deriv f (Real.cos h * Real.cos x + Real.sin h * Real.sin x) *
        (Real.sin h * Real.cos x - Real.cos h * Real.sin x) -
      deriv f (Real.cos h * Real.cos x - Real.sin h * Real.sin x) *
        (Real.sin h * Real.cos x + Real.cos h * Real.sin x) +
      2 * deriv f (a * Real.cos x + b * Real.sin x) * (-(a * Real.sin x) + b * Real.cos x) =
      0 := by
  have i1 : HasDerivAt (fun y => Real.cos h * Real.cos y - Real.sin h * Real.sin y)
      (Real.cos h * -Real.sin x - Real.sin h * Real.cos x) x :=
    HasDerivAt.fun_sub ((Real.hasDerivAt_cos x).const_mul _) ((Real.hasDerivAt_sin x).const_mul _)
  have i2 : HasDerivAt (fun y => Real.cos h * Real.cos y + Real.sin h * Real.sin y)
      (Real.cos h * -Real.sin x + Real.sin h * Real.cos x) x :=
    HasDerivAt.fun_add ((Real.hasDerivAt_cos x).const_mul _) ((Real.hasDerivAt_sin x).const_mul _)
  have i3 : HasDerivAt (fun y => a * Real.cos y + b * Real.sin y)
      (a * -Real.sin x + b * Real.cos x) x :=
    HasDerivAt.fun_add ((Real.hasDerivAt_cos x).const_mul _) ((Real.hasDerivAt_sin x).const_mul _)
  have c1 : HasDerivAt (fun y => f (Real.cos h * Real.cos y - Real.sin h * Real.sin y))
      (deriv f (Real.cos h * Real.cos x - Real.sin h * Real.sin x) *
        (Real.cos h * -Real.sin x - Real.sin h * Real.cos x)) x :=
    g7_comp (g := fun y => Real.cos h * Real.cos y - Real.sin h * Real.sin y)
      (g7_hasDerivAt hf htm) i1
  have c2 : HasDerivAt (fun y => f (Real.cos h * Real.cos y + Real.sin h * Real.sin y))
      (deriv f (Real.cos h * Real.cos x + Real.sin h * Real.sin x) *
        (Real.cos h * -Real.sin x + Real.sin h * Real.cos x)) x :=
    g7_comp (g := fun y => Real.cos h * Real.cos y + Real.sin h * Real.sin y)
      (g7_hasDerivAt hf htp) i2
  have c3 : HasDerivAt (fun y => f (a * Real.cos y + b * Real.sin y))
      (deriv f (a * Real.cos x + b * Real.sin x) * (a * -Real.sin x + b * Real.cos x)) x :=
    g7_comp (g := fun y => a * Real.cos y + b * Real.sin y) (g7_hasDerivAt hf hz0) i3
  have c4 : HasDerivAt (fun y => 2 * (f (a * Real.cos y + b * Real.sin y) +
      f (a * Real.cos h + b * Real.sin h) + f (a * Real.cos h - b * Real.sin h)))
      (2 * (deriv f (a * Real.cos x + b * Real.sin x) * (a * -Real.sin x + b * Real.cos x))) x :=
    ((c3.add_const _).add_const _).const_mul 2
  have hD : HasDerivAt (fun y => f (Real.cos h ^ 2 - Real.sin h ^ 2) +
      f (Real.cos h * Real.cos y - Real.sin h * Real.sin y) +
      f (Real.cos h * Real.cos y + Real.sin h * Real.sin y) +
      2 * (f (a * Real.cos y + b * Real.sin y) + f (a * Real.cos h + b * Real.sin h) +
        f (a * Real.cos h - b * Real.sin h)) + f (2 * (a ^ 2 + b ^ 2) - 1))
      (0 + deriv f (Real.cos h * Real.cos x - Real.sin h * Real.sin x) *
          (Real.cos h * -Real.sin x - Real.sin h * Real.cos x) +
        deriv f (Real.cos h * Real.cos x + Real.sin h * Real.sin x) *
          (Real.cos h * -Real.sin x + Real.sin h * Real.cos x) +
        2 * (deriv f (a * Real.cos x + b * Real.sin x) * (a * -Real.sin x + b * Real.cos x)) +
        0) x :=
    HasDerivAt.fun_add (HasDerivAt.fun_add (HasDerivAt.fun_add (HasDerivAt.fun_add
      (hasDerivAt_const x _) c1) c2) c4) (hasDerivAt_const x _)
  have hfun : (fun y => mirrorEnergy f (openArcTriple h y) ![a, b, 0]) = fun y =>
      f (Real.cos h ^ 2 - Real.sin h ^ 2) +
        f (Real.cos h * Real.cos y - Real.sin h * Real.sin y) +
        f (Real.cos h * Real.cos y + Real.sin h * Real.sin y) +
        2 * (f (a * Real.cos y + b * Real.sin y) + f (a * Real.cos h + b * Real.sin h) +
          f (a * Real.cos h - b * Real.sin h)) + f (2 * (a ^ 2 + b ^ 2) - 1) :=
    funext fun y => g7_arc_energy f h y a b
  have hloc : IsLocalMin (fun y => mirrorEnergy f (openArcTriple h y) ![a, b, 0]) x := by
    obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
    filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
    exact hmin y (abs_lt.mpr hy)
  rw [hfun] at hloc
  have h0 := hloc.hasDerivAt_eq_zero hD
  linear_combination h0

/-- The standard-coordinate core of G-7: an open-arc triple with a minimizing midpoint and
middle angle contradicts the contact bound. -/
private theorem g7_core {f : ℝ → ℝ} (hf : StrictAnalytic f) {h x : ℝ} {m : Point}
    (hh : 0 < h) (hh2 : h < Real.pi / 2) (hx0 : 0 ≤ x) (hxh : x < h)
    (htp3 : Real.cos (h - x) < 3 / 10) (hm : m ∈ mirrorDisk arcNormal)
    (hmin : ∀ Y, Valid Y → MirrorSymmetric Y →
      mirrorEnergy f (openArcTriple h x) m ≤ energy f Y) : False := by
  have hvar : ∀ x' m', |x'| < h → m' ∈ mirrorDisk arcNormal →
      mirrorEnergy f (openArcTriple h x) m ≤ mirrorEnergy f (openArcTriple h x') m' := by
    intro x' m' hx' hm'
    obtain ⟨hv, hs, he⟩ := g7_candidate f hh hh2 hx' hm'
    rw [← he]
    exact hmin _ hv hs
  have hxabs : |x| < h := abs_lt.mpr ⟨by linarith, hxh⟩
  have hcos : Real.cos h ≤ Real.cos (h - x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rcases hx0.lt_or_eq with hxpos | hxz
  · -- Off the arc midpoint: the M05 contradiction.
    have hm2 : m 2 = 0 := by simpa [arcNormal, g7_dot] using hm.1
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, m = ![a, b, 0] := ⟨m 0, m 1, g7_point m hm2⟩
    have hab1 : a ^ 2 + b ^ 2 < 1 := by
      have := hm.2
      simp [g7_dot] at this
      nlinarith
    have hc0 : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hh2⟩
    have hs0 : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh (by linarith [Real.pi_pos])
    have hC0 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hS0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith [Real.pi_pos])
    have hab0 : 0 < a ^ 2 + b ^ 2 := by
      refine lt_of_not_ge fun hle => ?_
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst ha
      subst hb
      obtain ⟨ε, hε0, hε1, hlt⟩ := g7_center_descent hf h x hC0 hc0
      have hle := hvar x ![-ε, 0, 0] hxabs (by
        refine ⟨by simp [arcNormal, g7_dot], ?_⟩
        simp [g7_dot]
        nlinarith)
      linarith
    have hcs := Real.cos_sq_add_sin_sq h
    have hCS := Real.cos_sq_add_sin_sq x
    have hcs' : Real.cos h ^ 2 + (-Real.sin h) ^ 2 = 1 := by rw [neg_sq]; exact hcs
    have htpe : Real.cos h * Real.cos x + Real.sin h * Real.sin x = Real.cos (h - x) := by
      rw [Real.cos_sub]
    have hspe : Real.sin h * Real.cos x - Real.cos h * Real.sin x = Real.sin (h - x) := by
      rw [Real.sin_sub]
    have htme : Real.cos h * Real.cos x - Real.sin h * Real.sin x = Real.cos (h + x) := by
      rw [Real.cos_add]
    have hsp : 0 < Real.sin h * Real.cos x - Real.cos h * Real.sin x := by
      rw [hspe]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have htp_mem : Real.cos h * Real.cos x + Real.sin h * Real.sin x ∈ Ioo (-1 : ℝ) 1 := by
      rw [htpe]
      constructor <;> linarith
    have htm_mem : Real.cos h * Real.cos x - Real.sin h * Real.sin x ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [htme]
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := h + x) (y := Real.pi) (by linarith)
          le_rfl (by linarith [Real.pi_pos])
        rw [Real.cos_pi] at this
        exact this
      · have := mul_pos hs0 hS0
        linarith [htp_mem.2]
    have hz0 : a * Real.cos x + b * Real.sin x ∈ Ioo (-1 : ℝ) 1 := g7_mem_of_cs hCS hab1
    have hz1 : a * Real.cos h + b * Real.sin h ∈ Ioo (-1 : ℝ) 1 := g7_mem_of_cs hcs hab1
    have hz2 : a * Real.cos h - b * Real.sin h ∈ Ioo (-1 : ℝ) 1 := by
      have := g7_mem_of_cs (a := a) (b := b) hcs' hab1
      rwa [mul_neg, ← sub_eq_add_neg] at this
    have hd : 2 * (a ^ 2 + b ^ 2) - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨hR9x, hR9y⟩ := g7_grad hf hh hh2 hxabs hab0 hab1
      (fun m' hm' => hvar x m' hxabs hm')
    have hAng := g7_angle hf hxabs htm_mem htp_mem hz0 (fun x' hx' => hvar x' _ hx' hm)
    exact g7_m05 (g := deriv f) (fun t ht => g7_force_pos hf ht) (g7_force_strictMono hf)
      (g7_force_convex hf) hcs hCS hc0 hs0 hS0 (by linarith) (by rw [htpe]; exact htp3)
      (by rw [htpe]; exact hcos) hsp hd hz0 hz1 hz2 htp_mem htm_mem hR9x hR9y hAng
  · -- On the arc midpoint: G-18 gives a strictly lower mirror configuration.
    subst hxz
    rw [sub_zero] at htp3
    obtain ⟨Y, hYv, hYs, hYlt⟩ := g18 f h m hf hh hh2 htp3 hm
      (fun m' hm' => hvar 0 m' (by simpa using hh) hm')
    exact absurd (hmin Y hYv hYs) (not_le.mpr hYlt)

/-! ### The open half-circle (M03) -/

private theorem g7_comb_dot_n {u : Triple} {n : Point} (hunit : ∀ i, dot n (u i) = 0)
    (l : Fin 3 → ℝ) : dot n (∑ i, l i • u i) = 0 := by
  have h0 := hunit 0
  have h1 := hunit 1
  have h2 := hunit 2
  simp only [g7_dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2 ⊢
  linear_combination l 0 * h0 + l 1 * h1 + l 2 * h2

/-- The standard simplex of barycentric weights. -/
private def g7Simplex : Set (Fin 3 → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}

private theorem g7_simplex_compact : IsCompact g7Simplex := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hcube.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {l : Fin 3 → ℝ | ∀ i, 0 ≤ l i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {l : Fin 3 → ℝ | ∑ i, l i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · intro l hl i _
    obtain ⟨hnn, hsum⟩ := hl
    refine ⟨hnn i, ?_⟩
    have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    linarith

/-- The point of the closed triangle nearest to the center sees every vertex at a positive
inner product, so a non-centered triangle lies in an open half-circle. -/
private theorem g7_half_circle {u : Triple} {n : Point} (hu : UnitPlaneTriple u n)
    (hnc : ¬ ClosedCentered u) : ∃ v : Point, dot n v = 0 ∧ ∀ i, 0 < dot v (u i) := by
  obtain ⟨-, -, hunit⟩ := hu
  set F : (Fin 3 → ℝ) → ℝ := fun l => dot (∑ i, l i • u i) (∑ i, l i • u i) with hF
  have hcont : Continuous F := by
    rw [hF]
    simp only [g7_dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hne : g7Simplex.Nonempty :=
    ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩
  obtain ⟨l, hl, hmin⟩ := g7_simplex_compact.exists_isMinOn hne hcont.continuousOn
  set v := ∑ i, l i • u i with hv
  have hvv : 0 < dot v v := by
    have hnn : 0 ≤ dot v v := by
      simp only [g7_dot]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    refine lt_of_le_of_ne hnn fun h0 => hnc ⟨l, ⟨hl.2, ?_⟩, hl.1⟩
    simp only [g7_dot] at h0
    have e0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have e1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have e2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    rw [← hv]
    funext k
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
  refine ⟨v, g7_comb_dot_n (fun i => (hunit i).2) l, fun j => ?_⟩
  -- First-order optimality toward the vertex `u j`.
  have hopt : 0 ≤ dot v (u j - v) := by
    refine le_of_not_gt fun hδ => ?_
    set δ := dot v (u j - v) with hδdef
    set W := dot (u j - v) (u j - v) with hWdef
    have hW : 0 < W := by
      have hnn : 0 ≤ W := by
        simp only [hWdef, g7_dot]
        nlinarith [sq_nonneg ((u j - v) 0), sq_nonneg ((u j - v) 1), sq_nonneg ((u j - v) 2)]
      refine lt_of_le_of_ne hnn fun h0 => ?_
      have hz : u j - v = 0 := by
        simp only [hWdef, g7_dot] at h0
        have e0 : (u j - v) 0 = 0 := by
          nlinarith [sq_nonneg ((u j - v) 0), sq_nonneg ((u j - v) 1), sq_nonneg ((u j - v) 2)]
        have e1 : (u j - v) 1 = 0 := by
          nlinarith [sq_nonneg ((u j - v) 0), sq_nonneg ((u j - v) 1), sq_nonneg ((u j - v) 2)]
        have e2 : (u j - v) 2 = 0 := by
          nlinarith [sq_nonneg ((u j - v) 0), sq_nonneg ((u j - v) 1), sq_nonneg ((u j - v) 2)]
        funext k
        fin_cases k
        · exact e0
        · exact e1
        · exact e2
      have : δ = 0 := by rw [hδdef, hz]; simp [g7_dot]
      linarith
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min 1 (-δ / W) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [htdef]; exact lt_min one_pos (div_pos (by linarith) hW)
    have ht1 : t ≤ 1 := by rw [htdef]; exact min_le_left _ _
    have htW : t * W ≤ -δ := by
      have : t ≤ -δ / W := by rw [htdef]; exact min_le_right _ _
      rwa [le_div_iff₀ hW] at this
    set l' : Fin 3 → ℝ := fun i => (1 - t) * l i + t * (if i = j then 1 else 0) with hl'
    have hl'mem : l' ∈ g7Simplex := by
      refine ⟨fun i => ?_, ?_⟩
      · have := hl.1 i
        simp only [hl']
        split_ifs <;> nlinarith
      · simp only [hl', Finset.sum_add_distrib, ← Finset.mul_sum, hl.2]
        simp
    have hcomb : ∑ i, l' i • u i = v + t • (u j - v) := by
      simp only [hl', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hv]
      module
    have hval : F l' = dot v v + 2 * t * δ + t ^ 2 * W := by
      rw [hF]
      simp only []
      rw [hcomb]
      simp only [hδdef, hWdef, g7_dot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hle := hmin hl'mem
    change F l ≤ _ at hle
    have hFl : F l = dot v v := rfl
    rw [hFl] at hle
    nlinarith [mul_le_mul_of_nonneg_left htW ht0.le]
  have : dot v (u j) = dot v (u j - v) + dot v v := by
    simp only [g7_dot, Pi.sub_apply]
    ring
  linarith

/-! ### Angular coordinates on the mirror plane -/

/-- The symmetric arc energy of three angles and a midpoint. -/
private def g7Phi (f : ℝ → ℝ) (α β γ m1 m2 : ℝ) : ℝ :=
  f (Real.cos (β - α)) + f (Real.cos (γ - β)) + f (Real.cos (γ - α)) +
    2 * (f (m1 * Real.cos α + m2 * Real.sin α) + f (m1 * Real.cos β + m2 * Real.sin β) +
      f (m1 * Real.cos γ + m2 * Real.sin γ)) + f (2 * (m1 ^ 2 + m2 ^ 2) - 1)

private theorem g7_cos_comm (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg, neg_sub]

private theorem g7_phi_swap12 (f : ℝ → ℝ) (α β γ m1 m2 : ℝ) :
    g7Phi f α β γ m1 m2 = g7Phi f β α γ m1 m2 := by
  unfold g7Phi
  rw [g7_cos_comm β α]
  ring

private theorem g7_phi_swap23 (f : ℝ → ℝ) (α β γ m1 m2 : ℝ) :
    g7Phi f α β γ m1 m2 = g7Phi f α γ β m1 m2 := by
  unfold g7Phi
  rw [g7_cos_comm γ β]
  ring

/-- A sorted open arc: rotate by the bisector and apply the standard-coordinate core. -/
private theorem g7_sorted {f : ℝ → ℝ} (hf : StrictAnalytic f) {α β γ m1 m2 : ℝ}
    (hα : -(Real.pi / 2) < α) (hαβ : α < β) (hβγ : β < γ) (hγ : γ < Real.pi / 2)
    (hc1 : Real.cos (β - α) < 3 / 10) (hc2 : Real.cos (γ - β) < 3 / 10)
    (hm : m1 ^ 2 + m2 ^ 2 < 1)
    (hmin : ∀ Y, Valid Y → MirrorSymmetric Y → g7Phi f α β γ m1 m2 ≤ energy f Y) : False := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = (α + γ) / 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (γ - α) / 2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = β - φ := ⟨_, rfl⟩
  have eα : α = φ - h := by rw [hφ, hh]; ring
  have eβ : β = φ + x := by rw [hx]; ring
  have eγ : γ = φ + h := by rw [hφ, hh]; ring
  have hh0 : 0 < h := by rw [hh]; linarith
  have hh2 : h < Real.pi / 2 := by rw [hh]; linarith
  have hxl : -h < x := by rw [hx, hφ, hh]; linarith
  have hxr : x < h := by rw [hx, hφ, hh]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = m1 * Real.cos φ + m2 * Real.sin φ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = -(m1 * Real.sin φ) + m2 * Real.cos φ := ⟨_, rfl⟩
  have hφs := Real.cos_sq_add_sin_sq φ
  have hAB : A ^ 2 + B ^ 2 = m1 ^ 2 + m2 ^ 2 := by
    rw [hA, hB]
    linear_combination (m1 ^ 2 + m2 ^ 2) * hφs
  have e1 : Real.cos (β - α) = Real.cos h * Real.cos x - Real.sin h * Real.sin x := by
    rw [show β - α = h + x by rw [eα, eβ]; ring, Real.cos_add]
  have e2 : Real.cos (γ - β) = Real.cos h * Real.cos x + Real.sin h * Real.sin x := by
    rw [show γ - β = h - x by rw [eβ, eγ]; ring, Real.cos_sub]
  have e3 : Real.cos (γ - α) = Real.cos h ^ 2 - Real.sin h ^ 2 := by
    rw [show γ - α = 2 * h by rw [eα, eγ]; ring, Real.cos_two_mul]
    linear_combination Real.cos_sq_add_sin_sq h
  have e4 : m1 * Real.cos α + m2 * Real.sin α = A * Real.cos h - B * Real.sin h := by
    rw [eα, Real.cos_sub, Real.sin_sub, hA, hB]
    ring
  have e5 : m1 * Real.cos β + m2 * Real.sin β = A * Real.cos x + B * Real.sin x := by
    rw [eβ, Real.cos_add, Real.sin_add, hA, hB]
    ring
  have e6 : m1 * Real.cos γ + m2 * Real.sin γ = A * Real.cos h + B * Real.sin h := by
    rw [eγ, Real.cos_add, Real.sin_add, hA, hB]
    ring
  have hPhi : g7Phi f α β γ m1 m2 =
      f (Real.cos h ^ 2 - Real.sin h ^ 2) +
        f (Real.cos h * Real.cos x - Real.sin h * Real.sin x) +
        f (Real.cos h * Real.cos x + Real.sin h * Real.sin x) +
        2 * (f (A * Real.cos x + B * Real.sin x) + f (A * Real.cos h + B * Real.sin h) +
          f (A * Real.cos h - B * Real.sin h)) + f (2 * (A ^ 2 + B ^ 2) - 1) := by
    unfold g7Phi
    rw [e1, e2, e3, e4, e5, e6, hAB]
    ring
  rcases le_or_gt 0 x with hx0 | hx0
  · have hdisk : (![A, B, 0] : Point) ∈ mirrorDisk arcNormal := by
      refine ⟨by simp [arcNormal, g7_dot], ?_⟩
      simp [g7_dot]
      nlinarith
    refine g7_core hf hh0 hh2 hx0 hxr ?_ hdisk fun Y hv hs => ?_
    · rw [show h - x = γ - β by rw [eβ, eγ]; ring]
      exact hc2
    · rw [g7_arc_energy, ← hPhi]
      exact hmin Y hv hs
  · have hdisk : (![A, -B, 0] : Point) ∈ mirrorDisk arcNormal := by
      refine ⟨by simp [arcNormal, g7_dot], ?_⟩
      simp [g7_dot]
      nlinarith
    refine g7_core (x := -x) hf hh0 hh2 (by linarith) (by linarith) ?_ hdisk fun Y hv hs => ?_
    · rw [show h - -x = β - α by rw [eα, eβ]; ring]
      exact hc1
    · rw [g7_arc_energy, Real.cos_neg, Real.sin_neg]
      rw [show Real.cos h * Real.cos x - Real.sin h * -Real.sin x =
          Real.cos h * Real.cos x + Real.sin h * Real.sin x by ring,
        show Real.cos h * Real.cos x + Real.sin h * -Real.sin x =
          Real.cos h * Real.cos x - Real.sin h * Real.sin x by ring,
        show A * Real.cos x + -B * -Real.sin x = A * Real.cos x + B * Real.sin x by ring,
        show A * Real.cos h + -B * Real.sin h = A * Real.cos h - B * Real.sin h by ring,
        show A * Real.cos h - -B * Real.sin h = A * Real.cos h + B * Real.sin h by ring,
        show 2 * (A ^ 2 + (-B) ^ 2) - 1 = 2 * (A ^ 2 + B ^ 2) - 1 by ring]
      have := hmin Y hv hs
      rw [hPhi] at this
      linarith

/-! ### A frame of the mirror plane -/

private def g7Cross (a b : Point) : Point :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Binet–Cauchy for the triple product against `n × e`. -/
private theorem g7_triple_gram (w w' n e : Point) :
    dot w (g7Cross n e) * dot w' (g7Cross n e) =
      dot w w' * (dot n n * dot e e - dot n e * dot n e) -
        dot w n * (dot w' n * dot e e - dot n e * dot w' e) +
        dot w e * (dot w' n * dot n e - dot n n * dot w' e) := by
  simp only [g7_dot, g7Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Inner products of vectors in the plane `n⊥` through an orthonormal frame `(e, n × e)`. -/
private theorem g7_parseval {w w' n e : Point} (hn : dot n n = 1) (he : dot e e = 1)
    (hne : dot n e = 0) (hw : dot w n = 0) (hw' : dot w' n = 0) :
    dot w w' = dot w e * dot w' e + dot w (g7Cross n e) * dot w' (g7Cross n e) := by
  rw [g7_triple_gram, hn, he, hne, hw, hw']
  ring

private theorem g7_dot_comm (x y : Point) : dot x y = dot y x := by
  simp only [g7_dot]
  ring

private theorem g7_dot_sq_le (x y : Point) : dot x y ^ 2 ≤ dot x x * dot y y := by
  simp only [g7_dot]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

/-- A unit vector of the plane with positive first frame coordinate has an angle in
`(-π/2, π/2)`. -/
private theorem g7_angle_of {w n e : Point} (hn : dot n n = 1) (he : dot e e = 1)
    (hne : dot n e = 0) (hw : dot w n = 0) (hww : dot w w = 1) (hpos : 0 < dot w e) :
    ∃ θ : ℝ, -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 ∧ Real.cos θ = dot w e ∧
      Real.sin θ = dot w (g7Cross n e) := by
  have hpar := g7_parseval hn he hne hw hw
  rw [hww] at hpar
  have hb1 : dot w (g7Cross n e) < 1 := by nlinarith
  have hb2 : -1 < dot w (g7Cross n e) := by nlinarith
  refine ⟨Real.arcsin (dot w (g7Cross n e)), Real.neg_pi_div_two_lt_arcsin.mpr hb2,
    Real.arcsin_lt_pi_div_two.mpr hb1, ?_, Real.sin_arcsin hb2.le hb1.le⟩
  rw [Real.cos_arcsin,
    show 1 - dot w (g7Cross n e) ^ 2 = dot w e ^ 2 by nlinarith, Real.sqrt_sq hpos.le]

/-- G-7. A three-fixed-point mirror whose fixed triangle avoids the center is never a
mirror-class minimizer under the weak contact bound. -/
theorem g7 : OpenSemicircleExclusion where
  halfCircle _ _ hu hnc := g7_half_circle hu hnc
  noExteriorMinimum f X u n m hf hX hcb hu hm hnc := by
    intro hcong
    have hEX : energy f X = mirrorEnergy f u m :=
      (FivePointMonotone.Solutions.Foundation.f1.congruentEnergy f X _ hcong).trans
        (g14.energyFormula f u n m hu hm).2
    obtain ⟨π, hπ⟩ :=
      (FivePointMonotone.Solutions.Foundation.f7.congruent_iff X (mirrorConfig u n m)).mp hcong
    have hct : ∀ a b : Fin 5, a ≠ b → ip (mirrorConfig u n m) a b < 3 / 10 := by
      intro a b hab
      have := hcb (π.symm a) (π.symm b) fun h => hab (π.symm.injective h)
      rwa [hπ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    have h01 : dot (u 0) (u 1) < 3 / 10 := by simpa [ip, mirrorConfig] using hct 0 1 (by decide)
    have h02 : dot (u 0) (u 2) < 3 / 10 := by simpa [ip, mirrorConfig] using hct 0 2 (by decide)
    have h12 : dot (u 1) (u 2) < 3 / 10 := by simpa [ip, mirrorConfig] using hct 1 2 (by decide)
    obtain ⟨hn, hinj, hunit⟩ := hu
    obtain ⟨hnm, hmm⟩ := hm
    -- An orthonormal frame `(e, n × e)` of the plane with `e · uᵢ > 0`.
    obtain ⟨v, hvn, hvu⟩ := g7_half_circle ⟨hn, hinj, hunit⟩ hnc
    have hvv : 0 < dot v v := by
      have h1 := g7_dot_sq_le v (u 0)
      rw [(hunit 0).1, mul_one] at h1
      nlinarith [hvu 0]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (dot v v) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hvv
    have hr2 : r ^ 2 = dot v v := by rw [hr]; exact Real.sq_sqrt hvv.le
    set e : Point := (1 / r) • v with he_def
    have hdot_e : ∀ w : Point, dot w e = dot w v / r := by
      intro w
      simp only [he_def, g7_dot, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hee : dot e e = 1 := by
      rw [hdot_e, g7_dot_comm, hdot_e, ← hr2]
      field_simp
    have hne : dot n e = 0 := by rw [hdot_e, hvn, zero_div]
    have hue : ∀ i, 0 < dot (u i) e := by
      intro i
      rw [hdot_e, g7_dot_comm]
      exact div_pos (hvu i) hr0
    have hun : ∀ i, dot (u i) n = 0 := fun i => by rw [g7_dot_comm]; exact (hunit i).2
    have hmn : dot m n = 0 := by rw [g7_dot_comm]; exact hnm
    -- Angular coordinates of the fixed points and frame coordinates of the midpoint.
    obtain ⟨θ0, hb0l, hb0r, hc0, hs0⟩ := g7_angle_of hn hee hne (hun 0) (hunit 0).1 (hue 0)
    obtain ⟨θ1, hb1l, hb1r, hc1, hs1⟩ := g7_angle_of hn hee hne (hun 1) (hunit 1).1 (hue 1)
    obtain ⟨θ2, hb2l, hb2r, hc2, hs2⟩ := g7_angle_of hn hee hne (hun 2) (hunit 2).1 (hue 2)
    have huu : ∀ i j, dot (u i) (u j) = dot (u i) e * dot (u j) e +
        dot (u i) (g7Cross n e) * dot (u j) (g7Cross n e) :=
      fun i j => g7_parseval hn hee hne (hun i) (hun j)
    have hmu : ∀ i, dot m (u i) = dot m e * dot (u i) e +
        dot m (g7Cross n e) * dot (u i) (g7Cross n e) :=
      fun i => g7_parseval hn hee hne hmn (hun i)
    have hmm' : dot m m = dot m e ^ 2 + dot m (g7Cross n e) ^ 2 := by
      rw [g7_parseval hn hee hne hmn hmn]
      ring
    have c10 : Real.cos (θ1 - θ0) < 3 / 10 := by
      rw [Real.cos_sub, hc0, hc1, hs0, hs1]
      rw [huu 0 1] at h01
      linarith
    have c20 : Real.cos (θ2 - θ0) < 3 / 10 := by
      rw [Real.cos_sub, hc0, hc2, hs0, hs2]
      rw [huu 0 2] at h02
      linarith
    have c21 : Real.cos (θ2 - θ1) < 3 / 10 := by
      rw [Real.cos_sub, hc1, hc2, hs1, hs2]
      rw [huu 1 2] at h12
      linarith
    have hPhi : mirrorEnergy f u m =
        g7Phi f θ0 θ1 θ2 (dot m e) (dot m (g7Cross n e)) := by
      have e01 : ((0 : Fin 3) + 1) = 1 := rfl
      have e02 : ((0 : Fin 3) + 2) = 2 := rfl
      have e11 : ((1 : Fin 3) + 1) = 2 := rfl
      have e12 : ((1 : Fin 3) + 2) = 0 := rfl
      have e21 : ((2 : Fin 3) + 1) = 0 := rfl
      have e22 : ((2 : Fin 3) + 2) = 1 := rfl
      simp only [mirrorEnergy, triangleEdges, triangleOpposite, Fin.sum_univ_three, e01, e02,
        e11, e12, e21, e22]
      rw [huu 1 2, huu 2 0, huu 0 1, hmu 0, hmu 1, hmu 2, hmm']
      unfold g7Phi
      rw [Real.cos_sub θ1 θ0, Real.cos_sub θ2 θ1, Real.cos_sub θ2 θ0, hc0, hc1, hc2, hs0, hs1, hs2]
      ring_nf
    have hmin : ∀ Y, Valid Y → MirrorSymmetric Y →
        g7Phi f θ0 θ1 θ2 (dot m e) (dot m (g7Cross n e)) ≤ energy f Y := by
      intro Y hv hs
      rw [← hPhi, ← hEX]
      exact hX.2.2 Y hv hs
    have hm12 : dot m e ^ 2 + dot m (g7Cross n e) ^ 2 < 1 := by rw [← hmm']; exact hmm
    have cc : ∀ a b : ℝ, Real.cos (a - b) = Real.cos (b - a) := g7_cos_comm
    have hne01 : θ0 ≠ θ1 := fun h => by
      rw [h, sub_self, Real.cos_zero] at c10
      norm_num at c10
    have hne02 : θ0 ≠ θ2 := fun h => by
      rw [h, sub_self, Real.cos_zero] at c20
      norm_num at c20
    have hne12 : θ1 ≠ θ2 := fun h => by
      rw [h, sub_self, Real.cos_zero] at c21
      norm_num at c21
    rcases lt_or_gt_of_ne hne01 with h01' | h01' <;>
      rcases lt_or_gt_of_ne hne02 with h02' | h02' <;>
      rcases lt_or_gt_of_ne hne12 with h12' | h12'
    · exact g7_sorted hf hb0l h01' h12' hb2r c10 c21 hm12 hmin
    · exact g7_sorted hf hb0l h02' h12' hb1r c20 (by rw [cc]; exact c21) hm12
        fun Y hv hs => by rw [← g7_phi_swap23]; exact hmin Y hv hs
    · linarith
    · exact g7_sorted hf hb2l (by linarith) h01' hb1r (by rw [cc]; exact c20) c10 hm12
        fun Y hv hs => by rw [← g7_phi_swap12, ← g7_phi_swap23]; exact hmin Y hv hs
    · exact g7_sorted hf hb1l h01' h02' hb2r (by rw [cc]; exact c10) c20 hm12
        fun Y hv hs => by rw [← g7_phi_swap12]; exact hmin Y hv hs
    · linarith
    · exact g7_sorted hf hb1l h12' h02' hb0r c21 (by rw [cc]; exact c20) hm12
        fun Y hv hs => by rw [← g7_phi_swap23, ← g7_phi_swap12]; exact hmin Y hv hs
    · exact g7_sorted hf hb2l h12' h01' hb0r (by rw [cc]; exact c21) (by rw [cc]; exact c10)
        hm12 fun Y hv hs => by
          rw [← g7_phi_swap12, ← g7_phi_swap23, ← g7_phi_swap12]
          exact hmin Y hv hs

end

end FivePointMonotone.Solutions.Geometry
