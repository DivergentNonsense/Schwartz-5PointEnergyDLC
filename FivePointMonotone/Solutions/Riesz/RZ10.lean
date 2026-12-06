import FivePointMonotone.TaskStatements.Riesz
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone.Riesz
open Set
open scoped Topology

noncomputable section

/-! The bases `1 + t`, `2 (1 - t²)` and `1 - x y` stay positive on open neighbourhoods
of the closed depth square, so every derivative below is an ordinary real-power
derivative on a positive base. -/

private theorem depthCurvature_pos (q t : ℝ) (hq : 0 < q) (h1 : 0 < 1 + t)
    (h2 : 0 < 1 - t ^ 2) : 0 < depthCurvature q t := by
  show 0 < q * (1 + t) ^ (-q - 1) +
    2 * (2 * (1 - t ^ 2)) ^ (-q) * (1 + 2 * q * t ^ 2 / (1 - t ^ 2))
  have a := Real.rpow_pos_of_pos h1 (-q - 1)
  have b := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 * (1 - t ^ 2)) (-q)
  have c : 0 ≤ 2 * q * t ^ 2 / (1 - t ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hq.le) (sq_nonneg t)) h2.le
  have d : 0 < 2 * (2 * (1 - t ^ 2)) ^ (-q) * (1 + 2 * q * t ^ 2 / (1 - t ^ 2)) :=
    mul_pos (mul_pos two_pos b) (by linarith)
  linarith [mul_pos hq a]

/-- `A_p' = -2p u_{p+1}` for the latitude term. -/
private theorem hasDerivAt_latitudeTerm (p t : ℝ) (h1 : 0 < 1 + t) (h2 : 0 < 1 - t ^ 2) :
    HasDerivAt (latitudeTerm p) (-(2 * p) * depthForce (p + 1) t) t := by
  have hA : HasDerivAt (fun s : ℝ => (1 + s) ^ (-p)) (1 * (-p) * (1 + t) ^ (-p - 1)) t :=
    ((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl h1.ne')
  have hB0 : HasDerivAt (fun s : ℝ => 2 * (1 - s ^ 2)) (-(4 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_sub 1).const_mul 2
    convert this using 1
    norm_num
    ring
  have hB : HasDerivAt (fun s : ℝ => (2 * (1 - s ^ 2)) ^ (-p))
      (-(4 * t) * (-p) * (2 * (1 - t ^ 2)) ^ (-p - 1)) t :=
    hB0.rpow_const (Or.inl (by positivity))
  have h := (hA.const_mul 2).add hB
  show HasDerivAt (fun s : ℝ => 2 * (1 + s) ^ (-p) + (2 * (1 - s ^ 2)) ^ (-p)) _ t
  convert h using 1
  show -(2 * p) * ((1 + t) ^ (-(p + 1)) - 2 * t * (2 * (1 - t ^ 2)) ^ (-(p + 1))) = _
  rw [show -(p + 1) = -p - 1 by ring]
  ring

/-- `u_q' = -h_q` for the depth force. -/
private theorem hasDerivAt_depthForce (q t : ℝ) (h1 : 0 < 1 + t) (h2 : 0 < 1 - t ^ 2) :
    HasDerivAt (depthForce q) (-depthCurvature q t) t := by
  have hA : HasDerivAt (fun s : ℝ => (1 + s) ^ (-q)) (1 * (-q) * (1 + t) ^ (-q - 1)) t :=
    ((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl h1.ne')
  have hB0 : HasDerivAt (fun s : ℝ => 2 * (1 - s ^ 2)) (-(4 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_sub 1).const_mul 2
    convert this using 1
    norm_num
    ring
  have hb : (2 * (1 - t ^ 2)) ≠ 0 := by positivity
  have hB : HasDerivAt (fun s : ℝ => (2 * (1 - s ^ 2)) ^ (-q))
      (-(4 * t) * (-q) * (2 * (1 - t ^ 2)) ^ (-q - 1)) t :=
    hB0.rpow_const (Or.inl hb)
  have hC : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
  have h := hA.sub (hC.mul hB)
  show HasDerivAt (fun s : ℝ => (1 + s) ^ (-q) - 2 * s * (2 * (1 - s ^ 2)) ^ (-q)) _ t
  convert h using 1
  show -(q * (1 + t) ^ (-q - 1) +
    2 * (2 * (1 - t ^ 2)) ^ (-q) * (1 + 2 * q * t ^ 2 / (1 - t ^ 2))) = _
  rw [Real.rpow_sub_one hb]
  have h2' : 1 - t ^ 2 ≠ 0 := h2.ne'
  field_simp
  ring

private theorem hasDerivAt_planar_left (p x y : ℝ) (hx1 : 0 < 1 + x) (hx2 : 0 < 1 - x ^ 2)
    (hxy : 0 < 1 - x * y) :
    HasDerivAt (fun t => planarEnergy p t y)
      (2 * p * (2 * y * Real.rpow (1 - x * y) (-(p + 1)) - depthForce (p + 1) x)) x := by
  have hL := hasDerivAt_latitudeTerm p x hx1 hx2
  have hK0 : HasDerivAt (fun t : ℝ => 1 - t * y) (-y) x := by
    have := ((hasDerivAt_id' x).mul_const y).const_sub 1
    convert this using 1
    ring
  have hK : HasDerivAt (fun t : ℝ => 4 * (1 - t * y) ^ (-p))
      (4 * (-y * (-p) * (1 - x * y) ^ (-p - 1))) x :=
    (hK0.rpow_const (Or.inl hxy.ne')).const_mul 4
  have h := (hL.add_const (latitudeTerm p y)).add hK
  show HasDerivAt (fun t : ℝ => latitudeTerm p t + latitudeTerm p y + 4 * (1 - t * y) ^ (-p))
    _ x
  convert h using 1
  show 2 * p * (2 * y * (1 - x * y) ^ (-(p + 1)) - depthForce (p + 1) x) = _
  rw [show -(p + 1) = -p - 1 by ring]
  ring

private theorem hasDerivAt_planar_right (p x y : ℝ) (hy1 : 0 < 1 + y) (hy2 : 0 < 1 - y ^ 2)
    (hxy : 0 < 1 - x * y) :
    HasDerivAt (fun t => planarEnergy p x t)
      (2 * p * (2 * x * Real.rpow (1 - x * y) (-(p + 1)) - depthForce (p + 1) y)) y := by
  have hL := hasDerivAt_latitudeTerm p y hy1 hy2
  have hK0 : HasDerivAt (fun t : ℝ => 1 - x * t) (-x) y := by
    have := ((hasDerivAt_id' y).const_mul x).const_sub 1
    convert this using 1
    ring
  have hK : HasDerivAt (fun t : ℝ => 4 * (1 - x * t) ^ (-p))
      (4 * (-x * (-p) * (1 - x * y) ^ (-p - 1))) y :=
    (hK0.rpow_const (Or.inl hxy.ne')).const_mul 4
  have h := (hL.const_add (latitudeTerm p x)).add hK
  show HasDerivAt (fun t : ℝ => latitudeTerm p x + latitudeTerm p t + 4 * (1 - x * t) ^ (-p))
    _ y
  convert h using 1
  show 2 * p * (2 * x * (1 - x * y) ^ (-(p + 1)) - depthForce (p + 1) y) = _
  rw [show -(p + 1) = -p - 1 by ring]
  ring

/-- The slope of `h ↦ P_p(x + h, y + h)`, valid while all bases are positive. -/
private def diagonalSlope (p x y h : ℝ) : ℝ :=
  -(2 * p) * depthForce (p + 1) (x + h) + -(2 * p) * depthForce (p + 1) (y + h) +
    4 * p * (x + y + 2 * h) * (1 - (x + h) * (y + h)) ^ (-(p + 1))

private theorem hasDerivAt_diagonal (p x y h : ℝ) (hx1 : 0 < 1 + (x + h))
    (hx2 : 0 < 1 - (x + h) ^ 2) (hy1 : 0 < 1 + (y + h)) (hy2 : 0 < 1 - (y + h) ^ 2)
    (hxy : 0 < 1 - (x + h) * (y + h)) :
    HasDerivAt (fun s => planarEnergy p (x + s) (y + s)) (diagonalSlope p x y h) h := by
  have hLx := HasDerivAt.comp_const_add x h (hasDerivAt_latitudeTerm p (x + h) hx1 hx2)
  have hLy := HasDerivAt.comp_const_add y h (hasDerivAt_latitudeTerm p (y + h) hy1 hy2)
  have hK0 : HasDerivAt (fun s : ℝ => 1 - (x + s) * (y + s)) (-(x + y + 2 * h)) h := by
    have := (((hasDerivAt_id' h).const_add x).mul ((hasDerivAt_id' h).const_add y)).const_sub 1
    convert this using 1
    ring
  have hK : HasDerivAt (fun s : ℝ => 4 * (1 - (x + s) * (y + s)) ^ (-p))
      (4 * (-(x + y + 2 * h) * (-p) * (1 - (x + h) * (y + h)) ^ (-p - 1))) h :=
    (hK0.rpow_const (Or.inl hxy.ne')).const_mul 4
  have H := (hLx.add hLy).add hK
  show HasDerivAt (fun s : ℝ => latitudeTerm p (x + s) + latitudeTerm p (y + s) +
    4 * (1 - (x + s) * (y + s)) ^ (-p)) _ h
  convert H using 1
  rw [diagonalSlope, show -(p + 1) = -p - 1 by ring]
  ring

private theorem hasDerivAt_diagonalSlope (p x y : ℝ) (hx1 : 0 < 1 + x) (hx2 : 0 < 1 - x ^ 2)
    (hy1 : 0 < 1 + y) (hy2 : 0 < 1 - y ^ 2) (hxy : 0 < 1 - x * y) :
    HasDerivAt (diagonalSlope p x y)
      (2 * p * depthCurvature (p + 1) x + 2 * p * depthCurvature (p + 1) y +
        8 * p * (1 - x * y) ^ (-(p + 1)) +
        4 * p * (p + 1) * (x + y) ^ 2 * (1 - x * y) ^ (-(p + 1) - 1)) 0 := by
  have hu : HasDerivAt (fun h => depthForce (p + 1) (x + h)) (-depthCurvature (p + 1) x) 0 :=
    HasDerivAt.comp_const_add x 0 (by rw [add_zero]; exact hasDerivAt_depthForce _ x hx1 hx2)
  have hv : HasDerivAt (fun h => depthForce (p + 1) (y + h)) (-depthCurvature (p + 1) y) 0 :=
    HasDerivAt.comp_const_add y 0 (by rw [add_zero]; exact hasDerivAt_depthForce _ y hy1 hy2)
  have hc : HasDerivAt (fun h : ℝ => 4 * p * (x + y + 2 * h)) (4 * p * 2) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (x + y)).const_mul (4 * p)
    convert this using 1
    ring
  have hd0 : HasDerivAt (fun h : ℝ => 1 - (x + h) * (y + h)) (-(x + y)) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_add x).mul
      ((hasDerivAt_id' (0 : ℝ)).const_add y)).const_sub 1
    convert this using 1
    ring
  have hd : HasDerivAt (fun h : ℝ => (1 - (x + h) * (y + h)) ^ (-(p + 1)))
      (-(x + y) * (-(p + 1)) * (1 - (x + 0) * (y + 0)) ^ (-(p + 1) - 1)) 0 :=
    hd0.rpow_const (Or.inl (by simpa using hxy.ne'))
  have H := ((hu.const_mul (-(2 * p))).add (hv.const_mul (-(2 * p)))).add (hc.mul hd)
  show HasDerivAt (fun h : ℝ => -(2 * p) * depthForce (p + 1) (x + h) +
    -(2 * p) * depthForce (p + 1) (y + h) +
    4 * p * (x + y + 2 * h) * (1 - (x + h) * (y + h)) ^ (-(p + 1))) _ 0
  convert H using 1
  simp only [add_zero, mul_zero]
  ring

/-- R03: the fixed-difference second derivative is at least `8p`. -/
private theorem diagonal_second_derivative (p x y : ℝ) (hp : 0 < p) (hD : DepthDomain x y) :
    8 * p ≤ deriv (deriv (fun h => planarEnergy p (x + h) (y + h))) 0 := by
  obtain ⟨hx0, hxy, hy⟩ := hD
  have hU : Ioo (-1 / 4 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hEq : deriv (fun h => planarEnergy p (x + h) (y + h)) =ᶠ[𝓝 0] diagonalSlope p x y := by
    filter_upwards [hU] with h hh
    obtain ⟨hl, hr⟩ := hh
    have a1 : 0 < 1 + (x + h) := by linarith
    have a2 : 0 < 1 - (x + h) ^ 2 := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (x + h)) a1]
    have b1 : 0 < 1 + (y + h) := by linarith
    have b2 : 0 < 1 - (y + h) ^ 2 := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (y + h)) b1]
    have c : 0 < 1 - (x + h) * (y + h) := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 3 / 4 - (x + h))
          (by linarith : (0 : ℝ) < 3 / 4 + (y + h)),
        mul_pos (by linarith : (0 : ℝ) < 3 / 4 + (x + h))
          (by linarith : (0 : ℝ) < 3 / 4 - (y + h))]
    exact (hasDerivAt_diagonal p x y h a1 a2 b1 b2 c).deriv
  have hx1 : 0 < 1 + x := by linarith
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hy1 : 0 < 1 + y := by linarith
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith
  have hk0 : 0 ≤ x * y := mul_nonneg hx0 (by linarith)
  have hk : 0 < 1 - x * y := by nlinarith
  rw [hEq.deriv_eq, (hasDerivAt_diagonalSlope p x y hx1 hx2 hy1 hy2 hk).deriv]
  have hW : 1 ≤ (1 - x * y) ^ (-(p + 1)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hk (by linarith) (by linarith)
  have hW' : 0 < (1 - x * y) ^ (-(p + 1) - 1) := Real.rpow_pos_of_pos hk _
  have h1 := mul_pos hp (depthCurvature_pos (p + 1) x (by linarith) hx1 hx2)
  have h2 := mul_pos hp (depthCurvature_pos (p + 1) y (by linarith) hy1 hy2)
  have h3 : 0 ≤ p * ((1 - x * y) ^ (-(p + 1)) - 1) := mul_nonneg hp.le (by linarith)
  have h4 : 0 ≤ p * (p + 1) * (x + y) ^ 2 * (1 - x * y) ^ (-(p + 1) - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp.le (by linarith)) (sq_nonneg _)) hW'.le
  linarith

/-- RZ-10. Partial derivatives of the two-depth energy, the derivative and positivity
of the depth curvature, and the fixed-difference convexity bound `P_mm ≥ 8p`. -/
theorem rz10 : DepthDifferentialBounds := by
  refine ⟨?_, ?_, ?_⟩
  · intro p x y _ hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    have hxy : 0 < 1 - x * y := by nlinarith
    exact ⟨hasDerivAt_planar_left p x y (by linarith) (by nlinarith) hxy,
      hasDerivAt_planar_right p x y (by linarith) (by nlinarith) hxy⟩
  · intro p x hp hx
    obtain ⟨hx0, hx1⟩ := hx
    exact ⟨hasDerivAt_depthForce (p + 1) x (by linarith) (by nlinarith),
      depthCurvature_pos (p + 1) x (by linarith) (by linarith) (by nlinarith)⟩
  · intro p x y hp hD
    exact diagonal_second_derivative p x y hp hD

end

end FivePointMonotone.Solutions.Riesz
