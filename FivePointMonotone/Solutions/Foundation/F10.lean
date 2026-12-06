import FivePointMonotone.Solutions.Foundation.F9

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation Set Filter
open scoped Topology ContDiff

noncomputable section

private def D (V : ℝ → ℝ) (n : ℕ) (x : ℝ) := (-1 : ℝ)^n * deriv^[n] V x

variable {V : ℝ → ℝ}

private lemma d_deriv (hv : PositiveHalfline V) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D V n) (-D V (n+1) x) x := by
  have h (k : ℕ) : ContDiffOn ℝ ∞ (deriv^[k] V) (Ioi 0) := by
    induction k with
    | zero => exact hv.1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp ih).2
  have hd := ((h n).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
  exact (hd.hasDerivAt.const_mul ((-1 : ℝ)^n)).congr_deriv
    (by simp [D, Function.iterate_succ_apply', pow_succ])

private lemma change_on (hv : PositiveHalfline V) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ Ioo a b, D V n a - D V n b = D V (n+1) x * (b-a) := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (D V n) (fun y => -D V (n+1) y) hab
    (fun y hy => (d_deriv hv n (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => d_deriv hv n (ha.trans hy.1))
  refine ⟨x,hx,?_⟩
  linarith only [(eq_div_iff (sub_pos.mpr hab).ne').mp h]

/-- Expand from any positive scale towards zero. -/
private lemma from_scale (hv : PositiveHalfline V) {b x : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    HasSum (fun n : ℕ => D V n b / (n.factorial : ℝ) * (b-x)^n) (V x) := by
  have hb := hx.trans_le hxb
  let u := fun t : ℝ => b - b*t
  have hu : MapsTo u physicalInterval (Ioi 0) := by
    intro t ht
    change 0 < b - b*t
    exact sub_pos.mpr (mul_lt_of_lt_one_right hb ht.2)
  have hi : MapsTo u interiorInterval (Ioi 0) := hu.mono_left Ioo_subset_Ico_self
  have hc : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hf : WeakAnalytic (V ∘ u) := by
    refine ⟨hv.1.continuousOn.comp hc.continuous.continuousOn hu,
      hv.1.comp hc.contDiffOn hi, ?_⟩
    intro n t ht
    change 0 ≤ deriv^[n] (fun z => V (b - b*z)) t
    rw [deriv_affine_pullback isOpen_Ioi hv.1 b n t (hi ht), ← neg_one_mul b,
      mul_comm (-1 : ℝ) b, mul_pow, mul_assoc]
    exact mul_nonneg (pow_nonneg hb.le _) (hv.2.1 n _ (hi ht))
  let t := (b-x)/b
  have he : b*t = b-x := mul_div_cancel₀ _ hb.ne'
  have h := f9.atCenter _ hf 0 t (by norm_num) (div_nonneg (sub_nonneg.mpr hxb) hb.le)
    ((div_lt_one hb).mpr (by linarith))
  rw [show (V ∘ u) t = V x by simp [u, he]] at h
  refine h.congr_fun fun n => ?_
  change _ = deriv^[n] (fun z => V (b - b*z)) 0 / (n.factorial : ℝ) * (t-0)^n
  rw [deriv_affine_pullback isOpen_Ioi hv.1 b n 0 (by simpa using hb),
    mul_zero, sub_zero, sub_zero, ← he, mul_pow, ← neg_one_mul b, mul_pow]
  unfold D
  ring

/-- A zero persists to the right, since every signed derivative is nonincreasing. -/
private lemma vanishes (hv : PositiveHalfline V) (n : ℕ) {s : ℝ}
    (hs : 0 < s) (hz : D V n s = 0) : ∀ x, s < x → D V n x = 0 := by
  intro x hx
  obtain ⟨y,hy,h⟩ := change_on hv n hs hx
  have hnn : 0 ≤ D V (n+1) y := hv.2.1 _ _ (hs.trans hy.1)
  have hx0 : 0 ≤ D V n x := hv.2.1 _ _ (hs.trans hx)
  linarith only [hx0, hz, h, mul_nonneg hnn (sub_nonneg.mpr hx.le)]

private lemma first_pos (hv : PositiveHalfline V) {s : ℝ} (hs : 0 < s) : 0 < D V 1 s := by
  refine lt_of_le_of_ne (hv.2.1 1 _ hs) ?_
  intro h
  have hz (n : ℕ) (x : ℝ) (hx : s < x) : D V (n+1) x = 0 := by
    induction n generalizing x with
    | zero => exact vanishes hv 1 hs h.symm x hx
    | succ n ih =>
      have he : D V (n+1) =ᶠ[𝓝 x] fun _ => 0 := (isOpen_Ioi.eventually_mem hx).mono ih
      have hd := (d_deriv hv (n+1) (hs.trans hx)).deriv
      rw [he.deriv_eq, deriv_const'] at hd
      exact neg_eq_zero.mp hd.symm
  obtain ⟨x,y,hx,hy,hxy⟩ := hv.2.2
  obtain ⟨b,hb⟩ := exists_gt (max s (max x y))
  have const (z : ℝ) (hp : 0 < z) (hle : z ≤ b) : V z = V b := by
    have hsum := from_scale hv hp hle
    have hzero : ∀ n : ℕ, n ≠ 0 → D V n b / (n.factorial : ℝ) * (b-z)^n = 0 := by
      rintro (_|n) hn
      · contradiction
      · rw [hz n b ((le_max_left _ _).trans_lt hb), zero_div, zero_mul]
    simpa [D] using hsum.unique (hasSum_single 0 hzero)
  have hmax := (le_max_right _ _).trans hb.le
  exact hxy ((const x hx ((le_max_left _ _).trans hmax)).trans
    (const y hy ((le_max_right _ _).trans hmax)).symm)

/-- If the next derivative vanishes on a ray, its predecessor is constant there.
A positive constant would make the derivative one order lower eventually negative. -/
private lemma strict (hv : PositiveHalfline V) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < D V (n+1) s := by
  induction n with
  | zero => exact first_pos hv hs
  | succ n ih =>
    refine lt_of_le_of_ne (hv.2.1 _ _ hs) ?_
    intro hz
    have hc (x : ℝ) (hx : s < x) : D V (n+1) x = D V (n+1) s := by
      obtain ⟨y,hy,h⟩ := change_on hv (n+1) hs hx
      rw [vanishes hv _ hs hz.symm y hy.1, zero_mul] at h
      exact (sub_eq_zero.mp h).symm
    have hnn : 0 ≤ D V n s := hv.2.1 n _ hs
    let b := s + (D V n s + 1) / D V (n+1) s
    have hsb : s < b := lt_add_of_pos_right _ (div_pos (by linarith) ih)
    obtain ⟨x,hx,h⟩ := change_on hv n hs hsb
    rw [hc x hx.1, show b - s = _ from add_sub_cancel_left _ _, mul_div_cancel₀ _ ih.ne'] at h
    have hb : 0 ≤ D V n b := hv.2.1 n _ (hs.trans hsb)
    linarith

theorem f10 : HalflineStrictTaylor where
  strictDerivatives V hv n s hn hs := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact strict hv k hs
  expansion V hv := by
    let c := fun n : ℕ => D V n 4 / (n.factorial : ℝ) * 2^n
    refine ⟨c, ⟨?_, fun n => mul_nonneg
      (div_nonneg (hv.2.1 n 4 (by norm_num)) (by positivity)) (by positivity)⟩, ?_⟩
    · rintro t ⟨hl,hu⟩
      have h := from_scale hv (b := 4) (x := 2-2*t) (by linarith) (by linarith)
      refine h.congr_fun fun n => ?_
      dsimp [c]
      rw [mul_assoc, ← mul_pow, show 4 - (2-2*t) = 2 * (1+t) by ring]
    · intro n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact mul_pos (div_pos (strict hv k (by norm_num)) (by positivity)) (by positivity)

end
end FivePointMonotone.Solutions.Foundation
