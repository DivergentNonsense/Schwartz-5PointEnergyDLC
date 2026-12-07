import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F2
import FivePointMonotone.Solutions.Geometry.G8
import FivePointMonotone.Solutions.Geometry.G14
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone FivePointMonotone.Foundation FivePointMonotone.Geometry
open scoped BigOperators Matrix

noncomputable section

private lemma dot_expand (x y : Point) : dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dot, Fin.sum_univ_three]

private lemma dot_symm (x y : Point) : dot x y = dot y x := by
  simp only [dot_expand]; ring

private lemma dot_self_nonneg (x : Point) : 0 ≤ dot x x := by
  simp only [dot_expand]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma dot_self_pos {x : Point} (hx : x ≠ 0) : 0 < dot x x := by
  rcases (dot_self_nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hx
    simp only [dot_expand] at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2

private def crossVec (x y : Point) : Point :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private lemma dot_cross_left (x y : Point) : dot (crossVec x y) x = 0 := by
  simp [crossVec, dot_expand]; ring

private lemma dot_cross_right (x y : Point) : dot (crossVec x y) y = 0 := by
  simp [crossVec, dot_expand]; ring

private lemma dot_cross_self (x y : Point) :
    dot (crossVec x y) (crossVec x y) = dot x x * dot y y - (dot x y) ^ 2 := by
  simp [crossVec, dot_expand]; ring

private lemma tripleDet_eq_cross (X : Config) (i j k : Vertex) :
    tripleDet X i j k = dot (crossVec (X i) (X j)) (X k) := by
  change Matrix.det (Matrix.of fun p q => ![X i, X j, X k] q p) = _
  rw [Matrix.det_fin_three]
  simp [crossVec, dot_expand]
  ring

private lemma dot_add_smul_orth {w m n : Point} (s : ℝ) (hw : dot n w = 0) :
    dot w (m + s • n) = dot m w := by
  simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw ⊢
  linear_combination s * hw

private lemma dot_mirror_pair_eq {n m : Point} {s : ℝ}
    (hn : dot n n = 1) (_hnm : dot n m = 0) (hs : s ^ 2 = 1 - dot m m) :
    dot (m + s • n) (m - s • n) = 2 * dot m m - 1 := by
  simp only [dot_expand, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn hs ⊢
  linear_combination -s ^ 2 * hn - hs

private lemma ortho_decomp (n b v : Point) :
    (dot n n * dot b b - (dot n b) ^ 2) • v =
      (dot b b * dot n v - dot n b * dot b v) • n +
        (dot n n * dot b v - dot n b * dot n v) • b +
        dot (crossVec n b) v • crossVec n b := by
  funext k
  simp only [dot_expand, crossVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> dsimp <;> ring

private lemma pairs_eq_ten : pairs =
    {((0 : Fin 5), (1 : Fin 5)), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
      (3, 4)} := by
  decide

private lemma energy_expand_ten (f : ℝ → ℝ) (X : Config) :
    energy f X =
      (f (dot (X 1) (X 2)) + f (dot (X 2) (X 0)) + f (dot (X 0) (X 1))) +
        ((f (dot (X 0) (X 3)) + f (dot (X 0) (X 4))) +
         (f (dot (X 1) (X 3)) + f (dot (X 1) (X 4))) +
         (f (dot (X 2) (X 3)) + f (dot (X 2) (X 4)))) +
        f (dot (X 3) (X 4)) := by
  rw [energy, pairs_eq_ten]
  simp [ip, dot_symm (X 0) (X 2)]
  ring

private lemma mirrorConfig_mirrorSymmetric (u : Triple) {n m : Point}
    (hu : UnitPlaneTriple u n) (hm : m ∈ mirrorDisk n) :
    MirrorSymmetric (mirrorConfig u n m) := by
  obtain ⟨hn, -, hunit⟩ := hu
  obtain ⟨hnm, hmm⟩ := hm
  let s := Real.sqrt (1 - dot m m)
  refine ⟨n, Equiv.swap (3 : Vertex) 4, hn, fun i => ?_⟩
  fin_cases i
  · have h0 := (hunit 0).2
    have hs0 : Equiv.swap (3 : Vertex) 4 0 = 0 := by decide
    simp [mirrorConfig, reflect, h0, hs0]
  · have h1 := (hunit 1).2
    have hs1 : Equiv.swap (3 : Vertex) 4 1 = 1 := by decide
    simp [mirrorConfig, reflect, h1, hs1]
  · have h2 := (hunit 2).2
    have hs2 : Equiv.swap (3 : Vertex) 4 2 = 2 := by decide
    simp [mirrorConfig, reflect, h2, hs2]
  · have hdot : dot n (m + s • n) = s := by
      simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn hnm ⊢
      linear_combination hnm + s * hn
    have hv : m + s • n - (2 * s) • n = m - s • n := by
      funext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa [mirrorConfig, reflect, s, hdot] using hv
  · have hdot : dot n (m - s • n) = -s := by
      simp only [dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn hnm ⊢
      linear_combination hnm - s * hn
    have hv : m - s • n - (2 * -s) • n = m + s • n := by
      funext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa [mirrorConfig, reflect, s, hdot] using hv

private lemma mono_le_and_eq {f : ℝ → ℝ} (hmono : StrictMonoOn f physicalInterval)
    {x y : ℝ} (hx : x ∈ physicalInterval) (hy : y ∈ physicalInterval) (hle : x ≤ y) :
    f x ≤ f y ∧ (f x = f y → x = y) := by
  refine ⟨?_, ?_⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hmono hx hy hlt).le
  · intro heq
    rcases hle.eq_or_lt with rfl | hlt
    · rfl
    · exact absurd heq (hmono hx hy hlt).ne

private lemma midpoint_convex_le {f : ℝ → ℝ} (hconv : StrictConvexOn ℝ physicalInterval f)
    {x y : ℝ} (hx : x ∈ physicalInterval) (hy : y ∈ physicalInterval) :
    (x + y) / 2 ∈ physicalInterval ∧
      2 * f ((x + y) / 2) ≤ f x + f y ∧
      (2 * f ((x + y) / 2) = f x + f y → x = y) := by
  have hmid_eq : (x + y) / 2 = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    simp only [smul_eq_mul]; ring
  have hmid : (x + y) / 2 ∈ physicalInterval := by
    rw [hmid_eq]
    exact hconv.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have harg : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  refine ⟨hmid, ?_, ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      have : (x + x) / 2 = x := by ring
      rw [this]; linarith
    · have hlt := @hconv.2 _ hx _ hy hxy (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [smul_eq_mul, harg] at hlt
      linarith
  · intro heq
    by_contra hxy
    have hlt := @hconv.2 _ hx _ hy hxy (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, harg] at hlt
    linarith

/-- Three distinct unit vectors orthogonal to `n` cannot all be orthogonal to a nonzero vector `b ⊥ n`. -/
private lemma perp_zero_of_three_unit {n b u0 u1 u2 : Point}
    (hn : dot n n = 1) (hnb : dot n b = 0)
    (hu0 : dot u0 u0 = 1) (hu1 : dot u1 u1 = 1) (hu2 : dot u2 u2 = 1)
    (hn0 : dot n u0 = 0) (hn1 : dot n u1 = 0) (hn2 : dot n u2 = 0)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2)
    (hb0 : dot b u0 = 0) (hb1 : dot b u1 = 0) (hb2 : dot b u2 = 0) :
    b = 0 := by
  by_contra hbne
  have hbb_pos : 0 < dot b b := dot_self_pos hbne
  let w := crossVec n b
  have hww : dot w w = dot b b := by
    change dot (crossVec n b) (crossVec n b) = dot b b
    rw [dot_cross_self, hn, hnb]; ring
  have hcol : ∀ v : Point, dot n v = 0 → dot b v = 0 → dot b b • v = dot w v • w := by
    intro v hnv hbv
    have hdec := ortho_decomp n b v
    rw [hn, hnb, hnv, hbv] at hdec
    simpa [w] using hdec
  have hc0 := hcol u0 hn0 hb0
  have hc1 := hcol u1 hn1 hb1
  have hc2 := hcol u2 hn2 hb2
  have hsq : ∀ v : Point, dot v v = 1 → dot b b • v = dot w v • w → (dot w v) ^ 2 = dot b b := by
    intro v hvv hcv
    have hd : dot (dot b b • v) (dot b b • v) = dot (dot w v • w) (dot w v • w) := by rw [hcv]
    have hl : dot (dot b b • v) (dot b b • v) = (dot b b) ^ 2 * dot v v := by
      simp only [dot_expand, Pi.smul_apply, smul_eq_mul]; ring
    have hr : dot (dot w v • w) (dot w v • w) = (dot w v) ^ 2 * dot w w := by
      simp only [dot_expand, Pi.smul_apply, smul_eq_mul]; ring
    rw [hl, hr, hvv, hww, mul_one] at hd
    nlinarith [hbb_pos]
  have hs0 := hsq u0 hu0 hc0
  have hs1 := hsq u1 hu1 hc1
  have hs2 := hsq u2 hu2 hc2
  have eq_of_w : ∀ v1 v2 : Point, dot b b • v1 = dot w v1 • w →
      dot b b • v2 = dot w v2 • w → dot w v1 = dot w v2 → v1 = v2 := by
    intro v1 v2 he1 he2 hweq
    have hsm : dot b b • v1 = dot b b • v2 := by rw [he1, hweq, ← he2]
    funext k
    have hk := congrArg (fun p : Point => p k) hsm
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    exact mul_left_cancel₀ hbb_pos.ne' hk
  have htrich : dot w u0 = dot w u1 ∨ dot w u0 = dot w u2 ∨ dot w u1 = dot w u2 := by
    have hp01 : (dot w u0 - dot w u1) * (dot w u0 + dot w u1) = 0 := by linarith
    have hp02 : (dot w u0 - dot w u2) * (dot w u0 + dot w u2) = 0 := by linarith
    rcases mul_eq_zero.mp hp01 with h1 | h1
    · exact Or.inl (sub_eq_zero.mp h1)
    · rcases mul_eq_zero.mp hp02 with h2 | h2
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (by linarith))
  rcases htrich with hw | hw | hw
  · exact h01 (eq_of_w u0 u1 hc0 hc1 hw)
  · exact h02 (eq_of_w u0 u2 hc0 hc2 hw)
  · exact h12 (eq_of_w u1 u2 hc1 hc2 hw)

set_option maxHeartbeats 800000 in
private lemma reflectionComparison_id (f : ℝ → ℝ) (X : Config) (n : Point) (h : ℝ)
    (hf : StrictAnalytic f) (hX : Valid X) (hn : dot n n = 1)
    (h0 : dot n (X 0) = h) (h1 : dot n (X 1) = h) (h2 : dot n (X 2) = h)
    (hhz : 0 ≤ h * dot n (X 3 + X 4)) :
    ∃ Y, Valid Y ∧ MirrorSymmetric Y ∧ energy f Y ≤ energy f X ∧
      (energy f Y = energy f X → MirrorSymmetric X) := by
  obtain ⟨-, -, hmono, hconv, -⟩ := hf
  let a : Triple := ![X 0, X 1, X 2]
  have ha_dot : ∀ i : Fin 3, dot n (a i) = h := by
    intro i; fin_cases i <;> assumption
  have ha_unit : ∀ i : Fin 3, dot (a i) (a i) = 1 := by
    intro i; fin_cases i <;> exact hX.1 _
  let p : Fin 3 → Point := fun i => a i - h • n
  have hp_norm : ∀ i : Fin 3, dot (p i) (p i) = 1 - h ^ 2 := by
    intro i
    have hai := ha_unit i
    have hni := ha_dot i
    simp only [p, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hai hni hn ⊢
    linear_combination hai - 2 * h * hni + h ^ 2 * hn
  have hp_orth : ∀ i : Fin 3, dot n (p i) = 0 := by
    intro i
    have hni := ha_dot i
    simp only [p, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hni hn ⊢
    linear_combination hni - h * hn
  have h1mh2_pos : 0 < 1 - h ^ 2 := by
    have hnn : 0 ≤ 1 - h ^ 2 := by rw [← hp_norm 0]; exact dot_self_nonneg (p 0)
    rcases hnn.lt_or_eq with hpos | heq0
    · exact hpos
    · exfalso
      have hp0_zero : p 0 = 0 := by
        by_contra hne
        have := dot_self_pos hne
        linarith [hp_norm 0]
      have hp1_zero : p 1 = 0 := by
        by_contra hne
        have := dot_self_pos hne
        linarith [hp_norm 1]
      have hx01 : X 0 = X 1 := by
        have e0 : a 0 = h • n := sub_eq_zero.mp hp0_zero
        have e1 : a 1 = h • n := sub_eq_zero.mp hp1_zero
        exact e0.trans e1.symm
      exact absurd (hX.2 hx01) (by decide)
  let r := Real.sqrt (1 - h ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1mh2_pos
  have hr_sq : r ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1mh2_pos.le
  let u : Triple := fun i => r⁻¹ • p i
  have hu : UnitPlaneTriple u n := by
    refine ⟨hn, ?_, fun i => ⟨?_, ?_⟩⟩
    · intro i j hij
      have hpij : p i = p j := by
        funext k
        have hk := congrArg (fun q : Point => q k) hij
        simp only [u, Pi.smul_apply, smul_eq_mul] at hk
        exact mul_left_cancel₀ (inv_ne_zero hr_pos.ne') hk
      have haij : a i = a j := by
        funext k
        have hk := congrArg (fun q : Point => q k) hpij
        simp only [p, Pi.sub_apply] at hk
        linarith
      fin_cases i <;> fin_cases j <;> simp [a] at haij ⊢
      all_goals exact absurd (hX.2 haij) (by decide)
    · have hpn := hp_norm i
      have hcalc : dot (u i) (u i) = (r ^ 2)⁻¹ * dot (p i) (p i) := by
        simp only [u, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hpn, hr_sq, inv_mul_cancel₀ h1mh2_pos.ne']
    · have hpo := hp_orth i
      have hcalc : dot n (u i) = r⁻¹ * dot n (p i) := by
        simp only [u, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hpo, mul_zero]
  let z : Point := (1 / 2 : ℝ) • (X 3 + X 4)
  let c : ℝ := dot n z
  have hhc : 0 ≤ h * c := by
    have h2c : dot n (X 3 + X 4) = 2 * c := by
      change dot n (X 3 + X 4) = 2 * dot n ((1 / 2 : ℝ) • (X 3 + X 4))
      simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2c] at hhz
    linarith
  let zpar : Point := z - c • n
  have hnz : dot n z = c := rfl
  have hzpar_orth : dot n zpar = 0 := by
    simp only [zpar, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn hnz ⊢
    linear_combination hnz - c * hn
  have hz_decomp : dot z z = c ^ 2 + dot zpar zpar := by
    simp only [zpar, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn hnz ⊢
    linear_combination 2 * c * hnz - c ^ 2 * hn
  have hz_lt_one : dot z z < 1 := by
    have hdiff_ne : X 3 - X 4 ≠ 0 := sub_ne_zero.mpr (fun heq => absurd (hX.2 heq) (by decide))
    have hdiff_pos : 0 < dot (X 3 - X 4) (X 3 - X 4) := dot_self_pos hdiff_ne
    have h3 := hX.1 3
    have h4 := hX.1 4
    have hpara : 4 * dot z z + dot (X 3 - X 4) (X 3 - X 4) = 2 * dot (X 3) (X 3) + 2 * dot (X 4) (X 4) := by
      simp only [z, dot_expand, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    linarith
  let m : Point := r • zpar
  have hmm_eq : dot m m = (1 - h ^ 2) * dot zpar zpar := by
    have hcalc : dot m m = r ^ 2 * dot zpar zpar := by
      simp only [m, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcalc, hr_sq]
  have hm_disk : m ∈ mirrorDisk n := by
    refine ⟨?_, ?_⟩
    · have hcalc : dot n m = r * dot n zpar := by
        simp only [m, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hzpar_orth, mul_zero]
    · have hzpar_nn : 0 ≤ dot zpar zpar := dot_self_nonneg zpar
      nlinarith [sq_nonneg h, sq_nonneg c, hmm_eq, hz_decomp, hz_lt_one]
  let Y := mirrorConfig u n m
  obtain ⟨hYvalid, hYenergy⟩ := g14.energyFormula f u n m hu hm_disk
  have hYmir : MirrorSymmetric Y := mirrorConfig_mirrorSymmetric u hu hm_disk
  -- Inner-edge comparison helper
  have inner_rel : ∀ i j : Fin 3, dot (a i) (a j) = dot (u i) (u j) + h ^ 2 * (1 - dot (u i) (u j)) := by
    intro i j
    have hpij : dot (p i) (p j) = r ^ 2 * dot (u i) (u j) := by
      have : p i = r • u i := by
        funext k; simp only [u, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr_pos.ne']
      have hj : p j = r • u j := by
        funext k; simp only [u, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr_pos.ne']
      rw [this, hj]
      simp only [dot_expand, Pi.smul_apply, smul_eq_mul]; ring
    have haij : dot (a i) (a j) = dot (p i) (p j) + h ^ 2 := by
      have hi := hp_orth i
      have hj := hp_orth j
      have : a i = p i + h • n := by simp [p]
      have hj' : a j = p j + h • n := by simp [p]
      rw [this, hj']
      simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hj hn ⊢
      linear_combination h * hi + h * hj + h ^ 2 * hn
    rw [haij, hpij, hr_sq]
    ring
  have hu12_mem : dot (u 1) (u 2) ∈ physicalInterval := by
    simpa [Y, mirrorConfig, ip] using Foundation.f1.bounds Y hYvalid 1 2 (by decide)
  have hu20_mem : dot (u 2) (u 0) ∈ physicalInterval := by
    simpa [Y, mirrorConfig, ip] using Foundation.f1.bounds Y hYvalid 2 0 (by decide)
  have hu01_mem : dot (u 0) (u 1) ∈ physicalInterval := by
    simpa [Y, mirrorConfig, ip] using Foundation.f1.bounds Y hYvalid 0 1 (by decide)
  have ha12_mem : dot (X 1) (X 2) ∈ physicalInterval :=
    Foundation.f1.bounds X hX 1 2 (by decide)
  have ha20_mem : dot (X 2) (X 0) ∈ physicalInterval :=
    Foundation.f1.bounds X hX 2 0 (by decide)
  have ha01_mem : dot (X 0) (X 1) ∈ physicalInterval :=
    Foundation.f1.bounds X hX 0 1 (by decide)
  have hin12 := mono_le_and_eq hmono hu12_mem ha12_mem (by
    have hlt1 : dot (u 1) (u 2) < 1 := hu12_mem.2
    have hrel := inner_rel 1 2
    dsimp [a] at hrel
    nlinarith [sq_nonneg h])
  have hin20 := mono_le_and_eq hmono hu20_mem ha20_mem (by
    have hlt1 : dot (u 2) (u 0) < 1 := hu20_mem.2
    have hrel := inner_rel 2 0
    dsimp [a] at hrel
    nlinarith [sq_nonneg h])
  have hin01 := mono_le_and_eq hmono hu01_mem ha01_mem (by
    have hlt1 : dot (u 0) (u 1) < 1 := hu01_mem.2
    have hrel := inner_rel 0 1
    dsimp [a] at hrel
    nlinarith [sq_nonneg h])
  -- Cross-edge comparison for each i : Fin 3
  have cross_rel : ∀ i : Fin 3, (dot (a i) (X 3) + dot (a i) (X 4)) / 2 = dot m (u i) + h * c := by
    intro i
    have hmid : (dot (a i) (X 3) + dot (a i) (X 4)) / 2 = dot (a i) z := by
      simp only [z, dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmu : dot m (u i) = dot zpar (p i) := by
      simp only [m, u, dot_expand, Pi.smul_apply, smul_eq_mul]
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
      linear_combination (zpar 0 * p i 0 + zpar 1 * p i 1 + zpar 2 * p i 2) * hrr
    have haz : dot (a i) z = dot zpar (p i) + h * c := by
      have hpi := hp_orth i
      have hzp := hzpar_orth
      have hai : a i = p i + h • n := by simp [p]
      have hzi : z = zpar + c • n := by simp [zpar]
      rw [hai, hzi]
      simp only [dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpi hzp hn ⊢
      linear_combination c * hpi + h * hzp + h * c * hn
    rw [hmid, haz, ← hmu]
  have hmu_mem : ∀ i : Fin 3, dot m (u i) ∈ physicalInterval := by
    intro i
    fin_cases i
    · change dot m (u 0) ∈ physicalInterval
      rw [← dot_add_smul_orth (Real.sqrt (1 - dot m m)) (hu.2.2 0).2]
      simpa [Y, mirrorConfig, ip] using Foundation.f1.bounds Y hYvalid 0 3 (by decide)
    · change dot m (u 1) ∈ physicalInterval
      rw [← dot_add_smul_orth (Real.sqrt (1 - dot m m)) (hu.2.2 1).2]
      simpa [Y, mirrorConfig, ip] using Foundation.f1.bounds Y hYvalid 1 3 (by decide)
    · change dot m (u 2) ∈ physicalInterval
      rw [← dot_add_smul_orth (Real.sqrt (1 - dot m m)) (hu.2.2 2).2]
      simpa [Y, mirrorConfig, ip] using Foundation.f1.bounds Y hYvalid 2 3 (by decide)
  have hc0_jensen := midpoint_convex_le hconv
    (Foundation.f1.bounds X hX 0 3 (by decide)) (Foundation.f1.bounds X hX 0 4 (by decide))
  have hc1_jensen := midpoint_convex_le hconv
    (Foundation.f1.bounds X hX 1 3 (by decide)) (Foundation.f1.bounds X hX 1 4 (by decide))
  have hc2_jensen := midpoint_convex_le hconv
    (Foundation.f1.bounds X hX 2 3 (by decide)) (Foundation.f1.bounds X hX 2 4 (by decide))
  have hc0_mono := mono_le_and_eq hmono (hmu_mem 0) hc0_jensen.1 (by
    change dot m (u 0) ≤ (dot (X 0) (X 3) + dot (X 0) (X 4)) / 2
    have hr0 := cross_rel 0; dsimp [a] at hr0; linarith)
  have hc1_mono := mono_le_and_eq hmono (hmu_mem 1) hc1_jensen.1 (by
    change dot m (u 1) ≤ (dot (X 1) (X 3) + dot (X 1) (X 4)) / 2
    have hr1 := cross_rel 1; dsimp [a] at hr1; linarith)
  have hc2_mono := mono_le_and_eq hmono (hmu_mem 2) hc2_jensen.1 (by
    change dot m (u 2) ≤ (dot (X 2) (X 3) + dot (X 2) (X 4)) / 2
    have hr2 := cross_rel 2; dsimp [a] at hr2; linarith)
  -- Last edge (3, 4) comparison
  have hlast_Y_mem : 2 * dot m m - 1 ∈ physicalInterval := by
    have hsq : Real.sqrt (1 - dot m m) ^ 2 = 1 - dot m m :=
      Real.sq_sqrt (by linarith [hm_disk.2])
    have hp3 : dot (Y 3) (Y 4) = 2 * dot m m - 1 :=
      dot_mirror_pair_eq hn hm_disk.1 hsq
    have hb := Foundation.f1.bounds Y hYvalid 3 4 (by decide)
    simpa [ip, hp3] using hb
  have hlast_X_mem : dot (X 3) (X 4) ∈ physicalInterval :=
    Foundation.f1.bounds X hX 3 4 (by decide)
  have hlast_rel : dot (X 3) (X 4) = (2 * dot m m - 1) + 2 * (c ^ 2 + h ^ 2 * dot zpar zpar) := by
    have h3 := hX.1 3
    have h4 := hX.1 4
    have hzz : 2 * dot z z - 1 = dot (X 3) (X 4) := by
      simp only [z, dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
      linear_combination (1 / 2 : ℝ) * h3 + (1 / 2 : ℝ) * h4
    linarith [hzz, hz_decomp, hmm_eq]
  have hlast_mono := mono_le_and_eq hmono hlast_Y_mem hlast_X_mem (by
    nlinarith [sq_nonneg c, sq_nonneg h, dot_self_nonneg zpar, hlast_rel])
  -- Assemble total energy inequality and equality implication
  have hY_exp : energy f Y =
      (f (dot (u 1) (u 2)) + f (dot (u 2) (u 0)) + f (dot (u 0) (u 1))) +
        2 * (f (dot m (u 0)) + f (dot m (u 1)) + f (dot m (u 2))) +
        f (2 * dot m m - 1) := by
    rw [hYenergy]
    simp [mirrorEnergy, triangleEdges, triangleOpposite, Fin.sum_univ_three]
  have hX_exp := energy_expand_ten f X
  refine ⟨Y, hYvalid, hYmir, ?_, ?_⟩
  · rw [hY_exp, hX_exp]
    dsimp [ip] at hc0_jensen hc1_jensen hc2_jensen hc0_mono hc1_mono hc2_mono
    linarith [hin12.1, hin20.1, hin01.1, hc0_mono.1, hc1_mono.1, hc2_mono.1,
      hc0_jensen.2.1, hc1_jensen.2.1, hc2_jensen.2.1, hlast_mono.1]
  · intro heq
    rw [hY_exp, hX_exp] at heq
    dsimp [ip] at hc0_jensen hc1_jensen hc2_jensen hc0_mono hc1_mono hc2_mono
    have heq01 : f (dot (u 0) (u 1)) = f (dot (X 0) (X 1)) := by
      linarith [hin12.1, hin20.1, hin01.1, hc0_mono.1, hc1_mono.1, hc2_mono.1,
        hc0_jensen.2.1, hc1_jensen.2.1, hc2_jensen.2.1, hlast_mono.1]
    have heq_last : f (2 * dot m m - 1) = f (dot (X 3) (X 4)) := by
      linarith [hin12.1, hin20.1, hin01.1, hc0_mono.1, hc1_mono.1, hc2_mono.1,
        hc0_jensen.2.1, hc1_jensen.2.1, hc2_jensen.2.1, hlast_mono.1]
    have heq_j0 : 2 * f ((dot (X 0) (X 3) + dot (X 0) (X 4)) / 2) =
        f (dot (X 0) (X 3)) + f (dot (X 0) (X 4)) := by
      linarith [hin12.1, hin20.1, hin01.1, hc0_mono.1, hc1_mono.1, hc2_mono.1,
        hc0_jensen.2.1, hc1_jensen.2.1, hc2_jensen.2.1, hlast_mono.1]
    have heq_j1 : 2 * f ((dot (X 1) (X 3) + dot (X 1) (X 4)) / 2) =
        f (dot (X 1) (X 3)) + f (dot (X 1) (X 4)) := by
      linarith [hin12.1, hin20.1, hin01.1, hc0_mono.1, hc1_mono.1, hc2_mono.1,
        hc0_jensen.2.1, hc1_jensen.2.1, hc2_jensen.2.1, hlast_mono.1]
    have heq_j2 : 2 * f ((dot (X 2) (X 3) + dot (X 2) (X 4)) / 2) =
        f (dot (X 2) (X 3)) + f (dot (X 2) (X 4)) := by
      linarith [hin12.1, hin20.1, hin01.1, hc0_mono.1, hc1_mono.1, hc2_mono.1,
        hc0_jensen.2.1, hc1_jensen.2.1, hc2_jensen.2.1, hlast_mono.1]
    have hh0 : h = 0 := by
      have hd01 := hin01.2 heq01
      have hrel := inner_rel 0 1
      dsimp [a] at hrel
      have hlt1 : dot (u 0) (u 1) < 1 := hu01_mem.2
      have hsq0 : h ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    have hc0 : c = 0 := by
      have hdlast := hlast_mono.2 heq_last
      have hnn : 0 ≤ h ^ 2 * dot zpar zpar := mul_nonneg (sq_nonneg h) (dot_self_nonneg zpar)
      have hcsq : c ^ 2 = 0 := by nlinarith [hlast_rel, hdlast, sq_nonneg c]
      exact sq_eq_zero_iff.mp hcsq
    have hd0 := hc0_jensen.2.2 heq_j0
    have hd1 := hc1_jensen.2.2 heq_j1
    have hd2 := hc2_jensen.2.2 heq_j2
    let d := X 3 - X 4
    let nd := dot n d
    have hnd : dot n d = nd := rfl
    let b := d - nd • n
    have hnb : dot n b = 0 := by
      simp only [b, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn hnd ⊢
      linear_combination hnd - nd * hn
    have hnX0 : dot n (X 0) = 0 := by rw [h0, hh0]
    have hnX1 : dot n (X 1) = 0 := by rw [h1, hh0]
    have hnX2 : dot n (X 2) = 0 := by rw [h2, hh0]
    have hbX0 : dot b (X 0) = 0 := by
      have hd0' : dot (X 0) d = 0 := by
        simp only [d, dot_expand, Pi.sub_apply] at hd0 ⊢; linarith
      simp only [b, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnX0 hd0' ⊢
      linear_combination hd0' - nd * hnX0
    have hbX1 : dot b (X 1) = 0 := by
      have hd1' : dot (X 1) d = 0 := by
        simp only [d, dot_expand, Pi.sub_apply] at hd1 ⊢; linarith
      simp only [b, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnX1 hd1' ⊢
      linear_combination hd1' - nd * hnX1
    have hbX2 : dot b (X 2) = 0 := by
      have hd2' : dot (X 2) d = 0 := by
        simp only [d, dot_expand, Pi.sub_apply] at hd2 ⊢; linarith
      simp only [b, dot_expand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnX2 hd2' ⊢
      linear_combination hd2' - nd * hnX2
    have hb_zero : b = 0 := perp_zero_of_three_unit hn hnb (hX.1 0) (hX.1 1) (hX.1 2)
      hnX0 hnX1 hnX2
      (fun e => absurd (hX.2 e) (by decide))
      (fun e => absurd (hX.2 e) (by decide))
      (fun e => absurd (hX.2 e) (by decide))
      hbX0 hbX1 hbX2
    have hd_eq : X 3 - X 4 = dot n (X 3 - X 4) • n := sub_eq_zero.mp hb_zero
    have hsum0 : dot n (X 3) + dot n (X 4) = 0 := by
      have : dot n z = 0 := hc0
      simp only [z, dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    have hdiff_n : dot n (X 3 - X 4) = 2 * dot n (X 3) := by
      simp only [dot_expand, Pi.sub_apply] at hsum0 ⊢
      linarith
    refine ⟨n, Equiv.swap (3 : Vertex) 4, hn, fun i => ?_⟩
    fin_cases i
    · have hs0 : Equiv.swap (3 : Vertex) 4 0 = 0 := by decide
      simp [reflect, hnX0, hs0]
    · have hs1 : Equiv.swap (3 : Vertex) 4 1 = 1 := by decide
      simp [reflect, hnX1, hs1]
    · have hs2 : Equiv.swap (3 : Vertex) 4 2 = 2 := by decide
      simp [reflect, hnX2, hs2]
    · change reflect n (X 3) = X (Equiv.swap (3 : Vertex) 4 3)
      have hs3 : Equiv.swap (3 : Vertex) 4 3 = 4 := by decide
      rw [hs3]
      change X 3 - (2 * dot n (X 3)) • n = X 4
      rw [← hdiff_n, ← hd_eq, sub_sub_cancel]
    · change reflect n (X 4) = X (Equiv.swap (3 : Vertex) 4 4)
      have hs4 : Equiv.swap (3 : Vertex) 4 4 = 3 := by decide
      rw [hs4]
      change X 4 - (2 * dot n (X 4)) • n = X 3
      have hn4 : 2 * dot n (X 4) = - dot n (X 3 - X 4) := by
        simp only [dot_expand, Pi.sub_apply] at hsum0 ⊢
        linarith
      rw [hn4]
      funext k
      have hk := congrArg (fun q : Point => q k) hd_eq
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      linarith

private lemma reflectionComparison_proof :
    ∀ f X (π : Equiv.Perm Vertex) n h,
      StrictAnalytic f → Valid X → dot n n = 1 →
      (∀ j : Fin 3, dot n (X (π (Fin.castLE (by decide) j))) = h) →
      0 ≤ h * dot n (X (π 3) + X (π 4)) →
      ∃ Y, Valid Y ∧ MirrorSymmetric Y ∧ energy f Y ≤ energy f X ∧
        (energy f Y = energy f X → MirrorSymmetric X) := by
  intro f X π n h hf hX hn ha hhz
  let X' : Config := fun i => X (π i)
  have hX' : Valid X' := ⟨fun i => hX.1 (π i), hX.2.comp π.injective⟩
  have hcong : Congruent X' X := ⟨1, π, by simp, fun i => by simp [X']⟩
  have heX' : energy f X' = energy f X := Foundation.f1.congruentEnergy f X' X hcong
  have h0 : dot n (X' 0) = h := ha 0
  have h1 : dot n (X' 1) = h := ha 1
  have h2 : dot n (X' 2) = h := ha 2
  obtain ⟨Y, hYv, hYm, hYle, hYeq⟩ := reflectionComparison_id f X' n h hf hX' hn h0 h1 h2 hhz
  rw [heX'] at hYle hYeq
  refine ⟨Y, hYv, hYm, hYle, fun he => ?_⟩
  obtain ⟨m, σ, hm1, hσ⟩ := hYeq he
  refine ⟨m, π * σ * π⁻¹, hm1, fun i => ?_⟩
  have hi := hσ (π⁻¹ i)
  simpa [X', Equiv.Perm.mul_apply] using hi

private lemma planeSign_proof :
    ∀ f c X (π : Equiv.Perm Vertex) n h,
      SeriesData f c → PositiveAtLeast 7 c → OutsideMinimum f X → dot n n = 1 →
      dot n (X (π 0)) = h → dot n (X (π 1)) = h → dot n (X (π 2)) = h →
      h * dot n (X (π 3) + X (π 4)) < 0 := by
  intro f c X π n h hf hp hout hn h0 h1 h2
  obtain ⟨m_idx, hm7, hcm⟩ := hp
  have hp2 : PositiveAtLeast 2 c := ⟨m_idx, by omega, hcm⟩
  have hstrict : StrictAnalytic f := Foundation.f2.strictness f c hf hp2
  have hnot_mir : ¬ MirrorSymmetric X := by
    intro hmir
    have his_mir : IsMirrorMinimizer f X := ⟨hout.1.1, hmir, fun W hW _ => hout.1.2 W hW⟩
    obtain ⟨a, b, hfam, hcong⟩ := g8.mirror f c X hf hp2 his_mir
    exact hout.2 ⟨a, b, hfam.1, hcong⟩
  by_contra hge
  push Not at hge
  have ha : ∀ j : Fin 3, dot n (X (π (Fin.castLE (by decide) j))) = h := by
    intro j; fin_cases j
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨Y, hYv, -, hYle, hYeq⟩ := reflectionComparison_proof f X π n h hstrict hout.1.1 hn ha hge
  have hXle : energy f X ≤ energy f Y := hout.1.2 Y hYv
  exact hnot_mir (hYeq (le_antisymm hYle hXle))

private lemma antipodal_of_cross_zero {x y : Point}
    (hx : dot x x = 1) (hy : dot y y = 1) (hxy : x ≠ y) (hcr : crossVec x y = 0) :
    y = -x := by
  have hcr0 : dot (crossVec x y) (crossVec x y) = 0 := by simp [hcr, dot_expand]
  rw [dot_cross_self, hx, hy, one_mul] at hcr0
  have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hdiff_pos : 0 < dot (x - y) (x - y) := dot_self_pos hdiff_ne
  have hdiff_eq : dot (x - y) (x - y) = 2 * (1 - dot x y) := by
    simp only [dot_expand, Pi.sub_apply] at hx hy ⊢
    linear_combination hx + hy
  have h1m_pos : 0 < 1 - dot x y := by linarith
  have h1p_zero : 1 + dot x y = 0 := by nlinarith
  have hsum_eq : dot (x + y) (x + y) = 2 * (1 + dot x y) := by
    simp only [dot_expand, Pi.add_apply] at hx hy ⊢
    linear_combination hx + hy
  have hsum0 : x + y = 0 := by
    by_contra hne
    have hp := dot_self_pos hne
    linarith
  funext k
  have hk := congrArg (fun p : Point => p k) hsum0
  simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hk ⊢
  linarith

private lemma unit_normal_of_tripleDet_zero {X : Config} (hX : Valid X)
    {i j k : Vertex} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdet : tripleDet X i j k = 0) :
    ∃ n : Point, dot n n = 1 ∧ dot n (X i) = 0 ∧ dot n (X j) = 0 ∧ dot n (X k) = 0 := by
  by_cases hcr : crossVec (X i) (X j) ≠ 0
  · let w := crossVec (X i) (X j)
    have hw_pos : 0 < dot w w := dot_self_pos hcr
    let s := Real.sqrt (dot w w)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
    have hs_sq : s ^ 2 = dot w w := Real.sq_sqrt hw_pos.le
    let n : Point := s⁻¹ • w
    refine ⟨n, ?_, ?_, ?_, ?_⟩
    · have hcalc : dot n n = (s ^ 2)⁻¹ * dot w w := by
        simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hs_sq, inv_mul_cancel₀ hw_pos.ne']
    · have hc := dot_cross_left (X i) (X j)
      have hcalc : dot n (X i) = s⁻¹ * dot w (X i) := by
        simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hc, mul_zero]
    · have hc := dot_cross_right (X i) (X j)
      have hcalc : dot n (X j) = s⁻¹ * dot w (X j) := by
        simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hc, mul_zero]
    · have hc : dot w (X k) = 0 := by rw [← tripleDet_eq_cross]; exact hdet
      have hcalc : dot n (X k) = s⁻¹ * dot w (X k) := by
        simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hc, mul_zero]
  · push Not at hcr
    have hj_neg : X j = -X i := antipodal_of_cross_zero (hX.1 i) (hX.1 j) (hX.2.ne hij) hcr
    have hcr_ik : crossVec (X i) (X k) ≠ 0 := by
      intro hc0
      have hk_neg : X k = -X i := antipodal_of_cross_zero (hX.1 i) (hX.1 k) (hX.2.ne hik) hc0
      exact hjk (hX.2 (hj_neg.trans hk_neg.symm))
    let w := crossVec (X i) (X k)
    have hw_pos : 0 < dot w w := dot_self_pos hcr_ik
    let s := Real.sqrt (dot w w)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
    have hs_sq : s ^ 2 = dot w w := Real.sq_sqrt hw_pos.le
    let n : Point := s⁻¹ • w
    have hn_unit : dot n n = 1 := by
      have hcalc : dot n n = (s ^ 2)⁻¹ * dot w w := by
        simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hs_sq, inv_mul_cancel₀ hw_pos.ne']
    have hni : dot n (X i) = 0 := by
      have hc := dot_cross_left (X i) (X k)
      have hcalc : dot n (X i) = s⁻¹ * dot w (X i) := by
        simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hc, mul_zero]
    have hnk : dot n (X k) = 0 := by
      have hc := dot_cross_right (X i) (X k)
      have hcalc : dot n (X k) = s⁻¹ * dot w (X k) := by
        simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, hc, mul_zero]
    have hnj : dot n (X j) = 0 := by
      rw [hj_neg]
      have hcalc : dot n (-X i) = - dot n (X i) := by
        simp only [dot_expand, Pi.neg_apply]; ring
      rw [hcalc, hni, neg_zero]
    exact ⟨n, hn_unit, hni, hnj, hnk⟩

private lemma determinantNonzero_proof :
    ∀ f c X, SeriesData f c → PositiveAtLeast 7 c → OutsideMinimum f X →
      ∀ i j k, i < j → j < k → tripleDet X i j k ≠ 0 := by
  intro f c X hf hp hout i j k hij hjk hdet
  have hik : i < k := hij.trans hjk
  obtain ⟨n, hn, hni, hnj, hnk⟩ :=
    unit_normal_of_tripleDet_zero hout.1.1 hij.ne hik.ne hjk.ne hdet
  have hinj : Function.Injective ![i, j, k] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij.ne, hij.ne', hik.ne, hik.ne', hjk.ne, hjk.ne']
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Vertex), 1, 2] ![i, j, k] (by decide) hinj
  have hπ0 : π 0 = i := hπ 0
  have hπ1 : π 1 = j := hπ 1
  have hπ2 : π 2 = k := hπ 2
  have hlt := planeSign_proof f c X π n 0 hf hp hout hn
    (by rw [hπ0]; exact hni) (by rw [hπ1]; exact hnj) (by rw [hπ2]; exact hnk)
  linarith

/-- G-9. Mirror comparison for a three-point plane, opposite midpoint height, and nonvanishing
three-point determinants for outside-family global minimizers. -/
theorem g9 : ThreePointPlaneComparison where
  reflectionComparison := reflectionComparison_proof
  determinantNonzero := determinantNonzero_proof
  planeSign := planeSign_proof

end
end FivePointMonotone.Solutions.Geometry
