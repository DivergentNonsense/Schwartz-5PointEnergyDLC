import FivePointMonotone.Solutions.Geometry.G9
import Mathlib.Logic.Equiv.Fintype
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

private lemma tripleDet_eq (X : Config) (i j k : Vertex) :
    tripleDet X i j k =
      X i 0 * X j 1 * X k 2 - X i 0 * X k 1 * X j 2 - X j 0 * X i 1 * X k 2 +
        X j 0 * X k 1 * X i 2 + X k 0 * X i 1 * X j 2 - X k 0 * X j 1 * X i 2 := by
  change Matrix.det (Matrix.of fun p q => (![X i, X j, X k] q) p) = _
  rw [Matrix.det_fin_three]
  simp

private lemma plane_normal_dot_vertex (X : Config) (i j k s : Vertex) :
    dot (crossVec (X j - X i) (X k - X i)) (X s) =
      tripleDet X j k s - tripleDet X i k s + tripleDet X i j s := by
  rw [tripleDet_eq, tripleDet_eq, tripleDet_eq]
  simp [crossVec, dot_expand]
  ring

private lemma plane_normal_dot_first (X : Config) (i j k : Vertex) :
    dot (crossVec (X j - X i) (X k - X i)) (X i) = tripleDet X i j k := by
  rw [tripleDet_eq]
  simp [crossVec, dot_expand]
  ring

private lemma plane_normal_dot_second (X : Config) (i j k : Vertex) :
    dot (crossVec (X j - X i) (X k - X i)) (X j) = tripleDet X i j k := by
  rw [tripleDet_eq]
  simp [crossVec, dot_expand]
  ring

private lemma plane_normal_dot_third (X : Config) (i j k : Vertex) :
    dot (crossVec (X j - X i) (X k - X i)) (X k) = tripleDet X i j k := by
  rw [tripleDet_eq]
  simp [crossVec, dot_expand]
  ring

private lemma remaining_swap23 (a b c : Vertex) : remaining a b c = remaining a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma remaining_rot (a b c : Vertex) : remaining a b c = remaining c a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma remaining_spec : ∀ i j k : Vertex, i < j → j < k →
    ∃ u v : Vertex, remaining i j k = [u, v] ∧ u < v ∧
      u ≠ i ∧ u ≠ j ∧ u ≠ k ∧ v ≠ i ∧ v ≠ j ∧ v ≠ k := by
  decide

private lemma tripleDet_eq_signedComplement {f : ℝ → ℝ} {X : Config} {d : StressData f X} {s : ℝ}
    (hs : ∀ a b c : Vertex, a < b → b < c →
      tripleDet X a b c = s * (-1 : ℝ) ^ (a.val + b.val + c.val) *
        plucker d ((remaining a b c).getD 0 0) ((remaining a b c).getD 1 0))
    {a b c : Vertex} (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    tripleDet X a b c = s * signedComplement d a b c := by
  rcases lt_or_gt_of_ne hca with hlt_a | hgt_a
  · have hdet : tripleDet X a b c = tripleDet X c a b := by
      rw [tripleDet_eq, tripleDet_eq]; ring
    have hcb' : c < b := hlt_a.trans hab
    have hps : permutationSign a b c = 1 := by
      simp [permutationSign, not_lt.mpr hab.le, hlt_a, hcb']
    have hexp : c.val + a.val + b.val = a.val + b.val + c.val := by omega
    rw [hdet, hs c a b hlt_a hab, ← remaining_rot a b c, hexp]
    unfold signedComplement
    rw [hps]
    ring
  · rcases lt_or_gt_of_ne hcb with hlt_b | hgt_b
    · have hdet : tripleDet X a b c = -tripleDet X a c b := by
        rw [tripleDet_eq, tripleDet_eq]; ring
      have hps : permutationSign a b c = -1 := by
        simp [permutationSign, not_lt.mpr hab.le, not_lt.mpr hgt_a.le, hlt_b]
      have hexp : a.val + c.val + b.val = a.val + b.val + c.val := by omega
      rw [hdet, hs a c b hgt_a hlt_b, ← remaining_swap23 a b c, hexp]
      unfold signedComplement
      rw [hps]
      ring
    · have hac : a < c := hab.trans hgt_b
      have hps : permutationSign a b c = 1 := by
        simp [permutationSign, not_lt.mpr hab.le, not_lt.mpr hac.le, not_lt.mpr hgt_b.le]
      rw [hs a b c hab hgt_b]
      unfold signedComplement
      rw [hps]
      ring

private lemma plane_proof :
    ∀ f c X (d : OrderedGaleData f X), SeriesData f c → PositiveAtLeast 7 c →
      OutsideMinimum f X → ∀ i j k : Vertex, i < j → j < k →
      0 < -(-1 : ℝ) ^ (i.val + j.val + k.val) *
        ((remaining i j k).map (fun s =>
          signedComplement d.data j k s - signedComplement d.data i k s +
            signedComplement d.data i j s)).sum := by
  intro f c X d hf hp hout i j k hij hjk
  have hik : i < k := hij.trans hjk
  have hD_ne : tripleDet X i j k ≠ 0 := g9.determinantNonzero f c X hf hp hout i j k hij hjk
  obtain ⟨u, v, hrem, huv, hui, huj, huk, hvi, hvj, hvk⟩ := remaining_spec i j k hij hjk
  let N := crossVec (X j - X i) (X k - X i)
  have hNi : dot N (X i) = tripleDet X i j k := plane_normal_dot_first X i j k
  have hNj : dot N (X j) = tripleDet X i j k := plane_normal_dot_second X i j k
  have hNk : dot N (X k) = tripleDet X i j k := plane_normal_dot_third X i j k
  have hN_ne : N ≠ 0 := by
    intro h0
    have : dot N (X i) = 0 := by simp [h0, dot_expand]
    exact hD_ne (hNi.symm.trans this)
  have hNN_pos : 0 < dot N N := dot_self_pos hN_ne
  let L := Real.sqrt (dot N N)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hNN_pos
  have hL_sq : L ^ 2 = dot N N := Real.sq_sqrt hNN_pos.le
  let n : Point := L⁻¹ • N
  have hn_unit : dot n n = 1 := by
    have hcalc : dot n n = (L ^ 2)⁻¹ * dot N N := by
      simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcalc, hL_sq, inv_mul_cancel₀ hNN_pos.ne']
  let f5 : Vertex → Vertex := ![i, j, k, u, v]
  have hinj_f5 : Function.Injective f5 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f5, hij.ne, hij.ne', hik.ne, hik.ne', hjk.ne, hjk.ne', huv.ne, huv.ne',
        hui, hui.symm, huj, huj.symm, huk, huk.symm, hvi, hvi.symm, hvj, hvj.symm, hvk, hvk.symm]
  let π : Equiv.Perm Vertex := Equiv.ofBijective f5 hinj_f5.bijective_of_finite
  have hπ0 : π 0 = i := rfl
  have hπ1 : π 1 = j := rfl
  have hπ2 : π 2 = k := rfl
  have hπ3 : π 3 = u := rfl
  have hπ4 : π 4 = v := rfl
  let h : ℝ := L⁻¹ * tripleDet X i j k
  have hn0 : dot n (X (π 0)) = h := by
    dsimp only [h]
    rw [hπ0, ← hNi]
    simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
  have hn1 : dot n (X (π 1)) = h := by
    dsimp only [h]
    rw [hπ1, ← hNj]
    simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
  have hn2 : dot n (X (π 2)) = h := by
    dsimp only [h]
    rw [hπ2, ← hNk]
    simp only [n, dot_expand, Pi.smul_apply, smul_eq_mul]; ring
  have hsign := g9.planeSign f c X π n h hf hp hout hn_unit hn0 hn1 hn2
  rw [hπ3, hπ4] at hsign
  have hn34 : dot n (X u + X v) = L⁻¹ * (dot N (X u) + dot N (X v)) := by
    simp only [n, dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hn34] at hsign
  have hDN_neg : tripleDet X i j k * (dot N (X u) + dot N (X v)) < 0 := by
    have hmul : 0 < L ^ 2 := sq_pos_of_pos hL_pos
    have hprod := mul_lt_mul_of_pos_left hsign hmul
    have hsimp : L ^ 2 * (h * (L⁻¹ * (dot N (X u) + dot N (X v)))) =
        tripleDet X i j k * (dot N (X u) + dot N (X v)) := by
      calc L ^ 2 * (h * (L⁻¹ * (dot N (X u) + dot N (X v))))
          = (L * L⁻¹) ^ 2 * (tripleDet X i j k * (dot N (X u) + dot N (X v))) := by dsimp only [h]; ring
        _ = tripleDet X i j k * (dot N (X u) + dot N (X v)) := by
            rw [mul_inv_cancel₀ hL_pos.ne']; ring
    simpa [hsimp] using hprod
  rw [plane_normal_dot_vertex X i j k u, plane_normal_dot_vertex X i j k v] at hDN_neg
  obtain ⟨s, hs_ne, hs_comp⟩ := d.complementary
  have hD_ijk : tripleDet X i j k = s * (-1 : ℝ) ^ (i.val + j.val + k.val) * plucker d.data u v := by
    have hc := hs_comp i j k hij hjk
    simpa [hrem] using hc
  rw [hD_ijk,
    tripleDet_eq_signedComplement hs_comp hjk huj huk,
    tripleDet_eq_signedComplement hs_comp hik hui huk,
    tripleDet_eq_signedComplement hs_comp hij hui huj,
    tripleDet_eq_signedComplement hs_comp hjk hvj hvk,
    tripleDet_eq_signedComplement hs_comp hik hvi hvk,
    tripleDet_eq_signedComplement hs_comp hij hvi hvj] at hDN_neg
  have hP_pos : 0 < plucker d.data u v := d.positive u v huv
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
  have hpos_fac : 0 < s ^ 2 * plucker d.data u v := mul_pos hs2_pos hP_pos
  rw [hrem]
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
  set S_sum := (signedComplement d.data j k u - signedComplement d.data i k u +
      signedComplement d.data i j u) +
    (signedComplement d.data j k v - signedComplement d.data i k v +
      signedComplement d.data i j v)
  have hrew : s * (-1 : ℝ) ^ (i.val + j.val + k.val) * plucker d.data u v *
      (s * signedComplement d.data j k u - s * signedComplement d.data i k u +
        s * signedComplement d.data i j u +
      (s * signedComplement d.data j k v - s * signedComplement d.data i k v +
        s * signedComplement d.data i j v)) =
      (s ^ 2 * plucker d.data u v) * ((-1 : ℝ) ^ (i.val + j.val + k.val) * S_sum) := by
    dsimp only [S_sum]; ring
  rw [hrew] at hDN_neg
  have hneg : (-1 : ℝ) ^ (i.val + j.val + k.val) * S_sum < 0 := by
    by_contra hge
    push Not at hge
    have := mul_nonneg hpos_fac.le hge
    linarith
  linarith

private lemma columns_proof :
    ∀ f X (d : OrderedGaleData f X) i j k s, i < j → j < k →
      plucker d.data j k * stress f X i s - plucker d.data i k * stress f X j s +
        plucker d.data i j * stress f X k s = 0 := by
  intro f X d i j k s _ _
  rw [d.data.decomposition i s, d.data.decomposition j s, d.data.decomposition k s]
  unfold plucker
  ring

private lemma force_eq_decomp {f : ℝ → ℝ} {X : Config} (d : StressData f X)
    {a b : Vertex} (hab : a ≠ b) :
    force f X a b = stressScale f X * (d.θ a * d.θ b - d.τ * d.ξ a * d.ξ b) := by
  have hst : stress f X a b = force f X a b := by simp [stress, hab]
  rw [← hst, d.decomposition a b]

private lemma products_proof :
    ∀ f X (_d : OrderedGaleData f X) i j k l, i < j → j < k → k < l →
      force f X i j * force f X k l < force f X i k * force f X j l ∧
        force f X i k * force f X j l < force f X i l * force f X j k := by
  intro f X d i j k l hij hjk hkl
  have hik : i < k := hij.trans hjk
  have hil : i < l := hik.trans hkl
  have hjl : j < l := hjk.trans hkl
  have fij := force_eq_decomp d.data hij.ne
  have fkl := force_eq_decomp d.data hkl.ne
  have fik := force_eq_decomp d.data hik.ne
  have fjl := force_eq_decomp d.data hjl.ne
  have fil := force_eq_decomp d.data hil.ne
  have fjk := force_eq_decomp d.data hjk.ne
  have hS2_pos : 0 < (stressScale f X) ^ 2 := sq_pos_of_pos d.data.scalePos
  have hτ_pos : 0 < d.data.τ := d.data.tauPos
  have hPil : 0 < plucker d.data i l := d.positive i l hil
  have hPjk : 0 < plucker d.data j k := d.positive j k hjk
  have hPij : 0 < plucker d.data i j := d.positive i j hij
  have hPkl : 0 < plucker d.data k l := d.positive k l hkl
  constructor
  · have hdiff : force f X i k * force f X j l - force f X i j * force f X k l =
        (stressScale f X) ^ 2 * d.data.τ * plucker d.data i l * plucker d.data j k := by
      rw [fik, fjl, fij, fkl]
      unfold plucker
      ring
    have hpos : 0 < (stressScale f X) ^ 2 * d.data.τ * plucker d.data i l * plucker d.data j k :=
      mul_pos (mul_pos (mul_pos hS2_pos hτ_pos) hPil) hPjk
    linarith
  · have hdiff : force f X i l * force f X j k - force f X i k * force f X j l =
        (stressScale f X) ^ 2 * d.data.τ * plucker d.data i j * plucker d.data k l := by
      rw [fil, fjk, fik, fjl]
      unfold plucker
      ring
    have hpos : 0 < (stressScale f X) ^ 2 * d.data.τ * plucker d.data i j * plucker d.data k l :=
      mul_pos (mul_pos (mul_pos hS2_pos hτ_pos) hPij) hPkl
    linarith

/-- G-11. Three-point plane Plücker inequality, stress-column three-row identities, and
four-vertex force-product ordering. -/
theorem g11 : GaleLinearIdentities where
  plane := plane_proof
  columns := columns_proof
  products := products_proof

end
end FivePointMonotone.Solutions.Geometry
