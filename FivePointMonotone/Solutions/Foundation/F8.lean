import FivePointMonotone.TaskStatements.Foundation
import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation
open scoped BigOperators

noncomputable section

private theorem ip_comm (X : Config) (i j : Fin 5) : ip X i j = ip X j i := by
  simp only [ip, dot, mul_comm]

private theorem ip_neg_right (X : Config) (i j : Fin 5) {v : Point} (hj : X j = -v) :
    ip X i j = -dot (X i) v := by
  simp [ip, dot, hj, Fin.sum_univ_succ]

private theorem ip_neg_left (X : Config) (i j : Fin 5) {v : Point} (hi : X i = -v) :
    ip X i j = -dot v (X j) := by
  simp [ip, dot, hi, Fin.sum_univ_succ]

private theorem pairs_eq : pairs =
    {((0 : Fin 5), (1 : Fin 5)), (0, 2), (0, 3), (0, 4),
     (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
  decide

private theorem energy_ten (f : ℝ → ℝ) (Y : Config) :
    energy f Y =
      f (ip Y 0 1) + f (ip Y 0 2) + f (ip Y 0 3) + f (ip Y 0 4) + f (ip Y 1 2) +
      f (ip Y 1 3) + f (ip Y 1 4) + f (ip Y 2 3) + f (ip Y 2 4) + f (ip Y 3 4) := by
  simp only [energy, pairs_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private theorem energy_tbp (f : ℝ → ℝ) :
    energy f tbp = f (-1) + 6 * f 0 + 3 * f (-1 / 2) := by
  change energy f (depthConfig 0 (1 / 2)) = _
  rw [f1.depthEnergy_eq f 0 (1 / 2) (by norm_num) (by norm_num)]
  unfold depthEnergy
  have h0 : -(0 : ℝ) = 0 := by norm_num
  have h1 : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  have h2 : (0 : ℝ) * (1 / 2) = 0 := by norm_num
  have h3 : 2 * (0 : ℝ) ^ 2 - 1 = -1 := by norm_num
  have h4 : 2 * (1 / 2 : ℝ) ^ 2 - 1 = -1 / 2 := by norm_num
  rw [h0, h1, h2, h3, h4]
  ring

private theorem strictConvex_two {f : ℝ → ℝ} (hf : StrictConvexOn ℝ physicalInterval f)
    {x y a b : ℝ} (hx : x ∈ physicalInterval) (hy : y ∈ physicalInterval)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * x + b * y ∈ physicalInterval ∧
      f (a * x + b * y) ≤ a * f x + b * f y ∧
      (f (a * x + b * y) = a * f x + b * f y → x = y) := by
  have hmem : a * x + b * y ∈ physicalInterval := by
    simpa [smul_eq_mul] using hf.1 hx hy ha.le hb.le hab
  refine ⟨hmem, ?_, ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · have h1 : a * x + b * x = x := by linear_combination x * hab
      have h2 : a * f x + b * f x = f x := by linear_combination f x * hab
      rw [h1, h2]
    · have hlt := hf.2 hx hy hne ha hb hab
      simpa [smul_eq_mul] using hlt.le
  · intro heq
    by_contra hne
    have hlt := hf.2 hx hy hne ha hb hab
    simp only [smul_eq_mul] at hlt
    linarith

private theorem pair_zero_bound {f : ℝ → ℝ} (hf : StrictConvexOn ℝ physicalInterval f)
    {t : ℝ} (ht : t ∈ physicalInterval) (hnt : -t ∈ physicalInterval) :
    2 * f 0 ≤ f t + f (-t) ∧ (2 * f 0 = f t + f (-t) → t = 0) := by
  obtain ⟨_, hle, heq⟩ :=
    strictConvex_two hf ht hnt (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) * t + (1 / 2) * (-t) = 0 := by ring
  rw [hmid] at hle heq
  refine ⟨by linarith, fun h => ?_⟩
  have htt : t = -t := heq (by linarith)
  linarith

private theorem triple_bound {f : ℝ → ℝ} (hf : StrictAnalytic f)
    {s1 s2 s3 : ℝ} (hs1 : s1 ∈ physicalInterval) (hs2 : s2 ∈ physicalInterval)
    (hs3 : s3 ∈ physicalInterval) (hsum : -3 / 2 ≤ s1 + s2 + s3) :
    3 * f (-1 / 2) ≤ f s1 + f s2 + f s3 ∧
      (3 * f (-1 / 2) = f s1 + f s2 + f s3 →
        s1 = -1 / 2 ∧ s2 = -1 / 2 ∧ s3 = -1 / 2) := by
  have hconv := hf.2.2.2.1
  have hmono := hf.2.2.1
  obtain ⟨hm23_mem, hle23, heq23⟩ :=
    strictConvex_two hconv hs2 hs3 (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hm_mem, hlem, heqm⟩ :=
    strictConvex_two hconv hs1 hm23_mem (a := 1 / 3) (b := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num)
  let m : ℝ := (1 / 3 : ℝ) * s1 + (2 / 3) * ((1 / 2) * s2 + (1 / 2) * s3)
  have hm_ge : -1 / 2 ≤ m := by dsimp [m]; linarith
  have hnhalf_mem : (-1 / 2 : ℝ) ∈ physicalInterval := ⟨by norm_num, by norm_num⟩
  have hmono_le : f (-1 / 2) ≤ f m ∧ (f (-1 / 2) = f m → m = -1 / 2) := by
    rcases lt_or_eq_of_le hm_ge with hlt | heq
    · have hflt : f (-1 / 2) < f m := hmono hnhalf_mem hm_mem hlt
      exact ⟨hflt.le, fun h => absurd h hflt.ne⟩
    · exact ⟨by rw [heq], fun _ => heq.symm⟩
  refine ⟨by dsimp [m] at hmono_le; linarith [hmono_le.1], fun htot => ?_⟩
  dsimp [m] at hmono_le
  have eq1 : f ((1 / 2 : ℝ) * s2 + (1 / 2) * s3) = (1 / 2) * f s2 + (1 / 2) * f s3 := by
    linarith [hmono_le.1]
  have eq2 : f ((1 / 3 : ℝ) * s1 + (2 / 3) * ((1 / 2) * s2 + (1 / 2) * s3)) =
      (1 / 3) * f s1 + (2 / 3) * f ((1 / 2) * s2 + (1 / 2) * s3) := by
    linarith [hmono_le.1]
  have eq3 : f (-1 / 2) = f ((1 / 3 : ℝ) * s1 + (2 / 3) * ((1 / 2) * s2 + (1 / 2) * s3)) := by
    linarith
  have hs23 : s2 = s3 := heq23 eq1
  have hs123 : s1 = (1 / 2 : ℝ) * s2 + (1 / 2) * s3 := heqm eq2
  have hm_val : (1 / 3 : ℝ) * s1 + (2 / 3) * ((1 / 2) * s2 + (1 / 2) * s3) = -1 / 2 :=
    hmono_le.2 eq3
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem tbp_gram_values :
    ip tbp 0 1 = 0 ∧ ip tbp 0 2 = 0 ∧ ip tbp 0 3 = -1 / 2 ∧ ip tbp 0 4 = -1 / 2 ∧
    ip tbp 1 2 = -1 ∧ ip tbp 1 3 = 0 ∧ ip tbp 1 4 = 0 ∧
    ip tbp 2 3 = 0 ∧ ip tbp 2 4 = 0 ∧ ip tbp 3 4 = -1 / 2 := by
  have hs : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 3 / 4 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hs' : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by
    nlinarith [hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tbp, depthConfig, ip, dot, Fin.sum_univ_succ] <;>
    nlinarith [hs']

private theorem antipodal_relabel {i0 j0 : Fin 5} (hne : i0 ≠ j0) :
    ∃ σ : Equiv.Perm (Fin 5), σ 1 = i0 ∧ σ 2 = j0 := by
  let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 1 i0
  have hne1 : τ1.symm j0 ≠ 1 := by
    intro h
    have := congrArg τ1 h
    simp [τ1] at this
    exact hne this.symm
  let τ2 : Equiv.Perm (Fin 5) := Equiv.swap 2 (τ1.symm j0)
  refine ⟨τ2.trans τ1, ?_, ?_⟩
  · change τ1 (τ2 1) = i0
    have hτ2 : τ2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hne1.symm
    rw [hτ2]
    simp [τ1]
  · change τ1 (τ2 2) = j0
    have hτ2 : τ2 2 = τ1.symm j0 := Equiv.swap_apply_left 2 (τ1.symm j0)
    rw [hτ2, τ1.apply_symm_apply]

private theorem antipodal_minimum : AntipodalMinimum := by
  intro f X hf hX ⟨i0, j0, hij, hanti⟩
  obtain ⟨σ, hσ1, hσ2⟩ := antipodal_relabel hij
  let Y : Config := fun k => X (σ k)
  have hXY : Congruent X Y := ⟨1, σ.symm, by simp, fun k => by simp [Y]⟩
  have hY : Valid Y := f1.congruentValid X Y hXY hX
  have henergyXY : energy f X = energy f Y := f1.congruentEnergy f X Y hXY
  have hcong_iff : Congruent X tbp ↔ Congruent Y tbp := by
    rw [f7.congruent_iff X tbp, f7.congruent_iff Y tbp]
    constructor
    · rintro ⟨π, hπ⟩
      exact ⟨σ.trans π, fun a b => hπ (σ a) (σ b)⟩
    · rintro ⟨π, hπ⟩
      refine ⟨σ.symm.trans π, fun a b => ?_⟩
      simpa [Y, ip] using hπ (σ.symm a) (σ.symm b)
  have hY2 : Y 2 = -Y 1 := by
    have h12 : Y 1 = -Y 2 := by simpa [Y, hσ1, hσ2] using hanti
    simp [h12]
  have hip12 : ip Y 1 2 = -1 := by
    rw [ip_neg_right Y 1 2 hY2, hY.1 1]
  have hip02 : ip Y 0 2 = -ip Y 0 1 := by
    rw [ip_neg_right Y 0 2 hY2]
    rfl
  have hip23 : ip Y 2 3 = -ip Y 1 3 := by
    rw [ip_neg_left Y 2 3 hY2]
    rfl
  have hip24 : ip Y 2 4 = -ip Y 1 4 := by
    rw [ip_neg_left Y 2 4 hY2]
    rfl
  have hb01 := f1.bounds Y hY 0 1 (by decide)
  have hb02 : -ip Y 0 1 ∈ physicalInterval := hip02 ▸ f1.bounds Y hY 0 2 (by decide)
  have hb13 := f1.bounds Y hY 1 3 (by decide)
  have hb23 : -ip Y 1 3 ∈ physicalInterval := hip23 ▸ f1.bounds Y hY 2 3 (by decide)
  have hb14 := f1.bounds Y hY 1 4 (by decide)
  have hb24 : -ip Y 1 4 ∈ physicalInterval := hip24 ▸ f1.bounds Y hY 2 4 (by decide)
  have hb03 := f1.bounds Y hY 0 3 (by decide)
  have hb04 := f1.bounds Y hY 0 4 (by decide)
  have hb34 := f1.bounds Y hY 3 4 (by decide)
  have hsum3 : -3 / 2 ≤ ip Y 0 3 + ip Y 0 4 + ip Y 3 4 := by
    have h0 := hY.1 0
    have h3 := hY.1 3
    have h4 := hY.1 4
    have hnn : 0 ≤ dot (Y 0 + Y 3 + Y 4) (Y 0 + Y 3 + Y 4) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg ((Y 0 + Y 3 + Y 4) k)
    have hid : dot (Y 0 + Y 3 + Y 4) (Y 0 + Y 3 + Y 4) =
        dot (Y 0) (Y 0) + dot (Y 3) (Y 3) + dot (Y 4) (Y 4) +
        2 * (ip Y 0 3 + ip Y 0 4 + ip Y 3 4) := by
      simp [dot, ip, Fin.sum_univ_three]
      ring
    linarith [h0, h3, h4, hnn, hid]
  have hconv := hf.2.2.2.1
  obtain ⟨hp0, heq0⟩ := pair_zero_bound hconv hb01 hb02
  obtain ⟨hp3, heq3⟩ := pair_zero_bound hconv hb13 hb23
  obtain ⟨hp4, heq4⟩ := pair_zero_bound hconv hb14 hb24
  obtain ⟨htri, heqtri⟩ := triple_bound hf hb03 hb04 hb34 hsum3
  have hY_expand : energy f Y =
      f (-1) + (f (ip Y 0 1) + f (-ip Y 0 1)) +
      (f (ip Y 1 3) + f (-ip Y 1 3)) + (f (ip Y 1 4) + f (-ip Y 1 4)) +
      (f (ip Y 0 3) + f (ip Y 0 4) + f (ip Y 3 4)) := by
    rw [energy_ten, hip12, hip02, hip23, hip24]
    ring
  have htbp_expand := energy_tbp f
  refine ⟨?_, ?_⟩
  · rw [henergyXY, hY_expand, htbp_expand]
    linarith
  · constructor
    · intro heq_tot
      rw [hcong_iff, f7.congruent_iff]
      rw [henergyXY, hY_expand, htbp_expand] at heq_tot
      have ht0 : ip Y 0 1 = 0 := heq0 (by linarith)
      have ht3 : ip Y 1 3 = 0 := heq3 (by linarith)
      have ht4 : ip Y 1 4 = 0 := heq4 (by linarith)
      obtain ⟨hs03, hs04, hs34⟩ := heqtri (by linarith)
      have ht02 : ip Y 0 2 = 0 := by rw [hip02, ht0, neg_zero]
      have ht23 : ip Y 2 3 = 0 := by rw [hip23, ht3, neg_zero]
      have ht24 : ip Y 2 4 = 0 := by rw [hip24, ht4, neg_zero]
      obtain ⟨g01, g02, g03, g04, g12, g13, g14, g23, g24, g34⟩ := tbp_gram_values
      refine ⟨Equiv.refl (Fin 5), fun i j => ?_⟩
      change ip Y i j = ip tbp i j
      have hdiag : ∀ k : Fin 5, ip Y k k = ip tbp k k := fun k =>
        (hY.1 k).trans (f1.tbpValid.1 k).symm
      have hupper : ∀ a b : Fin 5, a < b → ip Y a b = ip tbp a b := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp at hab ⊢
        all_goals first
          | exact absurd hab (by decide)
          | exact ht0.trans g01.symm
          | exact ht02.trans g02.symm
          | exact hs03.trans g03.symm
          | exact hs04.trans g04.symm
          | exact hip12.trans g12.symm
          | exact ht3.trans g13.symm
          | exact ht4.trans g14.symm
          | exact ht23.trans g23.symm
          | exact ht24.trans g24.symm
          | exact hs34.trans g34.symm
      rcases lt_trichotomy i j with hij' | rfl | hij'
      · exact hupper i j hij'
      · exact hdiag i
      · rw [ip_comm Y i j, ip_comm tbp i j]
        exact hupper j i hij'
    · intro hcong
      exact f1.congruentEnergy f X tbp hcong

theorem f8 : AntipodalMinimum := antipodal_minimum

end

end FivePointMonotone.Solutions.Foundation
