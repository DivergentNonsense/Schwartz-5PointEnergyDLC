import FivePointMonotone.TaskStatements.Foundation
import FivePointMonotone.Solutions.Foundation.F1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation
open scoped BigOperators Topology ContDiff

noncomputable section

private def GoodCoeffs (d : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ d n) ∧ ∀ r : ℝ, 0 ≤ r → r < 2 → Summable (fun n : ℕ => d n * r ^ n)

private def derivCoeff (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * d (n + 1)

private def seriesEval (d : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, d n * (1 + t) ^ n

private theorem goodCoeffs_of_seriesData {f : ℝ → ℝ} {c : ℕ → ℝ} (hs : SeriesData f c) :
    GoodCoeffs c := by
  refine ⟨hs.2, fun r hr0 hr2 => ?_⟩
  have ht : -1 + r ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsum := (hs.1 (-1 + r) ht).summable
  simpa using hsum

private theorem goodCoeffs_derivCoeff {d : ℕ → ℝ} (hd : GoodCoeffs d) :
    GoodCoeffs (derivCoeff d) := by
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (hd.1 (n + 1)), fun r hr0 hr2 => ?_⟩
  let s : ℝ := (r + 2) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  have hs2 : s < 2 := by dsimp [s]; linarith
  let q : ℝ := r / s
  have hq0 : 0 ≤ q := div_nonneg hr0 hs_pos.le
  have hq1 : q < 1 := (div_lt_one hs_pos).mpr hrs
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    exact hq1
  have hpow1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  have hpow0 : Summable (fun n : ℕ => (n : ℝ) ^ 0 * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 0 hq_norm
  have hpow : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) := by
    refine (hpow1.add hpow0).congr fun n => ?_
    push_cast
    ring
  let M : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * q ^ m
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun m =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 m)
  have hM_le : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * q ^ n ≤ M := fun n =>
    hpow.le_tsum n fun m _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 m)
  have hs_shift : Summable (fun n : ℕ => d (n + 1) * s ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (hd.2 s hs_pos.le hs2)
  have hdom : Summable (fun n : ℕ => (M / s) * (d (n + 1) * s ^ (n + 1))) :=
    hs_shift.mul_left (M / s)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hd.1 (n + 1))) (pow_nonneg hr0 n))
    (fun n => ?_) hdom
  have hqs_pow : q ^ n * s ^ n = r ^ n := by
    rw [← mul_pow, div_mul_cancel₀ r hs_pos.ne']
  calc
    derivCoeff d n * r ^ n
      = (((n + 1 : ℕ) : ℝ) * q ^ n) * (d (n + 1) * s ^ n) := by
          simp only [derivCoeff]
          rw [← hqs_pow]
          ring
    _ ≤ M * (d (n + 1) * s ^ n) :=
          mul_le_mul_of_nonneg_right (hM_le n)
            (mul_nonneg (hd.1 (n + 1)) (pow_nonneg hs_pos.le n))
    _ = (M / s) * (d (n + 1) * s ^ (n + 1)) := by
          rw [pow_succ]
          field_simp [hs_pos.ne']

private theorem continuousOn_seriesEval {d : ℕ → ℝ} (hd : GoodCoeffs d) :
    ContinuousOn (seriesEval d) (Set.Ico (-1) 1) := by
  intro t ht
  let b : ℝ := (t + 1) / 2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hb0 : 0 ≤ 1 + b := by dsimp [b]; linarith [ht.1]
  have hb2 : 1 + b < 2 := by dsimp [b]; linarith [ht.2]
  have hcontK : ContinuousOn (seriesEval d) (Set.Icc (-1) b) := by
    refine continuousOn_tsum
      (fun n => (continuous_const.mul ((continuous_const.add continuous_id).pow n)).continuousOn)
      (hd.2 (1 + b) hb0 hb2) (fun n y hy => ?_)
    have hy0 : 0 ≤ 1 + y := by linarith [hy.1]
    have hyb : 1 + y ≤ 1 + b := by linarith [hy.2]
    rw [Real.norm_of_nonneg (mul_nonneg (hd.1 n) (pow_nonneg hy0 n))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyb n) (hd.1 n)
  have htK : t ∈ Set.Icc (-1) b := ⟨ht.1, htb.le⟩
  refine (hcontK t htK).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio b, isOpen_Iio, htb, fun y hy => ⟨hy.2.1, hy.1.le⟩⟩

private theorem hasDerivAt_seriesEval {d : ℕ → ℝ} (hd : GoodCoeffs d)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (seriesEval d) (seriesEval (derivCoeff d) t) t := by
  let b : ℝ := max (1 / 2) ((t + 1) / 2)
  have hb_half : (1 / 2 : ℝ) ≤ b := le_max_left _ _
  have htb : t < b := lt_of_lt_of_le (by linarith [ht.2]) (le_max_right _ _)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith [ht.2])
  let U : Set ℝ := Set.Ioo (-1) b
  have h0U : (0 : ℝ) ∈ U := ⟨by norm_num, by linarith⟩
  have htU : t ∈ U := ⟨ht.1, htb⟩
  let g : ℕ → ℝ → ℝ := fun n y => d n * (1 + y) ^ n
  let g' : ℕ → ℝ → ℝ
    | 0, _ => 0
    | n + 1, y => derivCoeff d n * (1 + y) ^ n
  let u : ℕ → ℝ
    | 0 => 0
    | n + 1 => derivCoeff d n * (1 + b) ^ n
  have hd' : GoodCoeffs (derivCoeff d) := goodCoeffs_derivCoeff hd
  have hu_shift : Summable (fun n : ℕ => derivCoeff d n * (1 + b) ^ n) :=
    hd'.2 (1 + b) (by linarith) (by linarith)
  have hu : Summable u := (HasSum.zero_add hu_shift.hasSum).summable
  have hg : ∀ n y, y ∈ U → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      simpa [g, g'] using hasDerivAt_const y (d 0)
    | succ n =>
      have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 y :=
        (hasDerivAt_id y).const_add 1
      have h2 : HasDerivAt (g (n + 1))
          (d (n + 1) * (((n + 1 : ℕ) : ℝ) * (1 + y) ^ n * 1)) y :=
        HasDerivAt.const_mul (d (n + 1)) (HasDerivAt.pow h1 (n + 1))
      convert h2 using 1
      simp only [g', derivCoeff]
      ring
  have hg' : ∀ n y, y ∈ U → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ n =>
      have hy0 : 0 ≤ 1 + y := by linarith [hy.1]
      have hyb : 1 + y ≤ 1 + b := by linarith [hy.2]
      have hdn : 0 ≤ derivCoeff d n := hd'.1 n
      dsimp [g', u]
      rw [abs_of_nonneg (mul_nonneg hdn (pow_nonneg hy0 n))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyb n) hdn
  have hg0 : Summable (fun n : ℕ => g n 0) := by
    simpa [g] using hd.2 1 (by norm_num) (by norm_num)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg hg' h0U hg0 htU
  have hst : Summable (fun n : ℕ => derivCoeff d n * (1 + t) ^ n) :=
    hd'.2 (1 + t) (by linarith [ht.1]) (by linarith [ht.2])
  have htsum : (∑' n : ℕ, g' n t) = seriesEval (derivCoeff d) t := by
    have hh : HasSum (fun n : ℕ => g' n t) (0 + seriesEval (derivCoeff d) t) :=
      HasSum.zero_add hst.hasSum
    simpa using hh.tsum_eq
  rw [htsum] at hderiv
  exact hderiv

private theorem deriv_seriesEval {d : ℕ → ℝ} (hd : GoodCoeffs d)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (seriesEval d) t = seriesEval (derivCoeff d) t :=
  (hasDerivAt_seriesEval hd ht).deriv

private theorem contDiffOn_seriesEval :
    ∀ (k : ℕ) {d : ℕ → ℝ}, GoodCoeffs d → ContDiffOn ℝ k (seriesEval d) (Set.Ioo (-1) 1)
  | 0, d, hd =>
    contDiffOn_zero.mpr ((continuousOn_seriesEval hd).mono Set.Ioo_subset_Ico_self)
  | k + 1, d, hd => by
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨?_, by simp, ?_⟩
    · intro y hy
      exact (hasDerivAt_seriesEval hd hy).differentiableAt.differentiableWithinAt
    · refine (contDiffOn_seriesEval k (goodCoeffs_derivCoeff hd)).congr ?_
      intro y hy
      exact deriv_seriesEval hd hy

private theorem seriesEval_nonneg {d : ℕ → ℝ} (hd : GoodCoeffs d)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ seriesEval d t := by
  have hy0 : 0 ≤ 1 + t := by linarith [ht.1]
  exact tsum_nonneg fun n => mul_nonneg (hd.1 n) (pow_nonneg hy0 n)

private theorem seriesEval_pos {d : ℕ → ℝ} (hd : GoodCoeffs d)
    {m : ℕ} (hm : 0 < d m) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < seriesEval d t := by
  have hy0 : 0 < 1 + t := by linarith [ht.1]
  have hy2 : 1 + t < 2 := by linarith [ht.2]
  have hsum : Summable (fun n : ℕ => d n * (1 + t) ^ n) :=
    hd.2 (1 + t) hy0.le hy2
  have hterm : 0 < d m * (1 + t) ^ m := mul_pos hm (pow_pos hy0 m)
  have hle : d m * (1 + t) ^ m ≤ seriesEval d t :=
    hsum.le_tsum m fun n _ => mul_nonneg (hd.1 n) (pow_nonneg hy0.le n)
  exact lt_of_lt_of_le hterm hle

private theorem taylor_strictness (f : ℝ → ℝ) (c : ℕ → ℝ)
    (hs : SeriesData f c) (hpos : PositiveAtLeast 2 c) :
    StrictAnalytic f := by
  have hc0 : GoodCoeffs c := goodCoeffs_of_seriesData hs
  have hc1 : GoodCoeffs (derivCoeff c) := goodCoeffs_derivCoeff hc0
  have hc2 : GoodCoeffs (derivCoeff (derivCoeff c)) := goodCoeffs_derivCoeff hc1
  have hc3 : GoodCoeffs (derivCoeff (derivCoeff (derivCoeff c))) := goodCoeffs_derivCoeff hc2
  have hfeq : Set.EqOn f (seriesEval c) physicalInterval := fun t ht =>
    (hs.1 t ht).tsum_eq.symm
  have hfeq_int : Set.EqOn f (seriesEval c) interiorInterval :=
    hfeq.mono Set.Ioo_subset_Ico_self
  have hcont : ContinuousOn f physicalInterval :=
    (continuousOn_seriesEval hc0).congr hfeq
  have hdiff3 : ContDiffOn ℝ 3 f interiorInterval :=
    (contDiffOn_seriesEval 3 hc0).congr hfeq_int
  have hderiv1_eq : ∀ t ∈ interiorInterval, deriv f t = seriesEval (derivCoeff c) t := by
    intro t ht
    have hev : f =ᶠ[𝓝 t] seriesEval c :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hfeq_int
    rw [hev.deriv_eq, deriv_seriesEval hc0 ht]
  have hderiv2_eq : ∀ t ∈ interiorInterval,
      (deriv^[2]) f t = seriesEval (derivCoeff (derivCoeff c)) t := by
    intro t ht
    change deriv (deriv f) t = _
    have hev : deriv f =ᶠ[𝓝 t] seriesEval (derivCoeff c) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hderiv1_eq
    rw [hev.deriv_eq, deriv_seriesEval hc1 ht]
  have hderiv3_eq : ∀ t ∈ interiorInterval,
      (deriv^[3]) f t = seriesEval (derivCoeff (derivCoeff (derivCoeff c))) t := by
    intro t ht
    change deriv ((deriv^[2]) f) t = _
    have hev : (deriv^[2]) f =ᶠ[𝓝 t] seriesEval (derivCoeff (derivCoeff c)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hderiv2_eq
    rw [hev.deriv_eq, deriv_seriesEval hc2 ht]
  obtain ⟨n0, hn0, hcn0⟩ := hpos
  let m : ℕ := n0 - 2
  have hm_eq : m + 2 = n0 := Nat.sub_add_cancel hn0
  have hd1_pos : 0 < derivCoeff c (m + 1) := by
    dsimp [derivCoeff]
    rw [hm_eq]
    have hn0_pos : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast (show 0 < n0 by omega)
    exact mul_pos hn0_pos hcn0
  have hd2_pos : 0 < derivCoeff (derivCoeff c) m := by
    dsimp [derivCoeff]
    rw [hm_eq]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hn0_pos : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast (show 0 < n0 by omega)
    exact mul_pos hm1_pos (mul_pos hn0_pos hcn0)
  have hd1 : ∀ t ∈ interiorInterval, 0 < deriv f t := by
    intro t ht
    rw [hderiv1_eq t ht]
    exact seriesEval_pos hc1 hd1_pos ht
  have hd2 : ∀ t ∈ interiorInterval, 0 < (deriv^[2]) f t := by
    intro t ht
    rw [hderiv2_eq t ht]
    exact seriesEval_pos hc2 hd2_pos ht
  have hd3 : ∀ t ∈ interiorInterval, 0 ≤ (deriv^[3]) f t := by
    intro t ht
    rw [hderiv3_eq t ht]
    exact seriesEval_nonneg hc3 ht
  have hmono : StrictMonoOn f physicalInterval := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (-1) 1) hcont fun x hx => ?_
    rw [interior_Ico] at hx
    exact hd1 x hx
  have hconv : StrictConvexOn ℝ physicalInterval f := by
    refine strictConvexOn_of_deriv2_pos (convex_Ico (-1) 1) hcont fun x hx => ?_
    rw [interior_Ico] at hx
    exact hd2 x hx
  exact ⟨hcont, hdiff3, hmono, hconv, fun t ht => ⟨hd1 t ht, hd2 t ht, hd3 t ht⟩⟩

private theorem hasSum_energy {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}
    (hs : SeriesData f c) (hX : Valid X) :
    HasSum (fun n : ℕ => c n * moment n X) (energy f X) := by
  have hp : ∀ p ∈ pairs, HasSum (fun n : ℕ => c n * (1 + ip X p.1 p.2) ^ n) (f (ip X p.1 p.2)) := by
    intro p hp
    have hlt : p.1 < p.2 := by simpa [pairs] using hp
    exact hs.1 (ip X p.1 p.2) (f1.bounds X hX p.1 p.2 hlt.ne)
  have hsum := hasSum_sum hp
  simpa only [energy, moment, Finset.mul_sum] using hsum

private theorem energy_compare (f : ℝ → ℝ) (c : ℕ → ℝ) (X Y : Config)
    (hs : SeriesData f c) (hX : Valid X) (hY : Valid Y)
    (hm : ∀ n : ℕ, moment n Y ≤ moment n X) :
    energy f Y ≤ energy f X := by
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (hm n) (hs.2 n))
    (hasSum_energy hs hY) (hasSum_energy hs hX)

private theorem energy_strict (f : ℝ → ℝ) (c : ℕ → ℝ) (X Y : Config)
    (hs : SeriesData f c) (hX : Valid X) (hY : Valid Y)
    (hm : ∀ n : ℕ, moment n Y ≤ moment n X)
    (hstrict : ∃ n : ℕ, 0 < c n ∧ moment n Y < moment n X) :
    energy f Y < energy f X := by
  obtain ⟨n0, hcn0, hmn0⟩ := hstrict
  have hdiff : HasSum (fun n : ℕ => c n * (moment n X - moment n Y)) (energy f X - energy f Y) := by
    simpa only [mul_sub] using (hasSum_energy hs hX).sub (hasSum_energy hs hY)
  have hpos : 0 < c n0 * (moment n0 X - moment n0 Y) :=
    mul_pos hcn0 (sub_pos.mpr hmn0)
  have hle : c n0 * (moment n0 X - moment n0 Y) ≤ energy f X - energy f Y :=
    le_hasSum hdiff n0 fun n _ => mul_nonneg (hs.2 n) (sub_nonneg.mpr (hm n))
  linarith

theorem f2 : TaylorAndComparison where
  strictness := taylor_strictness
  energyCompare := energy_compare
  energyStrict := energy_strict

end

end FivePointMonotone.Solutions.Foundation
