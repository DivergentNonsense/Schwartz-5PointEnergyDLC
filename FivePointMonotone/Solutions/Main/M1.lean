import FivePointMonotone.TaskStatements.Main
import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F9
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace FivePointMonotone.Solutions.Main
open FivePointMonotone.Main FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Foundation
open scoped Matrix
noncomputable section

namespace Moments

variable {f : ℝ → ℝ} {c : ℕ → ℝ} {X Y : Config}

lemma series (hf : SeriesData f c) (hx : Valid X) :
    HasSum (fun n : ℕ => c n * moment n X) (energy f X) := by
  have h (e) (he : e ∈ pairs) :
      HasSum (fun n => c n * (1 + ip X e.1 e.2)^n) (f (ip X e.1 e.2)) :=
    hf.1 _ (f1.bounds _ hx _ _ (Finset.mem_filter.mp he).2.ne)
  simpa only [energy,moment,Finset.mul_sum] using hasSum_sum h

/-- If Y minimizes every moment with a positive coefficient, the
minimizers of the series are exactly the simultaneous minimizers of
those moments. The support may be infinite and need not be an interval. -/
theorem common_minimum (hf : SeriesData f c) (hy : Valid Y)
    (lower : ∀ n, 0 < c n → ∀ Z, Valid Z → moment n Y ≤ moment n Z) (hx : Valid X) :
    IsMinimizer f X ↔ ∀ n, 0 < c n → moment n X = moment n Y := by
  have le (Z) (hz : Valid Z) (n) : c n * moment n Y ≤ c n * moment n Z := by
    rcases (hf.2 n).eq_or_lt with e | h
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (lower n h Z hz) h.le
  constructor
  · intro hm n hn
    have hd := (series hf hx).sub (series hf hy)
    have hl := le_hasSum hd n (fun i _ => sub_nonneg.mpr (le X hx i))
    exact le_antisymm (le_of_mul_le_mul_left
      (sub_nonpos.mp (hl.trans (sub_nonpos.mpr (hm.2 Y hy)))) hn) (lower n hn X hx)
  · intro eq
    refine ⟨hx,fun Z hz => hasSum_le ?_ (series hf hx) (series hf hz)⟩
    intro n
    rcases (hf.2 n).eq_or_lt with e | h
    · simp [← e]
    · rw [eq n h]
      exact le Z hz n

lemma zero (X Y : Config) : moment 0 X = moment 0 Y := by simp [moment]

lemma first (hx : Valid X) :
    moment 1 tbp ≤ moment 1 X ∧ (moment 1 X = moment 1 tbp ↔ Centered X) := by
  have e : moment 1 X - moment 1 tbp = (centroidSum X ⬝ᵥ centroidSum X) / 2 := by
    rw [f1.momentOne X hx.1, f1.momentT 1 (by decide)]
    unfold dot dotProduct
    norm_num
    ring
  constructor
  · apply sub_nonneg.mp
    rw [e]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)
  · rw [← sub_eq_zero,e,div_eq_zero_iff,dotProduct_self_eq_zero]
    simp [Centered]

theorem constant (hf : SeriesData f c) (hc : ConstantCoefficients c) (hx : Valid X) :
    IsMinimizer f X := by
  have only_zero (n) (hn : 0 < c n) : n = 0 :=
    Classical.byContradiction fun h => hn.ne' (hc n (Nat.one_le_iff_ne_zero.mpr h))
  apply (common_minimum hf f1.tbpValid _ hx).mpr
  · intro n hn
    rw [only_zero n hn,zero X tbp]
  · intro n hn Z _
    rw [only_zero n hn,zero Z tbp]

theorem affine (hf : SeriesData f c) (hc : AffineCoefficients c) (hx : Valid X) :
    IsMinimizer f X ↔ Centered X := by
  have cases (n) (hn : 0 < c n) : n = 0 ∨ n = 1 := by
    have : ¬ 2 ≤ n := fun h => hn.ne' (hc.2 n h)
    omega
  have lo (n) (hn : 0 < c n) (Z) (hz : Valid Z) : moment n tbp ≤ moment n Z := by
    rcases cases n hn with rfl | rfl
    · exact (zero _ _).le
    · exact (first hz).1
  rw [common_minimum hf f1.tbpValid lo hx]
  refine ⟨fun h => (first hx).2.mp (h 1 hc.1),?_⟩
  intro h n hn
  rcases cases n hn with rfl | rfl
  · exact zero _ _
  · exact (first hx).2.mpr h

/-- A single active nonlinear moment gives rigidity. Only the active
orders need sharp estimates. -/
theorem rigid (hf : SeriesData f c) (hp : PositiveAtLeast 2 c)
    (bounds : ∀ n, 2 ≤ n → 0 < c n → MomentBound n) (hx : Valid X) :
    IsMinimizer f X ↔ Congruent X tbp := by
  have lo (n) (hn : 0 < c n) (Z) (hz : Valid Z) : moment n tbp ≤ moment n Z := by
    rcases n with _ | (_ | n)
    · exact (zero _ _).le
    · exact (first hz).1
    · exact (bounds _ (by omega) hn _ hz.1).1
  constructor
  · intro hm
    obtain ⟨n,hn,hc⟩ := hp
    exact (bounds n hn hc _ hx.1).2.mp ((common_minimum hf f1.tbpValid lo hx).mp hm n hc)
  · intro he
    have ht := (common_minimum hf f1.tbpValid lo f1.tbpValid).mpr (fun _ _ => rfl)
    refine ⟨hx,fun Z hz => ?_⟩
    rw [f1.congruentEnergy f _ _ he]
    exact ht.2 Z hz

end Moments

theorem m1_of (low : LowMomentBounds) (five : FifthMomentBound) (six : SixthMomentBound)
    (high : HighMinimumReduction) : FiniteIntervalClassification := by
  intro V hv
  obtain ⟨c,hc⟩ := f9.atEndpoint _ (f9.fromPhysical V hv)
  refine ⟨⟨c,hc.2,hc.1⟩,?_⟩
  intro a ha ht
  have hf : SeriesData (pullbackPotential V) a := ⟨ht,ha⟩
  refine ⟨fun h _ hx => Moments.constant hf h hx,fun h _ hx => Moments.affine hf h hx,
    ?_,high _ _ hf⟩
  rintro ⟨cut,⟨k,hk,_,hp⟩⟩ X hx
  apply Moments.rigid hf ⟨k,hk,hp⟩ _ hx
  intro n hn hpos
  have hlt : ¬ 7 ≤ n := fun e => hpos.ne' (cut n e)
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact low.second
  · exact low.third
  · exact low.fourth
  · exact five
  · exact six

end
end FivePointMonotone.Solutions.Main
