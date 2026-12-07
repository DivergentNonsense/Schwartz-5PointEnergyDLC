import FivePointMonotone.TaskStatements.Main
import FivePointMonotone.Solutions.Foundation.F10

namespace FivePointMonotone.Solutions.Main
open FivePointMonotone.Main FivePointMonotone.Foundation
open FivePointMonotone.Solutions.Foundation Set
noncomputable section

namespace Halfline

/-- A positive multiple of a nonconstant half-line potential can be
added to any finite-interval potential, however small the multiplier.
Every positive-order coefficient of the resulting expansion is positive. -/
theorem mixture {V W : ℝ → ℝ} (hv : PositiveHalfline V) (hw : FiniteCM W)
    {a : ℝ} (ha : 0 < a) :
    ∃ c, SeriesData (pullbackPotential (fun s => a * V s + W s)) c ∧
      ∀ n : ℕ, 0 < n → 0 < c n := by
  obtain ⟨u,hu,hpos⟩ := f10.expansion V hv
  obtain ⟨v,hw'⟩ := f9.atEndpoint _ (f9.fromPhysical W hw)
  refine ⟨fun n => a * u n + v n,⟨?_,fun n =>
    add_nonneg (mul_nonneg ha.le (hu.2 n)) (hw'.2 n)⟩,fun n hn =>
      add_pos_of_pos_of_nonneg (mul_pos ha (hpos n hn)) (hw'.2 n)⟩
  intro t ht
  simpa only [pullbackPotential,add_mul,mul_assoc] using
    ((hu.1 t ht).mul_left a).add (hw'.1 t ht)

theorem classify_mixture (high : HighMinimumReduction) {V W : ℝ → ℝ}
    (hv : PositiveHalfline V) (hw : FiniteCM W) {a : ℝ} (ha : 0 < a) :
    HighClassification (pullbackPotential (fun s => a * V s + W s)) := by
  obtain ⟨c,hc,hpos⟩ := mixture hv hw ha
  exact high _ c hc ⟨7,le_rfl,hpos 7 (by decide)⟩

/-- In particular, continuity at the finite endpoint uses only
continuity at the interior point 4 of the half-line. -/
lemma restrict {V : ℝ → ℝ} (hv : PositiveHalfline V) : FiniteCM V := by
  refine ⟨hv.1.mono Ioo_subset_Ioi_self,?_,fun n s hs => hv.2.1 n s hs.1⟩
  exact (hv.1.continuousOn.continuousAt
    (isOpen_Ioi.mem_nhds (show (4 : ℝ) ∈ Ioi 0 by norm_num))).continuousWithinAt

end Halfline

/-- Direct route through the high-coefficient reduction. -/
theorem m2_of (high : HighMinimumReduction) : PositiveHalfLineClassification := by
  intro V hv
  obtain ⟨c,hc,hpos⟩ := f10.expansion V hv
  exact high _ c hc ⟨7,le_rfl,hpos 7 (by decide)⟩

/-- Alternatively use the universal quantifier over expansions in
the interval theorem. No uniqueness of Taylor coefficients is needed. -/
theorem m2_from_interval (finite : FiniteIntervalClassification) :
    PositiveHalfLineClassification := by
  intro V hv
  obtain ⟨c,hc,hpos⟩ := f10.expansion V hv
  have branches := (finite V (Halfline.restrict hv)).2 c hc.2 hc.1
  exact branches.2.2.2 ⟨7,le_rfl,hpos 7 (by decide)⟩

end
end FivePointMonotone.Solutions.Main
