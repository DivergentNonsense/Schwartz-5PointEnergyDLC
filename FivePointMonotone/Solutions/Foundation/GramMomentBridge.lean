import FivePointMonotone.Solutions.Foundation.F11

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation
open scoped BigOperators

noncomputable section

private def sortedPair (a b : Fin 5) : Fin 5 × Fin 5 := (min a b, max a b)

private theorem sortedPair_mem {a b : Fin 5} (h : a ≠ b) :
    sortedPair a b ∈ pairs := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [sortedPair, pairs, min_eq_left h.le, max_eq_right h.le, h]
  · simp [sortedPair, pairs, min_eq_right h.le, max_eq_left h.le, h]

private theorem reverse_sorted (σ : Equiv.Perm (Fin 5)) (p : Fin 5 × Fin 5)
    (hp : p ∈ pairs) :
    sortedPair (σ.symm (min (σ p.1) (σ p.2))) (σ.symm (max (σ p.1) (σ p.2))) = p := by
  have h : p.1 < p.2 := by simpa [pairs] using hp
  rcases le_total (σ p.1) (σ p.2) with hσ | hσ
  · simp [sortedPair, min_eq_left hσ, max_eq_right hσ, min_eq_left h.le, max_eq_right h.le]
  · simp [sortedPair, min_eq_right hσ, max_eq_left hσ, min_eq_right h.le, max_eq_left h.le]

private theorem gramEnergy_perm (J : ℝ → ℝ) (g : GramEntries)
    (hsym : ∀ i j, g i j = g j i) (σ : Equiv.Perm (Fin 5)) :
    gramEnergy J (fun i j => g (σ i) (σ j)) = gramEnergy J g := by
  unfold gramEnergy
  refine Finset.sum_bij'
    (fun p _ => sortedPair (σ p.1) (σ p.2))
    (fun p _ => sortedPair (σ.symm p.1) (σ.symm p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact sortedPair_mem (fun h =>
      (show p.1 < p.2 by simpa [pairs] using hp).ne (σ.injective h))
  · intro p hp
    exact sortedPair_mem (fun h =>
      (show p.1 < p.2 by simpa [pairs] using hp).ne (σ.symm.injective h))
  · intro p hp
    exact reverse_sorted σ p hp
  · intro p hp
    exact reverse_sorted σ.symm p hp
  · intro p hp
    have h : p.1 < p.2 := by simpa [pairs] using hp
    rcases lt_trichotomy (σ p.1) (σ p.2) with hσ | hσ | hσ
    · simp [sortedPair, min_eq_left hσ.le, max_eq_right hσ.le]
    · exact (h.ne (σ.injective hσ)).elim
    · simp [sortedPair, min_eq_right hσ.le, max_eq_left hσ.le, hsym]

private theorem gramOrbitAverage_sub_const (p : GramEntries → ℝ) (g : GramEntries) (c : ℝ) :
    gramOrbitAverage (fun h => p h - c) g = gramOrbitAverage p g - c := by
  unfold gramOrbitAverage
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  ring_nf

private theorem energy_two_pow (n : ℕ) (X : Config) :
    energy (fun t => (2 * (1 + t)) ^ n) X = 2 ^ n * moment n X := by
  simp only [energy, moment, mul_pow, Finset.mul_sum]

theorem gramMoment_of_defect (n : ℕ) (terms : List GramSOSTerm) (D : ℕ) (hD : 0 < D)
    (hw : ∀ t ∈ terms, t.hasNonnegativeWeight)
    (hzero : ∀ g, UnitDiagonalSymmetric g →
      gramOrbitAverage
        (fun h => (D : ℝ) *
          ((1 / 256 : ℝ) * rigiditySquares h +
            (terms.map (GramSOSTerm.eval h)).sum -
              (gramEnergy (fun q => q ^ n) h -
                ((0 : ℝ) ^ n + 3 * 1 ^ n + 6 * 2 ^ n)))) g = 0) :
    MomentBound n := by
  have hcert : GramSOSIdentity (fun q : ℝ => q ^ n) (1 / 256 : ℚ) terms := by
    intro g hg
    let A : GramEntries → ℝ := fun h =>
      (1 / 256 : ℝ) * rigiditySquares h + (terms.map (GramSOSTerm.eval h)).sum
    let C : ℝ := gramEnergy (fun q : ℝ => q ^ n) g -
      ((0 : ℝ) ^ n + 3 * 1 ^ n + 6 * 2 ^ n)
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hperm (σ : Equiv.Perm (Fin 5)) :
        gramEnergy (fun q : ℝ => q ^ n) (fun i j => g (σ i) (σ j)) =
          gramEnergy (fun q : ℝ => q ^ n) g :=
      gramEnergy_perm _ g hg.2 σ
    have hdefect :
        (D : ℝ) * gramOrbitAverage (fun h => A h - C) g = 0 := by
      have hsum : (∑ σ : Equiv.Perm (Fin 5),
          (A (fun i j => g (σ i) (σ j)) - C)) = 0 := by
        have hz := hzero g hg
        unfold gramOrbitAverage at hz
        dsimp [A, C] at hz
        simp_rw [hperm] at hz
        have hz' := (div_eq_zero_iff.mp hz).resolve_right (by norm_num : (120 : ℝ) ≠ 0)
        rw [← Finset.mul_sum] at hz'
        exact (mul_eq_zero.mp hz').resolve_left hD'
      unfold gramOrbitAverage
      change (D : ℝ) *
        ((∑ σ : Equiv.Perm (Fin 5),
          (A (fun i j => g (σ i) (σ j)) - C)) / 120) = 0
      rw [hsum]
      norm_num
    have havg : gramOrbitAverage (fun h => A h - C) g = 0 :=
      (mul_eq_zero.mp hdefect).resolve_left hD'
    rw [gramOrbitAverage_sub_const] at havg
    linarith
  exact fun X hX => by
    have h := f11.certified (fun q : ℝ => q ^ n) (1 / 256 : ℚ) terms
      (by norm_num) hw hcert X hX
    simpa only [energy_two_pow,
      mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n),
      mul_right_inj' (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))] using h

end
end FivePointMonotone.Solutions.Foundation
