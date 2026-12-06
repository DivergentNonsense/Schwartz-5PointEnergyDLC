import FivePointMonotone.TaskStatements.Foundation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation
open scoped BigOperators

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def toE3 : Point →ₗ[ℝ] E3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap

private def ofE3 : E3 →ₗ[ℝ] Point :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap

private theorem ofE3_toE3 (u : Point) : ofE3 (toE3 u) = u :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).apply_symm_apply u

private theorem inner_toE3 (u v : Point) :
    inner ℝ (toE3 u) (toE3 v) = dot u v := by
  simp [toE3, PiLp.inner_apply, dot, mul_comm]

private def linCombE3 (V : Config) : (Fin 5 → ℝ) →ₗ[ℝ] E3 where
  toFun c := ∑ i : Fin 5, c i • toE3 (V i)
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, mul_smul]

private theorem linCombE3_single (V : Config) (i : Fin 5) :
    linCombE3 V (Pi.single i 1) = toE3 (V i) := by
  simp [linCombE3, Pi.single_apply]

private theorem inner_linCombE3 (V : Config) (c d : Fin 5 → ℝ) :
    inner ℝ (linCombE3 V c) (linCombE3 V d) =
      ∑ i : Fin 5, ∑ j : Fin 5, c i * d j * ip V i j := by
  change inner ℝ (∑ i : Fin 5, c i • toE3 (V i)) (∑ j : Fin 5, d j • toE3 (V j)) = _
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_toE3, ip]
  ring

private theorem norm_linCombE3_eq {X Z : Config}
    (h : ∀ i j : Fin 5, ip X i j = ip Z i j) (c : Fin 5 → ℝ) :
    ‖linCombE3 X c‖ = ‖linCombE3 Z c‖ := by
  have hsq : ‖linCombE3 X c‖ ^ 2 = ‖linCombE3 Z c‖ ^ 2 := by
    have hx := norm_sq_eq_re_inner (𝕜 := ℝ) (linCombE3 X c)
    have hz := norm_sq_eq_re_inner (𝕜 := ℝ) (linCombE3 Z c)
    simp only [RCLike.re_to_real, inner_linCombE3, h] at hx hz
    exact hx.trans hz.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem gram_realizable (X Y : Config) (π : Equiv.Perm (Fin 5)) :
    (∀ i j, ip X i j = ip Y (π i) (π j)) ↔
      ∃ L : Point →ₗ[ℝ] Point, OrthogonalMap L ∧ ∀ i, X i = L (Y (π i)) := by
  constructor
  · intro h
    let Z : Config := fun i => Y (π i)
    have hXZ : ∀ i j, ip X i j = ip Z i j := h
    let ΦZ := linCombE3 Z
    let ΦX := linCombE3 X
    have hker : LinearMap.ker ΦZ ≤ LinearMap.ker ΦX := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      have hnorm : ‖ΦX c‖ = ‖ΦZ c‖ := norm_linCombE3_eq hXZ c
      rw [hc, norm_zero, norm_eq_zero] at hnorm
      exact hnorm
    let S : Submodule ℝ E3 := LinearMap.range ΦZ
    let L0_lin : S →ₗ[ℝ] E3 :=
      ((LinearMap.ker ΦZ).liftQ ΦX hker).comp ΦZ.quotKerEquivRange.symm.toLinearMap
    have hL0_apply : ∀ c : Fin 5 → ℝ,
        L0_lin ⟨ΦZ c, LinearMap.mem_range_self ΦZ c⟩ = ΦX c := by
      intro c
      change (ΦZ.ker.liftQ ΦX hker) (ΦZ.quotKerEquivRange.symm ⟨ΦZ c, _⟩) = ΦX c
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    have hL0_norm : ∀ s : S, ‖L0_lin s‖ = ‖s‖ := by
      rintro ⟨v, c, rfl⟩
      have hv : ‖(⟨ΦZ c, LinearMap.mem_range_self ΦZ c⟩ : S)‖ = ‖ΦZ c‖ := rfl
      rw [hL0_apply c, hv]
      exact norm_linCombE3_eq hXZ c
    let L0 : S →ₗᵢ[ℝ] E3 :=
      { toLinearMap := L0_lin
        norm_map' := hL0_norm }
    let L_ext : E3 →ₗᵢ[ℝ] E3 := L0.extend
    let L : Point →ₗ[ℝ] Point := ofE3.comp (L_ext.toLinearMap.comp toE3)
    refine ⟨L, ?_, ?_⟩
    · intro u v
      have h1 : toE3 (L u) = L_ext (toE3 u) := by
        simp [L, toE3, ofE3]
      have h2 : toE3 (L v) = L_ext (toE3 v) := by
        simp [L, toE3, ofE3]
      rw [← inner_toE3 (L u) (L v), h1, h2, L_ext.inner_map_map, inner_toE3]
    · intro i
      have hmem : toE3 (Z i) ∈ S := ⟨Pi.single i 1, linCombE3_single Z i⟩
      have hext : L_ext (toE3 (Z i)) = L0 ⟨toE3 (Z i), hmem⟩ :=
        L0.extend_apply ⟨toE3 (Z i), hmem⟩
      have hval : L0 ⟨toE3 (Z i), hmem⟩ = toE3 (X i) := by
        have hs : (⟨toE3 (Z i), hmem⟩ : S) =
            ⟨ΦZ (Pi.single i 1), LinearMap.mem_range_self ΦZ (Pi.single i 1)⟩ :=
          Subtype.ext (linCombE3_single Z i).symm
        rw [hs]
        exact (hL0_apply (Pi.single i 1)).trans (linCombE3_single X i)
      have hLX : L (Y (π i)) = X i := by
        change ofE3 (L_ext (toE3 (Z i))) = X i
        rw [hext, hval, ofE3_toE3]
      exact hLX.symm
  · rintro ⟨L, hL, hXY⟩ i j
    simp only [ip, hXY i, hXY j]
    exact hL (Y (π i)) (Y (π j))

private theorem orthogonalMap_iff_toMatrix (L : Point →ₗ[ℝ] Point) :
    OrthogonalMap L ↔ (LinearMap.toMatrix' L).transpose * LinearMap.toMatrix' L = 1 := by
  let q := LinearMap.toMatrix' L
  have hq : ∀ v : Point, q.mulVec v = L v := fun v => Matrix.toLin'_toMatrix' L ▸ rfl
  constructor
  · intro hL
    ext a b
    have hab := hL (Pi.single a 1) (Pi.single b 1)
    rw [← hq, ← hq] at hab
    have hmul : (q.transpose * q) a b = dot (q.mulVec (Pi.single a 1)) (q.mulVec (Pi.single b 1)) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, dot, Pi.single_apply]
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) a b = dot (Pi.single a 1) (Pi.single b 1) := by
      rcases eq_or_ne a b with rfl | h
      · simp [dot, Pi.single_apply]
      · simp [h, h.symm, dot, Pi.single_apply]
    exact hmul.trans (hab.trans hone.symm)
  · intro hqt u v
    rw [← hq u, ← hq v]
    change dotProduct (q.mulVec u) (q.mulVec v) = dotProduct u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hqt, Matrix.one_mulVec]

private theorem gram_congruent_iff (X Y : Config) :
    Congruent X Y ↔ ∃ π : Equiv.Perm (Fin 5), ∀ i j, ip X i j = ip Y (π i) (π j) := by
  constructor
  · rintro ⟨q, σ, hqt, hXY⟩
    refine ⟨σ, (gram_realizable X Y σ).mpr ⟨Matrix.toLin' q, ?_, ?_⟩⟩
    · rw [orthogonalMap_iff_toMatrix, LinearMap.toMatrix'_toLin']
      exact hqt
    · intro i
      exact hXY i
  · rintro ⟨π, hgram⟩
    obtain ⟨L, hL, hXY⟩ := (gram_realizable X Y π).mp hgram
    refine ⟨LinearMap.toMatrix' L, π, (orthogonalMap_iff_toMatrix L).mp hL, ?_⟩
    intro i
    have hmul : (LinearMap.toMatrix' L).mulVec (Y (π i)) = L (Y (π i)) := by
      change Matrix.toLin' (LinearMap.toMatrix' L) (Y (π i)) = L (Y (π i))
      rw [Matrix.toLin'_toMatrix']
    rw [hmul]
    exact hXY i

private theorem gram_unique (X Y : Config) (π : Equiv.Perm (Fin 5)) (L K : Point →ₗ[ℝ] Point)
    (hspan : Submodule.span ℝ (Set.range Y) = ⊤)
    (hL : ∀ i, X i = L (Y (π i))) (hK : ∀ i, X i = K (Y (π i))) : L = K := by
  apply LinearMap.ext
  intro v
  have hv : v ∈ Submodule.span ℝ (Set.range Y) := by
    rw [hspan]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    have hj : Y j = Y (π (π.symm j)) := by simp
    rw [hj, ← hL (π.symm j), ← hK (π.symm j)]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro r x _ hx
    simp [hx]

theorem f7 : GramCongruence where
  congruent_iff := gram_congruent_iff
  realizable := gram_realizable
  unique := gram_unique

end

end FivePointMonotone.Solutions.Foundation
