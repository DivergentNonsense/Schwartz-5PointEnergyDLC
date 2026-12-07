import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F7
import FivePointMonotone.Solutions.Foundation.F8
import FivePointMonotone.Solutions.Geometry.G3
import FivePointMonotone.Solutions.Geometry.G4
import FivePointMonotone.Solutions.Geometry.G14
import FivePointMonotone.Solutions.Geometry.G17
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Foundation FivePointMonotone.Geometry
open Set
open scoped BigOperators

noncomputable section

/-! ### Dot-product algebra -/

private theorem g5_dot_comm (x y : Point) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem g5_dot_add_right (x y z : Point) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Fin.sum_univ_three, Pi.add_apply]
  ring

private theorem g5_dot_sub_right (x y z : Point) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Fin.sum_univ_three, Pi.sub_apply]
  ring

private theorem g5_dot_smul_right (x y : Point) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

private theorem g5_dot_add_left (x y z : Point) : dot (x + y) z = dot x z + dot y z := by
  rw [g5_dot_comm, g5_dot_add_right, g5_dot_comm z, g5_dot_comm z]

private theorem g5_dot_sub_left (x y z : Point) : dot (x - y) z = dot x z - dot y z := by
  rw [g5_dot_comm, g5_dot_sub_right, g5_dot_comm z, g5_dot_comm z]

private theorem g5_dot_smul_left (x y : Point) (c : ℝ) : dot (c • x) y = c * dot x y := by
  rw [g5_dot_comm, g5_dot_smul_right, g5_dot_comm]

private theorem g5_dot_self_nonneg (x : Point) : 0 ≤ dot x x := by
  unfold dot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

private theorem g5_dot_self_eq_zero {x : Point} (h : dot x x = 0) : x = 0 := by
  have hk : ∀ k ∈ Finset.univ, x k * x k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 h
  funext k
  exact mul_self_eq_zero.1 (hk k (Finset.mem_univ _))

/-! ### Congruence bookkeeping -/

private theorem g5_trans {X Y Z : Config} (h1 : Congruent X Y) (h2 : Congruent Y Z) :
    Congruent X Z := by
  obtain ⟨π₁, hπ₁⟩ := (FivePointMonotone.Solutions.Foundation.f7.congruent_iff X Y).1 h1
  obtain ⟨π₂, hπ₂⟩ := (FivePointMonotone.Solutions.Foundation.f7.congruent_iff Y Z).1 h2
  refine (FivePointMonotone.Solutions.Foundation.f7.congruent_iff X Z).2 ⟨π₁.trans π₂, ?_⟩
  intro i j
  rw [hπ₁, hπ₂]
  rfl

/-- Extend a relabelling of the three fixed points to the five points. -/
private def g5Ext (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr π (Equiv.refl (Fin 2)))).trans finSumFinEquiv

private theorem g5Ext_castAdd (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    g5Ext π (Fin.castAdd 2 i) = Fin.castAdd 2 (π i) := by
  fin_cases i <;> rfl

private theorem g5Ext_natAdd (π : Equiv.Perm (Fin 3)) (k : Fin 2) :
    g5Ext π (Fin.natAdd 3 k) = Fin.natAdd 3 k := by
  fin_cases k <;> rfl

private theorem g5_fin5 (i : Fin 5) :
    (∃ i' : Fin 3, i = Fin.castAdd 2 i') ∨ ∃ k : Fin 2, i = Fin.natAdd 3 k := by
  fin_cases i
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

/-! ### Gram data of a mirror configuration -/

private theorem g5_mc_castAdd (u : Triple) (n m : Point) (i : Fin 3) :
    mirrorConfig u n m (Fin.castAdd 2 i) = u i := by
  fin_cases i <;> rfl

private theorem g5_mc_natAdd (u : Triple) (n m : Point) (k : Fin 2) :
    mirrorConfig u n m (Fin.natAdd 3 k) =
      m + ((-1 : ℝ) ^ (k : ℕ) * Real.sqrt (1 - dot m m)) • n := by
  fin_cases k
  · simp [mirrorConfig]
  · simp [mirrorConfig, sub_eq_add_neg, neg_smul]

private theorem g5_ip_cc (u : Triple) (n m : Point) (i j : Fin 3) :
    ip (mirrorConfig u n m) (Fin.castAdd 2 i) (Fin.castAdd 2 j) = dot (u i) (u j) := by
  simp only [ip, g5_mc_castAdd]

private theorem g5_ip_cn {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n) (i : Fin 3)
    (k : Fin 2) : ip (mirrorConfig u n m) (Fin.castAdd 2 i) (Fin.natAdd 3 k) = dot (u i) m := by
  simp only [ip, g5_mc_castAdd, g5_mc_natAdd, g5_dot_add_right, g5_dot_smul_right]
  rw [g5_dot_comm (u i) n, (hu.2.2 i).2]
  ring

private theorem g5_ip_nc {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n) (k : Fin 2)
    (i : Fin 3) : ip (mirrorConfig u n m) (Fin.natAdd 3 k) (Fin.castAdd 2 i) = dot (u i) m := by
  rw [ip, g5_dot_comm]
  exact g5_ip_cn hu i k

private theorem g5_ip_nn {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n)
    (hm : m ∈ mirrorDisk n) (k l : Fin 2) :
    ip (mirrorConfig u n m) (Fin.natAdd 3 k) (Fin.natAdd 3 l) =
      if k = l then 1 else 2 * dot m m - 1 := by
  have hn : dot n n = 1 := hu.1
  have hmn : dot m n = 0 := by rw [g5_dot_comm]; exact hm.1
  have hs : Real.sqrt (1 - dot m m) ^ 2 = 1 - dot m m := Real.sq_sqrt (by linarith [hm.2])
  simp only [ip, g5_mc_natAdd, g5_dot_add_right, g5_dot_add_left, g5_dot_smul_right,
    g5_dot_smul_left, hn, hmn, g5_dot_comm n m]
  fin_cases k <;> fin_cases l <;> simp <;> nlinarith [hs]

/-- Two mirror configurations with the same labelled data are congruent. -/
private theorem g5_mirror_congr {u u' : Triple} {n n' m m' : Point} (hu : UnitPlaneTriple u n)
    (hm : m ∈ mirrorDisk n) (hu' : UnitPlaneTriple u' n') (hm' : m' ∈ mirrorDisk n')
    (π : Equiv.Perm (Fin 3)) (hG : ∀ i j, dot (u i) (u j) = dot (u' (π i)) (u' (π j)))
    (hc : ∀ i, dot (u i) m = dot (u' (π i)) m') (hs : dot m m = dot m' m') :
    Congruent (mirrorConfig u n m) (mirrorConfig u' n' m') := by
  refine (FivePointMonotone.Solutions.Foundation.f7.congruent_iff _ _).2 ⟨g5Ext π, fun i j => ?_⟩
  rcases g5_fin5 i with ⟨i', rfl⟩ | ⟨k, rfl⟩ <;> rcases g5_fin5 j with ⟨j', rfl⟩ | ⟨l, rfl⟩
  · rw [g5Ext_castAdd, g5Ext_castAdd, g5_ip_cc, g5_ip_cc, hG]
  · rw [g5Ext_castAdd, g5Ext_natAdd, g5_ip_cn hu, g5_ip_cn hu', hc]
  · rw [g5Ext_natAdd, g5Ext_castAdd, g5_ip_nc hu, g5_ip_nc hu', hc]
  · rw [g5Ext_natAdd, g5Ext_natAdd, g5_ip_nn hu hm, g5_ip_nn hu' hm', hs]

/-! ### The reference configuration -/

/-- The normal of the reference plane. -/
private def g5e3 : Point := ![0, 0, 1]

private theorem g5_ref_dot {b : ℝ} (hb : b ^ 2 ≤ 1) :
    (∀ i, dot (triangleReference b i) (triangleReference b i) = 1) ∧
      dot (triangleReference b 0) (triangleReference b 1) = -b ∧
      dot (triangleReference b 0) (triangleReference b 2) = -b ∧
      dot (triangleReference b 1) (triangleReference b 2) = 2 * b ^ 2 - 1 := by
  have hs : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [dot, triangleReference, Fin.sum_univ_three] <;> nlinarith [hs]
  · simp [dot, triangleReference, Fin.sum_univ_three]
  · simp [dot, triangleReference, Fin.sum_univ_three]
  · simp [dot, triangleReference, Fin.sum_univ_three]
    nlinarith [hs]

private theorem g5_ref_unit {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    UnitPlaneTriple (triangleReference b) g5e3 := by
  have hspos : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨hunit, -, -, -⟩ := g5_ref_dot (b := b) (by nlinarith)
  refine ⟨by simp [dot, g5e3, Fin.sum_univ_three], ?_, fun i => ⟨hunit i, ?_⟩⟩
  · intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;> simp [triangleReference] at h0 h1 ⊢ <;> linarith
  · fin_cases i <;> simp [dot, triangleReference, g5e3, Fin.sum_univ_three]

private theorem g5_refMid_dot (a : ℝ) :
    dot (referenceMidpoint a) (referenceMidpoint a) = a ^ 2 := by
  simp [dot, referenceMidpoint, Fin.sum_univ_three]
  ring

private theorem g5_refMid_disk {a : ℝ} (ha : a ^ 2 < 1) :
    referenceMidpoint a ∈ mirrorDisk g5e3 := by
  refine ⟨by simp [dot, g5e3, referenceMidpoint, Fin.sum_univ_three], ?_⟩
  rw [g5_refMid_dot]
  exact ha

private theorem g5_refMid_eq (a b : ℝ) :
    referenceMidpoint a = (-a) • triangleReference b 0 := by
  funext k
  fin_cases k <;> simp [referenceMidpoint, triangleReference]

/-- The reference mirror configuration is the two-depth configuration `D(a, b)`. -/
private theorem g5_ref_depth (a b : ℝ) :
    Congruent (mirrorConfig (triangleReference b) g5e3 (referenceMidpoint a)) (depthConfig a b) := by
  refine ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], Equiv.swap 1 3 * Equiv.swap 2 4, ?_, fun i => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · unfold mirrorConfig
    rw [g5_refMid_dot]
    funext k
    fin_cases i <;> fin_cases k <;>
      simp [depthConfig, triangleReference, referenceMidpoint, g5e3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Equiv.swap_apply_def, Equiv.Perm.mul_apply]

/-- The same configuration with the two depths exchanged, `D(b, a)`. -/
private theorem g5_ref_depth' (a b : ℝ) :
    Congruent (mirrorConfig (triangleReference b) g5e3 (referenceMidpoint a)) (depthConfig b a) := by
  refine ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], Equiv.refl _, ?_, fun i => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · unfold mirrorConfig
    rw [g5_refMid_dot]
    funext k
    fin_cases i <;> fin_cases k <;>
      simp [depthConfig, triangleReference, referenceMidpoint, g5e3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]

/-! ### Energies -/

private theorem g5_mirrorEnergy_split (f : ℝ → ℝ) (u : Triple) (m : Point) :
    mirrorEnergy f u m = triangleEdges f u + mirrorPairEnergy f u m := by
  unfold mirrorEnergy mirrorPairEnergy
  ring

private theorem g5_ref_energy (f : ℝ → ℝ) (a : ℝ) {b : ℝ} (hb : b ^ 2 ≤ 1) :
    triangleEdges f (triangleReference b) +
        mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) = depthEnergy f a b := by
  obtain ⟨-, r01, r02, r12⟩ := g5_ref_dot hb
  have m0 : dot (referenceMidpoint a) (triangleReference b 0) = -a := by
    simp [dot, referenceMidpoint, triangleReference, Fin.sum_univ_three]
  have m1 : dot (referenceMidpoint a) (triangleReference b 1) = a * b := by
    simp [dot, referenceMidpoint, triangleReference, Fin.sum_univ_three]
  have m2 : dot (referenceMidpoint a) (triangleReference b 2) = a * b := by
    simp [dot, referenceMidpoint, triangleReference, Fin.sum_univ_three]
  have e : triangleEdges f (triangleReference b) = f (2 * b ^ 2 - 1) + f (-b) + f (-b) := by
    simp only [triangleEdges, triangleOpposite, Fin.sum_univ_three]
    norm_num
    rw [r12, g5_dot_comm, r02, r01]
  unfold mirrorPairEnergy depthEnergy
  rw [e, Fin.sum_univ_three, m0, m1, m2, g5_refMid_dot]
  ring

private theorem g5_depthEnergy_symm (f : ℝ → ℝ) (a b : ℝ) :
    depthEnergy f a b = depthEnergy f b a := by
  unfold depthEnergy
  rw [mul_comm a b]
  ring

private theorem g5_energy_depth (f : ℝ → ℝ) {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
    energy f (depthConfig a b) = depthEnergy f a b :=
  FivePointMonotone.Solutions.Foundation.f1.depthEnergy_eq f a b
    (abs_le_of_sq_le_sq' (by simpa using ha) zero_le_one |> fun h => abs_le.2 h)
    (abs_le_of_sq_le_sq' (by simpa using hb) zero_le_one |> fun h => abs_le.2 h)

/-! ### Centre on the boundary: an antipodal pair (F-8) -/

private theorem g5_two {x y : Point} {α β : ℝ} (hx : dot x x = 1) (hy : dot y y = 1)
    (hs : α + β = 1) (hc : ∀ c, α * x c + β * y c = 0) : x = -y := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [dot, Fin.sum_univ_three] at hx hy
  have hsq : α ^ 2 - β ^ 2 = 0 := by
    linear_combination (-α ^ 2) * hx + β ^ 2 * hy + (α * x 0 - β * y 0) * h0 +
      (α * x 1 - β * y 1) * h1 + (α * x 2 - β * y 2) * h2
  have hαβ : α = β := by
    have : (α - β) * (α + β) = 0 := by linear_combination hsq
    rw [hs, mul_one] at this
    linarith
  have hα : α = 1 / 2 := by linarith
  have hβ : β = 1 / 2 := by linarith
  funext c
  have := hc c
  rw [hα, hβ] at this
  simp only [Pi.neg_apply]
  linarith

private theorem g5_antipodal {u : Triple} (hunit : ∀ i, dot (u i) (u i) = 1)
    {bary : Fin 3 → ℝ} (hbary : Barycentric u bary) {k : Fin 3} (hk : bary k = 0) :
    ∃ p q : Fin 3, p ≠ q ∧ u p = -u q := by
  have hs : bary 0 + bary 1 + bary 2 = 1 := by
    have := hbary.1
    simpa [Fin.sum_univ_three] using this
  have hc : ∀ c, bary 0 * u 0 c + bary 1 * u 1 c + bary 2 * u 2 c = 0 := by
    intro c
    have := congrFun hbary.2 c
    simpa [Fin.sum_univ_three] using this
  fin_cases k
  · simp only [Fin.zero_eta] at hk
    refine ⟨1, 2, by decide, g5_two (α := bary 1) (β := bary 2) (hunit 1) (hunit 2) (by linarith) fun c => ?_⟩
    have := hc c
    rw [hk] at this
    linarith
  · simp only [Fin.mk_one] at hk
    refine ⟨0, 2, by decide, g5_two (α := bary 0) (β := bary 2) (hunit 0) (hunit 2) (by linarith) fun c => ?_⟩
    have := hc c
    rw [hk] at this
    linarith
  · simp only [Fin.reduceFinMk] at hk
    refine ⟨0, 1, by decide, g5_two (α := bary 0) (β := bary 1) (hunit 0) (hunit 1) (by linarith) fun c => ?_⟩
    have := hc c
    rw [hk] at this
    linarith

private theorem g5_boundary {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f) (hX : Valid X)
    {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n)
    (hcong : Congruent X (mirrorConfig u n m)) {bary : Fin 3 → ℝ} (hbary : Barycentric u bary)
    {k : Fin 3} (hk : bary k = 0) :
    ∃ a b, DepthDomain a b ∧ energy f (depthConfig a b) ≤ energy f X ∧
      (energy f (depthConfig a b) = energy f X → Congruent X (depthConfig a b)) := by
  obtain ⟨p, q, hpq, hanti⟩ := g5_antipodal (fun i => (hu.2.2 i).1) hbary hk
  obtain ⟨Q, σ, -, hXQ⟩ := hcong
  have hXa : ∃ i j, i ≠ j ∧ X i = -X j := by
    refine ⟨σ.symm (Fin.castAdd 2 p), σ.symm (Fin.castAdd 2 q), ?_, ?_⟩
    · exact σ.symm.injective.ne ((Fin.castAdd_injective 3 2).ne hpq)
    · rw [hXQ, hXQ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, g5_mc_castAdd, g5_mc_castAdd,
        hanti, Matrix.mulVec_neg]
  obtain ⟨hle, hiff⟩ := FivePointMonotone.Solutions.Foundation.f8 f X hf hX hXa
  exact ⟨0, 1 / 2, ⟨le_rfl, by norm_num, le_rfl⟩, hle, fun heq => hiff.1 heq.symm⟩

/-! ### Analytic helpers -/

private theorem g5_tangent {φ : ℝ → ℝ} {S : Set ℝ} (hc : ConvexOn ℝ S φ) {x t φ' : ℝ}
    (hx : x ∈ S) (ht : t ∈ S) (hd : HasDerivAt φ φ' x) : φ x + φ' * (t - x) ≤ φ t := by
  rcases lt_trichotomy x t with h | h | h
  · have := hc.le_slope_of_hasDerivAt hx ht h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h
    simp
  · have := hc.slope_le_of_hasDerivAt ht hx h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

private theorem g5_CS (x y : Point) : dot x y ^ 2 ≤ dot x x * dot y y := by
  simp only [dot, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private theorem g5_mu_mem {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n)
    (hm : m ∈ mirrorDisk n) (i : Fin 3) : dot m (u i) ∈ Ico (-1 : ℝ) 1 := by
  have h := g5_CS m (u i)
  rw [(hu.2.2 i).1, mul_one] at h
  have h' : dot m (u i) ^ 2 < 1 ^ 2 := by rw [one_pow]; exact lt_of_le_of_lt h hm.2
  have := abs_lt_of_sq_lt_sq' h' zero_le_one
  exact ⟨this.1.le, this.2⟩

private theorem g5_gram_eq (u w : Triple) (hu : ∀ i, dot (u i) (u i) = 1)
    (hw : ∀ i, dot (w i) (w i) = 1) (h01 : dot (u 0) (u 1) = dot (w 0) (w 1))
    (h02 : dot (u 0) (u 2) = dot (w 0) (w 2)) (h12 : dot (u 1) (u 2) = dot (w 1) (w 2)) :
    ∀ i j, dot (u i) (u j) = dot (w i) (w j) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [hu, hw])
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; assumption)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
       first
        | rw [g5_dot_comm (u 1) (u 0), g5_dot_comm (w 1) (w 0)]; exact h01
        | rw [g5_dot_comm (u 2) (u 0), g5_dot_comm (w 2) (w 0)]; exact h02
        | rw [g5_dot_comm (u 2) (u 1), g5_dot_comm (w 2) (w 1)]; exact h12)

/-- If the three unit vectors sum to zero, all pairwise inner products are `-1/2`. -/
private theorem g5_equi (u : Triple) (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : triangleLength u = 0) :
    (∀ k, u 0 k + u 1 k + u 2 k = 0) ∧ dot (u 0) (u 1) = -1 / 2 ∧ dot (u 0) (u 2) = -1 / 2 ∧
      dot (u 1) (u 2) = -1 / 2 := by
  have hSS : dot (∑ i, u i) (∑ i, u i) = 0 := by
    unfold triangleLength at h0
    exact (Real.sqrt_eq_zero (g5_dot_self_nonneg _)).1 h0
  have hS : ∀ k, u 0 k + u 1 k + u 2 k = 0 := by
    have hS0 := g5_dot_self_eq_zero hSS
    intro k
    have := congrFun hS0 k
    simpa [Finset.sum_apply, Fin.sum_univ_three] using this
  have h0' := hu 0
  have h1' := hu 1
  have h2' := hu 2
  have e0 := hS 0
  have e1 := hS 1
  have e2 := hS 2
  simp only [dot, Fin.sum_univ_three] at h0' h1' h2' ⊢
  refine ⟨hS, ?_, ?_, ?_⟩
  · linear_combination (1 / 2) * h2' - (1 / 2) * h0' - (1 / 2) * h1' -
      (1 / 2) * ((u 2 0 - u 0 0 - u 1 0) * e0 + (u 2 1 - u 0 1 - u 1 1) * e1 +
        (u 2 2 - u 0 2 - u 1 2) * e2)
  · linear_combination (1 / 2) * h1' - (1 / 2) * h0' - (1 / 2) * h2' -
      (1 / 2) * ((u 1 0 - u 0 0 - u 2 0) * e0 + (u 1 1 - u 0 1 - u 2 1) * e1 +
        (u 1 2 - u 0 2 - u 2 2) * e2)
  · linear_combination (1 / 2) * h0' - (1 / 2) * h1' - (1 / 2) * h2' -
      (1 / 2) * ((u 0 0 - u 1 0 - u 2 0) * e0 + (u 0 1 - u 1 1 - u 2 1) * e1 +
        (u 0 2 - u 1 2 - u 2 2) * e2)

/-! ### Centre inside an equilateral triangle -/

private theorem g5_equilateral_case {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f)
    {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n) (hm : m ∈ mirrorDisk n)
    (hcong : Congruent X (mirrorConfig u n m)) (hEX : energy f X = mirrorEnergy f u m)
    (h0 : triangleLength u = 0) :
    ∃ a b, DepthDomain a b ∧ energy f (depthConfig a b) ≤ energy f X ∧
      (energy f (depthConfig a b) = energy f X → Congruent X (depthConfig a b)) := by
  have hunit : ∀ i, dot (u i) (u i) = 1 := fun i => (hu.2.2 i).1
  obtain ⟨hS, d01, d02, d12⟩ := g5_equi u hunit h0
  have hS0 : dot m (u 0) + dot m (u 1) + dot m (u 2) = 0 := by
    simp only [dot, Fin.sum_univ_three]
    linear_combination m 0 * hS 0 + m 1 * hS 1 + m 2 * hS 2
  have hT : triangleEdges f u = 3 * f (-1 / 2) := by
    have o : triangleEdges f u =
        f (dot (u 1) (u 2)) + f (dot (u 2) (u 0)) + f (dot (u 0) (u 1)) := by
      simp only [triangleEdges, Fin.sum_univ_three]
      rfl
    rw [o, d12, g5_dot_comm, d02, d01]
    ring
  have hc : ConvexOn ℝ (Ico (-1 : ℝ) 1) f := hf.2.2.2.1.convexOn
  have hd : HasDerivAt f (deriv f 0) 0 :=
    ((hf.2.1.differentiableOn (by norm_num) 0 (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num))).hasDerivAt
  have htan : ∀ i, f 0 + deriv f 0 * dot m (u i) ≤ f (dot m (u i)) := fun i => by
    have := g5_tangent hc (show (0 : ℝ) ∈ Ico (-1) 1 by norm_num) (g5_mu_mem hu hm i) hd
    simpa using this
  have hz : deriv f 0 * (dot m (u 0) + dot m (u 1) + dot m (u 2)) = 0 := by rw [hS0, mul_zero]
  have hmm0 := g5_dot_self_nonneg m
  have hmem : 2 * dot m m - 1 ∈ Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith [hm.2]⟩
  have hbot : f (-1) ≤ f (2 * dot m m - 1) :=
    hf.2.2.1.monotoneOn (show (-1 : ℝ) ∈ Ico (-1) 1 by norm_num) hmem (by linarith)
  have hE : mirrorEnergy f u m = triangleEdges f u +
      2 * (f (dot m (u 0)) + f (dot m (u 1)) + f (dot m (u 2))) + f (2 * dot m m - 1) := by
    unfold mirrorEnergy
    rw [Fin.sum_univ_three]
  have hD : energy f (depthConfig 0 (1 / 2)) = 6 * f 0 + 3 * f (-1 / 2) + f (-1) := by
    rw [g5_energy_depth f (by norm_num) (by norm_num)]
    unfold depthEnergy
    norm_num
    ring
  refine ⟨0, 1 / 2, ⟨le_rfl, by norm_num, le_rfl⟩, ?_, fun heq => ?_⟩
  · rw [hD, hEX, hE, hT]
    linarith [htan 0, htan 1, htan 2]
  · -- equality forces the midpoint to be the centre
    have hf1 : f (2 * dot m m - 1) = f (-1) := by
      rw [hD, hEX, hE, hT] at heq
      exact le_antisymm (by linarith [htan 0, htan 1, htan 2]) hbot
    have hmm : dot m m = 0 := by
      have := hf.2.2.1.injOn hmem (show (-1 : ℝ) ∈ Ico (-1) 1 by norm_num) hf1
      linarith
    have hm0 : m = 0 := g5_dot_self_eq_zero hmm
    obtain ⟨r1, r01, r02, r12⟩ := g5_ref_dot (b := 1 / 2) (by norm_num)
    refine g5_trans hcong (g5_trans (g5_mirror_congr hu hm
      (g5_ref_unit (b := 1 / 2) (by norm_num) (by norm_num)) (g5_refMid_disk (a := 0) (by norm_num))
      (Equiv.refl _) ?_ ?_ ?_) (g5_ref_depth 0 (1 / 2)))
    · simp only [Equiv.refl_apply]
      refine g5_gram_eq u _ hunit r1 ?_ ?_ ?_
      · rw [d01, r01]; norm_num
      · rw [d02, r02]; norm_num
      · rw [d12, r12]; norm_num
    · intro i
      rw [hm0]
      simp [dot, referenceMidpoint, Fin.sum_univ_three]
    · rw [hmm, g5_refMid_dot]
      norm_num

/-! ### Centre inside a non-equilateral triangle (G-4 and G-17) -/

private theorem g5_eq_core {f : ℝ → ℝ} (hf : StrictAnalytic f) {u : Triple} {n m : Point}
    {a b : ℝ} (hu : UnitPlaneTriple u n) (hm : m ∈ mirrorDisk n) (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hb0 : 0 < b) (hb1 : b < 1 / 2)
    (hlb : ∀ m', m' ∈ mirrorDisk n → mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) ≤
      mirrorPairEnergy f u m')
    (hLπ : ∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 3)),
      OrthogonalMap L ∧ ∀ i, u i = L (triangleReference b (π i)))
    (hPeq : mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) =
      mirrorPairEnergy f u m) :
    Congruent (mirrorConfig u n m) (mirrorConfig (triangleReference b) g5e3 (referenceMidpoint a)) := by
  obtain ⟨L, π, hL, hLu⟩ := hLπ
  have hG : ∀ i j, dot (u i) (u j) =
      dot (triangleReference b (π i)) (triangleReference b (π j)) := by
    intro i j
    rw [hLu i, hLu j, hL]
  have hπ0 : π (π.symm 0) = 0 := Equiv.apply_symm_apply π 0
  obtain ⟨ms, hms⟩ : ∃ x : Point, x = (-a) • u (π.symm 0) := ⟨_, rfl⟩
  have hcs : ∀ i, dot ms (u i) = dot (referenceMidpoint a) (triangleReference b (π i)) := by
    intro i
    rw [hms, g5_dot_smul_left, hG, hπ0, g5_refMid_eq a b, g5_dot_smul_left]
  have hss : dot ms ms = dot (referenceMidpoint a) (referenceMidpoint a) := by
    rw [hms, g5_dot_smul_left, g5_dot_smul_right, (hu.2.2 _).1, g5_refMid_dot]
    ring
  have hmsdisk : ms ∈ mirrorDisk n := by
    refine ⟨?_, ?_⟩
    · rw [hms, g5_dot_smul_right, (hu.2.2 _).2, mul_zero]
    · rw [hss, g5_refMid_dot]
      nlinarith
  have hPs : mirrorPairEnergy f u ms =
      mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) := by
    have hsum : ∑ i, f (dot ms (u i)) =
        ∑ i, f (dot (referenceMidpoint a) (triangleReference b i)) := by
      simp only [hcs]
      exact Equiv.sum_comp π (fun j => f (dot (referenceMidpoint a) (triangleReference b j)))
    unfold mirrorPairEnergy
    rw [hsum, hss]
  -- the midpoint is unique by strict convexity (G-14)
  have hmeq : m = ms := by
    by_contra hne
    have hconv := g14.diskConvex f u n hf hu
    have hmid := hconv.2 hm hmsdisk hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmidmem := hconv.1 hm hmsdisk (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hl := hlb _ hmidmem
    rw [g5_mirrorEnergy_split, g5_mirrorEnergy_split, g5_mirrorEnergy_split] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  subst hmeq
  refine g5_mirror_congr hu hm (g5_ref_unit hb0 (by linarith)) (g5_refMid_disk (by nlinarith)) π hG
    (fun i => ?_) hss
  rw [g5_dot_comm, hcs, g5_dot_comm]

private theorem g5_interior_case {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f)
    {u : Triple} {n m : Point} (hu : UnitPlaneTriple u n) (hpos : PosCentered u)
    (hm : m ∈ mirrorDisk n) (hcong : Congruent X (mirrorConfig u n m))
    (hEX : energy f X = mirrorEnergy f u m) (hd0 : 0 < triangleLength u) :
    ∃ a b, DepthDomain a b ∧ energy f (depthConfig a b) ≤ energy f X ∧
      (energy f (depthConfig a b) = energy f X → Congruent X (depthConfig a b)) := by
  have hd1 : triangleLength u < 1 := by
    obtain ⟨bary, hbary, hbpos⟩ := hpos
    have hid := g3.cubicIdentities u n bary hu hbary hbpos
    dsimp only at hid
    exact hid.2.2.1
  obtain ⟨b, hb⟩ : ∃ b, (1 - triangleLength u) / 2 = b := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [← hb]; linarith
  have hb1 : b < 1 / 2 := by rw [← hb]; linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  obtain ⟨a, ⟨ha0, ha1, hK⟩, -⟩ := g17.optimalDepth f b hf hb0 hb1
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hcmp : triangleEdges f (triangleReference b) ≤ triangleEdges f u ∧
      (triangleEdges f (triangleReference b) = triangleEdges f u ↔
        ∃ (L : Point →ₗ[ℝ] Point) (π : Equiv.Perm (Fin 3)),
          OrthogonalMap L ∧ ∀ i, u i = L (triangleReference b (π i))) := by
    rw [← hb]
    exact g4.comparison f u n hf hu hpos
  have hlb : ∀ m', m' ∈ mirrorDisk n →
      mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) ≤ mirrorPairEnergy f u m' := by
    intro m' hm'
    have h := g17.lowerBound f u n m' a hf hu hpos hm' hd0
    dsimp only at h
    rw [hb] at h
    exact h ha0 ha1 hK
  have hE := g5_mirrorEnergy_split f u m
  have href := g5_ref_energy f a hb2
  have hP := hlb m hm
  have hsum : depthEnergy f a b ≤ energy f X := by
    rw [hEX, hE, ← href]
    linarith [hcmp.1]
  have heqcase : depthEnergy f a b = energy f X →
      Congruent X (mirrorConfig (triangleReference b) g5e3 (referenceMidpoint a)) := by
    intro heq
    rw [hEX, hE, ← href] at heq
    have hTeq : triangleEdges f (triangleReference b) = triangleEdges f u :=
      le_antisymm hcmp.1 (by linarith)
    have hPeq : mirrorPairEnergy f (triangleReference b) (referenceMidpoint a) =
        mirrorPairEnergy f u m := by linarith
    exact g5_trans hcong (g5_eq_core hf hu hm ha0 ha1 hb0 hb1 hlb (hcmp.2.1 hTeq) hPeq)
  rcases le_total a b with hab | hba
  · refine ⟨a, b, ⟨ha0.le, hab, hb1.le⟩, ?_, fun heq => ?_⟩
    · rw [g5_energy_depth f ha2 hb2]
      exact hsum
    · rw [g5_energy_depth f ha2 hb2] at heq
      exact g5_trans (heqcase heq) (g5_ref_depth a b)
  · refine ⟨b, a, ⟨hb0.le, hba, ha1.le⟩, ?_, fun heq => ?_⟩
    · rw [g5_energy_depth f hb2 ha2, g5_depthEnergy_symm]
      exact hsum
    · rw [g5_energy_depth f hb2 ha2, g5_depthEnergy_symm] at heq
      exact g5_trans (heqcase heq) (g5_ref_depth' a b)

/-- G-5. A three-fixed-point mirror configuration whose centre lies in the closed fixed triangle
is matched or beaten by a standard two-depth configuration, with equality only for congruent
configurations. -/
theorem g5 : CenteredTriangleReduction where
  comparison f X hf hX hT := by
    obtain ⟨u, n, m, hu, hcc, hm, hcong⟩ := hT
    have hEX : energy f X = mirrorEnergy f u m := by
      rw [FivePointMonotone.Solutions.Foundation.f1.congruentEnergy f X _ hcong]
      exact (g14.energyFormula f u n m hu hm).2
    obtain ⟨bary, hbary, hnn⟩ := hcc
    by_cases hall : ∀ i, 0 < bary i
    · rcases (show 0 ≤ triangleLength u from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
      · exact g5_equilateral_case hf hu hm hcong hEX h0.symm
      · exact g5_interior_case hf hu ⟨bary, hbary, hall⟩ hm hcong hEX h0
    · obtain ⟨k, hk⟩ := not_forall.1 hall
      exact g5_boundary hf hX hu hcong hbary (le_antisymm (not_lt.1 hk) (hnn k))

end

end FivePointMonotone.Solutions.Geometry
