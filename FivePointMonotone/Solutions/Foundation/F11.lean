import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F7
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Logic.Equiv.Fintype

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation Finset
open scoped Matrix

noncomputable section

private abbrev V := Fin 5

private lemma dep (Y : Fin 4 → Point) :
    ∃ c : Fin 4 → ℝ, ∑ i, c i • Y i = 0 ∧ ∃ i, c i ≠ 0 := by
  have h : ¬LinearIndependent ℝ Y := by
    intro hi
    have := hi.fintype_card_le_finrank
    norm_num [Point, Module.finrank_pi] at this
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  exact h

private lemma minor_zero (X : Config) (r c : Fin 4 ↪ Fin 5) :
    (Matrix.of fun i j => ip X (r i) (c j)).det = 0 := by
  obtain ⟨w,hw,k,hk⟩ := dep (fun i => X (r i))
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hi
  apply hk
  refine Fintype.linearIndependent_iff.mp hi w ?_ k
  funext j
  have h := congrArg (fun z : Point => z ⬝ᵥ X (c j)) hw
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct] at h
  change (∑ i, w i • (fun t => ip X (r i) (c t) : Fin 4 → ℝ)) j = 0
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact h

private lemma cross_nonneg (X : Config) (a : GramEdge → ℝ) :
    0 ≤ ∑ e ∈ pairs, ∑ h ∈ pairs, a e * a h * gramCrossDot (ip X) e h := by
  let u := fun e : GramEdge => X e.1 ⨯₃ X e.2
  let z := ∑ e ∈ pairs, a e • u e
  have hn : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _
  refine hn.trans_eq ?_
  unfold z
  rw [sum_dotProduct]
  refine sum_congr rfl fun e _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact congrArg (a e * a h * ·) (cross_dot_cross _ _ _ _)

private lemma sym (X : Config) (i j : V) : ip X i j = ip X j i := dotProduct_comm _ _

private lemma weight_nonneg {X : Config} (hx : OnSphere X) (l : List (GramEdge × Bool)) :
    0 ≤ gramWeight l (ip X) := by
  apply List.prod_nonneg
  intro x h
  obtain ⟨⟨⟨i,j⟩,b⟩,_,rfl⟩ := List.mem_map.mp h
  have hn (z : Point) : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _
  have hii : X i ⬝ᵥ X i = 1 := hx i
  have hjj : X j ⬝ᵥ X j = 1 := hx j
  have hp := hn (X i + X j)
  have hm := hn (X i - X j)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    hii, hjj, dotProduct_comm (X j) (X i)] at hp hm
  change 0 ≤ 1 + (if b then X i ⬝ᵥ X j else -(X i ⬝ᵥ X j))
  split <;> linarith

private lemma term_nonneg {X : Config} (hx : OnSphere X)
    (t : GramSOSTerm) (h : t.hasNonnegativeWeight) : 0 ≤ t.eval (ip X) := by
  cases t with
  | scalar w l p =>
    change 0 ≤ w at h
    exact mul_nonneg (mul_nonneg (by exact_mod_cast h) (weight_nonneg hx l)) (sq_nonneg _)
  | cross w l a =>
    change 0 ≤ w at h
    exact mul_nonneg (mul_nonneg (by exact_mod_cast h) (weight_nonneg hx l))
      (cross_nonneg _ _)
  | minor w r c p => simp [GramSOSTerm.eval, minor_zero]

private lemma arrange {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm V, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  have h : Function.Injective ![i,j,k] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hij.symm,hik,hik.symm,hjk,hjk.symm]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair ![(0 : V),1,2] ![i,j,k] (by decide) h
  exact ⟨σ,hσ 0,hσ 1,hσ 2⟩

private lemma rigid_rows {X : Config} (hz : gramOrbitAverage rigiditySquares (ip X) = 0) :
    (∀ i, ∑ j, ip X i j = 0) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ip X i j ≠ 0 → ip X i k = ip X j k := by
  unfold gramOrbitAverage at hz
  have hh := (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
  have h (σ : Equiv.Perm V) : (∑ j, ip X (σ 0) (σ j))^2 +
      (ip X (σ 0) (σ 1) * (ip X (σ 0) (σ 2) - ip X (σ 1) (σ 2)))^2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp
      hh σ (mem_univ _)
  constructor
  · intro i
    let σ := Equiv.swap (0 : V) i
    have he := h σ
    rw [Equiv.sum_comp σ (fun j => ip X (σ 0) j), show σ 0 = i from Equiv.swap_apply_left _ _] at he
    nlinarith [sq_nonneg (ip X i (σ 1) * (ip X i (σ 2) - ip X (σ 1) (σ 2)))]
  · intro i j k hij hik hjk hn
    obtain ⟨σ,hi,hj,hk⟩ := arrange hij hik hjk
    have he := h σ
    rw [hi,hj,hk] at he
    have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
    exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hz.2)).resolve_left hn)

/-- If every off-diagonal entry were nonzero, the four differences from the
last column would separate the first four vectors, contradicting dimension. -/
private lemma zero_entry {X : Config} (hx : OnSphere X)
    (hr : ∀ i, ∑ j, ip X i j = 0)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ip X i j ≠ 0 → ip X i k = ip X j k) :
    ∃ i j, ip X i j = 0 := by
  by_contra! hn
  have he (i j : V) (hij : i ≠ j) : ip X i j = -1/4 := by
    have hs : ∑ k ∈ univ.erase i, ip X i k = ∑ _k ∈ univ.erase i, ip X i j := by
      refine sum_congr rfl fun k hk => ?_
      have hki := (mem_erase.mp hk).1
      by_cases hkj : k = j
      · rw [hkj]
      · rw [sym X i k, sym X i j, ht k j i hkj hki hij.symm (hn _ _)]
    rw [sum_erase_eq_sub (mem_univ i), hr, show ip X i i = 1 from hx i, sum_const,
      card_erase_of_mem (mem_univ i)] at hs
    norm_num [V] at hs
    linarith
  obtain ⟨w,hw,k,hk⟩ := dep (fun i => X i.castSucc)
  let y := X k.castSucc - X (Fin.last 4)
  have h (i : Fin 4) : X i.castSucc ⬝ᵥ y = if i = k then 5/4 else 0 := by
    unfold y
    rw [dotProduct_sub]
    change ip X i.castSucc k.castSucc - ip X i.castSucc (Fin.last 4) = _
    rw [he _ _ (Fin.castSucc_ne_last i)]
    by_cases hik : i = k
    · subst i
      rw [ite_eq_left rfl, show ip X k.castSucc k.castSucc = 1 from hx _]
      norm_num
    · rw [ite_eq_right hik, he _ _ (by simpa using hik), sub_self]
  have hh := congrArg (fun z : Point => z ⬝ᵥ y) hw
  simp [sum_dotProduct, smul_dotProduct, h, hk] at hh

/-- Two orthogonal vertices have disjoint row supports. One support therefore
has at most two elements, and the zero row sum forces an antipodal pair. -/
private lemma isolated_pair {X : Config} (hx : OnSphere X)
    (hr : ∀ i, ∑ j, ip X i j = 0)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ip X i j ≠ 0 → ip X i k = ip X j k) :
    ∃ i j, i ≠ j ∧ ip X i j = -1 ∧
      ∀ k, k ≠ i → k ≠ j → ip X i k = 0 ∧ ip X j k = 0 := by
  let S := fun i => univ.filter fun j => ip X i j ≠ 0
  have mem (i j) : j ∈ S i ↔ ip X i j ≠ 0 := by simp [S]
  have diag (i) : ip X i i = 1 := hx i
  obtain ⟨p,q,hpq⟩ := zero_entry hx hr ht
  have hd : Disjoint (S p) (S q) := by
    refine disjoint_left.mpr fun k hp hq => ?_
    have hpk := (mem p k).mp hp
    have hkq : ip X k q ≠ 0 := by rw [sym]; exact (mem q k).mp hq
    have he : p ≠ q := by rintro rfl; simp [diag] at hpq
    have h₁ : p ≠ k := by rintro rfl; contradiction
    have h₂ : k ≠ q := by rintro rfl; contradiction
    exact hkq ((ht p k q h₁ he h₂ hpk).symm.trans hpq)
  have hsmall : ∃ i, (S i).card ≤ 2 := by
    have h := card_le_univ (S p ∪ S q)
    rw [card_union_of_disjoint hd, Fintype.card_fin] at h
    by_cases hq : (S q).card ≤ 2
    · exact ⟨q,hq⟩
    · exact ⟨p,by omega⟩
  obtain ⟨i,hi⟩ := hsmall
  have hii : i ∈ S i := (mem i i).mpr (by rw [diag]; norm_num)
  have hs : ∑ j ∈ (S i).erase i, ip X i j = -1 := by
    rw [sum_erase_eq_sub hii, diag, show ∑ j ∈ S i, ip X i j = ∑ j, ip X i j from
      sum_subset (subset_univ _) (fun j _ hj => by simpa [mem] using hj), hr, zero_sub]
  have hne : ((S i).erase i).Nonempty := by
    by_contra! h
    simp [h] at hs
  have hc : ((S i).erase i).card = 1 := by
    rw [card_erase_of_mem hii]
    have h := card_pos.mpr hne
    rw [card_erase_of_mem hii] at h
    omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  rw [hj,sum_singleton] at hs
  have hij : i ≠ j := by rintro rfl; norm_num [diag] at hs
  refine ⟨i,j,hij,hs,fun k hki hkj => ?_⟩
  have hz : ip X i k = 0 := by
    by_contra h
    have hm := mem_erase.mpr ⟨hki,(mem i k).mpr h⟩
    rw [hj] at hm
    exact hkj (mem_singleton.mp hm)
  exact ⟨hz,(ht i j k hij hki.symm hkj.symm (by rw [hs]; norm_num)).symm.trans hz⟩

private def model : GramEntries :=
  ![![1,0,0,-1/2,-1/2], ![0,1,-1,0,0], ![0,-1,1,0,0],
    ![-1/2,0,0,1,-1/2], ![-1/2,0,0,-1/2,1]]

private lemma tbp_gram (i j : V) : ip tbp i j = model i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [model, ip, dot, tbp, depthConfig, Fin.sum_univ_succ] <;>
    norm_num [← sq, div_pow, Real.sq_sqrt]

private lemma rigidity (X : Config) (hx : OnSphere X)
    (hz : gramOrbitAverage rigiditySquares (ip X) = 0) : Congruent X tbp := by
  obtain ⟨hr,ht⟩ := rigid_rows hz
  obtain ⟨i,j,hij,hp,hz⟩ := isolated_pair hx hr ht
  have hi : Function.Injective ![i,j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hij.symm]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair ![(1 : V),2] ![i,j] (by decide) hi
  have h₁ : σ 1 = i := hσ 0
  have h₂ : σ 2 = j := hσ 1
  let g := fun a b => ip X (σ a) (σ b)
  have diag (a) : g a a = 1 := hx _
  have gs (a b) : g a b = g b a := sym X _ _
  have h12 : g 1 2 = -1 := by simp [g,h₁,h₂,hp]
  have orth (a : V) (h1 : a ≠ 1) (h2 : a ≠ 2) : g 1 a = 0 ∧ g 2 a = 0 := by
    unfold g
    rw [h₁,h₂]
    exact hz (σ a) (h₁ ▸ σ.injective.ne h1) (h₂ ▸ σ.injective.ne h2)
  obtain ⟨h10,h20⟩ := orth 0 (by decide) (by decide)
  obtain ⟨h13,h23⟩ := orth 3 (by decide) (by decide)
  obtain ⟨h14,h24⟩ := orth 4 (by decide) (by decide)
  have row (a : V) : g a 0 + g a 1 + g a 2 + g a 3 + g a 4 = 0 := by
    have h : ∑ b, g a b = 0 := (Equiv.sum_comp σ (ip X (σ a))).trans (hr _)
    simpa [Fin.sum_univ_succ, add_assoc] using h
  have h0 := row 0
  have h3 := row 3
  have h4 := row 4
  rw [diag, gs 0 1, gs 0 2, h10, h20] at h0
  rw [diag, gs 3 0, gs 3 1, gs 3 2, h13, h23] at h3
  rw [diag, gs 4 0, gs 4 1, gs 4 2, gs 4 3, h14, h24] at h4
  have h03 : g 0 3 = -1/2 := by linarith only [h0,h3,h4]
  have h04 : g 0 4 = -1/2 := by linarith only [h0,h3,h4]
  have h34 : g 3 4 = -1/2 := by linarith only [h0,h3,h4]
  have table (a b : V) : g a b = model a b := by
    fin_cases a <;> fin_cases b <;>
      simp [model, diag, h12, h10, h20, h13, h23, h14, h24, h03, h04, h34] <;>
      rw [gs] <;> simp [h12,h10,h20,h13,h23,h14,h24,h03,h04,h34]
  refine (f7.congruent_iff _ _).mpr ⟨σ.symm, fun a b => ?_⟩
  have h := (table (σ.symm a) (σ.symm b)).trans (tbp_gram _ _).symm
  simpa only [g, Equiv.apply_symm_apply] using h

private lemma reference (J : ℝ → ℝ) :
    energy (fun t => J (2 * (1 + t))) tbp = J 0 + 3 * J 1 + 6 * J 2 := by
  unfold tbp
  rw [f1.depthEnergy_eq _ _ _ (by norm_num) (by norm_num)]
  norm_num [depthEnergy]
  ring

theorem f11 : GramSOSSoundness where
  rigidity := rigidity
  certified J ε terms he hw hid X hx := by
    have he' : (0 : ℝ) < ε := by exact_mod_cast he
    have hn : 0 ≤ gramOrbitAverage rigiditySquares (ip X) := by
      unfold gramOrbitAverage
      exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (by norm_num)
    have bound : (ε : ℝ) * gramOrbitAverage rigiditySquares (ip X) ≤
        energy (fun t => J (2 * (1 + t))) X - energy (fun t => J (2 * (1 + t))) tbp := by
      rw [reference, show energy (fun t => J (2 * (1 + t))) X = gramEnergy J (ip X) from rfl,
          hid (ip X) ⟨hx,sym X⟩]
      unfold gramOrbitAverage
      rw [← mul_div_assoc, mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => le_add_of_nonneg_right ?_)
        (by norm_num)
      apply List.sum_nonneg
      intro z hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      exact term_nonneg (X := fun i => X (σ i)) (fun i => hx (σ i)) t (hw t ht)
    refine ⟨sub_nonneg.mp ((mul_nonneg he'.le hn).trans bound), ?_, f1.congruentEnergy _ _ _⟩
    intro h
    rw [h, sub_self] at bound
    exact rigidity X hx (le_antisymm (nonpos_of_mul_nonpos_right bound he') hn)

end
end FivePointMonotone.Solutions.Foundation
