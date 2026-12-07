import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F7
import FivePointMonotone.TaskStatements.Geometry
import Mathlib.GroupTheory.Perm.Support
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Module

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry FivePointMonotone.Foundation Finset Equiv
open scoped Matrix

noncomputable section

private lemma sym (X : Config) (i j : Vertex) : ip X i j = ip X j i :=
  dotProduct_comm _ _

private def gramGroup (X : Config) : Subgroup (Perm Vertex) where
  carrier := {π | ∀ i j, ip X (π i) (π j) = ip X i j}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro π σ hπ hσ i j
    exact (hπ (σ i) (σ j)).trans (hσ i j)
  inv_mem' := by
    intro π hπ i j
    simpa using (hπ (π⁻¹ i) (π⁻¹ j)).symm

private def orbit (π : Perm Vertex) (i : Vertex) : Set Vertex :=
  {j | ∃ n : ℤ, (π ^ n) i = j}

private lemma iterate (π : Perm Vertex) (i : Vertex) (m n : ℤ) :
    (π ^ m) ((π ^ n) i) = (π ^ (m+n)) i := by rw [zpow_add, Perm.mul_apply]

/-- A cycle of length at least three leaves at most two vertices outside. -/
private lemma short_outside {π : Perm Vertex} {i : Vertex} (hi : π (π i) ≠ i)
    {j : Vertex} (hj : j ∉ orbit π i) : π (π j) = j := by
  classical
  let T := fun a => ({a,π a,π (π a)} : Finset Vertex)
  have card (a) (ha : π (π a) ≠ a) : (T a).card = 3 := by
    have ne : π a ≠ a := fun h => ha (by rw [h,h])
    simp [T,Ne.symm ha,Ne.symm ne]
  have mem (a b) (h : b ∈ T a) : b ∈ orbit π a := by
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · exact ⟨2,by norm_num [sq, Perm.mul_apply]⟩
  have hd : Disjoint (T i) (T j) := by
    refine disjoint_left.mpr fun b hb hb' => ?_
    obtain ⟨m,hm⟩ := mem _ _ hb
    obtain ⟨n,hn⟩ := mem _ _ hb'
    apply hj
    refine ⟨-n + m, ?_⟩
    rw [← iterate, hm, ← hn, iterate, neg_add_cancel, zpow_zero, Perm.one_apply]
  by_contra h
  have hle := card_le_univ (T i ∪ T j)
  rw [card_union_of_disjoint hd, card i hi, card j h, Fintype.card_fin] at hle
  omega

/-- Reverse a long orbit and fix its complement. On the orbit this preserves
each unordered edge up to a common shift. Outside, even shifts act trivially. -/
private lemma reverse_orbit {X : Config} {π : Perm Vertex} (hπ : π ∈ gramGroup X)
    {i : Vertex} (hi : π (π i) ≠ i) :
    ∃ σ : Perm Vertex, σ ∈ gramGroup X ∧ Function.Involutive σ ∧ ∃ x, σ x ≠ x := by
  classical
  let r : Vertex → Vertex := fun j =>
    if h : j ∈ orbit π i then (π ^ (-Classical.choose h : ℤ)) i else j
  have step (n : ℤ) : r ((π ^ n) i) = (π ^ (-n)) i := by
    have h : (π ^ n) i ∈ orbit π i := ⟨n,rfl⟩
    rw [show r ((π ^ n) i) = _ from dite_eq_left h]
    let m := Classical.choose h
    have he : (π ^ m) i = (π ^ n) i := Classical.choose_spec h
    apply (π ^ (m+n)).injective
    rw [iterate,iterate,show m+n + -m = n by omega,show m+n + -n = m by omega,he]
  have fix (j) (h : j ∉ orbit π i) : r j = j := dite_eq_right h
  have inv : Function.Involutive r := by
    intro j
    by_cases h : j ∈ orbit π i
    · obtain ⟨m,rfl⟩ := h
      rw [step,step,neg_neg]
    · rw [fix _ h,fix _ h]
  have shift (n : ℤ) (a b) : ip X ((π ^ n) a) ((π ^ n) b) = ip X a b :=
    (show ∀ x y, ip X ((π ^ n) x) ((π ^ n) y) = ip X x y from
      (gramGroup X).zpow_mem hπ n) a b
  have mixed (m : ℤ) (j : Vertex) (hj : j ∉ orbit π i) :
      ip X (r ((π ^ m) i)) (r j) = ip X ((π ^ m) i) j := by
    have ho : (π ^ (m+m)) j = j := by
      rw [← two_mul, zpow_mul]
      exact Perm.zpow_apply_eq_self_of_apply_eq_self
        (show (π ^ (2:ℤ)) j = j by simpa [sq,Perm.mul_apply] using short_outside hi hj) m
    rw [step, fix _ hj, ← shift (m+m) ((π ^ (-m)) i) j, iterate, ho,
      show m+m + -m = m by omega]
  refine ⟨⟨r,r,inv,inv⟩,?_,inv,π i,?_⟩
  · intro a b
    change ip X (r a) (r b) = _
    by_cases ha : a ∈ orbit π i
    · obtain ⟨m,rfl⟩ := ha
      by_cases hb : b ∈ orbit π i
      · obtain ⟨n,rfl⟩ := hb
        rw [step,step, ← shift (m+n) ((π ^ (-m)) i) ((π ^ (-n)) i), iterate,iterate,
          show m+n + -m = n by omega,show m+n + -n = m by omega,sym]
      · exact mixed _ _ hb
    · by_cases hb : b ∈ orbit π i
      · obtain ⟨n,rfl⟩ := hb
        rw [sym, mixed _ _ ha, sym]
      · rw [fix _ ha,fix _ hb]
  · change r (π i) ≠ π i
    have h := step 1
    rw [zpow_one, zpow_neg, zpow_one] at h
    exact fun he => hi (by rw [← he,h]; simp)

private def fixed (π : Perm Vertex) := univ.filter fun i => π i = i
private def leaders (π : Perm Vertex) := univ.filter fun i => i < π i

private lemma census {π : Perm Vertex} (h : Function.Involutive π) :
    (fixed π).card + 2 * (leaders π).card = 5 := by
  have he (i : Vertex) : (if π i = i then 1 else 0 : ℕ) +
      ((if i < π i then 1 else 0) + (if π i < π (π i) then 1 else 0)) = 1 := by
    rw [h i]
    rcases lt_trichotomy i (π i) with ht | ht | ht
    · simp [ht,ht.ne',ht.not_gt]
    · simp [← ht]
    · simp [ht,ht.ne,ht.not_gt]
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  simp only [sum_add_distrib] at hs
  rw [Equiv.sum_comp π (fun i => if i < π i then (1:ℕ) else 0)] at hs
  simpa [fixed,leaders,two_mul, ← sum_filter] using hs

private lemma fixed_point {π : Perm Vertex} (h : Function.Involutive π) :
    ∃ i, π i = i := by
  have hc := census h
  have hp : 0 < (fixed π).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact ⟨i,(mem_filter.mp hi).2⟩

private lemma unit_multiple {v : Point} (hv : v ≠ 0) :
    ∃ n : Point, n ⬝ᵥ n = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ n = c • v := by
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  let c := (Real.sqrt (v ⬝ᵥ v))⁻¹
  refine ⟨c • v, ?_, c, inv_ne_zero (Real.sqrt_pos.mpr hp).ne', rfl⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
  unfold c
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private lemma parallel {n x : Point} (hn : n ⬝ᵥ n = 1) (hx : n ⨯₃ x = 0) :
    (n ⬝ᵥ x) • n = x := by
  have he := cross_cross_eq_smul_sub_smul' n n x
  rw [hx, map_zero, hn, one_smul] at he
  exact sub_eq_zero.mp he.symm

private lemma classify {X : Config} (hx : Valid X) {π : Perm Vertex}
    (hg : π ∈ gramGroup X) (hπ : Function.Involutive π) {j : Vertex} (hj : π j ≠ j) :
    MirrorSymmetric X ∨ AxiallySymmetric X := by
  let d := fun i => X i - X (π i)
  let s := fun i => X i + X (π i)
  have g : ∀ i k, ip X (π i) (π k) = ip X i k := hg
  have orth (i k) : d i ⬝ᵥ s k = 0 := by
    have h := g i (π k)
    rw [hπ] at h
    unfold d s
    rw [sub_dotProduct, dotProduct_add, dotProduct_add]
    change ip X i k + ip X i (π k) - (ip X (π i) k + ip X (π i) (π k)) = 0
    rw [h,g,add_comm,sub_self]
  have hj' : d j ≠ 0 := fun he => hj (hx.2 (sub_eq_zero.mp he).symm)
  obtain ⟨n,hn,c,_,hc⟩ := unit_multiple hj'
  have hn0 (i) : n ⬝ᵥ s i = 0 := by rw [hc,smul_dotProduct,orth,smul_zero]
  by_cases h : ∀ i, n ⨯₃ d i = 0
  · left
    refine ⟨n,π,hn,fun i => ?_⟩
    have hh := parallel hn (h i)
    have ho := hn0 i
    unfold s at ho
    rw [dotProduct_add] at ho
    unfold d at hh
    rw [dotProduct_sub, show n ⬝ᵥ X i - n ⬝ᵥ X (π i) = 2 * dot n (X i) by
      change _ = 2 * (n ⬝ᵥ X i); linarith] at hh
    rw [reflect,hh,sub_sub_cancel]
  · push Not at h
    obtain ⟨k,hk⟩ := h
    obtain ⟨m,hm,b,_,hb⟩ := unit_multiple hk
    have along (i) : (m ⬝ᵥ s i) • m = s i := by
      apply parallel hm
      rw [hb,map_smul,LinearMap.smul_apply,cross_cross_eq_smul_sub_smul,hn0,orth,zero_smul,zero_smul,sub_self,smul_zero]
    obtain ⟨a,ha⟩ := fixed_point hπ
    have hsa : s a ≠ 0 := by
      have hxx : X a ⬝ᵥ X a = 1 := hx.1 a
      intro hz
      have hzero := congrArg (fun x : Point => X a ⬝ᵥ x) hz
      norm_num [s,ha,dotProduct_add,hxx] at hzero
    have hma : m ⬝ᵥ s a ≠ 0 := fun hz => hsa (by rw [← along a,hz,zero_smul])
    have hm0 (i) : m ⬝ᵥ d i = 0 := by
      have he := orth i a
      rw [← along a,dotProduct_smul,smul_eq_mul,dotProduct_comm (d i) m] at he
      exact (mul_eq_zero.mp he).resolve_left hma
    right
    refine ⟨m,π,hm,fun i => ?_⟩
    have ho := hm0 i
    unfold d at ho
    rw [dotProduct_sub] at ho
    have hh := along i
    unfold s at hh
    rw [dotProduct_add, show m ⬝ᵥ X i + m ⬝ᵥ X (π i) = 2 * dot m (X i) by
      change _ = 2 * (m ⬝ᵥ X i); linarith] at hh
    rw [halfTurn,hh,add_sub_cancel_left]

private lemma stabilizer (X : Config) (hx : Valid X) (hX : HasOrthogonalSymmetry X) :
    MirrorSymmetric X ∨ AxiallySymmetric X := by
  obtain ⟨L,π,hL,⟨u,hu⟩,hp⟩ := hX
  have hg : π ∈ gramGroup X := by
    intro i j
    unfold ip
    rw [← hp,← hp,hL]
  by_cases hin : Function.Involutive π
  · by_cases hm : ∃ j, π j ≠ j
    · obtain ⟨j,hj⟩ := hm
      exact classify hx hg hin hj
    push Not at hm
    obtain ⟨n,hn,c,_,hc⟩ := unit_multiple (sub_ne_zero.mpr hu)
    left
    refine ⟨n,1,hn,fun i => ?_⟩
    have he : dot n (X i) = 0 := by
      have eq := hL u (X i)
      rw [hp,hm] at eq
      change n ⬝ᵥ X i = 0
      rw [hc,smul_dotProduct,sub_dotProduct,show L u ⬝ᵥ X i = u ⬝ᵥ X i from eq,sub_self,smul_zero]
    simp [reflect,he]
  · unfold Function.Involutive at hin
    push Not at hin
    obtain ⟨i,hi⟩ := hin
    obtain ⟨σ,hσ,inv,j,hj⟩ := reverse_orbit hg hi
    exact classify hx hσ inv hj

private lemma label_pairs {π : Perm Vertex} (inv : Function.Involutive π)
    {p : Vertex} (hp : π p = p) (hc : (fixed π).card ≤ 2) :
    ∃ σ : Perm Vertex, σ 0 = p ∧ π (σ 1) = σ 2 ∧ π (σ 3) = σ 4 := by
  have he := census inv
  have hl : (leaders π).card = 2 := by omega
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp hl
  have ha : a < π a := (mem_filter.mp (show a ∈ leaders π by rw [h]; simp)).2
  have hb : b < π b := (mem_filter.mp (show b ∈ leaders π by rw [h]; simp)).2
  have hpa : p ≠ a := by rintro rfl; exact ha.ne hp.symm
  have hpb : p ≠ b := by rintro rfl; exact hb.ne hp.symm
  have hqa : p ≠ π a := hp ▸ π.injective.ne hpa
  have hqb : p ≠ π b := hp ▸ π.injective.ne hpb
  have ha' : a ≠ π b := by
    intro heq
    rw [heq,inv] at ha
    exact ha.not_ge hb.le
  have hb' : b ≠ π a := by
    intro heq
    rw [heq,inv] at hb
    exact hb.not_ge ha.le
  let y : Vertex → Vertex := ![p,a,π a,b,π b]
  have hi : Function.Injective y := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [y,hpa,hpb,hqa,hqb,ha',hb',ha.ne,hb.ne,hab,hpa.symm,hpb.symm,hqa.symm,hqb.symm,
        ha'.symm,hb'.symm,ha.ne',hb.ne',hab.symm]
  exact ⟨Equiv.ofBijective y hi.bijective_of_finite,rfl,rfl,rfl⟩

private lemma axial_form {X : Config} (hx : Valid X) (ht : AxiallySymmetric X) :
    ∃ σ : Perm Vertex,
      X (σ 2) = (2 * ip X (σ 0) (σ 1)) • X (σ 0) - X (σ 1) ∧
      X (σ 4) = (2 * ip X (σ 0) (σ 3)) • X (σ 0) - X (σ 3) := by
  obtain ⟨n,π,hn,h⟩ := ht
  have hnn : n ⬝ᵥ n = 1 := hn
  have inv : Function.Involutive π := by
    intro i
    apply hx.2
    rw [← h,← h]
    change (2 * (n ⬝ᵥ ((2 * (n ⬝ᵥ X i)) • n - X i))) • n - ((2 * (n ⬝ᵥ X i)) • n - X i) = _
    rw [dotProduct_sub,dotProduct_smul,hnn,smul_eq_mul]
    module
  have pole (i : Vertex) (hi : π i = i) : X i = n ∨ X i = -n := by
    have he := h i
    rw [hi,halfTurn,sub_eq_iff_eq_add] at he
    have hx' : X i = (n ⬝ᵥ X i) • n := by
      funext k
      have hk := congrFun he k
      change 2 * (n ⬝ᵥ X i) * n k = X i k + X i k at hk
      change X i k = (n ⬝ᵥ X i) * n k
      linarith
    have hu : X i ⬝ᵥ X i = 1 := hx.1 i
    have hs : (n ⬝ᵥ X i)^2 = 1 := by
      calc
        _ = ((n ⬝ᵥ X i) • n) ⬝ᵥ ((n ⬝ᵥ X i) • n) := by
          rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hnn]; ring
        _ = 1 := by rw [← hx', hu]
    rcases sq_eq_one_iff.mp hs with he | he
    · left; simpa [he] using hx'
    · right; simpa [he] using hx'
  have hc : (fixed π).card ≤ 2 := by
    rw [← card_image_of_injective _ hx.2]
    refine (card_le_card (t := {n,-n}) ?_).trans card_le_two
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simpa using pole i (mem_filter.mp hi).2
  obtain ⟨p,hp⟩ := fixed_point inv
  obtain ⟨σ,h0,h1,h3⟩ := label_pairs inv hp hc
  have pair (i : Vertex) : X (π i) = (2 * ip X (σ 0) i) • X (σ 0) - X i := by
    rw [← h,halfTurn,h0]
    rcases pole p hp with he | he
    · rw [ip,he]
    · change (2 * (n ⬝ᵥ X i)) • n - X i = (2 * (X p ⬝ᵥ X i)) • X p - X i
      rw [he,neg_dotProduct,mul_neg,neg_smul,smul_neg,neg_neg]
  exact ⟨σ, h1 ▸ pair (σ 1), h3 ▸ pair (σ 3)⟩

/-- The four cross edges alternate between r and 2ab-r. -/
private def table (a b r : ℝ) : GramEntries :=
  ![![1,-a,-a,-b,-b], ![-a,1,2*a^2-1,r,2*a*b-r],
    ![-a,2*a^2-1,1,2*a*b-r,r], ![-b,r,2*a*b-r,1,2*b^2-1],
    ![-b,2*a*b-r,r,2*b^2-1,1]]

private lemma axial_gram {X : Config} (hx : OnSphere X) {a b : ℝ}
    (ha : ip X 0 1 = -a) (hb : ip X 0 3 = -b)
    (h2 : X 2 = (2 * ip X 0 1) • X 0 - X 1) (h4 : X 4 = (2 * ip X 0 3) • X 0 - X 3) :
    ∀ i j, ip X i j = table a b (ip X 1 3) i j := by
  have diag (i) : ip X i i = 1 := hx i
  have row2 (i) : ip X i 2 = 2 * (-a) * ip X i 0 - ip X i 1 := by
    change X i ⬝ᵥ X 2 = _
    rw [h2,ha,dotProduct_sub,dotProduct_smul]; rfl
  have row4 (i) : ip X i 4 = 2 * (-b) * ip X i 0 - ip X i 3 := by
    change X i ⬝ᵥ X 4 = _
    rw [h4,hb,dotProduct_sub,dotProduct_smul]; rfl
  have h02 : ip X 0 2 = -a := by rw [row2,diag,ha]; ring
  have h04 : ip X 0 4 = -b := by rw [row4,diag,hb]; ring
  have h12 : ip X 1 2 = 2*a^2-1 := by rw [row2,sym X 1 0,ha,diag]; ring
  have h34 : ip X 3 4 = 2*b^2-1 := by rw [row4,sym X 3 0,hb,diag]; ring
  have h14 : ip X 1 4 = 2*a*b-ip X 1 3 := by rw [row4,sym X 1 0,ha]; ring
  have h23 : ip X 2 3 = 2*a*b-ip X 1 3 := by
    rw [sym X 2 3,row2,sym X 3 0,sym X 3 1,hb]; ring
  have h24 : ip X 2 4 = ip X 1 3 := by rw [row4,sym X 2 0,h02,h23]; ring
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [table,diag,ha,hb,h02,h04,h12,h34,h14,h23,h24] <;>
    rw [sym] <;> simp [ha,hb,h02,h04,h12,h34,h14,h23,h24]

private lemma depth_mirror (a b : ℝ) : MirrorSymmetric (depthConfig a b) := by
  refine ⟨![1,0,0],Equiv.swap 1 2,by norm_num [dot,Fin.sum_univ_succ],?_⟩
  intro i
  funext k
  fin_cases i <;> fin_cases k <;>
    norm_num [reflect,depthConfig,dot,Fin.sum_univ_succ,Equiv.swap_apply_def] <;> ring

private lemma depth_table {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    ∀ i j, ip (depthConfig a b) i j = table a b (a*b) i j := by
  let X := depthConfig a b
  have h1 : ip X 0 1 = -a := by simp [ip,X,depthConfig,dot,Fin.sum_univ_succ]
  have h3 : ip X 0 3 = -b := by simp [ip,X,depthConfig,dot,Fin.sum_univ_succ]
  have h13 : ip X 1 3 = a*b := by simp [ip,X,depthConfig,dot,Fin.sum_univ_succ]
  rw [← h13]
  refine axial_gram (Foundation.f1.depthValid a b ha hb).1 h1 h3 ?_ ?_
  · rw [h1]
    funext k
    fin_cases k <;> simp [depthConfig]
    ring
  · rw [h3]
    funext k
    fin_cases k <;> simp [depthConfig]
    ring

private lemma axial_energy (f : ℝ → ℝ) {X : Config} {a b r : ℝ}
    (hg : ∀ i j, ip X i j = table a b r i j) :
    energy f X = 2*f (-a) + 2*f (-b) + f (2*a^2-1) + f (2*b^2-1) +
      2*(f r + f (2*a*b-r)) := by
  have edges : pairs =
      {((0 : Fin 5),(1 : Fin 5)),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} :=
    by decide
  simp [energy,edges,hg,table]
  ring

private lemma half_turn (f : ℝ → ℝ) (X : Config) (hf : StrictAnalytic f)
    (hx : Valid X) (ht : AxiallySymmetric X) :
    ∃ Y, Valid Y ∧ MirrorSymmetric Y ∧ energy f Y ≤ energy f X ∧
      (energy f Y = energy f X → Congruent X Y) := by
  obtain ⟨σ,h2,h4⟩ := axial_form hx ht
  let Z : Config := fun i => X (σ i)
  have hz : Valid Z := ⟨fun i => hx.1 _,hx.2.comp σ.injective⟩
  let a := -ip Z 0 1
  let b := -ip Z 0 3
  let r := ip Z 1 3
  have hg : ∀ i j, ip Z i j = table a b r i j :=
    axial_gram hz.1 (neg_neg _).symm (neg_neg _).symm h2 h4
  have bound (u : ℝ) (h : 2*u^2-1 < 1) : |u| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have ha : |a| < 1 := bound a (by
    have h := (Foundation.f1.bounds Z hz 1 2 (by decide)).2
    rw [hg] at h
    exact h)
  have hb : |b| < 1 := bound b (by
    have h := (Foundation.f1.bounds Z hz 3 4 (by decide)).2
    rw [hg] at h
    exact h)
  have hcon : Congruent Z X :=
    (Foundation.f7.congruent_iff Z X).mpr ⟨σ,fun _ _ => rfl⟩
  have henergy := (Foundation.f1.congruentEnergy f Z X hcon).symm.trans (axial_energy f hg)
  have he (hne : r ≠ a*b) : energy f (depthConfig a b) < energy f X := by
    have h1 : r ∈ physicalInterval := Foundation.f1.bounds Z hz 1 3 (by decide)
    have h2' : 2*a*b-r ∈ physicalInterval := by
      have h := Foundation.f1.bounds Z hz 1 4 (by decide)
      rw [hg] at h
      exact h
    have h := hf.2.2.2.1.2 h1 h2' (by intro he; apply hne; linarith)
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1/2*r + 1/2*(2*a*b-r) = a*b by ring] at h
    rw [henergy,Foundation.f1.depthEnergy_eq f a b ha.le hb.le,depthEnergy]
    linarith only [h]
  refine ⟨depthConfig a b,Foundation.f1.depthValid a b ha hb,depth_mirror a b,?_⟩
  by_cases h : r = a*b
  · have hc : Congruent X (depthConfig a b) := by
      refine (Foundation.f7.congruent_iff _ _).mpr ⟨σ.symm,fun i j => ?_⟩
      rw [depth_table ha hb, ← h, ← hg]
      simp only [ip,Z,Equiv.apply_symm_apply]
    exact ⟨(Foundation.f1.congruentEnergy f _ _ hc).symm.le,fun _ => hc⟩
  · exact ⟨(he h).le,fun eq => ((he h).ne eq).elim⟩

theorem g19 : OrthogonalStabilizerReduction where
  stabilizer := stabilizer
  halfTurn := half_turn

end
end FivePointMonotone.Solutions.Geometry
