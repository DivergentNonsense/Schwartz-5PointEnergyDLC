import FivePointMonotone.Solutions.Riesz.RZ12
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone FivePointMonotone.Riesz Polynomial Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

namespace Reference

/-! The same second-order recurrence controls the finite Taylor data and
the sign of the Hermite remainder. No infinite series are needed. -/

def U : Set ℝ := Ioo (-1/4) (5/4)
lemma openU : IsOpen U := isOpen_Ioo
lemma includes : Icc (0:ℝ) 1 ⊆ U := by
  rintro x ⟨hl,hu⟩
  exact ⟨by linarith,by linarith⟩

lemma smooth_derivs {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ContDiffOn ℝ ∞ (deriv^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ((contDiffOn_infty_iff_deriv_of_isOpen openU).mp ih).2

lemma next_deriv {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) {z : ℝ} (hz : z ∈ U) (n : ℕ) :
    HasDerivAt (deriv^[n] f) ((deriv^[n+1] f) z) z := by
  rw [Function.iterate_succ_apply']
  exact (((contDiffOn_infty_iff_deriv_of_isOpen openU).mp
    (smooth_derivs hf n)).1.differentiableAt (openU.mem_nhds hz)).hasDerivAt

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Quad
variable (Q : Quad)

def D (z : ℝ) := Q.a + Q.b*z + Q.c*z^2
def E (z : ℝ) := Q.b + 2*Q.c*z
def F (p z : ℝ) := Q.D z ^ (-p)
def J (p : ℝ) (n : ℕ) := deriv^[n] (Q.F p)
def Positive : Prop := ∀ z ∈ U, 0 < Q.D z

lemma first (z : ℝ) : HasDerivAt Q.D (Q.E z) z := by
  unfold D E
  convert (((hasDerivAt_id' z).const_mul Q.b).const_add Q.a).add
    ((hasDerivAt_pow 2 z).const_mul Q.c) using 1
  norm_num
  ring

lemma second (z : ℝ) : HasDerivAt Q.E (2*Q.c) z := by
  unfold E
  simpa using (((hasDerivAt_id' z).const_mul (2*Q.c)).const_add Q.b)

lemma smooth (h : Q.Positive) (p : ℝ) : ContDiffOn ℝ ∞ (Q.F p) U := by
  have hd : ContDiffOn ℝ ∞ Q.D U := by unfold D; fun_prop
  exact hd.rpow_const_of_ne (fun z hz => (h z hz).ne')

/-- Repeatedly differentiate D F' + p D' F = 0. The Taylor recursion
only retains the two previous terms because the base is quadratic. -/
lemma recurrence (h : Q.Positive) (p : ℝ) (n : ℕ) {z : ℝ} (hz : z ∈ U) :
    Q.D z * Q.J p (n+1) z + (p+n)*Q.E z*Q.J p n z +
      n*(2*p+(n:ℝ)-1)*Q.c*Q.J p (n-1) z = 0 := by
  induction n generalizing z with
  | zero =>
    have hd := (Q.first z).rpow_const (p := -p) (Or.inl (h z hz).ne')
    change HasDerivAt (Q.F p) _ z at hd
    simp only [J,Nat.zero_add,Function.iterate_zero_apply,Function.iterate_one,hd.deriv,Nat.cast_zero,
      add_zero,zero_mul]
    unfold F
    rw [Real.rpow_sub_one (h z hz).ne']
    have := h z hz
    field_simp
    ring
  | succ n ih =>
    have dj (k : ℕ) : HasDerivAt (Q.J p k) (Q.J p (k+1) z) z :=
      next_deriv (Q.smooth h p) hz k
    have hd := (((Q.first z).mul (dj (n+1))).add
      (((Q.second z).const_mul (p+n)).mul (dj n))).add
      ((dj (n-1)).const_mul ((n:ℝ)*(2*p+(n:ℝ)-1)*Q.c))
    have hc := hd.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ))
      (eventually_of_mem (openU.mem_nhds hz) (fun t ht => (ih ht).symm))
    have he := hc.unique (hasDerivAt_const z (0:ℝ))
    cases n with
    | zero =>
      norm_num at he ⊢
      linarith only [he]
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.cast_succ] at he ⊢
      linarith only [he]

end Quad

namespace Quad

/-- Choose the sign of the variable so that the base is decreasing at z.
For a concave quadratic all the resulting derivatives are nonnegative. -/
lemma signs (Q : Quad) (h : Q.Positive) {p z s : ℝ} (hp : 1 ≤ p) (hz : z ∈ U)
    (hc : Q.c ≤ 0) (hs : s^2 = 1) (he : 0 ≤ -s*Q.E z) (n : ℕ) :
    0 ≤ s^n*Q.J p n z ∧ (0 < -s*Q.E z → 0 < s^n*Q.J p n z) := by
  have hd := h z hz
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [pow_zero,one_mul]
      have h₀ : 0 < Q.J p 0 z := Real.rpow_pos_of_pos hd _
      exact ⟨h₀.le,fun _ => h₀⟩
    | succ n =>
      obtain ⟨hn,hn'⟩ := ih n (by omega)
      have hprev := (ih (n-1) (by omega)).1
      have hp' : 0 < p+(n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h' : 0 ≤ 2*p+(n:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) h')
        (neg_nonneg.mpr hc)) hprev
      have hrec : Q.D z * (s^(n+1)*Q.J p (n+1) z) =
          (p+n)*(-s*Q.E z)*(s^n*Q.J p n z) +
          n*(2*p+(n:ℝ)-1)*(-Q.c)*(s^(n-1)*Q.J p (n-1) z) := by
        have hr := congrArg (fun t : ℝ => s^(n+1)*t) (Q.recurrence h p n hz)
        cases n with
        | zero =>
          norm_num at hr ⊢
          rcases hr with hzero | hzero
          · rw [hzero]; ring
          · linear_combination s * hzero
        | succ m =>
          have hpow : s^(m+1+1) = s^m := by rw [pow_add s m 2,hs,mul_one]
          rw [hpow] at hr
          rw [hpow,pow_succ]
          simp only [Nat.succ_sub_one,Nat.cast_succ] at hr ⊢
          linear_combination hr + (p+((m:ℝ)+1))*Q.E z*s^m*Q.J p (m+1) z*hs
      constructor
      · apply nonneg_of_mul_nonneg_right _ hd
        rw [hrec]
        exact add_nonneg (mul_nonneg (mul_nonneg hp'.le he) hn) h₂
      · intro ht
        apply pos_of_mul_pos_right _ hd.le
        rw [hrec]
        exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hp' ht) (hn' ht)) h₂

end Quad

/-- One step of the finite table in powerJets. -/
def entry (d : List ℝ) (j : ℕ) := d[j]?.getD 0

def term (p : ℝ) (d xs : List ℝ) (n j : ℕ) :=
  (1 + (p-1)*(j:ℝ)/(n:ℝ))*entry d j / entry d 0 * entry xs (n-j)

def table (p : ℝ) (d : List ℝ) (b : ℝ) (n : ℕ) :=
  (List.range n).foldl (fun xs i =>
    xs ++ [-∑ j ∈ Finset.Icc (1:ℕ) (i+1), term p d xs (i+1) j]) [b]

lemma table_succ (p : ℝ) (d : List ℝ) (b : ℝ) (n : ℕ) :
    table p d b (n+1) = table p d b n ++
      [-∑ j ∈ Finset.Icc (1:ℕ) (n+1), term p d (table p d b n) (n+1) j] := by
  simp [table,List.range_succ]

namespace Quad

variable (Q : Quad)

structure Coefficients (z : ℝ) (d : List ℝ) : Prop where
  value : entry d 0 = Q.D z
  slope : entry d 1 = Q.E z
  quadratic : entry d 2 = Q.c
  higher : ∀ j, 2 < j → entry d j = 0

lemma next_entry (h : Q.Positive) {z : ℝ} (hz : z ∈ U) {d : List ℝ}
    (hd : Q.Coefficients z d) (p : ℝ) (xs : List ℝ) (n : ℕ)
    (hx : ∀ j ≤ n, entry xs j = Q.J p j z / (j.factorial:ℝ)) :
    -(∑ j ∈ Finset.Icc (1:ℕ) (n+1), term p d xs (n+1) j) =
      Q.J p (n+1) z / ((n+1).factorial:ℝ) := by
  have hr := Q.recurrence h p n hz
  have hv := h z hz
  cases n with
  | zero =>
    rw [zero_add,Finset.Icc_self,Finset.sum_singleton]
    unfold term
    rw [hd.value,hd.slope,Nat.sub_self,hx 0 le_rfl]
    norm_num at hr ⊢
    field_simp
    linarith only [hr]
  | succ n =>
    have hs : (∑ j ∈ Finset.Icc (1:ℕ) (n+1+1), term p d xs (n+1+1) j) =
        term p d xs (n+1+1) 1 + term p d xs (n+1+1) 2 := by
      rw [← Finset.sum_pair (f := term p d xs (n+1+1)) (by decide : (1:ℕ) ≠ 2)]
      symm
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj hj'
        simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc] at hj hj'
        unfold term
        rw [hd.higher j (by omega)]
        ring
    rw [hs]
    unfold term
    rw [hd.value,hd.slope,hd.quadratic,Nat.add_sub_cancel,
      show n+1+1-2 = n by omega,hx (n+1) le_rfl,hx n (by omega)]
    simp only [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      Nat.cast_zero] at hr ⊢
    have hf : 0 < (n.factorial:ℝ) := by positivity
    field_simp
    linarith only [hr]

lemma table_correct (h : Q.Positive) {z : ℝ} (hz : z ∈ U) {d : List ℝ}
    (hd : Q.Coefficients z d) (p : ℝ) (n : ℕ) :
    let xs := table p d (Q.F p z) n
    xs.length = n+1 ∧ ∀ j ≤ n, entry xs j = Q.J p j z / (j.factorial:ℝ) := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [entry,table,J]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [table_succ]
    refine ⟨by simp [ih.1],?_⟩
    intro j hj
    rcases hj.lt_or_eq with hlt | rfl
    · unfold entry
      rw [List.getElem?_append_left (by rw [ih.1]; exact hlt)]
      exact ih.2 j (by omega)
    · unfold entry
      rw [List.getElem?_append_right (by rw [ih.1]),ih.1,Nat.sub_self]
      exact Q.next_entry h hz hd p _ n ih.2

lemma powerJets_correct (h : Q.Positive) {z : ℝ} (hz : z ∈ U) {d : List ℝ}
    (hd : Q.Coefficients z d) (p : ℝ) (j : ℕ) (hj : j < 5) :
    entry (powerJets p d (Q.F p z)) j = Q.J p j z / (j.factorial:ℝ) :=
  (Q.table_correct h hz hd p 4).2 j (by omega)

end Quad

def north : Quad := ⟨3/2,-1/2,0⟩
def rim : Quad := ⟨3/2,1,-1/2⟩
def cross (a : ℝ) : Quad := ⟨1,-a^2,0⟩

lemma north_pos : north.Positive := by
  rintro z ⟨hl,hu⟩
  simp only [north,Quad.D]
  linarith

lemma rim_pos : rim.Positive := by
  rintro z ⟨hl,hu⟩
  simp only [rim,Quad.D]
  nlinarith

lemma cross_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1/4) : (cross a).Positive := by
  rintro z ⟨_,hu⟩
  simp only [cross,Quad.D]
  nlinarith [mul_lt_mul_of_pos_left hu (sq_pos_of_pos ha)]

lemma north_coeff (z : ℝ) : north.Coefficients z [(3-z)/2,-(1/2)] := by
  constructor
  · simp [entry,north,Quad.D]; ring
  · norm_num [entry,north,Quad.E]
  · rfl
  · intro j hj
    rw [entry,List.getElem?_eq_none (by simp; omega)]
    rfl

lemma rim_coeff (z : ℝ) : rim.Coefficients z [(3+2*z-z^2)/2,1-z,-(1/2)] := by
  constructor
  · simp [entry,rim,Quad.D]; ring
  · simp [entry,rim,Quad.E]; ring
  · norm_num [entry,rim]
  · intro j hj
    have h : [(3+2*z-z^2)/2,1-z,-(1/2)].length ≤ j := by simp; omega
    rw [entry,List.getElem?_eq_none h]
    rfl

lemma latitude_eq (p : ℝ) :
    latitudeInZ p = fun z => 2*north.F p z + rim.F p z := by
  ext z
  have h₁ : north.D z = 1+(1-z)/2 := by simp [north,Quad.D]; ring
  have h₂ : rim.D z = 2*(1-((1-z)/2)^2) := by simp [rim,Quad.D]; ring
  simp only [latitudeInZ,latitudeTerm,Quad.F,h₁,h₂,Real.rpow_eq_pow]

lemma latitude_smooth (p : ℝ) : ContDiffOn ℝ ∞ (latitudeInZ p) U := by
  rw [latitude_eq]
  exact (contDiffOn_const.mul (north.smooth north_pos p)).add (rim.smooth rim_pos p)

lemma latitude_derivs (p : ℝ) (n : ℕ) {z : ℝ} (hz : z ∈ U) :
    (deriv^[n] (latitudeInZ p)) z = 2*north.J p n z + rim.J p n z := by
  induction n generalizing z with
  | zero => rw [latitude_eq]; rfl
  | succ n ih =>
    have he : (deriv^[n] (latitudeInZ p)) =ᶠ[𝓝 z]
        (fun t => 2*north.J p n t + rim.J p n t) :=
      eventually_of_mem (openU.mem_nhds hz) fun t ht => ih ht
    rw [Function.iterate_succ_apply',he.deriv_eq]
    exact (((next_deriv (north.smooth north_pos p) hz n).const_mul 2).add
      (next_deriv (rim.smooth rim_pos p) hz n)).deriv

lemma latitude_eighth {p : ℝ} (hp : 1 ≤ p) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 < (deriv^[8] (latitudeInZ p)) z := by
  have hu := includes hz
  have hn := (north.signs north_pos hp hu (by norm_num [north])
    (show (1:ℝ)^2 = 1 by norm_num) (by norm_num [Quad.E,north]) 8).2 (by norm_num [Quad.E,north])
  have hr := (rim.signs rim_pos hp hu (by norm_num [rim])
    (show (-1:ℝ)^2 = 1 by norm_num) (by simp [Quad.E,rim]; linarith [hz.2]) 8).1
  norm_num at hn hr
  rw [latitude_derivs p 8 hu]
  linarith

lemma jets_at (p : ℝ) {z : ℝ} (hz : z ∈ U) (j : ℕ) (hj : j < 5) :
    entry (latitudeJets p z (north.F p z) (rim.F p z)) j =
      (deriv^[j] (latitudeInZ p)) z / (j.factorial:ℝ) := by
  let d := [(3-z)/2,-(1/2)]
  let e := [(3+2*z-z^2)/2,1-z,-(1/2)]
  change entry ((List.range 5).map (fun i => 2*entry (powerJets p d (north.F p z)) i +
    entry (powerJets p e (rim.F p z)) i)) j = _
  rw [entry,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some]
  rw [north.powerJets_correct north_pos hz (north_coeff z) p j hj,
    rim.powerJets_correct rim_pos hz (rim_coeff z) p j hj,latitude_derivs p j hz]
  ring

lemma latitude_rows {p a : ℝ} (ha : OptimalDepth p a) (i : Fin 3) (j : Fin 5) :
    let z := (criticalLatitudeNodes a)[i.val]?.getD 0
    let jet := (criticalLatitudeJets p a)[i.val]?.getD []
    jet[j.val]?.getD 0 = (deriv^[j.val] (latitudeInZ p)) z / (j.val.factorial : ℝ) := by
  have ha₀ := ha.1
  have ha₁ := ha.2.1
  have h₀ : 0 < 1-a := by linarith
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < 1-a^2 := by nlinarith
  have he := ha.2.2
  simp only [rootResidual,Real.rpow_eq_pow,sub_eq_zero] at he
  suffices h : ∀ i : Fin 3, (criticalLatitudeJets p a)[i.val]?.getD [] =
      let z := (criticalLatitudeNodes a)[i.val]?.getD 0
      latitudeJets p z (north.F p z) (rim.F p z) by
    dsimp only
    rw [h]
    have hh : (criticalLatitudeNodes a)[i.val]?.getD 0 ∈ Icc (0:ℝ) 1 := by
      fin_cases i <;> simp [criticalLatitudeNodes]
      constructor <;> linarith
    exact jets_at p (includes hh) j.val j.isLt
  intro k
  fin_cases k
  · change latitudeJets p 0 ((2/3:ℝ)^p) ((2/3:ℝ)^p) =
      latitudeJets p 0 (north.F p 0) (rim.F p 0)
    have he' : (3/2:ℝ)^(-p) = (2/3:ℝ)^p := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2),← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2)]
      norm_num
    norm_num [Quad.F,north,rim,Quad.D,he']
  · let M := (1-a^2)^(-p)
    let b := (2:ℝ)^(-p)
    change latitudeJets p (1-2*a) (M*(2+b)*a/(1-a)) (b*M) =
      latitudeJets p (1-2*a) (north.F p (1-2*a)) (rim.F p (1-2*a))
    have hn : north.F p (1-2*a) = M*(2+b)*a/(1-a) := by
      unfold Quad.F M b
      rw [show north.D (1-2*a) = 1+a by simp [north,Quad.D]; ring, mul_assoc _ (2+_) a,← he,
        Real.rpow_add_one h₀.ne',show 1-a^2 = (1-a)*(1+a) by ring,
        Real.mul_rpow h₀.le h₁.le,Real.rpow_neg h₀.le]
      have hp := Real.rpow_pos_of_pos h₀ p
      field_simp
    have hr : rim.F p (1-2*a) = b*M := by
      unfold Quad.F M b
      rw [show rim.D (1-2*a) = 2*(1-a^2) by simp [rim,Quad.D]; ring,
        Real.mul_rpow (by norm_num) h₂.le]
    rw [hn,hr]
  · change latitudeJets p 1 1 ((2:ℝ)^(-p)) = latitudeJets p 1 (north.F p 1) (rim.F p 1)
    norm_num [Quad.F,north,rim,Quad.D]

/-- The two minorants have the same three useful properties. -/
structure Minorant (f : ℝ → ℝ) (nodes : List ℝ) (k : ℕ) (H : ℝ[X]) : Prop where
  degree : H.natDegree ≤ k
  contact : ∀ z ∈ nodes, H.eval z = f z ∧ H.derivative.eval z = deriv f z
  lower : ∀ z ∈ Icc (0:ℝ) 1, H.eval z ≤ f z

lemma minorant_of_jets (f : ℝ → ℝ) (nodes : List ℝ) (jets : List (List ℝ)) (o : List ℕ)
    (hf : ContDiffOn ℝ ∞ f U) (hn : nodes.Pairwise (· < ·)) (ho : o.Pairwise (· ≤ ·))
    (hl : 0 < o.length) (hi : ∀ i ∈ o, i < nodes.length)
    (hb : ∀ z ∈ nodes, z ∈ Icc (0:ℝ) 1) (hm : ∀ i < nodes.length, 2 ≤ o.count i)
    (hj : ∀ i < nodes.length, ∀ j < o.count i,
      (jets[i]?.getD [])[j]?.getD 0 = (deriv^[j] f) (nodes[i]?.getD 0) / (j.factorial : ℝ))
    (hs : ∀ z ∈ Icc (0:ℝ) 1, 0 < (deriv^[o.length] f) z)
    (hw : ∀ x : ℝ, 0 ≤ (o.map fun i => x - nodes[i]?.getD 0).prod) :
    Minorant f nodes (o.length-1) (hermite nodes jets o) := by
  have bounds (i : ℕ) (h : i ∈ o) : i < nodes.length ∧ nodes[i]?.getD 0 ∈ Icc (0:ℝ) 1 := by
    refine ⟨hi i h,?_⟩
    rw [List.getElem?_eq_getElem (hi i h),Option.getD_some]
    exact hb _ (List.getElem_mem _)
  obtain ⟨hd,hc,hr⟩ := hermiteWithJets f U 0 1 nodes jets o openU includes hf hn ho hl bounds
    (fun i h => hj i (hi i h))
  refine ⟨Nat.le_pred_of_lt hd,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp hz
    have h₂ := hm i hi'
    have hmem := List.count_pos_iff.mp (show 0 < o.count i by omega)
    have h₀ := hc i hmem 0 (by omega)
    have h₁ := hc i hmem 1 (by omega)
    simp only [List.getElem?_eq_getElem hi',Option.getD_some,Function.iterate_zero_apply,
      Function.iterate_one] at h₀ h₁
    exact ⟨h₀,h₁⟩
  · intro x hx
    obtain ⟨ξ,hξ,he⟩ := hr x hx
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (div_nonneg (hs ξ hξ).le (by positivity)) (hw x)

def latPoly (p a : ℝ) : ℝ[X] :=
  hermite (criticalLatitudeNodes a) (criticalLatitudeJets p a) [0,0,0,0,1,1,2,2]

lemma nodes_sorted {p a : ℝ} (ha : OptimalDepth p a) :
    (criticalLatitudeNodes a).Pairwise (· < ·) := by
  simp [criticalLatitudeNodes]
  constructor <;> linarith [ha.1,ha.2.1]

lemma nodes_mem {p a : ℝ} (ha : OptimalDepth p a) (z : ℝ) (hz : z ∈ criticalLatitudeNodes a) :
    z ∈ Icc (0:ℝ) 1 := by
  simp only [criticalLatitudeNodes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> constructor <;> linarith [ha.1,ha.2.1]

lemma latitude_minorant {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) :
    Minorant (latitudeInZ p) (criticalLatitudeNodes a) 7 (latPoly p a) := by
  let o : List ℕ := [0,0,0,0,1,1,2,2]
  have hc (i : ℕ) (hi : i < (criticalLatitudeNodes a).length) :
      2 ≤ o.count i ∧ o.count i ≤ 4 := by
    change i < 3 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  refine minorant_of_jets (latitudeInZ p) (criticalLatitudeNodes a) (criticalLatitudeJets p a) o
    (latitude_smooth p) (nodes_sorted ha) (by decide) (by decide) ?_ (nodes_mem ha)
    (fun i hi => (hc i hi).1) ?_ (fun _ hz => latitude_eighth hp hz) ?_
  · intro i hi
    change i < 3
    simp [o] at hi
    omega
  · intro i hi j hj
    have hu := (hc i hi).2
    exact latitude_rows ha ⟨i,hi⟩ ⟨j,by omega⟩
  · intro x
    have h : 0 ≤ x^4 * (x-(1-2*a))^2 * (x-1)^2 := by positivity
    simp [o,criticalLatitudeNodes]
    linarith only [h]

def across (p a t : ℝ) := 4*(cross a).F p t

def crossRows (p a : ℝ) : List (List ℝ) :=
  let M := (1-a^2)^(-p)
  [[4,4*p*a^2],[4*M,4*p*a^2*M/(1-a^2)]]

def crossPoly (p a : ℝ) := hermite [0,1] (crossRows p a) [0,0,1,1]

lemma cross_base (a t : ℝ) : (cross a).D t = 1-a^2*t := by simp [cross,Quad.D]; ring

lemma across_eq (p a t : ℝ) : across p a t = 4*(1-a^2*t)^(-p) := by
  rw [across,Quad.F,cross_base]

lemma across_smooth {a : ℝ} (ha : 0 < a) (ha' : a < 1/4) (p : ℝ) :
    ContDiffOn ℝ ∞ (across p a) U :=
  contDiffOn_const.mul ((cross a).smooth (cross_pos ha ha') p)

lemma across_deriv {p a t : ℝ} (ha : 0 < a) (ha' : a < 1/4) (ht : t ∈ U) :
    deriv (across p a) t = 4*p*a^2*(1-a^2*t)^(-p)/(1-a^2*t) := by
  have hd := cross_pos ha ha' t ht
  have h := ((((cross a).first t).rpow_const (p := -p) (Or.inl hd.ne')).const_mul 4).deriv
  rw [Real.rpow_sub_one hd.ne',cross_base,show (cross a).E t = -a^2 by simp [cross,Quad.E]] at h
  exact h.trans (by ring)

lemma across_fourth {p a t : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (ha' : a < 1/4)
    (ht : t ∈ Icc (0:ℝ) 1) : 0 < (deriv^[4] (across p a)) t := by
  have hc := cross_pos ha ha'
  have he (n : ℕ) (x : ℝ) (hx : x ∈ U) :
      (deriv^[n] (across p a)) x = 4*(cross a).J p n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      have h : (deriv^[n] (across p a)) =ᶠ[𝓝 x] (fun t => 4*(cross a).J p n t) :=
        eventually_of_mem (openU.mem_nhds hx) fun y hy => ih y hy
      rw [Function.iterate_succ_apply',h.deriv_eq]
      exact ((next_deriv ((cross a).smooth hc p) hx n).const_mul 4).deriv
  have hs : 0 < -(1:ℝ)*(cross a).E t := by simp [cross,Quad.E]; positivity
  have h := ((cross a).signs hc hp (includes ht) le_rfl
    (show (1:ℝ)^2 = 1 by norm_num) hs.le 4).2 hs
  rw [he 4 t (includes ht)]
  norm_num at h
  exact mul_pos (by norm_num) h

lemma cross_minorant {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) :
    Minorant (across p a) [0,1] 3 (crossPoly p a) := by
  have ha₀ := ha.1
  have ha₁ := ha.2.1
  let o : List ℕ := [0,0,1,1]
  have hc (i : ℕ) (hi : i < 2) : o.count i = 2 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  refine minorant_of_jets _ [0,1] (crossRows p a) o (across_smooth ha₀ ha₁ p)
    (by simp) (by decide) (by decide) ?_ ?_ (fun i hi => (hc i hi).ge) ?_
    (fun _ ht => across_fourth hp ha₀ ha₁ ht) ?_
  · intro i hi
    change i < 2
    simp [o] at hi
    omega
  · simp
  · intro i hi j hj
    change i < 2 at hi
    rw [hc i hi] at hj
    have h₀ := across_deriv (p := p) ha₀ ha₁ (includes (show (0:ℝ) ∈ Icc 0 1 by simp))
    have h₁ := across_deriv (p := p) ha₀ ha₁ (includes (show (1:ℝ) ∈ Icc 0 1 by simp))
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp [crossRows,across_eq,h₀,h₁]
  · intro x
    simp [o]
    linarith only [show 0 ≤ x^2*(x-1)^2 by positivity]

/-- Evaluation and degree bounds for the repository's symmetric sum,
for arbitrary degrees. Odd powers of the radius cancel in pairs. -/
lemma even_terms (a c r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n/2+1), 2*(n.choose (2*j):ℝ)*a *
      c^(n-2*j) * (r^2)^j) = a*(c+r)^n + a*(c-r)^n := by
  rw [add_comm c r,sub_eq_add_neg,add_comm c (-r),add_pow,add_pow,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_of_injOn (fun j : ℕ => 2*j)
  · intro i _ j _ he
    dsimp only at he
    omega
  · intro i hi
    simp only [Finset.mem_coe,Finset.mem_range] at hi ⊢
    omega
  · intro i hi he
    rw [Finset.mem_range] at hi
    have hne : 2*(i/2) ≠ i :=
      fun h => he ⟨i/2,Finset.mem_range.mpr (by omega),h⟩
    have ho : Odd i := ⟨i/2,by omega⟩
    rw [ho.neg_pow]
    ring
  · intro j _
    rw [pow_mul r 2 j,pow_mul (-r) 2 j,neg_sq]
    ring

lemma symmetric_eval (H c w : ℝ[X]) {u r : ℝ} (hw : w.eval u = r^2) :
    (symmetricSum H c w).eval u = H.eval (c.eval u+r) + H.eval (c.eval u-r) := by
  rw [symmetricSum,eval_finsetSum,eval_eq_sum_range (p := H) (c.eval u+r),
    eval_eq_sum_range (p := H) (c.eval u-r),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,hw]
  exact even_terms _ _ _ _

lemma symmetric_degree (H c w : ℝ[X]) (hc : c.natDegree ≤ 1) (hw : w.natDegree ≤ 2) :
    (symmetricSum H c w).natDegree ≤ H.natDegree := by
  unfold symmetricSum
  apply natDegree_sum_le_of_forall_le
  intro n hn
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [Finset.mem_range] at hn hj
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (le_of_eq (natDegree_C _))
    (natDegree_pow_le_of_le _ hc))) (natDegree_pow_le_of_le _ hw)).trans
  omega

def β (a : ℝ) := (1/4-a)/(a+1/4)
def param (a : ℝ) := (referenceBasis a).1
def complement (a : ℝ) := (referenceBasis a).2.1
def mid (a : ℝ) := (referenceBasis a).2.2
def center (a : ℝ) := C 1-C 2*mid a
def radSq (a : ℝ) := C (1/4)*param a
def radius (a u : ℝ) := Real.sqrt ((param a).eval u)/4

lemma param_eval (a u : ℝ) : (param a).eval u = (1-β a)*u + β a*u^2 := by
  simp [param,referenceBasis,β]

lemma comp_eval (a u : ℝ) : (complement a).eval u = 1-(param a).eval u := by
  change (C 1-param a).eval u = _
  rw [eval_sub,eval_C]

lemma mid_eval (a u : ℝ) : (mid a).eval u = a+(1/4-a)*u := by
  simp [mid,referenceBasis]

lemma param_zero (a : ℝ) : (param a).eval 0 = 0 := by simp [param_eval]
lemma param_one (a : ℝ) : (param a).eval 1 = 1 := by simp [param_eval]

lemma param_strict {p a : ℝ} (ha : OptimalDepth p a) :
    StrictMonoOn (param a).eval (Icc 0 1) := by
  obtain ⟨h₀,h₁,_⟩ := ha
  have hβ : 0 < β a := div_pos (by linarith) (by linarith)
  have hb : β a < 1 := (div_lt_one (by linarith : 0 < a+1/4)).mpr (by linarith)
  intro u hu v _ huv
  change (param a).eval u < (param a).eval v
  rw [param_eval,param_eval]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left huv (sub_pos.mpr hb))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 huv.le 2) hβ.le)

lemma param_mem {p a u : ℝ} (ha : OptimalDepth p a) (hu : u ∈ Icc (0:ℝ) 1) :
    (param a).eval u ∈ Icc (0:ℝ) 1 := by
  have h := (param_strict ha).monotoneOn
  exact ⟨(param_zero a).symm.trans_le (h ⟨le_rfl,zero_le_one⟩ hu hu.1),
    (h hu ⟨zero_le_one,le_rfl⟩ hu.2).trans_eq (param_one a)⟩

lemma param_onto (a : ℝ) (d : ℝ) (hd : d ∈ Icc (0:ℝ) 1) :
    ∃ u ∈ Icc (0:ℝ) 1, (param a).eval u = d :=
  intermediate_value_Icc zero_le_one (param a).differentiable.continuous.continuousOn
    (show d ∈ Icc ((param a).eval 0) ((param a).eval 1) by rwa [param_zero,param_one])

lemma mid_sq {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (mid a).eval u ^ 2 = a^2*(1-(param a).eval u) + (param a).eval u/16 := by
  rw [mid_eval,param_eval,β]
  have : 0 < a+1/4 := by positivity
  field_simp
  ring

lemma radius_sq {a u : ℝ} (ht : 0 ≤ (param a).eval u) :
    radius a u ^ 2 = (param a).eval u/16 := by
  rw [radius,div_pow,Real.sq_sqrt ht]
  norm_num

lemma reference_point {p a u : ℝ} (ha : OptimalDepth p a) (hu : u ∈ Icc (0:ℝ) 1) :
    let (x,y) := criticalReferencePoint a u
    DepthDomain x y ∧ depthDifference x y = (param a).eval u ∧
      x*y = a^2*(1-(param a).eval u) := by
  have ht := param_mem ha hu
  have hm := mid_sq ha.1 u
  have hr := radius_sq ht.1
  have hm₀ : 0 ≤ (mid a).eval u := by
    rw [mid_eval]
    exact add_nonneg ha.1.le (mul_nonneg (sub_nonneg.mpr ha.2.1.le) hu.1)
  have hm₁ : (mid a).eval u ≤ 1/4 := by
    rw [mid_eval]
    linarith only [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ha.2.1.le)]
  have hr₀ : 0 ≤ radius a u := by unfold radius; positivity
  have hle : radius a u ≤ (mid a).eval u := by
    nlinarith only [hm,hr,hm₀,hr₀,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ht.2)]
  let m := (mid a).eval u
  let r := radius a u
  change DepthDomain (m-r) (m+r) ∧ depthDifference (m-r) (m+r) = (param a).eval u ∧
    (m-r)*(m+r) = a^2*(1-(param a).eval u)
  unfold m r depthDifference
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith only [hr],by linarith only [hm,hr]⟩

lemma param_degree (a : ℝ) : (param a).natDegree ≤ 2 := by
  change (C (1-β a)*X+C (β a)*X^2).natDegree ≤ 2
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact natDegree_C_mul_X_pow_le _ _

lemma comp_degree (a : ℝ) : (complement a).natDegree ≤ 2 := by
  change (C 1-param a).natDegree ≤ 2
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (param_degree a))

lemma mid_degree (a : ℝ) : (mid a).natDegree ≤ 1 := by
  change (C a+C (1/4-a)*X).natDegree ≤ 1
  exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

lemma paired_degree (a : ℝ) (H : ℝ[X]) :
    (symmetricSum H (center a) (radSq a)).natDegree ≤ H.natDegree :=
  symmetric_degree H _ _ ((natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (mid_degree a))))
    ((natDegree_C_mul_le _ _).trans (param_degree a))

def energyPoly (p a : ℝ) :=
  symmetricSum (latPoly p a) (center a) (radSq a) + (crossPoly p a).comp (complement a)

lemma energy_degree {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) :
    (energyPoly p a).natDegree ≤ 7 := by
  apply natDegree_add_le_of_degree_le
  · exact (paired_degree _ _).trans (latitude_minorant hp ha).degree
  · exact natDegree_comp_le.trans
      ((Nat.mul_le_mul (cross_minorant hp ha).degree (comp_degree a)).trans (by decide))

def zPlus (a u : ℝ) := 1-2*(mid a).eval u+2*radius a u
def zMinus (a u : ℝ) := 1-2*(mid a).eval u-2*radius a u

lemma paired_eval (H : ℝ[X]) {a u : ℝ} (ht : 0 ≤ (param a).eval u) :
    (symmetricSum H (center a) (radSq a)).eval u =
      H.eval (zPlus a u) + H.eval (zMinus a u) := by
  have he : (radSq a).eval u = (2*radius a u)^2 := by
    rw [radSq,eval_mul,eval_C,mul_pow,radius_sq ht]
    ring
  rw [symmetric_eval H _ _ he,center,eval_sub,eval_C,eval_mul,eval_C]
  rfl

lemma energy_eval (p : ℝ) {a u : ℝ} (ht : 0 ≤ (param a).eval u) :
    (energyPoly p a).eval u = (latPoly p a).eval (zPlus a u) +
      (latPoly p a).eval (zMinus a u) + (crossPoly p a).eval (1-(param a).eval u) := by
  rw [energyPoly,eval_add,paired_eval _ ht,eval_comp,comp_eval]

lemma z_coords (a u : ℝ) :
    let (x,y) := criticalReferencePoint a u
    zPlus a u = 1-2*x ∧ zMinus a u = 1-2*y := by
  change 1-2*(mid a).eval u+2*radius a u = 1-2*((mid a).eval u-radius a u) ∧
    1-2*(mid a).eval u-2*radius a u = 1-2*((mid a).eval u+radius a u)
  constructor <;> ring

lemma z_mem {p a u : ℝ} (ha : OptimalDepth p a) (hu : u ∈ Icc (0:ℝ) 1) :
    zPlus a u ∈ Icc (0:ℝ) 1 ∧ zMinus a u ∈ Icc (0:ℝ) 1 := by
  obtain ⟨⟨hx,hxy,hy⟩,_⟩ := reference_point ha hu
  obtain ⟨h₁,h₂⟩ := z_coords a u
  rw [h₁,h₂]
  constructor <;> constructor <;> linarith

lemma reference_energy {p a u : ℝ} (ha : OptimalDepth p a) (hu : u ∈ Icc (0:ℝ) 1) :
    let (x,y) := criticalReferencePoint a u
    DepthDomain x y ∧ depthDifference x y = (param a).eval u ∧
      x*y = a^2*(1-(param a).eval u) ∧
      planarEnergy p x y = latitudeInZ p (zPlus a u) + latitudeInZ p (zMinus a u) +
        across p a (1-(param a).eval u) := by
  obtain ⟨hd,hg,hk⟩ := reference_point ha hu
  refine ⟨hd,hg,hk,?_⟩
  obtain ⟨h₁,h₂⟩ := z_coords a u
  have he (t : ℝ) : latitudeInZ p (1-2*t) = latitudeTerm p t := by
    rw [latitudeInZ,show (1-(1-2*t))/2 = t by ring]
  rw [h₁,h₂,he,he,across_eq,planarEnergy,hk]
  rfl

lemma endpoints (a : ℝ) :
    zPlus a 0 = 1-2*a ∧ zMinus a 0 = 1-2*a ∧ zPlus a 1 = 1 ∧ zMinus a 1 = 0 := by
  norm_num [zPlus,zMinus,radius,mid_eval,param_zero,param_one]

lemma energy_zero {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) :
    (energyPoly p a).eval 0 = squareEnergy p a := by
  have h := (latitude_minorant hp ha).contact (1-2*a) (by simp [criticalLatitudeNodes])
  have hc := (cross_minorant hp ha).contact 1 (by simp)
  obtain ⟨hx,hy,_⟩ := endpoints a
  rw [energy_eval p (by rw [param_zero]),hx,hy,param_zero,sub_zero,h.1,hc.1,across_eq,
    latitudeInZ,show (1-(1-2*a))/2 = a by ring,squareEnergy,planarEnergy,mul_one,← sq a]
  rfl

lemma energy_one {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) :
    (energyPoly p a).eval 1 = bipyramidEnergy p := by
  have h₀ := (latitude_minorant hp ha).contact 0 (by simp [criticalLatitudeNodes])
  have h₁ := (latitude_minorant hp ha).contact 1 (by simp [criticalLatitudeNodes])
  have hc := (cross_minorant hp ha).contact 0 (by simp)
  obtain ⟨_,_,hx,hy⟩ := endpoints a
  have he : (3/2:ℝ)^(-p) = (2/3:ℝ)^p := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2),← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num
  rw [energy_eval p (by rw [param_one]; norm_num),hx,hy,param_one,sub_self,h₀.1,h₁.1,hc.1,
    across_eq]
  simp only [latitudeInZ,latitudeTerm,bipyramidEnergy,Real.rpow_eq_pow]
  norm_num
  rw [he]
  ring

lemma latitude_end_derivs (p : ℝ) :
    deriv (latitudeInZ p) 0 = 0 ∧ deriv (latitudeInZ p) 1 = p := by
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      deriv (latitudeInZ p) t =
      2*(north.E t*(-p)*north.D t^(-p-1)) + rim.E t*(-p)*rim.D t^(-p-1) := by
    have h := latitude_derivs p 1 (includes ht)
    have hn := ((north.first t).rpow_const (p := -p) (Or.inl (north_pos t (includes ht)).ne')).deriv
    have hr := ((rim.first t).rpow_const (p := -p) (Or.inl (rim_pos t (includes ht)).ne')).deriv
    change deriv (north.F p) t = _ at hn
    change deriv (rim.F p) t = _ at hr
    simp only [Quad.J,Function.iterate_one,hn,hr] at h
    exact h
  rw [he 0 (by simp),he 1 (by simp)]
  constructor <;> norm_num [north,rim,Quad.D,Quad.E] <;> ring

lemma param_deriv (a u : ℝ) :
    HasDerivAt (fun t => (param a).eval t) (1-β a + 2*β a*u) u := by
  simp only [param_eval]
  convert ((hasDerivAt_id' u).const_mul (1-β a)).add ((hasDerivAt_pow 2 u).const_mul (β a))
    using 1
  norm_num
  ring

lemma mid_deriv (a u : ℝ) :
    HasDerivAt (fun t => (mid a).eval t) (1/4-a) u := by
  simp only [mid_eval]
  simpa using (((hasDerivAt_id' u).const_mul (1/4-a)).const_add a)

lemma z_end_derivs {a : ℝ} (ha : 0 < a) :
    HasDerivAt (zPlus a) (4*a^2*(1+β a)) 1 ∧ DifferentiableAt ℝ (zMinus a) 1 := by
  have dt := param_deriv a 1
  have dr := (dt.sqrt (show (param a).eval 1 ≠ 0 by rw [param_one]; norm_num)).div_const 4
  have dc := ((mid_deriv a 1).const_mul 2).const_sub 1
  refine ⟨?_,(dc.sub (dr.const_mul 2)).differentiableAt⟩
  unfold zPlus radius
  convert dc.add (dr.const_mul 2) using 1
  rw [param_one,Real.sqrt_one,β]
  have : 0 < a+1/4 := by positivity
  field_simp
  ring

lemma energy_contact {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) :
    (energyPoly p a).derivative.eval 1 = 0 := by
  have h₀ := ((latitude_minorant hp ha).contact 0 (by simp [criticalLatitudeNodes])).2
  have h₁ := ((latitude_minorant hp ha).contact 1 (by simp [criticalLatitudeNodes])).2
  have hc := ((cross_minorant hp ha).contact 0 (by simp)).2
  rw [(latitude_end_derivs p).1] at h₀
  rw [(latitude_end_derivs p).2] at h₁
  rw [across_deriv ha.1 ha.2.1 (includes (by simp))] at hc
  obtain ⟨_,_,hx,hy⟩ := endpoints a
  obtain ⟨dz₁,dz₀⟩ := z_end_derivs ha.1
  have dt := param_deriv a 1
  have hh := ((((latPoly p a).hasDerivAt _).comp 1 dz₁).add
    (((latPoly p a).hasDerivAt _).comp 1 dz₀.hasDerivAt)).add
    (((crossPoly p a).hasDerivAt _).comp 1 (dt.const_sub 1))
  have hpos : ∀ᶠ u in 𝓝 (1:ℝ), 0 < (param a).eval u :=
    dt.continuousAt.eventually (lt_mem_nhds (show 0 < (param a).eval 1 by rw [param_one]; norm_num))
  have h := hh.congr_of_eventuallyEq (f₁ := fun u => (energyPoly p a).eval u)
    (hpos.mono (fun u hu => energy_eval p hu.le))
  have he := ((energyPoly p a).hasDerivAt 1).unique h
  simp only [hx,hy,h₀,h₁,param_one,sub_self,hc] at he
  rw [he]
  norm_num
  ring

lemma energy_lower {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    let (x,y) := criticalReferencePoint a u
    DepthDomain x y ∧ depthDifference x y = (param a).eval u ∧
      x*y = a^2*(1-(param a).eval u) ∧ (energyPoly p a).eval u ≤ planarEnergy p x y := by
  obtain ⟨hd,hg,hk,he⟩ := reference_energy ha hu
  refine ⟨hd,hg,hk,?_⟩
  obtain ⟨h₀,h₁⟩ := param_mem ha hu
  obtain ⟨hx,hy⟩ := z_mem ha hu
  have hl := (latitude_minorant hp ha).lower
  rw [he,energy_eval p h₀]
  exact add_le_add (add_le_add (hl _ hx) (hl _ hy))
    ((cross_minorant hp ha).lower _ ⟨by linarith,by linarith⟩)

end Reference
open Reference

/-- RZ-13. All Hermite tables are the fixed finite lists from criticalPolynomials. -/
theorem rz13 : CriticalReferenceEnergy := by
  intro p a hp ha
  have hp' : 1 ≤ p := by linarith [hp.1]
  exact ⟨latitude_rows ha,fun _ hz => latitude_eighth hp' hz,param_strict ha,
    param_zero a,param_one a,param_onto a,energy_lower hp' ha,energy_degree hp' ha,
    energy_zero hp' ha,energy_one hp' ha,energy_contact hp' ha⟩

end
end FivePointMonotone.Solutions.Riesz
