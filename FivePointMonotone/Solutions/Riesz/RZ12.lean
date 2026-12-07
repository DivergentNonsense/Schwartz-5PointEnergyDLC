import FivePointMonotone.TaskStatements.Riesz
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone.Riesz Polynomial Set
open scoped ContDiff
noncomputable section

/-! The two loops in hermite. A stage consists of the current column
and its first entries accumulated from columns 0 through k. -/

private structure Table where
  nodes : List ℝ
  jets : List (List ℝ)
  order : List ℕ

private def valAt {α : Type} [Zero α] (l : List α) (i : ℕ) := l[i]?.getD 0

namespace Table

variable (T : Table)

private def idx (i : ℕ) := valAt T.order i
private def x (i : ℕ) := valAt T.nodes (T.idx i)
private def jet (a k : ℕ) := valAt (T.jets[a]?.getD []) k

private def start : List ℝ × List ℝ :=
  let col := T.order.map fun i => T.jet i 0
  (col, [valAt col 0])

private def step (s : List ℝ × List ℝ) (k : ℕ) : List ℝ × List ℝ :=
  let col := (List.range (T.order.length - (k+1))).map fun i =>
    if T.idx i = T.idx (i+(k+1)) then T.jet (T.idx i) (k+1)
    else (valAt s.1 (i+1) - valAt s.1 i) / (T.x (i+(k+1)) - T.x i)
  (col,s.2 ++ [valAt col 0])

private def stage (k : ℕ) := (List.range k).foldl T.step T.start
private def dd (i k : ℕ) := valAt (T.stage k).1 i

private lemma stage_succ (k : ℕ) : T.stage (k+1) = T.step (T.stage k) k := by
  simp [stage,List.range_succ]

private lemma leading (k : ℕ) :
    (T.stage k).2.length = k+1 ∧ ∀ j ≤ k, valAt (T.stage k).2 j = T.dd 0 j := by
  induction k with
  | zero =>
    refine ⟨rfl,fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rfl
  | succ k ih =>
    rw [stage_succ]
    constructor
    · simp [step,ih.1]
    intro j hj
    rcases lt_or_eq_of_le hj with h | rfl
    · change valAt ((T.stage k).2 ++ [_]) j = _
      rw [valAt,List.getElem?_append_left (by rw [ih.1]; exact h)]
      exact ih.2 j (by omega)
    · rw [dd,stage_succ]
      change valAt ((T.stage k).2 ++ [_]) (k+1) = _
      rw [valAt,List.getElem?_append_right (by rw [ih.1]),ih.1,Nat.sub_self]
      rfl

private lemma dd_zero {i : ℕ} (hi : i < T.order.length) : T.dd i 0 = T.jet (T.idx i) 0 := by
  change valAt (T.order.map fun a => T.jet a 0) i = _
  simp only [valAt,idx,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
    Option.getD_some]

private lemma dd_succ {i k : ℕ} (h : i+(k+1) < T.order.length) :
    T.dd i (k+1) =
      if T.idx i = T.idx (i+(k+1)) then T.jet (T.idx i) (k+1)
      else (T.dd (i+1) k - T.dd i k) / (T.x (i+(k+1))-T.x i) := by
  rw [dd,stage_succ]
  simp only [step,valAt,List.getElem?_map,List.getElem?_range (show i < T.order.length-(k+1)
    by omega),Option.map_some,Option.getD_some,dd]

private def lead (k : ℕ) := valAt (T.stage (T.order.length-1)).2 k

private def tailPoly (k : ℕ) : ℝ[X] :=
  (List.range' k (T.order.length-k)).foldr
    (fun j p => C (T.lead j) + (X-C (T.x j))*p) 0

private lemma loop_eq (h : 0 < T.order.length) :
    hermite T.nodes T.jets T.order = T.tailPoly 0 := by
  simp only [hermite,List.forIn_pure_yield_eq_foldl,List.foldl_reverse]
  change (List.range (T.order.length-1)).foldr
      (fun j p => C (T.lead j) + (X-C (T.x j))*p) (C (T.lead (T.order.length-1))) = _
  rw [tailPoly,Nat.sub_zero,← List.range_eq_range']
  generalize he : T.order.length = n
  cases n with
  | zero => omega
  | succ n => simp only [List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,
      mul_zero,add_zero,Nat.add_sub_cancel]

private lemma tail_eq {k : ℕ} (hk : k < T.order.length) :
    T.tailPoly k = C (T.dd 0 k) + (X-C (T.x k))*T.tailPoly (k+1) := by
  have hl : T.lead k = T.dd 0 k := (T.leading _).2 _ (by omega)
  rw [tailPoly,show T.order.length-k = (T.order.length-(k+1))+1 by omega,
    List.range'_succ,List.foldr_cons,hl]
  rfl

private lemma degree_bound (h : 0 < T.order.length) :
    (hermite T.nodes T.jets T.order).natDegree < T.order.length := by
  have aux (m k : ℕ) (hk : k+m+1 = T.order.length) : (T.tailPoly k).natDegree ≤ m := by
    induction m generalizing k with
    | zero =>
      rw [tailPoly,show T.order.length-k = 1 by omega]
      simp
    | succ m ih =>
      rw [T.tail_eq (by omega)]
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
      · simp
      · rw [natDegree_X_sub_C]
        exact (Nat.add_le_add_left (ih (k+1) (by omega)) 1).trans_eq (by omega)
  rw [T.loop_eq h]
  exact lt_of_le_of_lt (aux (T.order.length - 1) 0 (by omega)) (by omega)

private lemma repeated {i k : ℕ} (h : i+k < T.order.length)
    (he : T.idx i = T.idx (i+k)) : T.dd i k = T.jet (T.idx i) k := by
  cases k with
  | zero => exact T.dd_zero h
  | succ k => rw [T.dd_succ h,ite_eq_left he]

private lemma idx_mem {i : ℕ} (hi : i < T.order.length) : T.idx i ∈ T.order := by
  simp only [idx,valAt,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem _

private lemma mono (ho : T.order.Pairwise (· ≤ ·)) {i j : ℕ} (h : i ≤ j)
    (hj : j < T.order.length) : T.idx i ≤ T.idx j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have hi := h.trans hj
    simp only [idx,valAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
    exact List.pairwise_iff_getElem.mp ho i j hi hj h

/-- The undivided form of the recurrence holds even when the denominator is zero. -/
private lemma shift (ho : T.order.Pairwise (· ≤ ·)) (hn : T.nodes.Pairwise (· < ·))
    (hb : ∀ a ∈ T.order, a < T.nodes.length) {i k : ℕ} (h : i+(k+1) < T.order.length) :
    T.dd (i+1) k = T.dd i k + (T.x (i+(k+1))-T.x i)*T.dd i (k+1) := by
  have hil : i+k < T.order.length := by omega
  have hir : i+1+k < T.order.length := by omega
  have hh := T.mono ho (by omega : i ≤ i+(k+1)) h
  rcases hh.eq_or_lt with he | he
  · have same (j : ℕ) (hl : i ≤ j) (hr : j ≤ i+(k+1)) : T.idx j = T.idx i :=
      le_antisymm ((T.mono ho hr h).trans_eq he.symm) (T.mono ho hl (by omega))
    rw [T.repeated hil (same _ (by omega) (by omega)).symm,
      T.repeated hir ((same _ (by omega) (by omega)).trans (same _ (by omega) (by omega)).symm),
      same (i+1) (by omega) (by omega),x,x,← he,sub_self,zero_mul,add_zero]
  · have h₁ := hb _ (T.idx_mem (by omega : i < T.order.length))
    have h₂ := hb _ (T.idx_mem h)
    have hlt : T.x i < T.x (i+(k+1)) := by
      simp only [x,valAt,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.getD_some]
      exact List.pairwise_iff_getElem.mp hn _ _ h₁ h₂ he
    rw [T.dd_succ h,ite_eq_right he.ne,mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    ring

/-- Change the origin of the Newton expansion by one position. If the old
tails are Pₖ, the new ones are Dᵢₖ + (X-xᵢ)Pₖ₊₁. The zeroth tail stays fixed.
No uniqueness theorem for interpolation is needed. -/
private lemma row (ho : T.order.Pairwise (· ≤ ·)) (hn : T.nodes.Pairwise (· < ·))
    (hb : ∀ a ∈ T.order, a < T.nodes.length) (i : ℕ) (hi : i < T.order.length) :
    ∃ P : ℕ → ℝ[X], P 0 = hermite T.nodes T.jets T.order ∧
      ∀ k, i+k < T.order.length → P k = C (T.dd i k) + (X-C (T.x (i+k))) * P (k+1) := by
  induction i with
  | zero =>
    refine ⟨T.tailPoly,(T.loop_eq hi).symm,fun k hk => ?_⟩
    rw [zero_add] at hk ⊢
    exact T.tail_eq hk
  | succ i ih =>
    obtain ⟨P,hP,rec⟩ := ih (by omega)
    refine ⟨fun k => C (T.dd i k) + (X-C (T.x i))*P (k+1),
      (rec 0 (by omega)).symm.trans hP,fun k hk => ?_⟩
    dsimp only
    rw [T.shift ho hn hb (by omega : i+(k+1) < T.order.length),
      show i+1+k = i+(k+1) by omega,rec (k+1) (by omega),map_add,map_mul,map_sub]
    ring

private lemma initial_run {a : ℕ} {l : List ℕ} (ho : l.Pairwise (· ≤ ·))
    (h : ∀ b ∈ l, a ≤ b) (j : ℕ) (hj : j < l.count a) : valAt l j = a := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.pairwise_cons.mp ho
    have hab := h b (by simp)
    rcases hab.eq_or_lt with rfl | hab
    · rw [List.count_cons_self] at hj
      cases j with
      | zero => rfl
      | succ j => exact ih hl hb j (by omega)
    · have hna : a ∉ l := fun ha => hab.not_ge (hb a ha)
      rw [List.count_cons_of_ne hab.ne',List.count_eq_zero.mpr hna] at hj
      omega

private lemma find_run {a : ℕ} {l : List ℕ} (ho : l.Pairwise (· ≤ ·)) (ha : a ∈ l) :
    ∃ i, i + l.count a ≤ l.length ∧ ∀ k < l.count a, valAt l (i+k) = a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.pairwise_cons.mp ho
    by_cases h : b = a
    · subst b
      refine ⟨0,by simpa using (List.count_le_length (a := a) (l := a::l)),fun j hj => ?_⟩
      rw [zero_add]
      exact initial_run ho (by simpa using hb) j hj
    · obtain ⟨i,hi,hr⟩ := ih hl ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
      rw [List.count_cons_of_ne h,List.length_cons]
      refine ⟨i+1,by omega,fun k hk => ?_⟩
      rw [show i+1+k = (i+k)+1 by omega]
      exact hr k hk

private lemma jets_eq (ho : T.order.Pairwise (· ≤ ·)) (hn : T.nodes.Pairwise (· < ·))
    (hb : ∀ a ∈ T.order, a < T.nodes.length) (a : ℕ) (ha : a ∈ T.order)
    (j : ℕ) (hj : j < T.order.count a) :
    (taylor (valAt T.nodes a) (hermite T.nodes T.jets T.order)).coeff j = T.jet a j := by
  obtain ⟨i,hi,hr⟩ := find_run ho ha
  obtain ⟨P,hP,hrec⟩ := T.row ho hn hb i (by omega)
  have hp (k : ℕ) (hk : k < T.order.count a) :
      P k = C (T.jet a k) + (X-C (valAt T.nodes a))*P (k+1) := by
    have h0 : T.idx i = a := hr 0 (by omega)
    have he : T.idx (i+k) = a := hr k hk
    rw [hrec k (by omega),T.repeated (by omega) (h0.trans he.symm),h0,x,he]
  have aux (m k : ℕ) (hm : k+m < T.order.count a) :
      (taylor (valAt T.nodes a) (P k)).coeff m = T.jet a (k+m) := by
    induction m generalizing k with
    | zero =>
      rw [hp k hm,map_add (taylor _),taylor_C,taylor_mul,taylor_X_sub_C,coeff_add,coeff_C_zero,
        coeff_X_mul_zero,add_zero,Nat.add_zero]
    | succ m ih =>
      rw [hp k (by omega),map_add (taylor _),taylor_C,taylor_mul,taylor_X_sub_C,coeff_add,coeff_C_succ,
        coeff_X_mul,zero_add,ih (k+1) (by omega),show k+1+m = k+(m+1) by omega]
  rw [← hP,aux j 0 (by omega),zero_add]

end Table

private lemma eval_derivatives (P : ℝ[X]) (x : ℝ) (k : ℕ) :
    (derivative^[k] P).eval x = (k.factorial : ℝ) * (taylor x P).coeff k := by
  rw [taylor_coeff,← factorial_smul_hasseDeriv]
  simp

/-! Rolle with multiplicity. Between consecutive distinct zeros use an
interior critical point. A block of m copies contributes m-1 copies. -/

private def Vanishes (f : ℝ → ℝ) (s : List ℝ) :=
  ∀ x : ℝ, ∀ j < s.count x, (deriv^[j] f) x = 0

private lemma rolle_step {l r : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
    (a : ℝ) (s : List ℝ) (ho : (a::s).Pairwise (· ≤ ·))
    (hb : ∀ x ∈ a::s, x ∈ Icc l r) (hz : Vanishes f (a::s)) :
    ∃ t : List ℝ, t.length = s.length ∧ t.Pairwise (· ≤ ·) ∧
      (∀ x ∈ t, x ∈ Icc a r) ∧ t.count a ≤ s.count a ∧ Vanishes (deriv f) t := by
  induction s generalizing a with
  | nil => exact ⟨[],by simp [Vanishes]⟩
  | cons b s ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp ho
    have hab := ha b (by simp)
    have h₁ := hb a (by simp)
    have h₂ := hb b (by simp)
    have ht : Vanishes f (b::s) := by
      intro x j hj
      exact hz x j (by rw [List.count_cons]; omega)
    obtain ⟨t,hlen,hord,hmem,hcount,hd⟩ :=
      ih b hs (fun x hx => hb x (List.mem_cons_of_mem _ hx)) ht
    rcases hab.eq_or_lt with rfl | hab
    · refine ⟨a::t,by simp [hlen],List.pairwise_cons.mpr ⟨fun x h => (hmem x h).1,hord⟩,
        ?_,by simpa using hcount,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨le_rfl,h₁.2⟩
        · exact hmem x hx
      · intro x j hj
        by_cases he : a = x
        · subst x
          rw [List.count_cons_self] at hj
          rw [← Function.iterate_succ_apply]
          exact hz a (j+1) (by simp only [List.count_cons_self]; omega)
        · rw [List.count_cons_of_ne he] at hj
          exact hd x j hj
    · have fa : f a = 0 := hz a 0 (List.count_pos_iff.mpr (by simp))
      have fb : f b = 0 := ht b 0 (List.count_pos_iff.mpr (by simp))
      obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_zero hab
        (hf.mono (Icc_subset_Icc h₁.1 h₂.2)) (fa.trans fb.symm)
      have sep (x) (hx : x ∈ t) : c < x := hc.2.trans_le (hmem x hx).1
      refine ⟨c::t,by simp [hlen],List.pairwise_cons.mpr ⟨fun x h => (sep x h).le,hord⟩,
        ?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hc.1.le,hc.2.le.trans h₂.2⟩
        · exact ⟨hab.le.trans (hmem x hx).1,(hmem x hx).2⟩
      · have hna : a ∉ t := fun h => (hc.1.trans (sep a h)).false
        rw [List.count_cons_of_ne hc.1.ne',List.count_eq_zero.mpr hna]
        exact Nat.zero_le _
      · intro x j hj
        by_cases he : c = x
        · subst x
          have hnc : c ∉ t := fun h => (sep c h).false
          rw [List.count_cons_self,List.count_eq_zero.mpr hnc] at hj
          obtain rfl : j = 0 := by omega
          exact hc'
        · rw [List.count_cons_of_ne he] at hj
          exact hd x j hj

private lemma rolle_many {l r : ℝ} {U : Set ℝ} (ho : IsOpen U) (hu : Icc l r ⊆ U)
    (n : ℕ) (s : List ℝ) (hlen : s.length = n+1) (hs : s.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ s, x ∈ Icc l r) (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hz : Vanishes f s) : ∃ ξ ∈ Icc l r, (deriv^[n] f) ξ = 0 := by
  induction n generalizing s f with
  | zero =>
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil s (show s ≠ [] by intro h; simp [h] at hlen)
    exact ⟨a,hb _ ha,hz _ 0 (List.count_pos_iff.mpr ha)⟩
  | succ n ih =>
    cases s with
    | nil => simp at hlen
    | cons a s =>
      obtain ⟨t,ht,hord,hmem,_,hd⟩ := rolle_step (hf.continuousOn.mono hu) a s hs hb hz
      have ha := (hb a (by simp)).1
      rw [Function.iterate_succ_apply]
      exact ih t (by simpa [ht] using hlen) hord
        (fun x hx => ⟨ha.trans (hmem x hx).1,(hmem x hx).2⟩)
        (deriv f) ((contDiffOn_infty_iff_deriv_of_isOpen ho).mp hf).2 hd

private def nodal (s : List ℝ) : ℝ[X] := (s.map fun t => X-C t).prod

private lemma nodal_degree (s : List ℝ) :
    (nodal s).Monic ∧ (nodal s).natDegree = s.length := by
  induction s with
  | nil => simp [nodal]
  | cons a s ih =>
    change ((X-C a)*nodal s).Monic ∧ ((X-C a)*nodal s).natDegree = _
    refine ⟨(monic_X_sub_C a).mul ih.1,?_⟩
    rw [natDegree_mul (monic_X_sub_C a).ne_zero ih.1.ne_zero,natDegree_X_sub_C,ih.2,
      List.length_cons,add_comm]

private lemma nodal_eval (s : List ℝ) (x : ℝ) :
    (nodal s).eval x = (s.map fun y => x-y).prod := by
  induction s with
  | nil => simp [nodal]
  | cons a s ih =>
    change ((X-C a)*nodal s).eval x = _
    simp [ih]

private lemma nodal_zero (s : List ℝ) (x : ℝ) :
    X^(s.count x) ∣ taylor x (nodal s) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    change _ ∣ taylor x ((X-C a)*nodal s)
    rw [taylor_mul]
    by_cases h : a = x
    · subst a
      rw [List.count_cons_self,pow_succ',taylor_X_sub_C]
      exact mul_dvd_mul_left _ ih
    · rw [List.count_cons_of_ne h]
      exact dvd_mul_of_dvd_right ih _

private lemma deriv_error {U : Set ℝ} (ho : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (P : ℝ[X]) (k : ℕ) (x : ℝ) (hx : x ∈ U) :
    (deriv^[k] (fun y => f y - P.eval y)) x =
      (deriv^[k] f) x - (derivative^[k] P).eval x := by
  have smooth (n : ℕ) : ContDiffOn ℝ ∞ (deriv^[n] f) U := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((contDiffOn_infty_iff_deriv_of_isOpen ho).mp ih).2
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' deriv k f,
      Function.iterate_succ_apply' derivative]
    have he : (deriv^[k] (fun y => f y - P.eval y)) =ᶠ[nhds x]
        (fun y => (deriv^[k] f) y - (derivative^[k] P).eval y) :=
      Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => ih y hy
    have hd := ((contDiffOn_infty_iff_deriv_of_isOpen ho).mp (smooth k)).1.differentiableAt
      (ho.mem_nhds hx)
    rw [he.deriv_eq,deriv_fun_sub hd (derivative^[k] P).differentiableAt,Polynomial.deriv]

private lemma error_rolle {l r : ℝ} {U : Set ℝ} (ho : IsOpen U) (hu : Icc l r ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (s : List ℝ)
    (hb : ∀ x ∈ s, x ∈ Icc l r) (P : ℝ[X])
    (hp : ∀ x, ∀ j < s.count x, (derivative^[j] P).eval x = (deriv^[j] f) x)
    (x : ℝ) (hx : x ∈ Icc l r) (hne : x ∉ s) (he : f x = P.eval x) :
    ∃ ξ ∈ Icc l r, (deriv^[s.length] f) ξ = (derivative^[s.length] P).eval ξ := by
  let g := fun y => f y - P.eval y
  have hP : ContDiff ℝ ∞ (fun y => P.eval y) := by
    simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) P ∞)
  have hg : ContDiffOn ℝ ∞ g U := hf.sub hP.contDiffOn
  let t := (x::s).mergeSort (fun a b => decide (a ≤ b))
  have ht : t.Perm (x::s) := List.mergeSort_perm _ _
  have hsort : t.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have hmem (a) (ha : a ∈ t) : a ∈ Icc l r := by
    rcases List.mem_cons.mp (ht.mem_iff.mp ha) with rfl | h
    · exact hx
    · exact hb _ h
  have hz : Vanishes g t := by
    intro a j hj
    have ha := hmem a (List.count_pos_iff.mp (Nat.zero_le j |>.trans_lt hj))
    rw [ht.count_eq] at hj
    by_cases ha' : x = a
    · subst a
      rw [List.count_cons_self,List.count_eq_zero.mpr hne] at hj
      obtain rfl : j = 0 := by omega
      exact sub_eq_zero.mpr he
    · rw [List.count_cons_of_ne ha'] at hj
      exact (deriv_error ho hf P j a (hu ha)).trans (sub_eq_zero.mpr (hp a j hj).symm)
  obtain ⟨ξ,hξ,hz'⟩ := rolle_many ho hu s.length t ht.length_eq hsort hmem g hg hz
  exact ⟨ξ,hξ,sub_eq_zero.mp ((deriv_error ho hf P _ ξ (hu hξ)).symm.trans hz')⟩

private lemma remainder {l r : ℝ} {U : Set ℝ} (ho : IsOpen U) (hu : Icc l r ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (s : List ℝ)
    (hb : ∀ x ∈ s, x ∈ Icc l r) (H : ℝ[X]) (hdeg : H.natDegree < s.length)
    (hp : ∀ x, ∀ j < s.count x, (derivative^[j] H).eval x = (deriv^[j] f) x)
    (x : ℝ) (hx : x ∈ Icc l r) :
    ∃ ξ ∈ Icc l r, f x - H.eval x =
      ((deriv^[s.length] f) ξ / (s.length.factorial : ℝ)) * (s.map fun y => x-y).prod := by
  rw [← nodal_eval]
  have hz : (nodal s).eval x = 0 ↔ x ∈ s := by
    rw [nodal_eval,List.prod_eq_zero_iff]
    simp [sub_eq_zero]
  by_cases he : x ∈ s
  · refine ⟨x,hx,?_⟩
    have h : H.eval x = f x := hp x 0 (List.count_pos_iff.mpr he)
    rw [h,hz.mpr he,mul_zero,sub_self]
  have hn := mt hz.mp he
  let c := (f x-H.eval x)/(nodal s).eval x
  let P := H + C c * nodal s
  have hc : c * (nodal s).eval x = f x - H.eval x := div_mul_cancel₀ _ hn
  have hx' : f x = P.eval x := by
    rw [show P = H + C c * nodal s from rfl,eval_add,eval_mul,eval_C,hc]
    ring
  have e (y : ℝ) (k : ℕ) : (taylor y P).coeff k =
      (taylor y H).coeff k + c * (taylor y (nodal s)).coeff k := by
    rw [show P = H + C c * nodal s from rfl,map_add (taylor y),taylor_mul,taylor_C,
      coeff_add,coeff_C_mul]
  have hp' (y : ℝ) (j : ℕ) (hj : j < s.count y) :
      (derivative^[j] P).eval y = (deriv^[j] f) y := by
    rw [← hp y j hj,eval_derivatives,eval_derivatives,e,
      X_pow_dvd_iff.mp (nodal_zero s y) j hj,mul_zero,add_zero]
  obtain ⟨ξ,hξ,heq⟩ := error_rolle ho hu hf s hb P hp' x hx he hx'
  have hlead : (taylor ξ (nodal s)).coeff s.length = 1 := by
    rw [← (nodal_degree s).2,coeff_taylor_natDegree]
    exact (nodal_degree s).1
  have hzero : (taylor ξ H).coeff s.length = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact hdeg)
  refine ⟨ξ,hξ,?_⟩
  rw [heq,eval_derivatives,e,hzero,hlead,mul_one,zero_add,
    mul_div_cancel_left₀ _ (by positivity : (s.length.factorial : ℝ) ≠ 0),hc]

private lemma count_map_nodes {nodes : List ℝ} (hn : nodes.Pairwise (· < ·))
    {order : List ℕ} (hb : ∀ a ∈ order, a < nodes.length) (a : ℕ) (ha : a < nodes.length) :
    (order.map (valAt nodes)).count (valAt nodes a) = order.count a := by
  induction order with
  | nil => rfl
  | cons b s ih =>
    have h := ih (fun i hi => hb _ (List.mem_cons_of_mem _ hi))
    rw [List.map_cons]
    by_cases he : b = a
    · subst b
      rw [List.count_cons_self,List.count_cons_self,h]
    · have hb' := hb b (by simp)
      have hne : valAt nodes b ≠ valAt nodes a := by
        simp only [valAt,List.getElem?_eq_getElem hb',List.getElem?_eq_getElem ha,Option.getD_some]
        rcases lt_or_gt_of_ne he with hb | hb
        · exact (List.pairwise_iff_getElem.mp hn _ _ hb' ha hb).ne
        · exact (List.pairwise_iff_getElem.mp hn _ _ ha hb' hb).ne'
      rw [List.count_cons_of_ne hne,List.count_cons_of_ne he,h]

/-- Only the jets actually requested by a repeated block have to be
present. In particular, different nodes may have rows of different lengths. -/
theorem hermiteWithJets (f : ℝ → ℝ) (U : Set ℝ) (l r : ℝ)
    (nodes : List ℝ) (jets : List (List ℝ)) (order : List ℕ)
    (hU : IsOpen U) (hsub : Icc l r ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hn : nodes.Pairwise (· < ·)) (ho : order.Pairwise (· ≤ ·)) (hlen : 0 < order.length)
    (hb : ∀ i ∈ order, i < nodes.length ∧ nodes[i]?.getD 0 ∈ Icc l r)
    (hjets : ∀ i ∈ order, ∀ j < order.count i,
      (jets[i]?.getD [])[j]?.getD 0 = (deriv^[j] f) (nodes[i]?.getD 0) / (j.factorial : ℝ)) :
    let H := hermite nodes jets order
    H.natDegree < order.length ∧
      (∀ i ∈ order, ∀ j < order.count i,
        ((derivative^[j]) H).eval (nodes[i]?.getD 0) =
          (deriv^[j] f) (nodes[i]?.getD 0)) ∧
      ∀ x ∈ Icc l r, ∃ ξ ∈ Icc l r,
        f x - H.eval x =
          ((deriv^[order.length] f) ξ / (order.length.factorial : ℝ)) *
            (order.map fun i => x - nodes[i]?.getD 0).prod := by
  let T : Table := ⟨nodes,jets,order⟩
  let H := hermite nodes jets order
  have hdeg : H.natDegree < order.length := T.degree_bound hlen
  have bounds (i) (hi : i ∈ order) := (hb i hi).1
  have interp (i : ℕ) (hi : i ∈ order) (j : ℕ) (hj : j < order.count i) :
      (derivative^[j] H).eval (valAt nodes i) = (deriv^[j] f) (valAt nodes i) := by
    have hjet : T.jet i j = (deriv^[j] f) (valAt nodes i) / (j.factorial : ℝ) :=
      hjets i hi j hj
    rw [eval_derivatives,T.jets_eq ho hn bounds i hi j hj,hjet,mul_div_cancel₀ _ (by positivity)]
  refine ⟨hdeg,interp,fun x hx => ?_⟩
  let s := order.map (valAt nodes)
  have hs : s.length = order.length := List.length_map _
  have hs' (t) (ht : t ∈ s) : t ∈ Icc l r := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact (hb i hi).2
  have he (t) (j : ℕ) (hj : j < s.count t) :
      (derivative^[j] H).eval t = (deriv^[j] f) t := by
    have ht := List.count_pos_iff.mp ((Nat.zero_le j).trans_lt hj)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    apply interp i hi j
    rwa [← count_map_nodes hn bounds i (bounds i hi)]
  have h := remainder hU hsub hf s hs' H (by rwa [hs]) he x hx
  rw [hs] at h
  simpa only [s,List.map_map,Function.comp_def,valAt] using h

theorem rz12 : HermiteRemainderOn := by
  intro f U l r nodes order hU _hlr hsub hf hn ho hlen hb jets
  apply hermiteWithJets f U l r nodes jets order hU hsub hf hn ho hlen hb
  intro i hi j hj
  have hj' := hj.trans_le List.count_le_length
  simp only [jets,List.getElem?_map,List.getElem?_eq_getElem (hb i hi).1,
    Option.map_some,Option.getD_some,List.getElem?_range hj']

end
end FivePointMonotone.Solutions.Riesz
