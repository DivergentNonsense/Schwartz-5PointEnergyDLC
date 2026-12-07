import FivePointMonotone.TaskStatements.Orders
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Orders

open FivePointMonotone.OrderCertificate
open scoped BigOperators

noncomputable section

private def evalRes (width : ℕ) (res : Array ℤ) (y : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range width, ((res[j]! : ℤ) : ℝ) * y j

private theorem evalRes_replicate_zero (width : ℕ) (y : ℕ → ℝ) :
    evalRes width (Array.replicate width 0) y = 0 := by
  unfold evalRes
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjlt : j < width := Finset.mem_range.mp hj
  have hsz : j < (Array.replicate width (0 : ℤ)).size := by simpa using hjlt
  rw [getElem!_pos _ j hsz, Array.getElem_replicate]
  simp

private theorem evalRes_modify {width : ℕ} {res : Array ℤ} (hsz : res.size = width)
    {j : ℕ} (hj : j < width) (c k : ℤ) (y : ℕ → ℝ) :
    evalRes width (res.modify j fun v => v + c * k) y =
      evalRes width res y + (k : ℝ) * ((c : ℝ) * y j) := by
  let res' := res.modify j fun v => v + c * k
  have hsz' : res'.size = width := by
    dsimp [res']
    rw [Array.size_modify, hsz]
  suffices hdiff : evalRes width res' y - evalRes width res y = (k : ℝ) * ((c : ℝ) * y j) by
    linarith
  unfold evalRes
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · have hj_res : j < res.size := hsz ▸ hj
    have hj_res' : j < res'.size := hsz' ▸ hj
    rw [getElem!_pos res' j hj_res', getElem!_pos res j hj_res]
    have hmod : res'[j] = res[j] + c * k := by
      dsimp [res']
      rw [Array.getElem_modify hj_res']
      simp
    rw [hmod]
    push_cast
    ring
  · intro t ht hne
    have ht_lt : t < width := Finset.mem_range.mp ht
    have ht_res : t < res.size := hsz ▸ ht_lt
    have ht_res' : t < res'.size := hsz' ▸ ht_lt
    rw [getElem!_pos res' t ht_res', getElem!_pos res t ht_res]
    have hmod : res'[t] = res[t] := by
      dsimp [res']
      rw [Array.getElem_modify ht_res']
      simp [hne.symm]
    rw [hmod, sub_self]
  · intro hmem
    exact absurd (Finset.mem_range.mpr hj) hmem

private def innerStep (width : ℕ) (k : ℤ) :
    Entry → Option (Option (Array ℤ)) × Array ℤ →
      Id (ForInStep (Option (Option (Array ℤ)) × Array ℤ)) :=
  fun x st =>
    if x.1 ≥ width then pure (ForInStep.done (some none, st.2))
    else pure (ForInStep.yield (none, st.2.modify x.1 fun v => v + x.2 * k))

private theorem innerLoop_spec (width : ℕ) (k : ℤ) (y : ℕ → ℝ) :
    ∀ (entries : List Entry) (res : Array ℤ), res.size = width →
      let out := Id.run (forIn entries (none, res) (innerStep width k))
      out.1 = some none ∨
        (out.1 = none ∧ out.2.size = width ∧
          evalRes width out.2 y =
            evalRes width res y + (k : ℝ) * (entries.map fun (j, c) => (c : ℝ) * y j).sum)
  | [], res, hsz => by
    right
    exact ⟨rfl, hsz, by simp⟩
  | (j, c) :: tl, res, hsz => by
    by_cases hge : j ≥ width
    · left
      simp [List.forIn_cons, innerStep, hge]
    · have hj : j < width := Nat.lt_of_not_le hge
      let res1 := res.modify j fun v => v + c * k
      have hsz1 : res1.size = width := by
        dsimp [res1]
        rw [Array.size_modify, hsz]
      have ih := innerLoop_spec width k y tl res1 hsz1
      have hstep : Id.run (forIn ((j, c) :: tl) (none, res) (innerStep width k)) =
          Id.run (forIn tl (none, res1) (innerStep width k)) := by
        simp [List.forIn_cons, innerStep, hge, res1]
      dsimp only
      rw [hstep]
      rcases ih with hnone | ⟨hok, hsz_out, heval_out⟩
      · exact Or.inl hnone
      · right
        refine ⟨hok, hsz_out, ?_⟩
        rw [heval_out, evalRes_modify hsz hj c k y]
        simp only [List.map_cons, List.sum_cons]
        ring

private def outerStep (width : ℕ) (eqs ineqs : Array Row) (x : Entry)
    (st : Option (Option (Array ℤ)) × Array ℤ × Array Bool) :
    Id (ForInStep (Option (Option (Array ℤ)) × Array ℤ × Array Bool)) :=
  have st2 := st.2
  have residual := st2.1
  have seen := st2.2
  match x with
  | (i, w) =>
    if (decide (i ≥ seen.size) || seen[i]! || w == 0) = true then
      pure (ForInStep.done (some none, residual, seen))
    else
      have seen := seen.set! i true
      have doRow := fun rk : Row × ℤ =>
        match rk with
        | (row, k) => do
          let s ← forIn row (none, residual) (innerStep width k)
          have r0 : Option (Option (Array ℤ)) := s.1
          have residual : Array ℤ := s.2
          match r0 with
          | some r => pure (ForInStep.done (some r, residual, seen))
          | none => pure (ForInStep.yield (none, residual, seen))
      if i < eqs.size then do
        let rk ← pure (eqs[i]!, w)
        doRow rk
      else if w > 0 then do
        let rk ← pure (ineqs[i - eqs.size]!, -w)
        doRow rk
      else pure (ForInStep.done (some none, residual, seen))

private def finishOuter (s : Option (Option (Array ℤ)) × Array ℤ × Array Bool) :
    Id (Option (Array ℤ)) :=
  match s.1 with
  | some r => pure r
  | none => pure (some s.2.1)

private theorem outerLoop_spec (width : ℕ) (eqs ineqs : Array Row) (y : ℕ → ℝ)
    (heqs : ∀ r ∈ eqs.toList, rowValue r y = 0)
    (hineqs : ∀ r ∈ ineqs.toList, 0 ≤ rowValue r y) :
    ∀ (ws : List Entry) (res : Array ℤ) (seen : Array Bool),
      res.size = width →
      seen.size = eqs.size + ineqs.size →
      evalRes width res y ≤ 0 →
      ∀ r : Array ℤ,
        Id.run (forIn ws (none, res, seen) (outerStep width eqs ineqs) >>= finishOuter) = some r →
        r.size = width ∧ evalRes width r y ≤ 0
  | [], res, seen, hres_sz, _, hres_le => by
    intro r hr
    change some res = some r at hr
    injection hr with hr'
    subst hr'
    exact ⟨hres_sz, hres_le⟩
  | (i, w) :: tl, res, seen, hres_sz, hseen_sz, hres_le => by
    intro r hr
    cases hbad : (decide (i ≥ seen.size) || seen[i]! || w == 0)
    · have hi_seen : i < seen.size := by
        have h1 : decide (i ≥ seen.size) = false := by
          revert hbad; cases decide (i ≥ seen.size) <;> simp
        exact Nat.lt_of_not_le (of_decide_eq_false h1)
      let seen1 := seen.set! i true
      have hseen1_sz : seen1.size = eqs.size + ineqs.size := by
        simp [seen1, hseen_sz]
      have hrun_row : ∀ (row : Row) (k : ℤ),
          (k : ℝ) * rowValue row y ≤ 0 →
          Id.run (forIn row (none, res) (innerStep width k) >>= fun x =>
            (match x.1 with
              | some r0 => pure (ForInStep.done (some r0, x.2, seen.set! i true))
              | none => pure (ForInStep.yield (none, x.2, seen.set! i true))) >>= fun step =>
            (match step with
              | ForInStep.done b => pure b
              | ForInStep.yield b => forIn tl b (outerStep width eqs ineqs)) >>=
              finishOuter) = some r →
          r.size = width ∧ evalRes width r y ≤ 0 := by
        intro row k hkrow hmatch
        have hfor_eq : forIn row (none, res) (innerStep width k) =
            forIn row.toList (none, res) (innerStep width k) :=
          (Array.forIn_toList).symm
        rw [hfor_eq] at hmatch
        rcases innerLoop_spec width k y row.toList res hres_sz with hnone | ⟨hok, hsz2, heval2⟩
        · change Id.run (
            (match (Id.run (forIn row.toList (none, res) (innerStep width k))).1 with
              | some r0 => pure (ForInStep.done (some r0, (Id.run (forIn row.toList (none, res) (innerStep width k))).2, seen.set! i true))
              | none => pure (ForInStep.yield (none, (Id.run (forIn row.toList (none, res) (innerStep width k))).2, seen.set! i true))) >>= fun step =>
            (match step with
              | ForInStep.done b => pure b
              | ForInStep.yield b => forIn tl b (outerStep width eqs ineqs)) >>=
              finishOuter) = some r at hmatch
          rw [hnone] at hmatch
          cases hmatch
        · let res2 := (Id.run (forIn row.toList (none, res) (innerStep width k))).2
          have hle2 : evalRes width res2 y ≤ 0 := by
            dsimp only [res2]
            rw [heval2]
            change evalRes width res y + (k : ℝ) * rowValue row y ≤ 0
            linarith
          change Id.run (
            (match (Id.run (forIn row.toList (none, res) (innerStep width k))).1 with
              | some r0 => pure (ForInStep.done (some r0, res2, seen1))
              | none => pure (ForInStep.yield (none, res2, seen1))) >>= fun step =>
            (match step with
              | ForInStep.done b => pure b
              | ForInStep.yield b => forIn tl b (outerStep width eqs ineqs)) >>=
              finishOuter) = some r at hmatch
          rw [hok] at hmatch
          exact outerLoop_spec width eqs ineqs y heqs hineqs tl res2 seen1
            hsz2 hseen1_sz hle2 r hmatch
      by_cases hi_eq : i < eqs.size
      · have hmem : eqs[i]! ∈ eqs.toList := by
          rw [getElem!_pos eqs i hi_eq]
          exact Array.getElem_mem_toList hi_eq
        have hk0 : (w : ℝ) * rowValue eqs[i]! y ≤ 0 := by
          rw [heqs eqs[i]! hmem, mul_zero]
        apply hrun_row eqs[i]! w hk0
        rw [List.forIn_cons] at hr
        simp only [outerStep, hbad, Bool.false_eq_true, ↓reduceIte, hi_eq,
          pure_bind, bind_assoc] at hr
        rw [← hr]
        congr 1
        congr 1
        funext x
        cases x.1 <;> rfl
      · by_cases hw : w > 0
        · have hidx : i - eqs.size < ineqs.size := by omega
          have hmem : ineqs[i - eqs.size]! ∈ ineqs.toList := by
            rw [getElem!_pos ineqs (i - eqs.size) hidx]
            exact Array.getElem_mem_toList hidx
          have hrv : 0 ≤ rowValue ineqs[i - eqs.size]! y := hineqs _ hmem
          have hkw : ((-w : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show -w ≤ 0 by omega)
          have hk0 : ((-w : ℤ) : ℝ) * rowValue ineqs[i - eqs.size]! y ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hkw hrv
          apply hrun_row ineqs[i - eqs.size]! (-w) hk0
          rw [List.forIn_cons] at hr
          simp only [outerStep, hbad, Bool.false_eq_true, ↓reduceIte, hi_eq, hw,
            pure_bind, bind_assoc] at hr
          rw [← hr]
          congr 1
          congr 1
          funext x
          cases x.1 <;> rfl
        · rw [List.forIn_cons] at hr
          simp only [outerStep, hbad, Bool.false_eq_true, ↓reduceIte, hi_eq, hw,
            pure_bind] at hr
          cases hr
    · rw [List.forIn_cons] at hr
      simp only [outerStep, hbad, ↓reduceIte, pure_bind] at hr
      cases hr

private theorem replayResidual_sound {width : ℕ} {eqs ineqs : Array Row}
    {weights : Array Entry} {r : Array ℤ} {y : ℕ → ℝ}
    (heqs : ∀ row ∈ eqs.toList, rowValue row y = 0)
    (hineqs : ∀ row ∈ ineqs.toList, 0 ≤ rowValue row y)
    (hrep : replayResidual width eqs ineqs weights = some r) :
    r.size = width ∧ evalRes width r y ≤ 0 := by
  have hspec := outerLoop_spec width eqs ineqs y heqs hineqs weights.toList
    (Array.replicate width 0) (Array.replicate (eqs.size + ineqs.size) false)
    (by simp) (by simp) (by rw [evalRes_replicate_zero]) r
  apply hspec
  have hfor : forIn weights.toList
      (none, Array.replicate width 0, Array.replicate (eqs.size + ineqs.size) false)
      (outerStep width eqs ineqs) =
    forIn weights
      (none, Array.replicate width 0, Array.replicate (eqs.size + ineqs.size) false)
      (outerStep width eqs ineqs) := Array.forIn_toList
  rw [hfor]
  unfold replayResidual at hrep
  rw [← hrep]
  congr 1
  congr 1
  · congr 1
    funext ⟨i, w⟩ ⟨o, res0, seen0⟩
    dsimp only [outerStep]
    by_cases hb : (decide (i ≥ seen0.size) || seen0[i]! || w == 0) = true
    · simp only [hb, ↓reduceIte]
    · have hb_f : (decide (i ≥ seen0.size) || seen0[i]! || w == 0) = false :=
        Bool.eq_false_iff.mpr hb
      simp only [hb_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i < eqs.size
      · unfold innerStep
        simp only [hi, ↓reduceIte, Bind.bind, Pure.pure]
        cases (forIn (m := Id) eqs[i]! (none, res0) fun x __s =>
          (if x.1 ≥ width then ForInStep.done (some none, __s.2)
           else ForInStep.yield (none, __s.2.modify x.1 fun v => v + x.2 * w) : Id _)).1 <;> rfl
      · simp only [hi, ↓reduceIte]
        by_cases hw : w > 0
        · unfold innerStep
          simp only [hw, ↓reduceIte, Bind.bind, Pure.pure]
          cases (forIn (m := Id) ineqs[i - eqs.size]! (none, res0) fun x __s =>
            (if x.1 ≥ width then ForInStep.done (some none, __s.2)
             else ForInStep.yield (none, __s.2.modify x.1 fun v => v + x.2 * (-w)) : Id _)).1 <;> rfl
        · simp only [hw, ↓reduceIte]
  · funext ⟨o, res0, seen0⟩
    dsimp only [finishOuter]
    cases o <;> rfl

private theorem edges_array_size : edges.toArray.size = 10 := by decide

private theorem edges_rev_index_lt :
    ∀ p ∈ edges, edge (4 - p.1) (4 - p.2) < 10 := by decide

private theorem oriented_size_and_lt {p : Claim}
    (hsz : p.ranks.size = 10) (hlt : p.ranks.all (· < 10) = true) :
    (oriented p).size = 10 ∧ (oriented p).all (· < 10) = true := by
  have hall_p : ∀ k (hk : k < p.ranks.size), p.ranks[k] < 10 := by
    intro k hk
    exact of_decide_eq_true ((Array.all_eq_true.mp hlt) k hk)
  unfold oriented
  cases hrev : p.reversed
  · exact ⟨hsz, hlt⟩
  · simp only [ite_true]
    refine ⟨by rw [Array.size_map, edges_array_size], ?_⟩
    rw [Array.all_eq_true]
    intro idx hidx
    rw [Array.size_map] at hidx
    rw [Array.getElem_map]
    let pair := edges.toArray[idx]
    have hmem : pair ∈ edges := Array.getElem_mem_toList hidx
    have he_lt : edge (4 - pair.1) (4 - pair.2) < 10 := edges_rev_index_lt pair hmem
    have he_sz : edge (4 - pair.1) (4 - pair.2) < p.ranks.size := hsz ▸ he_lt
    change decide (p.ranks[edge (4 - pair.1) (4 - pair.2)]! < 10) = true
    rw [getElem!_pos p.ranks _ he_sz]
    exact decide_eq_true (hall_p _ he_sz)

private theorem checkClaim_sound {m : Model} {positive : Array Axis} {p : Claim}
    (hchk : checkClaim m positive p = true) :
    supportedClaim m (oriented p) = true ∧
      ∃ a ∈ positive.toList, axisActive (oriented p) a = true := by
  unfold checkClaim at hchk
  dsimp only at hchk
  cases hb1 : (p.ranks.size != 10 || !p.ranks.all fun x => decide (x < 10))
  · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hchk
    have hsz : p.ranks.size = 10 := by
      have hb : (p.ranks.size != 10) = false := by
        revert hb1; cases (p.ranks.size != 10) <;> simp
      simp at hb
      exact hb
    have hall : p.ranks.all (· < 10) = true := by
      revert hb1
      cases (p.ranks.size != 10) <;> cases (p.ranks.all fun x => decide (x < 10)) <;> simp
    obtain ⟨hor_sz, hor_all⟩ := oriented_size_and_lt hsz hall
    have hrest :
        ((match m.fixed with
          | none => true
          | some fixed => oriented p == fixed) = true) ∧
        Id.run (if (!sortedMasks (chain (oriented p)) || !(chain (oriented p)).all m.allowed.contains) = true
          then pure false
          else pure (positive.any fun a =>
            (chain (oriented p)).contains a.c &&
              match a.d with | none => true | some d => (chain (oriented p)).contains d)) = true := by
      cases hfix : m.fixed with
      | none =>
        rw [hfix] at hchk
        exact ⟨rfl, hchk⟩
      | some expected =>
        rw [hfix] at hchk
        dsimp only at hchk
        cases hne : (oriented p != expected)
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
          have heq : (oriented p == expected) = true := by
            simp at hne
            simp [hne]
          exact ⟨heq, hchk⟩
        · simp only [hne, ↓reduceIte] at hchk
          cases hchk
    obtain ⟨hfixed_ok, hchain_chk⟩ := hrest
    cases hb2 : (!sortedMasks (chain (oriented p)) || !(chain (oriented p)).all m.allowed.contains)
    · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hchain_chk
      have hpos_any : (positive.any fun a =>
          (chain (oriented p)).contains a.c &&
            match a.d with | none => true | some d => (chain (oriented p)).contains d) = true :=
        hchain_chk
      have hsorted : sortedMasks (chain (oriented p)) = true := by
        revert hb2; cases sortedMasks (chain (oriented p)) <;> simp
      have hallowed : (chain (oriented p)).all m.allowed.contains = true := by
        revert hb2
        cases sortedMasks (chain (oriented p)) <;>
          cases (chain (oriented p)).all m.allowed.contains <;> simp
      have hvalidRank : validRank (oriented p) = true := by
        unfold validRank
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨beq_iff_eq.mpr hor_sz, hor_all⟩, hsorted⟩
      have hsupp : supportedClaim m (oriented p) = true := by
        unfold supportedClaim
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨hvalidRank, hallowed⟩, hfixed_ok⟩
      obtain ⟨idx, hidx, hact⟩ := Array.any_eq_true.mp hpos_any
      exact ⟨hsupp, positive[idx], Array.getElem_mem_toList hidx, hact⟩
    · simp only [hb2, ↓reduceIte] at hchain_chk
      cases hchain_chk
  · simp only [hb1, ↓reduceIte] at hchk
    cases hchk

theorem b05 : ReplaySound := by
  intro w _ hchk claim hclaim
  unfold checkWitness at hchk
  dsimp only at hchk
  cases hb0 : (!validModel w.model || w.claims.isEmpty)
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hchk
    let s := buildSystem w.model
    change Id.run (match replayResidual s.axes.size s.eqs s.ineqs w.multipliers with
      | some r =>
        if (!r.all fun x => decide (x ≥ 0)) = true then pure false
        else
          pure (w.claims.all (checkClaim w.model
            (Array.filterMap (fun i => if r[i]! > (0 : ℤ) then some s.axes[i]! else none)
              (Array.range s.axes.size))))
      | _ => pure false) = true at hchk
    cases hrep : replayResidual s.axes.size s.eqs s.ineqs w.multipliers with
    | none =>
      rw [hrep] at hchk
      cases hchk
    | some r =>
      rw [hrep] at hchk
      dsimp only at hchk
      cases hrneg : (!r.all fun x => decide (x ≥ 0))
      · simp only [hrneg, Bool.false_eq_true, ↓reduceIte] at hchk
        have hrnonneg_all : (r.all fun x => decide (x ≥ 0)) = true := by
          revert hrneg; cases (r.all fun x => decide (x ≥ 0)) <;> simp
        let positive :=
          Array.filterMap (fun i => if r[i]! > (0 : ℤ) then some s.axes[i]! else none)
            (Array.range s.axes.size)
        have hall_claims : w.claims.all (checkClaim w.model positive) = true := hchk
        obtain ⟨cidx, hcidx, rfl⟩ :
            ∃ cidx, ∃ (hcidx : cidx < w.claims.size), w.claims[cidx] = claim := by
          obtain ⟨cidx, hcidx, hce⟩ := List.mem_iff_getElem.mp hclaim
          exact ⟨cidx, by simpa using hcidx, by simpa using hce⟩
        have hclaim_ok : checkClaim w.model positive w.claims[cidx] = true :=
          (Array.all_eq_true.mp hall_claims) cidx hcidx
        obtain ⟨hsupp, a, ha_mem, ha_act⟩ := checkClaim_sound hclaim_ok
        refine ⟨hsupp, fun y hfeas => ?_⟩
        obtain ⟨hsz_r, heval_le⟩ := replayResidual_sound hfeas.2.1 hfeas.2.2 hrep
        have ha_arr : a ∈ positive := Array.mem_def.mpr ha_mem
        obtain ⟨j0, hj0_mem, hj0_some⟩ := Array.mem_filterMap.mp ha_arr
        have hj0_lt : j0 < s.axes.size := by
          have hj0_list : j0 ∈ (Array.range s.axes.size).toList := Array.mem_def.mp hj0_mem
          simpa using hj0_list
        by_cases hrpos : r[j0]! > (0 : ℤ)
        · simp only [hrpos, ite_true, Option.some.injEq] at hj0_some
          rw [getElem!_pos s.axes j0 hj0_lt] at hj0_some
          subst hj0_some
          have hy_pos : 0 < y j0 := (hfeas.1 j0 hj0_lt).2.1 ha_act
          have hr_pos_real : (0 : ℝ) < ((r[j0]! : ℤ) : ℝ) := by exact_mod_cast hrpos
          have hterm_pos : 0 < ((r[j0]! : ℤ) : ℝ) * y j0 := mul_pos hr_pos_real hy_pos
          have hnonneg_terms : ∀ j ∈ Finset.range s.axes.size,
              0 ≤ ((r[j]! : ℤ) : ℝ) * y j := by
            intro j hj
            have hj_lt : j < s.axes.size := Finset.mem_range.mp hj
            have hj_r : j < r.size := hsz_r ▸ hj_lt
            have hr_ge : r[j] ≥ 0 := of_decide_eq_true ((Array.all_eq_true.mp hrnonneg_all) j hj_r)
            rw [getElem!_pos r j hj_r]
            have hr_nn : (0 : ℝ) ≤ (r[j] : ℝ) := by exact_mod_cast hr_ge
            exact mul_nonneg hr_nn (hfeas.1 j hj_lt).1
          have hsingle : ((r[j0]! : ℤ) : ℝ) * y j0 ≤ evalRes s.axes.size r y :=
            Finset.single_le_sum hnonneg_terms (Finset.mem_range.mpr hj0_lt)
          linarith
        · simp [hrpos] at hj0_some
      · simp only [hrneg, ↓reduceIte] at hchk
        cases hchk
  · simp only [hb0, ↓reduceIte] at hchk
    cases hchk

end

end FivePointMonotone.Solutions.Orders
