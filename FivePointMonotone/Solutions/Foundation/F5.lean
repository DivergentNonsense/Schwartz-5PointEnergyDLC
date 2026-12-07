import FivePointMonotone.Solutions.Foundation.F5.Checked

namespace FivePointMonotone.Solutions.Foundation
open FivePointMonotone FivePointMonotone.Foundation
noncomputable section

namespace ContactProof

/-! Compare consecutive moments. One large edge offsets the greatest possible
loss on the other nine. The same estimate works at every higher order. -/

def loss (k : ℕ) : ℝ := ((k : ℝ) / (k+1))^k / (k+1)

/-- Sharp bound for the amount one edge can lose in a single step.
Apply Bernoulli at the ratio of the maximizer to the given argument. -/
lemma loss_bound {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    y^n * (1-y) ≤ loss k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 ≤ loss k := by unfold loss; positivity
  by_cases h : 1 ≤ y
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hy _) (by linarith)).trans hl
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hy (le_of_not_ge h) hn)
    (sub_nonneg.mpr (le_of_not_ge h))).trans ?_
  rcases hy.eq_or_lt with h0 | h0
  · simpa [← h0, zero_pow hk.ne'] using hl
  let r : ℝ := k / (k+1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hb := one_add_mul_sub_le_pow (show -1 ≤ r / y by
    linarith [div_pos hr h0]) (k+1)
  rw [div_pow, le_div_iff₀ (by positivity), pow_succ, pow_succ] at hb
  push_cast at hb
  have he : (1 + ((k:ℝ)+1) * (r/y - 1)) * (y^k*y) = k * (y^k * (1-y)) := by
    unfold r
    field_simp
    ring
  rw [he] at hb
  apply (mul_le_mul_iff_right₀ hk').mp
  convert hb using 1
  change (k:ℝ) * (r^k / (k+1)) = r^k * r
  unfold r
  ring

/-- One exceptional edge forces all subsequent moments to increase.
No low-moment theorem or equality case is used here. -/
lemma increasing {X : Config} (hX : Valid X) {e : Fin 5 × Fin 5} (he : e ∈ pairs)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ ip X e.1 e.2)
    {k : ℕ} (hk : 0 < k) (hgap : 9 * loss k < (1+a)^k * a) :
    ∀ n : ℕ, k ≤ n → moment n X < moment (n+1) X := by
  let u := fun p : Fin 5 × Fin 5 => 1 + ip X p.1 p.2
  intro n hn
  have hue : 1+a ≤ u e := by unfold u; linarith
  have hpow : (1+a)^k ≤ u e^n :=
    (pow_le_pow_left₀ (by linarith) hue _).trans (pow_le_pow_right₀ (by linarith) hn)
  have hbig : 9 * loss k < u e^n * (u e - 1) :=
    hgap.trans_le (mul_le_mul hpow (by linarith) ha (pow_nonneg (by linarith) _))
  let g := fun p => u p ^ n * (u p - 1) + loss k
  have hg : ∀ p ∈ pairs, 0 ≤ g p := by
    intro p hp
    have hb := (f1.bounds X hX _ _ (Finset.mem_filter.mp hp).2.ne).1
    have hy : 0 ≤ u p := by unfold u; linarith
    unfold g
    linarith only [loss_bound hk hn hy]
  have hsum := Finset.single_le_sum hg he
  have heq : ∑ p ∈ pairs, g p = moment (n+1) X - moment n X + 10 * loss k := by
    simp_rw [show ∀ p, g p = u p^(n+1) - u p^n + loss k from
      fun p => by unfold g; rw [pow_succ]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      show pairs.card = 10 by decide]
    simp [moment, u]
  unfold g at hsum heq
  linarith only [hbig, hsum, heq]

lemma higher {X : Config} (hX : Valid X) {e : Fin 5 × Fin 5} (he : e ∈ pairs)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ ip X e.1 e.2)
    {k : ℕ} (hk : 0 < k) (hgap : 9 * loss k < (1+a)^k * a)
    (hbase : moment k tbp ≤ moment k X) :
    ∀ n : ℕ, k+1 ≤ n → moment n tbp < moment n X := by
  intro n hn
  have hm : moment k X < moment n X := by
    induction n, hn using Nat.le_induction with
    | base => exact increasing hX he ha hu hk hgap k le_rfl
    | succ n _ ih => exact ih.trans (increasing hX he ha hu hk hgap n (by omega))
  refine lt_of_le_of_lt (le_trans ?_ hbase) hm
  rw [f1.momentT n (by omega), f1.momentT k hk]
  exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))) _

/-- A positive coefficient suffices if its order lies above k or if
its moment already has a rigid equality case. -/
theorem contact_at {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} {a : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hk : 0 < k) (hgap : 9 * loss k < (1+a)^k * a)
    (hf : SeriesData f c) (hc : ∃ n, 0 < c n ∧ (k < n ∨ MomentBound n)) (hX : Valid X)
    (hle : energy f X ≤ energy f tbp)
    (hlow : ∀ n, n ≤ k → moment n tbp ≤ moment n X) : ContactBound X a := by
  have step (i j : Fin 5) (hij : i < j) : ip X i j < a := by
    by_contra! hu
    have he : (i,j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have h := higher hX he ha hu hk hgap (hlow k le_rfl)
    refine hle.not_gt (f2.energyStrict f c X tbp hf hX f1.tbpValid ?_ ?_)
    · intro n
      rcases le_or_gt n k with hn | hn
      · exact hlow n hn
      · exact (h n hn).le
    · obtain ⟨n, hp, hn⟩ := hc
      refine ⟨n, hp, ?_⟩
      rcases hn with hn | hn
      · exact h n hn
      obtain ⟨hb, heq⟩ := hn X hX.1
      refine lt_of_le_of_ne hb fun he' => ?_
      have hm : moment (k+1) X = moment (k+1) tbp :=
        f1.congruentEnergy (fun t => (1+t)^(k+1)) _ _ (heq.mp he'.symm)
      exact (h _ le_rfl).ne hm.symm
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact step i j h
  · have heq : ip X i j = ip X j i := by simp [ip, dot, mul_comm]
    rw [heq]
    exact step j i h

/-- A contact criterion with no sharp equality hypotheses.
It suffices to bound the first k moments at just the configuration in question. -/
theorem contact {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} {a : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hk : 0 < k) (hgap : 9 * loss k < (1+a)^k * a)
    (hf : SeriesData f c) (hc : PositiveAtLeast (k+1) c) (hX : Valid X)
    (hle : energy f X ≤ energy f tbp)
    (hlow : ∀ n, n ≤ k → moment n tbp ≤ moment n X) : ContactBound X a := by
  obtain ⟨n, hn, hp⟩ := hc
  exact contact_at ha hk hgap hf ⟨n, hp, Or.inl hn⟩ hX hle hlow

lemma select {k : ℕ} (h3 : LowMomentBounds) {c : ℕ → ℝ} (hc : PositiveAtLeast 2 c)
    (more : ∀ n, 5 ≤ n → n ≤ k → MomentBound n) :
    ∃ n, 0 < c n ∧ (k < n ∨ MomentBound n) := by
  obtain ⟨n, hn, hp⟩ := hc
  refine ⟨n, hp, or_iff_not_imp_left.mpr fun h => ?_⟩
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | hn'
  · exact h3.second
  · exact h3.third
  · exact h3.fourth
  · exact more n hn' (not_lt.mp h)

lemma low {X : Config} (hX : Valid X) (h3 : LowMomentBounds) :
    ∀ n : ℕ, n ≤ 4 → moment n tbp ≤ moment n X := by
  intro n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · simp [moment]
  · rw [f1.momentT 1 (by decide), f1.momentOne X hX.1]
    have h : 0 ≤ dot (centroidSum X) (centroidSum X) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  · exact (h3.second X hX.1).1
  · exact (h3.third X hX.1).1
  · exact (h3.fourth X hX.1).1

/-- Both rational cutoffs leave room to spare in the one-edge test. -/
theorem four (h3 : LowMomentBounds) {f c X} (hf : SeriesData f c)
    (hc : PositiveAtLeast 2 c) (hX : Valid X) (hle : energy f X ≤ energy f tbp) :
    ContactBound X (5/18) :=
  contact_at (by norm_num) (k := 4) (by decide) (by norm_num [loss]) hf
    (select h3 hc (by intros; omega)) hX hle (low hX h3)

theorem six (h3 : LowMomentBounds) (h5 : MomentBound 5) (h6 : MomentBound 6)
    {f c X} (hf : SeriesData f c) (hc : PositiveAtLeast 2 c) (hX : Valid X)
    (hle : energy f X ≤ energy f tbp) : ContactBound X (3/16) := by
  refine contact_at (by norm_num) (k := 6) (by decide) (by norm_num [loss]) hf
    (select h3 hc ?_) hX hle ?_
  · intro n hn hn'
    rcases (show n = 5 ∨ n = 6 by omega) with rfl | rfl
    · exact h5
    · exact h6
  intro n hn
  by_cases h : n ≤ 4
  · exact low hX h3 n h
  rcases (show n = 5 ∨ n = 6 by omega) with rfl | rfl
  · exact (h5 X hX.1).1
  · exact (h6 X hX.1).1

end ContactProof

theorem f5_of (h3 : LowMomentBounds) : ContactBounds where
  weaker _ _ _ hf hc hX hle i j hij := by
    obtain ⟨n, hn, hp⟩ := hc
    exact (ContactProof.four h3 hf ⟨n, by omega, hp⟩ hX hle i j hij).trans (by norm_num)
  stronger h5 h6 _ _ _ hf hc hX hle i j hij := by
    obtain ⟨n, hn, hp⟩ := hc
    exact (ContactProof.six h3 h5 h6 hf ⟨n, by omega, hp⟩ hX hle i j hij).trans (by norm_num)

namespace ContactProof

open ContactSOS Equiv

/-- The large edge pays for every moment separately. Only orders two
through six need the local certificates. -/
theorem strict {X : Config} (hx : Valid X) (hu : 3/16 ≤ ip X 0 1) :
    ∀ k : ℕ, 2 ≤ k → moment k tbp < moment k X := by
  have h6 := strict_of_check (n := 6) (by decide) (by decide) checked6 hx hu
  intro k hk
  by_cases h : k ≤ 6
  · interval_cases k
    · exact strict_of_check (by decide) (by decide) checked2 hx hu
    · exact strict_of_check (by decide) (by decide) checked3 hx hu
    · exact strict_of_check (by decide) (by decide) checked4 hx hu
    · exact strict_of_check (by decide) (by decide) checked5 hx hu
    · exact h6
  exact higher hx (e := (0,1)) (by decide) (by norm_num) hu (k := 6) (by decide)
    (by norm_num [loss]) h6.le k (by omega)

/-- No global low-moment bound is needed, and a single strictly positive
coefficient in any degree from two on already suffices. -/
theorem local_contact {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) (hx : Valid X) (hle : energy f X ≤ energy f tbp) :
    ContactBound X (3/16) := by
  intro i j hij
  by_contra! h
  let τ := Equiv.swap 0 i
  let σ := (Equiv.swap 1 (τ j)).trans τ
  have hn : τ j ≠ 0 := by
    rw [← show τ i = 0 from swap_apply_right _ _]
    exact τ.injective.ne hij.symm
  have hi : σ 0 = i := by
    change τ (Equiv.swap 1 (τ j) 0) = i
    rw [swap_apply_of_ne_of_ne (by decide) hn.symm]
    exact swap_apply_left _ _
  have hj : σ 1 = j := by
    change τ (Equiv.swap 1 (τ j) 1) = j
    rw [swap_apply_left]
    exact swap_apply_self _ _ _
  let Y := X ∘ σ
  have hy : Valid Y := ⟨fun l => hx.1 _,hx.2.comp σ.injective⟩
  have hu : 3/16 ≤ ip Y 0 1 := by
    change 3/16 ≤ ip X (σ 0) (σ 1)
    rwa [hi,hj]
  have he : Congruent Y X := ⟨1,σ,by simp,fun _ => (Matrix.one_mulVec _).symm⟩
  rw [← f1.congruentEnergy f _ _ he] at hle
  obtain ⟨n,hn,hp⟩ := hp
  refine hle.not_gt (f2.energyStrict f c Y tbp hf hy f1.tbpValid
    ?_ ⟨n,hp,strict hy hu n hn⟩)
  intro k
  match k with
  | 0 => simp [moment]
  | 1 =>
    rw [f1.momentT _ (by decide), f1.momentOne _ hy.1]
    have hs : 0 ≤ dot (centroidSum Y) (centroidSum Y) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  | k+2 => exact (strict hy hu _ (by omega)).le

end ContactProof

theorem f5 : ContactBounds where
  weaker _ _ _ hf hc hX hle i j hij := by
    obtain ⟨n,hn,hp⟩ := hc
    exact (ContactProof.local_contact hf ⟨n,by omega,hp⟩ hX hle i j hij).trans (by norm_num)
  stronger _ _ _ _ _ hf hc hX hle i j hij := by
    obtain ⟨n,hn,hp⟩ := hc
    exact (ContactProof.local_contact hf ⟨n,by omega,hp⟩ hX hle i j hij).trans (by norm_num)

end
end FivePointMonotone.Solutions.Foundation
