import FivePointMonotone.TaskStatements.Foundation
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Foundation

open FivePointMonotone.Foundation Set Filter Finset
open scoped Topology ContDiff

noncomputable section

private lemma smooth_deriv {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) : ContDiffOn ℝ ∞ (deriv^[n] f) s := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (contDiffOn_infty_iff_deriv_of_isOpen hs).mp ih |>.2

/-- The affine change of variables also works at arbitrary scales for half-line potentials. -/
theorem deriv_affine_pullback {V : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ ∞ V s) (b : ℝ) (n : ℕ) (x : ℝ) (hx : b - b*x ∈ s) :
    deriv^[n] (fun t => V (b - b*t)) x = (-b)^n * deriv^[n] V (b - b*x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hd := ((smooth_deriv hs hv n).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
    have du : HasDerivAt (fun t : ℝ => b - b*t) (-b) x := by
      simpa using ((hasDerivAt_id' x).const_mul b).const_sub b
    have h := (HasDerivAt.comp x hd.hasDerivAt du).const_mul ((-b)^n)
    have hm := (du.continuousAt.eventually (hs.eventually_mem hx))
    have h' := h.congr_of_eventuallyEq (f₁ := deriv^[n] (fun t => V (b - b*t))) (hm.mono ih)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h'.deriv, pow_succ]
    ring

private lemma physical (V : ℝ → ℝ) (hv : FiniteCM V) : WeakAnalytic (pullbackPotential V) := by
  let u := fun t : ℝ => 2 - 2*t
  have hu : MapsTo u interiorInterval (Ioo 0 4) := by
    rintro x ⟨h₁,h₂⟩
    constructor <;> dsimp [u] <;> linarith
  have hc : ContDiff ℝ ∞ u := by unfold u; fun_prop
  refine ⟨?_, hv.1.comp hc.contDiffOn hu, ?_⟩
  · have cont : ContinuousOn V (Ioc 0 4) := by
      intro x hx
      rcases hx.2.eq_or_lt with h | h
      · exact h.symm ▸ hv.2.1
      · exact (hv.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨hx.1,h⟩)).continuousAt.continuousWithinAt
    apply cont.comp hc.continuous.continuousOn
    rintro x ⟨h₁,h₂⟩
    constructor <;> dsimp [u] <;> linarith
  intro n x hx
  unfold pullbackPotential
  rw [deriv_affine_pullback isOpen_Ioo hv.1 2 n x (hu hx), show (-2 : ℝ) = 2 * (-1) by norm_num, mul_pow, mul_assoc]
  exact mul_nonneg (by positivity) (hv.2.2 n _ (hu hx))

private def poly (f : ℝ → ℝ) (n : ℕ) (t a : ℝ) :=
  taylorWithinEval f n interiorInterval a t

private lemma poly_sum (f : ℝ → ℝ) (n : ℕ) (t a : ℝ) (ha : a ∈ interiorInterval) :
    poly f n t a = ∑ k ∈ range (n + 1), deriv^[k] f a / (k.factorial : ℝ) * (t-a)^k := by
  rw [poly, taylor_within_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_of_isOpen (show IsOpen interiorInterval from isOpen_Ioo) ha, iteratedDeriv_eq_iterate, smul_eq_mul]
  ring

/-- Differentiate with respect to the center, keeping the evaluation point fixed. -/
private lemma center_deriv {f : ℝ → ℝ} (hf : WeakAnalytic f) (n : ℕ) (t : ℝ)
    {a : ℝ} (ha : a ∈ interiorInterval) :
    HasDerivAt (poly f n t) ((t-a)^n * (deriv^[n+1] f a / (n.factorial : ℝ))) a := by
  have hu : UniqueDiffOn ℝ interiorInterval := isOpen_Ioo.uniqueDiffOn
  have hd := (contDiffOn_infty.mp hf.2.1 (n+1)).differentiableOn_iteratedDerivWithin
    (Nat.cast_lt.mpr n.lt_succ_self) hu a ha
  have h := hasDerivWithinAt_taylorWithinEval (x := t) hu self_mem_nhdsWithin ha
    (Subset.refl _) (contDiffOn_infty.mp hf.2.1 n) hd
  refine (h.hasDerivAt (isOpen_Ioo.mem_nhds ha)).congr_deriv ?_
  rw [iteratedDerivWithin_of_isOpen (show IsOpen interiorInterval from isOpen_Ioo) ha, iteratedDeriv_eq_iterate, smul_eq_mul]
  ring

private lemma mono_of_deriv {u v : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt u (v x) x) (hp : ∀ x ∈ s, 0 ≤ v x) : MonotoneOn u s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hp x (interior_subset hx))

private lemma poly_le {f : ℝ → ℝ} (hf : WeakAnalytic f) (n : ℕ)
    {a t : ℝ} (ha : -1 < a) (hat : a ≤ t) (ht : t < 1) : poly f n t a ≤ f t := by
  have hi : Icc a t ⊆ interiorInterval :=
    fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt ht⟩
  have hm := mono_of_deriv (convex_Icc a t) (fun x hx => center_deriv hf n t (hi hx))
    (fun x hx => mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)
      (div_nonneg (hf.2.2 _ x (hi hx)) (by positivity)))
  exact (hm (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat).trans_eq
    (taylorWithinEval_self _ _ _ _)

/-- A geometric remainder bound uniform in the center, all the way to the left endpoint. -/
private lemma remainder {f : ℝ → ℝ} (hf : WeakAnalytic f) (n : ℕ)
    {a t r q : ℝ} (ha : -1 < a) (hat : a ≤ t) (htr : t < r) (hr : r < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) (he : t + 1 = q * (r + 1)) :
    f t - q^n * f r ≤ poly f n t a := by
  have hi : Icc a t ⊆ interiorInterval :=
    fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt (htr.trans hr)⟩
  have hm : MonotoneOn (fun y => q^n * poly f n r y - poly f n t y) (Icc a t) := by
    refine mono_of_deriv (convex_Icc a t) (fun y hy =>
      ((center_deriv hf n r (hi hy)).const_mul (q^n)).sub (center_deriv hf n t (hi hy))) ?_
    intro y hy
    have hp : t - y ≤ q * (r - y) := by
      nlinarith only [he, mul_nonneg (sub_nonneg.mpr hq1.le)
        (show 0 ≤ y + 1 by linarith [(hi hy).1])]
    rw [sub_nonneg, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) hp _)
      (div_nonneg (hf.2.2 _ y (hi hy)) (by positivity))
  have h := hm (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat
  have hs : 0 ≤ poly f n r a := by
    rw [poly_sum _ _ _ _ (hi (left_mem_Icc.mpr hat))]
    exact sum_nonneg fun k _ => mul_nonneg
      (div_nonneg (hf.2.2 _ a (hi (left_mem_Icc.mpr hat))) (by positivity))
      (pow_nonneg (sub_nonneg.mpr (hat.trans htr.le)) _)
  have hp : poly f n t t = f t := taylorWithinEval_self _ _ _ _
  simp only [hp] at h
  linarith only [h, mul_nonneg (pow_nonneg hq n) hs,
    mul_le_mul_of_nonneg_left (poly_le hf n (ha.trans_le hat) htr.le hr) (pow_nonneg hq n)]

/-- Constant centers and centers tending to the endpoint use the same squeeze. -/
private lemma expansion {f : ℝ → ℝ} (hf : WeakAnalytic f) {x t : ℝ}
    (hx : -1 ≤ x) (hxt : x ≤ t) (ht : t < 1) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 x) (ha : ∀ᶠ a in l, -1 < a ∧ a ≤ t)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc' : ∀ k : ℕ, Tendsto (fun a => deriv^[k] f a / (k.factorial : ℝ)) l (𝓝 (c k))) :
    HasSum (fun k => c k * (t-x)^k) (f t) := by
  obtain ⟨r,htr,hr⟩ := exists_between ht
  let q := (t+1)/(r+1)
  have hrp : 0 < r + 1 := by linarith
  have hq : 0 ≤ q := div_nonneg (by linarith) hrp.le
  have hq1 : q < 1 := (div_lt_one hrp).mpr (by linarith)
  have he : t + 1 = q * (r + 1) := (div_mul_cancel₀ _ hrp.ne').symm
  have hp (n : ℕ) : Tendsto (poly f n t) l (𝓝 (∑ k ∈ range (n+1), c k * (t-x)^k)) := by
    have hid : Tendsto (fun a => a) l (𝓝 x) := tendsto_id.mono_left hl
    refine (tendsto_finsetSum _ fun k _ =>
      (hc' k).mul ((tendsto_const_nhds (x := t) |>.sub hid).pow k)).congr' ?_
    exact ha.mono fun a h => (poly_sum f n t a ⟨h.1,h.2.trans_lt ht⟩).symm
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg (hc k) (pow_nonneg (sub_nonneg.mpr hxt) _)),
    ← tendsto_add_atTop_iff_nat 1]
  have hlim := tendsto_const_nhds (x := f t) |>.sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (f r))
  rw [zero_mul, sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => ge_of_tendsto (hp n) (ha.mono fun _ h =>
      remainder hf n h.1 h.2 htr hr hq hq1 he))
    (fun n => le_of_tendsto (hp n) (ha.mono fun _ h => poly_le hf n h.1 h.2 ht))

private lemma coeff_limit {f : ℝ → ℝ} (hf : WeakAnalytic f) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun a => deriv^[k] f a / (k.factorial : ℝ))
      (𝓝[>] (-1)) (𝓝 c) := by
  have hm : MonotoneOn (deriv^[k] f) interiorInterval := by
    refine mono_of_deriv (v := deriv^[k+1] f) (convex_Ioo _ _) ?_ (hf.2.2 _)
    intro x hx
    rw [Function.iterate_succ_apply']
    exact ((smooth_deriv isOpen_Ioo hf.2.1 k).contDiffAt
      (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp) |>.hasDerivAt
  have hne : interiorInterval.Nonempty := ⟨0, by norm_num [interiorInterval]⟩
  have hb : ∀ y ∈ (deriv^[k] f) '' interiorInterval, 0 ≤ y := by
    rintro _ ⟨x,hx,rfl⟩
    exact hf.2.2 k x hx
  refine ⟨_, div_nonneg (le_csInf (hne.image _) hb) (by positivity : 0 ≤ (k.factorial : ℝ)), ?_⟩
  exact (hm.tendsto_nhdsWithin_Ioo_right hne ⟨0,hb⟩).div_const _

private lemma endpoint (f : ℝ → ℝ) (hf : WeakAnalytic f) : ∃ c, SeriesData f c := by
  choose c hc hlim using coeff_limit hf
  refine ⟨c, ?_, hc⟩
  rintro t ⟨ht,ht'⟩
  rcases ht.eq_or_lt with h | h
  · subst t
    have h0 : c 0 = f (-1) := by
      have he : Tendsto f (𝓝[>] (-1)) (𝓝 (f (-1))) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1 : ℝ) < 1)]
        exact (hf.1 (-1) (by norm_num [physicalInterval])).mono Ioo_subset_Ico_self
      exact tendsto_nhds_unique (by simpa using hlim 0) he
    have hs : HasSum (fun n : ℕ => c n * (1 + (-1 : ℝ))^n) (c 0 * (1 + (-1 : ℝ))^0) :=
      hasSum_single 0 fun n hn => by simp [zero_pow hn]
    simpa [h0] using hs
  · have ha : ∀ᶠ a in 𝓝[>] (-1 : ℝ), -1 < a ∧ a ≤ t := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with a h₁ h₂
      exact ⟨h₁,h₂.le⟩
    rw [show 1 + t = t - (-1) by ring]
    exact expansion hf le_rfl h.le ht' nhdsWithin_le_nhds ha c hc hlim

theorem f9 : FiniteTaylorExpansion where
  fromPhysical := physical
  atCenter f hf a t ha hat ht := by
    refine expansion hf ha.le hat ht (l := pure a) (pure_le_nhds _) ?_ _ ?_ ?_
    · exact eventually_pure.mpr ⟨ha,hat⟩
    · exact fun k => div_nonneg (hf.2.2 k _ ⟨ha,hat.trans_lt ht⟩) (by positivity)
    · exact fun k => tendsto_pure_nhds _ _
  atEndpoint := endpoint

end
end FivePointMonotone.Solutions.Foundation
