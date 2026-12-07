import FivePointMonotone.Solutions.Foundation.F6
import FivePointMonotone.Solutions.Foundation.F14
import FivePointMonotone.Solutions.Geometry.G5
import FivePointMonotone.Solutions.Geometry.G6
import FivePointMonotone.Solutions.Geometry.G7
import FivePointMonotone.Solutions.Geometry.G19

namespace FivePointMonotone.Solutions.Geometry
open FivePointMonotone.Geometry FivePointMonotone.Foundation
open Finset Equiv Filter
open Set (Icc Ioo Iio)
open scoped Topology Matrix
noncomputable section

namespace LargeEdge

/-! A local contact test. We only need strict comparison when a given
pair has inner product at least 3/10. Test the frame operator against
(3/2)I + W Wᵀ/6, where W is the sum of that pair. -/

def frame (X : Config) (j k : Fin 3) : ℝ := ∑ i, X i j * X i k

lemma quadratic (X : Config) (v : Point) :
    (∑ j, ∑ k, frame X j k * (v j * v k)) = ∑ i, (v ⬝ᵥ X i)^2 := by
  simp only [frame, sum_mul]
  conv_lhs => enter [2,j]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sq, dotProduct, sum_mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma trace_frame (X : Config) (hx : OnSphere X) : ∑ j, frame X j j = 5 := by
  unfold frame
  rw [sum_comm]
  change (∑ i, dot (X i) (X i)) = _
  simp_rw [show ∀ i, dot (X i) (X i) = 1 from hx]
  norm_num

lemma frame_norm (X : Config) :
    (∑ j, ∑ k, (frame X j k)^2) = ∑ i, ∑ l, (ip X i l)^2 := by
  have h (j k : Fin 3) : (frame X j k)^2 = ∑ i, frame X j k * (X i j * X i k) := by
    rw [← Finset.mul_sum, sq]
    rfl
  simp_rw [h]
  conv_lhs => enter [2,j]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => quadratic X (X i)

lemma frame_test (X : Config) (hx : OnSphere X) (W : Point) :
    15 - 27/4 - (W ⬝ᵥ W)/2 - (W ⬝ᵥ W)^2/36 + (∑ i, (W ⬝ᵥ X i)^2)/3 ≤
      ∑ i, ∑ l, (ip X i l)^2 := by
  have h (j : Fin 3) :
      3 * frame X j j - (W j * W j)/2 - 9/4 ≤
        ∑ k, (frame X j k - W j * W k / 6)^2 := by
    refine le_trans ?_ (single_le_sum (f := fun k => (frame X j k - W j * W k / 6)^2)
      (fun k _ => sq_nonneg _) (mem_univ j))
    linarith only [sq_nonneg (frame X j j - W j * W j / 6 - 3/2)]
  have H := sum_le_sum (s := univ) fun j _ => h j
  have ex (j k) : (frame X j k - W j * W k / 6)^2 =
      (frame X j k)^2 - frame X j k * (W j * W k) / 3 +
        (W j * W j) * (W k * W k) / 36 := by ring
  simp_rw [ex] at H
  simp only [sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum,
    ← Finset.sum_mul] at H
  rw [trace_frame X hx, frame_norm, quadratic] at H
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at H
  unfold dotProduct
  unfold dotProduct at H
  linarith only [H]
lemma edges : pairs =
    {((0 : Fin 5),(1 : Fin 5)),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} :=
  by decide

lemma moment_frame (X : Config) (hx : OnSphere X) :
    2 * moment 2 X = 5 + 2 * dot (centroidSum X) (centroidSum X) +
      ∑ i, ∑ l, (ip X i l)^2 := by
  have h := Foundation.f1.momentOne X hx
  have flip (i j : Fin 5) : ip X j i = ip X i j := dotProduct_comm _ _
  have diag (i : Fin 5) : ip X i i = 1 := hx i
  simp [moment, edges, Fin.sum_univ_succ, diag, flip 0 1, flip 0 2, flip 0 3, flip 0 4,
    flip 1 2, flip 1 3, flip 1 4, flip 2 3, flip 2 4, flip 3 4] at h ⊢
  linarith only [h]

def y (X : Config) (i j : Fin 5) : ℝ := 1 + ip X i j
def w (X : Config) (i : Fin 5) : ℝ := y X 0 i + y X 1 i - 2
def s (X : Config) := dot (centroidSum X) (centroidSum X)

lemma along (X : Config) (hx : OnSphere X) :
    let u := y X 0 1
    53/8 + s X - u/2 + 5*u^2/18 + ((w X 2)^2+(w X 3)^2+(w X 4)^2)/6 ≤ moment 2 X ∧
    ∀ e : ℝ, 2*e*(2*u + w X 2 + w X 3 + w X 4) - 2*u*e^2 ≤ s X := by
  let W := X 0 + X 1
  have h₀ : W ⬝ᵥ X 0 = y X 0 1 := by
    rw [show W = X 0 + X 1 from rfl, add_dotProduct, dotProduct_comm (X 1) (X 0),
      show X 0 ⬝ᵥ X 0 = 1 from hx 0]
    rfl
  have h₁ : W ⬝ᵥ X 1 = y X 0 1 := by
    unfold W
    rw [add_dotProduct, show X 1 ⬝ᵥ X 1 = 1 from hx 1, add_comm]
    rfl
  have hw : W ⬝ᵥ W = 2 * y X 0 1 := by
    change W ⬝ᵥ (X 0 + X 1) = _
    rw [dotProduct_add, h₀, h₁, two_mul]
  have hi (i : Fin 5) : W ⬝ᵥ X i = w X i := by
    unfold W w y ip
    rw [add_dotProduct]
    change dot (X 0) (X i) + dot (X 1) (X i) = _
    ring
  dsimp only
  constructor
  · have h := frame_test X hx W
    rw [hw, show (∑ i, (W ⬝ᵥ X i)^2) = 2*(y X 0 1)^2 +
        (w X 2)^2+(w X 3)^2+(w X 4)^2 by
      simp [Fin.sum_univ_succ,h₀,h₁,hi 2,hi 3,hi 4]; ring] at h
    unfold s
    linarith only [h,moment_frame X hx]
  · intro e
    let S := centroidSum X
    have hh : 0 ≤ (S - e • W) ⬝ᵥ (S - e • W) := sum_nonneg fun i _ => mul_self_nonneg _
    have hg : W ⬝ᵥ S = 2 * y X 0 1 + w X 2 + w X 3 + w X 4 := by
      simp [S,centroidSum,Fin.sum_univ_succ,dotProduct_add,h₀,h₁,hi 2,hi 3,hi 4]
      ring
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm S W,hg,hw] at hh
    change _ ≤ S ⬝ᵥ S
    linarith only [hh]
/-- The two edges to the same third vertex must be estimated together.
At fixed sum, their total cubic remainder is affine in their product. -/
def rem (x : ℝ) := x * (x-5/6)^2

lemma pair {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    -3/20 ≤ rem x + rem z + 5/18*(x+z-2)^2 + 95/216*(x+z-2) := by
  let t := x+z
  have ht : 0 ≤ t := add_nonneg hx hz
  rcases le_total (3*t) (10/3) with h | h
  · have lo : rem t ≤ rem x + rem z := by
      unfold rem t
      unfold t at h
      linarith only [mul_nonneg (mul_nonneg hx hz) (sub_nonneg.mpr h)]
    have l : -3/20 ≤ rem t + 5/18*(t-2)^2 + 95/216*(t-2) := by
      unfold rem
      linarith only [mul_nonneg ht (sq_nonneg (t-11/12)), sq_nonneg (t-353/384)]
    change _ ≤ rem x + rem z + 5/18*(t-2)^2 + 95/216*(t-2)
    linarith only [lo,l]
  · have lo : 2 * rem (t/2) ≤ rem x + rem z := by
      unfold rem t
      unfold t at h
      linarith only [mul_nonneg (sq_nonneg (x-z)) (sub_nonneg.mpr h)]
    have l : -3/20 ≤ 2*rem (t/2) + 5/18*(t-2)^2 + 95/216*(t-2) := by
      unfold rem
      linarith only [mul_nonneg ht (sq_nonneg (t-35/24)), sq_nonneg (t-703/480)]
    change _ ≤ rem x + rem z + 5/18*(t-2)^2 + 95/216*(t-2)
    linarith only [lo,l]

lemma nonneg {X : Config} (hx : Valid X) (i j : Fin 5) (h : i ≠ j) : 0 ≤ y X i j := by
  unfold y
  linarith [(Foundation.f1.bounds X hx i j h).1]

lemma second {X : Config} (hx : OnSphere X) (hu : 13/10 ≤ y X 0 1) :
    moment 2 tbp < moment 2 X := by
  rw [Foundation.f1.momentT _ (by decide)]
  have h := along X hx
  linarith only [h.1, h.2 (1/8), hu, sq_nonneg (y X 0 1 - 13/10),
    sq_nonneg (w X 2 + 3/4), sq_nonneg (w X 3 + 3/4), sq_nonneg (w X 4 + 3/4)]

lemma third {X : Config} (hx : Valid X) (hu : 13/10 ≤ y X 0 1) :
    moment 3 tbp < moment 3 X := by
  have lower (j : Fin 5) (h0 : 0 ≠ j) (h1 : 1 ≠ j) :
      -3/20 ≤ rem (y X 0 j) + rem (y X 1 j) + 5/18*(w X j)^2 + 95/216*w X j :=
    pair (nonneg hx _ _ h0) (nonneg hx _ _ h1)
  have rest (i j : Fin 5) (h : i ≠ j) : 0 ≤ rem (y X i j) :=
    mul_nonneg (nonneg hx i j h) (sq_nonneg _)
  have hsum : moment 3 X = 5/3 * moment 2 X - 25/36 * moment 1 X + rem (y X 0 1) +
      (rem (y X 0 2) + rem (y X 1 2)) + (rem (y X 0 3) + rem (y X 1 3)) +
      (rem (y X 0 4) + rem (y X 1 4)) + rem (y X 2 3) + rem (y X 2 4) + rem (y X 3 4) := by
    simp [moment, edges, rem, y]
    ring
  have h := along X hx.1
  have h₁ : moment 1 X = (15+s X)/2 := Foundation.f1.momentOne _ hx.1
  rw [Foundation.f1.momentT _ (by decide)]
  have hr : rem (y X 0 1) = y X 0 1 * (y X 0 1 - 5/6)^2 := rfl
  linarith only [h.1, h.2 (1/6), hu, h₁, hsum, hr,
    lower 2 (by decide) (by decide), lower 3 (by decide) (by decide),
    lower 4 (by decide) (by decide), rest 2 3 (by decide), rest 2 4 (by decide),
    rest 3 4 (by decide), sq_nonneg (y X 0 1 - 13/10),
    pow_nonneg (sub_nonneg.mpr hu) 3]
lemma keep_edge {X : Config} (hx : Valid X) (R : ℝ → ℝ) (h : ∀ t, 0 ≤ t → 0 ≤ R t) :
    R (y X 0 1) ≤ ∑ e ∈ pairs, R (y X e.1 e.2) := by
  have he : ((0:Fin 5),(1:Fin 5)) ∈ pairs := by decide
  have hn (e : Fin 5 × Fin 5) (he : e ∈ pairs) : 0 ≤ R (y X e.1 e.2) :=
    h _ (nonneg hx e.1 e.2 (mem_filter.mp he).2.ne)
  have hs := single_le_sum (f := fun e : Fin 5 × Fin 5 => R (y X e.1 e.2)) hn he
  exact hs

set_option maxHeartbeats 450000 in
lemma fourth {X : Config} (hx : Valid X) (hu : 13/10 ≤ y X 0 1) :
    moment 4 tbp < moment 4 X := by
  let R := fun t : ℝ => t * (t+8/5) * (t-4/5)^2
  have hr := keep_edge hx R (by intro t ht; unfold R; positivity)
  have heq : ∑ e ∈ pairs, R (y X e.1 e.2) =
      moment 4 X - 48/25*moment 2 X + 128/125*moment 1 X := by
    unfold moment
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by unfold R y; ring
  have h := along X hx.1
  have h₁ : moment 1 X = (15+s X)/2 := Foundation.f1.momentOne _ hx.1
  have huu : R (y X 0 1) = y X 0 1 * (y X 0 1+8/5) * (y X 0 1-4/5)^2 := rfl
  rw [Foundation.f1.momentT _ (by decide)]
  linarith only [h.1, h.2 (1/6), h₁, hr, heq, huu, hu, sq_nonneg (y X 0 1 - 13/10),
    pow_nonneg (sub_nonneg.mpr hu) 3, pow_nonneg (sub_nonneg.mpr hu) 4,
    sq_nonneg (w X 2 + 11/15), sq_nonneg (w X 3 + 11/15), sq_nonneg (w X 4 + 11/15)]

set_option maxHeartbeats 450000 in
/-- The fifth increment is positive. All subsequent increments are
larger by discrete convexity, independently of the contact hypothesis. -/
lemma fifth {X : Config} (hx : Valid X) (hu : 13/10 ≤ y X 0 1) :
    moment 4 X < moment 5 X := by
  let R := fun t : ℝ => t^5 - t^4 + 256/3125
  have h (t : ℝ) (ht : 0 ≤ t) : 0 ≤ R t := by
    have he : 3125 * R t = (5*t-4)^2 * (125*t^3 + 75*t^2 + 40*t + 16) := by
      unfold R
      ring
    linarith only [he, mul_nonneg (sq_nonneg (5*t-4))
      (show 0 ≤ 125*t^3 + 75*t^2 + 40*t + 16 by positivity)]
  have hr := keep_edge hx R h
  have hh : (13/10:ℝ)^4 * (3/10) ≤ (y X 0 1)^4 * (y X 0 1-1) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hu _) (by linarith) (by norm_num)
      (by positivity)
  unfold R at hr
  rw [sum_add_distrib,sum_sub_distrib,sum_const,show pairs.card = 10 by decide] at hr
  norm_num [nsmul_eq_mul] at hr
  change (∑ e ∈ pairs, (y X e.1 e.2)^4) < ∑ e ∈ pairs, (y X e.1 e.2)^5
  linarith only [hr,hh]
lemma convex (X : Config) (hx : Valid X) (n : ℕ) :
    2 * moment (n+1) X ≤ moment (n+2) X + moment n X := by
  unfold moment
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have hp := nonneg hx _ _ (mem_filter.mp he).2.ne
  unfold y at hp
  rw [pow_succ _ (n+1), pow_succ _ n]
  linarith only [mul_nonneg (pow_nonneg hp n) (sq_nonneg (1+ip X e.1 e.2-1))]

theorem strict {X : Config} (hx : Valid X) (hu : 13/10 ≤ y X 0 1) :
    ∀ n : ℕ, 2 ≤ n → moment n tbp < moment n X := by
  have inc (n : ℕ) (hn : 4 ≤ n) : moment n X < moment (n+1) X := by
    induction n, hn using Nat.le_induction with
    | base => exact fifth hx hu
    | succ n _ ih => linarith only [convex X hx n, ih]
  intro n hn
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h
  · exact second hx.1 hu
  · exact third hx hu
  · induction n, h using Nat.le_induction with
    | base => exact fourth hx hu
    | succ n h ih =>
      have ht : moment (n+1) tbp ≤ moment n tbp := by
        rw [Foundation.f1.momentT _ (by omega), Foundation.f1.momentT _ (by omega)]
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))) _
      exact ht.trans_lt ((ih (by omega)).trans (inc n h))

/-- Weak contact for every non-affine series, without using any global
moment bound. Only configurations with a large edge enter the proof. -/
theorem contact {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) (hx : Valid X) (hle : energy f X ≤ energy f tbp) :
    ContactBound X (3/10) := by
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
  have hu : 13/10 ≤ y Y 0 1 := by
    change 13/10 ≤ 1 + ip X (σ 0) (σ 1)
    rw [hi,hj]
    linarith
  have he : Congruent Y X := ⟨1,σ,by simp,fun _ => (Matrix.one_mulVec _).symm⟩
  rw [← Foundation.f1.congruentEnergy f _ _ he] at hle
  obtain ⟨n,hn,hp⟩ := hp
  refine hle.not_gt (Foundation.f2.energyStrict f c Y tbp hf hy Foundation.f1.tbpValid
    ?_ ⟨n,hp,strict hy hu n hn⟩)
  intro k
  match k with
  | 0 => simp [moment]
  | 1 =>
    rw [Foundation.f1.momentT _ (by decide), Foundation.f1.momentOne _ hy.1]
    have hs : 0 ≤ dot (centroidSum Y) (centroidSum Y) :=
      sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  | k+2 => exact (strict hy hu _ (by omega)).le

end LargeEdge

namespace MirrorClass

lemma interior {a b : ℝ} (hd : DepthDomain a b) : |a| < 1 ∧ |b| < 1 := by
  obtain ⟨ha, hab, hb⟩ := hd
  rw [abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma valid {a b : ℝ} (hd : DepthDomain a b) : Valid (depthConfig a b) :=
  Foundation.f1.depthValid a b (interior hd).1 (interior hd).2

lemma eval (f : ℝ → ℝ) {a b : ℝ} (hd : DepthDomain a b) :
    energy f (depthConfig a b) = depthEnergy f a b :=
  Foundation.f1.depthEnergy_eq f a b (interior hd).1.le (interior hd).2.le

lemma trans {X Y Z : Config} (h : Congruent X Y) (g : Congruent Y Z) : Congruent X Z := by
  obtain ⟨π, hp⟩ := (Foundation.f7.congruent_iff _ _).mp h
  obtain ⟨σ, hs⟩ := (Foundation.f7.congruent_iff _ _).mp g
  exact (Foundation.f7.congruent_iff _ _).mpr ⟨π.trans σ,
    fun i j => (hp i j).trans (hs _ _)⟩

lemma zero {f : ℝ → ℝ} (hf : StrictAnalytic f) {b : ℝ} (hm : FamilyMinimizer f 0 b) :
    b = 1/2 := by
  have ht : DepthDomain 0 (1/2) := by unfold DepthDomain; norm_num
  have hap : depthConfig 0 b 1 = -depthConfig 0 b 2 := by
    ext i
    fin_cases i <;> simp [depthConfig]
  obtain ⟨hle, he⟩ := Foundation.f8 f _ hf (valid hm.1) ⟨1,2,by decide,hap⟩
  have hc := he.mp (le_antisymm (by rw [tbp,eval f hm.1,eval f ht]; exact hm.2 _ _ ht) hle)
  have h := Foundation.f1.congruentEnergy (fun t => t) _ _ hc
  rw [tbp,eval _ hm.1,eval _ ht] at h
  unfold depthEnergy at h
  nlinarith [sq_nonneg (2*b-1)]

/-- Sorting the two depths turns a minimum in the triangle into one
in the square. This includes the corner with two upper endpoints. -/
lemma square {f : ℝ → ℝ} {a b : ℝ} (hm : FamilyMinimizer f a b)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) (hy : y ∈ Icc (0:ℝ) (1/2)) :
    depthEnergy f a b ≤ depthEnergy f x y := by
  rcases le_total x y with h | h
  · exact hm.2 _ _ ⟨hx.1,h,hy.2⟩
  · refine (hm.2 _ _ ⟨hy.1,h,hx.2⟩).trans_eq ?_
    unfold depthEnergy
    rw [mul_comm y x]
    ring

lemma upper {f : ℝ → ℝ} (hf : StrictAnalytic f) {a : ℝ} (hm : FamilyMinimizer f a (1/2)) :
    a = 0 := by
  have ha : a ∈ Icc (0:ℝ) (1/2) := ⟨hm.1.1,hm.1.2.1⟩
  by_contra hne
  have hp : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hne)
  have diff (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (deriv f x) x :=
    ((hf.2.1.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hi : a * (1/2) ∈ Ioo (-1:ℝ) 1 := by constructor <;> linarith [ha.2]
  have hd : HasDerivAt (depthEnergy f a) (4 * deriv f (a*(1/2)) * a) (1/2) := by
    have id := hasDerivAt_id' (1/2 : ℝ)
    have chain {g : ℝ → ℝ} {z : ℝ} (hg : HasDerivAt g z (1/2))
        (ht : g (1/2) ∈ Ioo (-1:ℝ) 1) :
        HasDerivAt (fun x => f (g x)) (deriv f (g (1/2)) * z) (1/2) :=
      (diff _ ht).comp _ hg
    have h₁ := chain id.neg (by change -(1/2:ℝ) ∈ _; constructor <;> norm_num)
    have h₂ := chain (id.const_mul a) hi
    have h₃ := chain (((id.pow 2).const_mul 2).sub_const 1)
      (by change (2*(1/2)^2-1:ℝ) ∈ _; constructor <;> norm_num)
    have d := (((((h₁.const_mul 2).const_add (2 * f (-a))).add
      (h₂.const_mul 4)).add_const (f (2*a^2-1))).add h₃)
    convert d using 1
    · rfl
    norm_num [Pi.neg_apply, Pi.pow_apply]
    ring
  have hpos : 0 < 4 * deriv f (a*(1/2)) * a :=
    mul_pos (mul_pos (by norm_num) (hf.2.2.2.2 _ hi).1) hp
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (lt_mem_nhds hpos)
  obtain ⟨x, ⟨hx, hx'⟩, h⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).and
      hs).exists
  rw [slope_def_field] at h
  have hlt : x < (1:ℝ)/2 := hx
  exact h.not_ge (div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (square hm ha ⟨hx'.le,hlt.le⟩)) (sub_nonpos.mpr hlt.le))

theorem boundary {f : ℝ → ℝ} (hf : StrictAnalytic f) {a b : ℝ}
    (hm : FamilyMinimizer f a b) : (a = 0 → b = 1/2) ∧ (b = 1/2 → a = 0) := by
  constructor
  · rintro rfl
    exact zero hf hm
  · rintro rfl
    exact upper hf hm

/-- Split along the sign of the height. A mirror pair consists of a
point of positive height and its unique partner of negative height. -/
lemma split_mirror {X : Config} (hx : Valid X) (hm : MirrorSymmetric X)
    (hc : ContactBound X (3/10)) :
    MirrorFixedCount X 1 ∨ ∃ u n m, UnitPlaneTriple u n ∧ m ∈ mirrorDisk n ∧
      Congruent X (mirrorConfig u n m) := by
  obtain ⟨n, π, hn, hπ⟩ := hm
  let t := fun i => n ⬝ᵥ X i
  have hn' : n ⬝ᵥ n = 1 := hn
  have opp (i) : t (π i) = -t i := by
    unfold t
    rw [← hπ, reflect, dotProduct_sub, dotProduct_smul, smul_eq_mul, hn']
    change _ - 2 * (n ⬝ᵥ X i) * 1 = _
    ring
  have fix (i) : π i = i ↔ t i = 0 := by
    constructor
    · intro hi
      have h := opp i
      rw [hi] at h
      linarith
    · intro hi
      apply hx.2
      rw [← hπ, reflect, show dot n (X i) = 0 from hi]
      simp
  obtain ⟨a, ha⟩ : ∃ i, 0 < t i := by
    by_contra! h
    refine Foundation.f14_delsarte.excludes X hx hc ⟨n,hn,fun i => ?_⟩
    change t i = 0
    linarith [h i, h (π i), opp i]
  let F := univ.filter fun i => π i = i
  let P := univ.filter fun i => 0 < t i
  have hp : 0 < P.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have count (i) : (if π i = i then 1 else 0 : ℕ) +
      ((if 0 < t i then 1 else 0) + (if 0 < t (π i) then 1 else 0)) = 1 := by
    simp only [fix,opp]
    rcases lt_trichotomy (t i) 0 with hi | hi | hi
    · simp [hi,hi.ne,hi.not_gt]
    · simp [hi]
    · simp [hi,hi.ne',hi.not_gt]
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => count i)
  simp only [sum_add_distrib] at hs
  rw [Equiv.sum_comp π (fun i => if 0 < t i then (1:ℕ) else 0)] at hs
  have hcount : F.card + (P.card + P.card) = 5 := by simpa [F,P,← sum_filter] using hs
  by_cases h1 : F.card = 1
  · exact Or.inl ⟨n,π,hn,hπ,h1⟩
  have h3 : F.card = 3 := by omega
  let u : Triple := X ∘ F.orderEmbOfFin h3
  have hu : UnitPlaneTriple u n := by
    refine ⟨hn,hx.2.comp (F.orderEmbOfFin h3).injective,fun i => ⟨hx.1 _,?_⟩⟩
    exact (fix _).mp (mem_filter.mp (F.orderEmbOfFin_mem h3 i)).2
  let m := X a - t a • n
  have hm : dot n m = 0 := by
    change n ⬝ᵥ (X a - t a • n) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hn', mul_one, sub_self]
  have hsq : dot m m = 1 - (t a)^2 := by
    change m ⬝ᵥ m = _
    unfold m
    rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hn', show X a ⬝ᵥ X a = 1 from hx.1 a, dotProduct_comm (X a) n]
    unfold t
    ring
  have hd : m ∈ mirrorDisk n := ⟨hm,by nlinarith⟩
  have hr : Real.sqrt (1 - dot m m) = t a := by
    rw [hsq, sub_sub_cancel, Real.sqrt_sq ha.le]
  let s : Vertex → Vertex :=
    ![F.orderEmbOfFin h3 0, F.orderEmbOfFin h3 1, F.orderEmbOfFin h3 2, a, π a]
  have he (i) : X (s i) = mirrorConfig u n m i := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change X a = m + Real.sqrt (1 - dot m m) • n
      rw [hr]
      exact (sub_add_cancel _ _).symm
    · change X (π a) = m - Real.sqrt (1 - dot m m) • n
      rw [hr, ← hπ, reflect]
      change X a - (2 * t a) • n = X a - t a • n - t a • n
      rw [sub_sub, two_mul, add_smul]
  have hv := (g14.energyFormula (fun _ => 0) u n m hu hd).1
  have hi : Function.Injective s := fun i j hij => hv.2 (by rw [← he, ← he, hij])
  let σ := Equiv.ofBijective s hi.bijective_of_finite
  refine Or.inr ⟨u,n,m,hu,hd,1,σ.symm,by simp,fun i => ?_⟩
  rw [Matrix.one_mulVec, ← he]
  exact congrArg X (σ.apply_symm_apply i).symm

lemma below {f : ℝ → ℝ} {X : Config} (hm : IsMirrorMinimizer f X)
    {a b : ℝ} (hd : DepthDomain a b) : energy f X ≤ energy f (depthConfig a b) :=
  hm.2.2 _ (valid hd) (Foundation.Attain.depth_mirror a b)

/-- Contact alone suffices for the geometric classification. -/
theorem mirror_of_contact {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}
    (hf : SeriesData f c) (hp : PositiveAtLeast 2 c) (hm : IsMirrorMinimizer f X)
    (hc : ContactBound X (3/10)) :
    ∃ a b, FamilyMinimizer f a b ∧ Congruent X (depthConfig a b) := by
  have hs := Foundation.f2.strictness _ _ hf hp
  have hx : InFamily X := by
    rcases split_mirror hm.1 hm.2.1 hc with h | ⟨u,n,m,hu,hd,he⟩
    · obtain ⟨a,ha,ha',he⟩ := g6_projected.minimizer f c X hf hp hm h hc
      exact ⟨a,a,⟨ha.le,le_rfl,ha'.le⟩,he⟩
    · have hcen : ClosedCentered u := by
        by_contra h
        exact g7.noExteriorMinimum f X u n m hs hm hc hu hd h he
      obtain ⟨a,b,hab,hl,heq⟩ := g5.comparison f X hs hm.1 ⟨u,n,m,hu,hcen,hd,he⟩
      exact ⟨a,b,hab,heq (le_antisymm hl (below hm hab))⟩
  obtain ⟨a,b,hab,h⟩ := hx
  refine ⟨a,b,⟨hab,fun x y hxy => ?_⟩,h⟩
  rw [← eval f hab, ← eval f hxy, ← Foundation.f1.congruentEnergy f _ _ h]
  exact below hm hxy

def MirrorContact : Prop :=
  ∀ {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}, SeriesData f c → PositiveAtLeast 2 c →
    Valid X → energy f X ≤ energy f tbp → ContactBound X (3/10)

lemma mirror (hc : MirrorContact) {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}
    (hf : SeriesData f c) (hp : PositiveAtLeast 2 c) (hm : IsMirrorMinimizer f X) :
    ∃ a b, FamilyMinimizer f a b ∧ Congruent X (depthConfig a b) := by
  have ht : DepthDomain 0 (1/2) := by unfold DepthDomain; norm_num
  exact mirror_of_contact hf hp hm (hc hf hp hm.1 (below hm ht))

/-- This is the only step that needs the stabilizer classification. -/
lemma to_mirror {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f)
    (hx : Valid X) (hs : HasOrthogonalSymmetry X) :
    ∃ Y, Valid Y ∧ MirrorSymmetric Y ∧ energy f Y ≤ energy f X ∧
      (energy f Y = energy f X → Congruent X Y) := by
  rcases g19.stabilizer X hx hs with h | h
  · exact ⟨X,hx,h,le_rfl,fun _ =>
      (Foundation.f7.congruent_iff _ _).mpr ⟨Equiv.refl _,fun _ _ => rfl⟩⟩
  · exact g19.halfTurn f X hf hx h

theorem symmetric (hcontact : MirrorContact) {f : ℝ → ℝ} {c : ℕ → ℝ} {X : Config}
    {a b : ℝ} (hf : SeriesData f c) (hp : PositiveAtLeast 2 c)
    (hx : Valid X) (hs : HasOrthogonalSymmetry X) (hm : FamilyMinimizer f a b) :
    depthEnergy f a b ≤ energy f X ∧
      (depthEnergy f a b = energy f X ↔
        ∃ x y, FamilyMinimizer f x y ∧ Congruent X (depthConfig x y)) := by
  obtain ⟨Y,hy,hmy,hxy,heq⟩ := to_mirror (Foundation.f2.strictness _ _ hf hp) hx hs
  obtain ⟨Z,hz⟩ := (Foundation.seriesMinima hf).1
  obtain ⟨u,v,huv,hcon⟩ := mirror hcontact hf hp hz
  have h₁ : depthEnergy f a b ≤ energy f Z := by
    rw [Foundation.f1.congruentEnergy f _ _ hcon, eval f huv.1]
    exact hm.2 _ _ huv.1
  have h₂ := hz.2.2 Y hy hmy
  have hlo := h₁.trans (h₂.trans hxy)
  refine ⟨hlo,?_,?_⟩
  · intro he
    have hmin : IsMirrorMinimizer f Y :=
      ⟨hy,hmy,fun W hw hmw => hxy.trans (he.ge.trans (h₁.trans (hz.2.2 W hw hmw)))⟩
    obtain ⟨x,y,hfamily,hc⟩ := mirror hcontact hf hp hmin
    exact ⟨x,y,hfamily,trans (heq (le_antisymm hxy (he.ge.trans (h₁.trans h₂)))) hc⟩
  · rintro ⟨x,y,h,hc⟩
    refine le_antisymm hlo ?_
    rw [Foundation.f1.congruentEnergy f _ _ hc, eval f h.1]
    exact h.2 _ _ hm.1

end MirrorClass

theorem g8_from_contact (hcontact : MirrorClass.MirrorContact) : SymmetricClassification where
  mirror _ _ _ hf hp hm := MirrorClass.mirror hcontact hf hp hm
  symmetric _ _ _ _ _ hf hp hx hs hm := MirrorClass.symmetric hcontact hf hp hx hs hm
  boundary _ _ _ _ hf hp hm := MirrorClass.boundary (Foundation.f2.strictness _ _ hf hp) hm


/-- No global low-moment theorem is needed for the symmetric class. -/
theorem g8 : SymmetricClassification := g8_from_contact LargeEdge.contact

end
end FivePointMonotone.Solutions.Geometry
