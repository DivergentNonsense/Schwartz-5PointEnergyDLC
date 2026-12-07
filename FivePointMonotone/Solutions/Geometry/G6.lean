import FivePointMonotone.Solutions.Foundation.F2
import FivePointMonotone.Solutions.Foundation.F7
import FivePointMonotone.TaskStatements.Geometry
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.LinearCombination

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry FivePointMonotone.Foundation Finset Equiv
open scoped Matrix

noncomputable section

/-! Order the vertices as P, U, V', V, U', where primes denote reflection
and U,V lie on the positive side. The proposed diagonals are UV' and VU'. -/

private lemma label {X : Config} (hx : Valid X) (hm : MirrorFixedCount X 1) :
    ∃ (σ : Perm Vertex) (n : Point), n ⬝ᵥ n = 1 ∧ n ⬝ᵥ X (σ 0) = 0 ∧
      0 < n ⬝ᵥ X (σ 1) ∧ 0 < n ⬝ᵥ X (σ 3) ∧
      X (σ 4) = reflect n (X (σ 1)) ∧ X (σ 2) = reflect n (X (σ 3)) := by
  obtain ⟨n,π,hn,h,hc⟩ := hm
  have hn' : n ⬝ᵥ n = 1 := hn
  let t := fun i => n ⬝ᵥ X i
  have opp (i) : t (π i) = -t i := by
    unfold t
    rw [← h,reflect,dotProduct_sub,dotProduct_smul,smul_eq_mul,hn']
    change _ - 2 * (n ⬝ᵥ X i) * 1 = _
    ring
  have zero (i) : π i = i ↔ t i = 0 := by
    constructor
    · intro hi
      have he := opp i
      rw [hi] at he
      linarith
    · intro hi
      apply hx.2
      rw [← h,reflect,show dot n (X i) = 0 from hi]
      simp
  have count (i) : (if π i = i then 1 else 0 : ℕ) +
      ((if 0 < t i then 1 else 0) + (if 0 < t (π i) then 1 else 0)) = 1 := by
    simp only [zero,opp]
    rcases lt_trichotomy (t i) 0 with hi | hi | hi
    · simp [hi,hi.ne,hi.not_gt]
    · simp [hi]
    · simp [hi,hi.ne',hi.not_gt]
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => count i)
  simp only [sum_add_distrib] at hs
  rw [Equiv.sum_comp π (fun i => if 0 < t i then (1:ℕ) else 0)] at hs
  simp only [← sum_filter, sum_const,smul_eq_mul,mul_one,hc,card_univ,Fintype.card_fin] at hs
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have h0 : t p = 0 := (zero p).mp (mem_filter.mp (by rw [hp]; simp :
    p ∈ univ.filter fun i => π i = i)).2
  have hc' : (univ.filter fun i => 0 < t i).card = 2 :=
    (show ∀ k : ℕ, 1 + (k+k) = 5 → k = 2 by omega) _ hs
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp hc'
  have hu : 0 < t u := (mem_filter.mp (by rw [he]; simp : u ∈ univ.filter fun i => 0 < t i)).2
  have hv : 0 < t v := (mem_filter.mp (by rw [he]; simp : v ∈ univ.filter fun i => 0 < t i)).2
  let y : Vertex → Vertex := ![p,u,π v,v,π u]
  have hi : Function.Injective y := by
    intro i j hij
    have ht := congrArg t hij
    fin_cases i <;> fin_cases j <;>
      simp [y,huv,huv.symm] at hij ⊢ <;>
      simp [y,opp,h0] at ht <;> linarith only [hu,hv,ht]
  exact ⟨Equiv.ofBijective y hi.bijective_of_finite,n,hn',h0,hu,hv,(h u).symm,(h v).symm⟩

/-- Entries are shifted by one, so all six quantities are nonnegative. -/
private structure Edges (X : Config) (p q d x y z : ℝ) : Prop where
  e01 : 1 + ip X 0 1 = p
  e04 : 1 + ip X 0 4 = p
  e02 : 1 + ip X 0 2 = q
  e03 : 1 + ip X 0 3 = q
  e12 : 1 + ip X 1 2 = d
  e34 : 1 + ip X 3 4 = d
  e14 : 1 + ip X 1 4 = x
  e23 : 1 + ip X 2 3 = y
  e13 : 1 + ip X 1 3 = z
  e24 : 1 + ip X 2 4 = z

private lemma Edges.sum {X : Config} {p q d x y z : ℝ} (h : Edges X p q d x y z) (k : ℕ) :
    moment k X = 2*p^k + 2*q^k + 2*d^k + x^k + y^k + 2*z^k := by
  have edges : pairs =
      {((0 : Fin 5),(1 : Fin 5)),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} :=
    by decide
  simp [moment,edges,h.e01,h.e02,h.e03,h.e04,h.e12,h.e13,h.e14,h.e23,h.e24,h.e34]
  ring

private lemma Edges.unique {X Y : Config} {p q d x y z : ℝ}
    (hX : OnSphere X) (hY : OnSphere Y) (h : Edges X p q d x y z)
    (g : Edges Y p q d x y z) (i j : Vertex) : ip X i j = ip Y i j := by
  have upper (a b : Vertex) (hab : a < b) : ip X a b = ip Y a b := by
    apply add_left_cancel (a := (1 : ℝ))
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
      simp [h.e01,h.e02,h.e03,h.e04,h.e12,h.e13,h.e14,h.e23,h.e24,h.e34,
        g.e01,g.e02,g.e03,g.e04,g.e12,g.e13,g.e14,g.e23,g.e24,g.e34]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact upper _ _ hij
  · exact (hX i).trans (hY i).symm
  · exact (dotProduct_comm _ _).trans ((upper _ _ hij).trans (dotProduct_comm _ _))

private lemma square_edges {a : ℝ} (ha : |a| < 1) :
    Edges (depthConfig a a) (1-a) (1-a) (2*a^2) (1+a^2) (1+a^2) (1+a^2) := by
  rw [abs_lt] at ha
  have hs := Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith [ha.1,ha.2])
  constructor <;> simp [ip,dot,depthConfig,Fin.sum_univ_succ] <;> nlinarith

private lemma bessel {P n : Point} (hp : P ⬝ᵥ P = 1) (hn : n ⬝ᵥ n = 1)
    (ho : n ⬝ᵥ P = 0) (v : Point) :
    (P ⬝ᵥ v)^2 + (n ⬝ᵥ v)^2 ≤ v ⬝ᵥ v := by
  let r := v - (P ⬝ᵥ v) • P - (n ⬝ᵥ v) • n
  have h : 0 ≤ r ⬝ᵥ r := sum_nonneg fun _ _ => mul_self_nonneg _
  unfold r at h
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hp,hn,ho,dotProduct_comm P n,dotProduct_comm v P,dotProduct_comm v n] at h
  linarith

private lemma entries {X : Config} (hx : OnSphere X) {n : Point}
    (hn : n ⬝ᵥ n = 1) (ho : n ⬝ᵥ X 0 = 0)
    (h4 : X 4 = reflect n (X 1)) (h2 : X 2 = reflect n (X 3)) :
    let p := 1 + ip X 0 1
    let q := 1 + ip X 0 3
    let u := n ⬝ᵥ X 1
    let v := n ⬝ᵥ X 3
    let z := 1 + ip X 1 3
    Edges X p q (z-2*u*v) (2-2*u^2) (2-2*v^2) z ∧
      (p+q-2)^2 + (u+v)^2 ≤ 2*z := by
  dsimp only
  have diag (i) : X i ⬝ᵥ X i = 1 := hx i
  have hr (i j) : X i ⬝ᵥ reflect n (X j) =
      ip X i j - 2 * (n ⬝ᵥ X i) * (n ⬝ᵥ X j) := by
    rw [reflect,dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm (X i) n]
    change _ - 2 * (n ⬝ᵥ X j) * _ = X i ⬝ᵥ X j - _
    ring
  have sym (i j) : ip X i j = ip X j i := dotProduct_comm _ _
  constructor
  · constructor
    · rfl
    · change 1 + X 0 ⬝ᵥ X 4 = _
      rw [h4,hr,ho]; ring
    · change 1 + X 0 ⬝ᵥ X 2 = _
      rw [h2,hr,ho]; ring
    · rfl
    · change 1 + X 1 ⬝ᵥ X 2 = _
      rw [h2,hr]; ring
    · change 1 + X 3 ⬝ᵥ X 4 = _
      rw [h4,hr,sym 3 1]; ring
    · change 1 + X 1 ⬝ᵥ X 4 = _
      rw [h4,hr,show ip X 1 1 = 1 from hx 1]; ring
    · change 1 + X 2 ⬝ᵥ X 3 = _
      rw [dotProduct_comm,h2,hr,show ip X 3 3 = 1 from hx 3]; ring
    · rfl
    · change 1 + X 2 ⬝ᵥ X 4 = _
      rw [h4,hr,show ip X 2 1 = X 1 ⬝ᵥ X 2 from dotProduct_comm _ _,h2,hr]
      rw [reflect,dotProduct_sub,dotProduct_smul,smul_eq_mul,hn]
      change 1 + (_ - 2 * (n ⬝ᵥ X 3 - 2 * (n ⬝ᵥ X 3) * 1) * _) = _
      ring
  · have h := bessel (diag 0) hn ho (X 1 + X 3)
    rw [dotProduct_add,dotProduct_add,add_dotProduct,dotProduct_add,dotProduct_add,
      diag,diag,dotProduct_comm (X 3) (X 1)] at h
    change (1 + X 0 ⬝ᵥ X 1 + (1 + X 0 ⬝ᵥ X 3) - 2)^2 + _ ≤ 2 * (1 + X 1 ⬝ᵥ X 3)
    linarith

/-- Multiply the tangent bound for degree k+1 by t. The spare square
k c^k (t-c)^2 turns it into the tangent bound in the variable t^2. -/
private lemma tangent (k : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    c^(k+1) + (k+1:ℝ)*c^k*(t-c) ≤ t^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    simp only [pow_succ] at ih ⊢
    linear_combination t * ih + (k+1:ℝ)*c^k * sq_nonneg (t-c)

private lemma square_tangent (k : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    (k+2:ℝ)*c^k*(t^2-c^2) ≤ 2*(t^(k+2)-c^(k+2)) := by
  have h := tangent k ht hc
  simp only [pow_succ] at h ⊢
  linear_combination 2*t * h + (k:ℝ)*c^k * sq_nonneg (t-c)

private def four (x y z : ℝ) (k : ℕ) := x^k + y^k + 2*z^k

/-- The geometric labelling, equality argument and energy comparison
are common to the two proofs. These are the three estimates that differ. -/
private structure Estimates : Prop where
  powers : ∀ k : ℕ, ∀ {t c : ℝ}, 0 ≤ t → 0 ≤ c →
    (k+2:ℝ)*c^k*(t^2-c^2) ≤ 2*(t^(k+2)-c^(k+2))
  base : ∀ {a u v d x y z : ℝ}, x = 2-2*u^2 → y = 2-2*v^2 → z = d+2*u*v →
    4*a^2 + (u-v)^2 ≤ 2*d → 1+a^2 < (u+v)^2 → a^2 < u*v →
    4*(1+a^2)^2 ≤ four x y z 2 ∧
      (four x y z 2 = 4*(1+a^2)^2 → x = 1+a^2 ∧ y = 1+a^2 ∧ z = 1+a^2)
  upper : ∀ {f : ℝ → ℝ} {c : ℕ → ℝ}, SeriesData f c → PositiveAtLeast 2 c →
    ∀ {a : ℝ}, |a| < 1 → (∀ b : ℝ, |b| < 1 → depthEnergy f a a ≤ depthEnergy f b b) → a < 1/2

private lemma lift_four (E : Estimates) {x y z c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 0 < c) (h : 4*c^2 ≤ four x y z 2) (k : ℕ) :
    4*c^(k+2) ≤ four x y z (k+2) ∧
      (four x y z (k+2) ≤ 4*c^(k+2) → four x y z 2 = 4*c^2) := by
  have hh : (k+2:ℝ)*c^k*(four x y z 2 - 4*c^2) ≤
      2*(four x y z (k+2) - 4*c^(k+2)) := by
    unfold four
    linear_combination E.powers k hx hc.le + E.powers k hy hc.le +
      2 * E.powers k hz hc.le
  have hp : 0 < (k+2:ℝ)*c^k := by positivity
  constructor
  · linarith only [hh,mul_nonneg hp.le (sub_nonneg.mpr h)]
  · intro he
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (by linarith only [hh,he]) hp)) h

/-- A certificate for the sides of the base. Their *mean* may be too small.
The difference of the two mirror edges pays for that deficit. -/
private lemma sides {a u v d x y z : ℝ}
    (hx : x = 2-2*u^2) (hy : y = 2-2*v^2) (hz : z = d+2*u*v)
    (hd : 4*a^2 + (u-v)^2 ≤ 2*d) (hs : 1+a^2 < (u+v)^2) :
    4*(1+a^2)^2 ≤ four x y z 2 ∧
      (four x y z 2 = 4*(1+a^2)^2 → x = 1+a^2 ∧ y = 1+a^2 ∧ z = 1+a^2) := by
  let w := 1+a^2
  have hw : 0 < w := by unfold w; positivity
  have h : 0 < (u+v)^2-w := sub_pos.mpr hs
  have cert : four x y z 2 - 4*w^2 =
      2*((x+y)/2-w)^2 + 2*(z-w)^2 + 2*(u-v)^2*((u+v)^2-w) +
      2*w*(2*d-4*a^2-(u-v)^2) := by
    rw [four,hx,hy,hz]
    unfold w
    ring
  have ht := mul_nonneg hw.le (sub_nonneg.mpr hd)
  have he : 0 ≤ w*(2*d-4*a^2-(u-v)^2) := by linarith
  have hm := mul_nonneg (sq_nonneg (u-v)) h.le
  constructor
  · change 4*w^2 ≤ _
    linarith only [cert,he,hm,sq_nonneg ((x+y)/2-w),sq_nonneg (z-w)]
  · intro eq
    change _ = 4*w^2 at eq
    have hdv : u = v := by
      by_contra hn
      have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) h
      linarith only [cert,eq,he,hp,sq_nonneg ((x+y)/2-w),sq_nonneg (z-w)]
    have hxy : x = y := by rw [hx,hy,hdv]
    have sm : ((x+y)/2-w)^2 + (z-w)^2 = 0 := by
      linarith only [cert,eq,he,hm,sq_nonneg ((x+y)/2-w),sq_nonneg (z-w)]
    obtain ⟨h1,h2⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp sm
    have hxw := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    exact ⟨by change x = w; linarith,by change y = w; linarith,sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩

/-- Second proof of the integer inequality, by a recurrence for its slack. -/
private lemma power_recurrence (k : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    (k+2:ℝ)*c^k*(t^2-c^2) ≤ 2*(t^(k+2)-c^(k+2)) := by
  have same (n : ℕ) : 0 ≤ (t-c)*(t^n-c^n) := by
    rcases le_total t c with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (pow_le_pow_left₀ ht h n))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hc h n))
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := same (k+2)
    have h2 := same (k+1)
    push_cast
    simp only [pow_succ] at h1 h2 ih ⊢
    linear_combination c * ih + h1 + t * h2

/-- Project U+V onto the plane of the pole and the normal before squaring.
The projected excess has just two terms, measuring the radius and height defects. -/
private lemma projected_sides {a u v d x y z : ℝ}
    (hx : x = 2-2*u^2) (hy : y = 2-2*v^2) (hz : z = d+2*u*v)
    (hd : 4*a^2 + (u-v)^2 ≤ 2*d) (hp : a^2 < u*v) :
    4*(1+a^2)^2 ≤ four x y z 2 ∧
      (four x y z 2 = 4*(1+a^2)^2 → x = 1+a^2 ∧ y = 1+a^2 ∧ z = 1+a^2) := by
  let z₀ := 2*a^2+(u+v)^2/2
  let B := (u-v)^2/2 + 4*(u*v-a^2)
  have hB : 0 < B := by unfold B; linarith only [hp,sq_nonneg (u-v)]
  have h0 : 0 ≤ z₀ := by unfold z₀; positivity
  have hle : z₀ ≤ z := by unfold z₀; linarith only [hz,hd]
  have ht := pow_le_pow_left₀ h0 hle 2
  have cert : four x y z 2 - 4*(1+a^2)^2 =
      4*(u^2+v^2+a^2-1)^2 + (u-v)^2*B + 2*(z^2-z₀^2) := by
    rw [four,hx,hy]
    unfold B z₀
    ring
  have h1 := sq_nonneg (u^2+v^2+a^2-1)
  have h2 := mul_nonneg (sq_nonneg (u-v)) hB.le
  constructor
  · linarith only [cert,h1,h2,ht]
  · intro he
    have huv : u = v := by
      by_contra hn
      have h := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hB
      linarith only [cert,h1,h,ht,he]
    have hl : u^2+v^2+a^2-1 = 0 :=
      sq_eq_zero_iff.mp (by linarith only [cert,h1,h2,ht,he])
    have hez : z = z₀ := le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) h0 (by linarith only [cert,h1,h2,he])) hle
    rw [hx,hy,hez]
    unfold z₀
    rw [huv] at hl ⊢
    exact ⟨by linarith,by linarith,by linarith⟩

private lemma compare_edges (E : Estimates) {X : Config} {p q d x y z u v a : ℝ}
    (hx : Valid X) (h : Edges X p q d x y z) (hc : ContactBound X (3/10))
    (hu : 0 < u) (hv : 0 < v) (ha : p+q = 2*(1-a))
    (ex : x = 2-2*u^2) (ey : y = 2-2*v^2) (ez : z = d+2*u*v)
    (proj : 4*a^2 + (u+v)^2 ≤ 2*z) :
    |a| < 1 ∧ (∀ n, moment n (depthConfig a a) ≤ moment n X) ∧
      (∀ n : ℕ, 2 ≤ n → moment n X ≤ moment n (depthConfig a a) →
        ∀ i j, ip X i j = ip (depthConfig a a) i j) := by
  have bound (i j : Vertex) (ne : i ≠ j) {b : ℝ} (hb : 1 + ip X i j = b) :
      0 ≤ b ∧ b < 13/10 := by
    have hl := (Foundation.f1.bounds X hx i j ne).1
    have hr := hc i j ne
    constructor <;> linarith
  have hp := (bound 0 1 (by decide) h.e01).1
  have hq := (bound 0 3 (by decide) h.e03).1
  obtain ⟨hx0,hx1⟩ := bound 1 4 (by decide) h.e14
  obtain ⟨hy0,hy1⟩ := bound 2 3 (by decide) h.e23
  obtain ⟨hz0,hz1⟩ := bound 1 3 (by decide) h.e13
  have hsum : 7/5 < (u+v)^2 := by
    rcases le_total u v with huv | huv
    · nlinarith only [ex,hx1,mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v+3*u by linarith)]
    · nlinarith only [ey,hy1,mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ u+3*v by linarith)]
  have hsq : a^2 < 3/10 := by linarith only [proj,hsum,hz1]
  have hvalid : |a| < 1 := by rw [abs_lt]; constructor <;> nlinarith only [hsq]
  have hdiag : 4*a^2 + (u-v)^2 ≤ 2*d := by linarith only [proj,ez]
  have hd : 2*a^2 ≤ d := by linarith only [hdiag,sq_nonneg (u-v)]
  have hw : 1+a^2 < (u+v)^2 := by linarith only [hsq,hsum]
  have hpv : a^2 < u*v := by
    rcases le_total u v with huv | huv
    · linarith only [ex,hx1,hsq,mul_le_mul_of_nonneg_left huv hu.le]
    · linarith only [ey,hy1,hsq,mul_le_mul_of_nonneg_right huv hv.le]
  have base := E.base ex ey ez hdiag hw hpv
  have top : four p p q 2 = 4*(1-a)^2 + (p-q)^2 := by
    unfold four
    linear_combination (p+q+2*(1-a))*ha
  have hpole := lift_four E hp hp hq (sub_pos.mpr (abs_lt.mp hvalid).2)
    (by rw [top]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hside := lift_four E hx0 hy0 hz0 (by positivity) base.1
  have hs := square_edges hvalid
  have all (k : ℕ) : moment (k+2) (depthConfig a a) ≤ moment (k+2) X ∧
      (moment (k+2) X ≤ moment (k+2) (depthConfig a a) →
        ∀ i j, ip X i j = ip (depthConfig a a) i j) := by
    obtain ⟨ht,het⟩ := hpole k
    obtain ⟨hb,heb⟩ := hside k
    have hd' := pow_le_pow_left₀ (by positivity : 0 ≤ 2*a^2) hd (k+2)
    rw [h.sum,hs.sum]
    unfold four at ht hb het heb
    constructor
    · linarith only [ht,hb,hd']
    · intro eq
      have ep := het (by linarith only [eq,hb,hd'])
      have eb := heb (by linarith only [eq,ht,hd'])
      have ed : d = 2*a^2 := by
        refine le_antisymm (le_of_pow_le_pow_left₀ (by omega : k+2 ≠ 0) (by positivity) ?_) hd
        linarith only [eq,ht,hb]
      have he : p = q := by
        apply sub_eq_zero.mp
        apply sq_eq_zero_iff.mp
        unfold four at top
        linarith only [ep,top]
      obtain ⟨e1,e2,e3⟩ := base.2 eb
      apply Edges.unique hx.1 (Foundation.f1.depthValid a a hvalid hvalid).1 _ hs
      rw [he,ed,e1,e2,e3,show q = 1-a by linarith only [he,ha]] at h
      exact h
  refine ⟨hvalid,?_,?_⟩
  · rintro (_|_|k)
    · simp [moment]
    · change moment 1 (depthConfig a a) ≤ moment 1 X
      rw [h.sum,hs.sum]
      simp only [pow_one]
      linarith only [ha,ex,ey,ez,hdiag]
    · exact (all k).1
  · intro k hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (all m).2

private lemma moment_compare (E : Estimates) (X : Config) (hx : Valid X) (hm : MirrorFixedCount X 1)
    (hc : ContactBound X (3/10)) :
    ∃ a : ℝ, |a| < 1 ∧ (∀ n, moment n (depthConfig a a) ≤ moment n X) ∧
      (¬ Congruent X (depthConfig a a) →
        ∀ n : ℕ, 2 ≤ n → moment n (depthConfig a a) < moment n X) := by
  obtain ⟨σ,n,hn,ho,hu,hv,h4,h2⟩ := label hx hm
  let Y := fun i => X (σ i)
  have hy : Valid Y := ⟨fun _ => hx.1 _,hx.2.comp σ.injective⟩
  have hc' : ContactBound Y (3/10) := fun i j ne => hc _ _ (σ.injective.ne ne)
  let a := - (ip Y 0 1 + ip Y 0 3) / 2
  obtain ⟨h,hproj⟩ := entries hy.1 hn ho h4 h2
  obtain ⟨ha,hall,he⟩ := compare_edges (a := a) E hy h hc' hu hv
    (by unfold a; ring) rfl rfl (by ring) (by unfold a; linarith only [hproj])
  have hcon : Congruent Y X := (Foundation.f7.congruent_iff Y X).mpr ⟨σ,fun _ _ => rfl⟩
  have eq (k : ℕ) : moment k Y = moment k X :=
    Foundation.f1.congruentEnergy (fun t => (1+t)^k) Y X hcon
  refine ⟨a,ha,fun k => (hall k).trans_eq (eq k),fun hne k hk => ?_⟩
  rw [← eq]
  by_contra! hle
  apply hne
  refine (Foundation.f7.congruent_iff _ _).mpr ⟨σ.symm,fun i j => ?_⟩
  rw [← he k hk hle]
  simp only [ip,Y,Equiv.apply_symm_apply]

/-! Secants suffice for both depth endpoints. In particular no derivative
at the antipodal edge, or even on the open interval, is needed here. -/

private lemma secant {f : ℝ → ℝ} (hf : StrictMonoOn f physicalInterval)
    (hconv : ConvexOn ℝ physicalInterval f) {x y : ℝ}
    (hx : x ∈ physicalInterval) (hy : y ∈ physicalInterval) (hxy : x < y) :
    ∃ m : ℝ, 0 < m ∧ f y = f x + (y-x)*m ∧
      ∀ z, x ≤ z → z ≤ y → f z ≤ f x + (z-x)*m := by
  let m := (f y - f x) / (y-x)
  have hd := sub_pos.mpr hxy
  have he : f y = f x + (y-x)*m := by
    unfold m
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  refine ⟨m,div_pos (sub_pos.mpr (hf hx hy hxy)) hd,he,fun z hl hr => ?_⟩
  let b := (z-x)/(y-x)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hb' : b ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h := hconv.2 hx hy (sub_nonneg.mpr hb') hb (by ring)
  simp only [smul_eq_mul] at h
  have hz : b*(y-x) = z-x := div_mul_cancel₀ _ hd.ne'
  rw [show (1-b)*x+b*y = z by linarith only [hz],he] at h
  linarith only [h,congrArg (· * m) hz]

private lemma small_step {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ t*m < r := by
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2) (div_pos hr hm))
  exact ⟨t,ht,(lt_min_iff.mp ht').1,(lt_div_iff₀ hm).mp (lt_min_iff.mp ht').2⟩

private lemma square_pos {f : ℝ → ℝ} (hf : StrictMonoOn f physicalInterval)
    (hconv : ConvexOn ℝ physicalInterval f) {a : ℝ} (ha : |a| < 1)
    (hmin : ∀ b : ℝ, |b| < 1 → depthEnergy f a a ≤ depthEnergy f b b) :
    0 < a := by
  have h := abs_lt.mp ha
  have ha' : -a ∈ physicalInterval := ⟨by linarith [h.2],by linarith [h.1]⟩
  have h0 : (-1:ℝ) ∈ physicalInterval := ⟨le_rfl,by norm_num⟩
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · have hne := hf (show a ∈ physicalInterval from ⟨h.1.le,h.2⟩) ha' (by linarith)
    have hc := hmin (-a) (by rwa [abs_neg])
    simp only [depthEnergy,neg_neg,neg_mul_neg,neg_sq] at hc
    linarith
  · have hz : (0:ℝ) ∈ physicalInterval := ⟨by norm_num,by norm_num⟩
    obtain ⟨m,hm,em,sm⟩ := secant hf hconv h0 hz (by norm_num)
    obtain ⟨n,hn,_,sn⟩ := secant hf hconv hz
      (show (1/2:ℝ) ∈ physicalInterval from ⟨by norm_num,by norm_num⟩) (by norm_num)
    obtain ⟨t,ht,ht',htm⟩ := small_step (add_pos hm hn) hm
    have hc := hmin t (by rw [abs_of_pos ht]; linarith)
    norm_num [depthEnergy,← sq] at hc
    have h1 := sm (-t) (by linarith) (by linarith)
    have h2 := sn (t^2) (sq_nonneg _) (by nlinarith)
    have h3 := sm (2*t^2-1) (by nlinarith) (by nlinarith)
    exfalso
    linarith only [hc,em,h1,h2,h3,mul_lt_mul_of_pos_left htm ht]
  · exact hp

private lemma secant_upper {f : ℝ → ℝ} (hf : StrictMonoOn f physicalInterval)
    (hconv : ConvexOn ℝ physicalInterval f) {a : ℝ} (ha : |a| < 1)
    (hmin : ∀ b : ℝ, |b| < 1 → depthEnergy f a a ≤ depthEnergy f b b) :
    a < 1/2 := by
  have h := abs_lt.mp ha
  have ha' : -a ∈ physicalInterval := ⟨by linarith [h.2],by linarith [h.1]⟩
  have h0 : (-1:ℝ) ∈ physicalInterval := ⟨le_rfl,by norm_num⟩
  by_contra! hhalf
  have hs : a^2 < 1 := by nlinarith [h.2]
  obtain ⟨m,hm,em,sm⟩ := secant hf hconv ha'
    (show a^2 ∈ physicalInterval from ⟨by nlinarith,hs⟩) (by nlinarith)
  obtain ⟨n,hn,en,sn⟩ := secant hf hconv h0
    (show 2*a^2-1 ∈ physicalInterval from ⟨by nlinarith,by linarith⟩) (by nlinarith)
  obtain ⟨t,ht,ht',htm⟩ := small_step hm (half_pos hn)
  have hc := hmin (a-t) (by rw [abs_lt]; constructor <;> linarith [h.2])
  simp only [depthEnergy,← sq] at hc
  have h1 := sm (-(a-t)) (by linarith) (by nlinarith)
  have h2 := sm ((a-t)^2) (by nlinarith) (by nlinarith)
  have h3 := sn (2*(a-t)^2-1) (by nlinarith) (by nlinarith)
  have h4 := mul_nonneg (show 0 ≤ 2*a-1 by linarith) (mul_pos ht hm).le
  have h5 := mul_nonneg (show 0 ≤ 2*a-t-1/2 by linarith) (mul_pos ht hn).le
  linarith only [hc,em,en,h1,h2,h3,h4,h5,mul_lt_mul_of_pos_left htm ht]

private lemma pyramid_mirror (a : ℝ) : MirrorSymmetric (depthConfig a a) := by
  refine ⟨![1,0,0],Equiv.swap 1 2,by norm_num [dot,Fin.sum_univ_succ],?_⟩
  intro i
  funext k
  fin_cases i <;> fin_cases k <;>
    norm_num [reflect,depthConfig,dot,Fin.sum_univ_succ,Equiv.swap_apply_def] <;> ring

/-- A fixed competitor, uniform in both the exponent and the original depth.
From degree three on, the four large sides alone pay for all ten trial edges. -/
theorem quarter_strict {a : ℝ} (ha : |a| < 1) (hh : 1/2 ≤ a) (n : ℕ) (hn : 0 < n) :
    moment n (depthConfig (1/4) (1/4)) < moment n (depthConfig a a) := by
  rw [(square_edges (by norm_num : |(1/4:ℝ)| < 1)).sum,(square_edges ha).sum]
  have hs : 1/4 ≤ a^2 := by nlinarith
  have he : 0 < 1-a := sub_pos.mpr (abs_lt.mp ha).2
  match n with
  | 0 => omega
  | 1 => norm_num; nlinarith
  | 2 =>
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hs 2
    norm_num
    linarith only [hs,h4,sq_nonneg (2*a-1)]
  | k+3 =>
    have bound (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 5/4) :
        t^(k+3) ≤ (5/4)^k * t^3 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 ht k) (by positivity)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/4) (by linarith : 5/4 ≤ 1+a^2) (k+3)
    rw [pow_add] at h
    have hp : 0 < (5/4:ℝ)^k := by positivity
    linarith only [h,hp,pow_nonneg he.le (k+3),pow_nonneg (by positivity : 0 ≤ 2*a^2) (k+3),
      bound (1-1/4) (by norm_num) (by norm_num),
      bound (2*(1/4)^2) (by norm_num) (by norm_num),
      bound (1+(1/4)^2) (by norm_num) (by norm_num)]

private lemma quarter_upper {f : ℝ → ℝ} {c : ℕ → ℝ} (hf : SeriesData f c)
    (hp : PositiveAtLeast 2 c) {a : ℝ} (ha : |a| < 1)
    (hmin : ∀ b : ℝ, |b| < 1 → depthEnergy f a a ≤ depthEnergy f b b) : a < 1/2 := by
  by_contra! hh
  have hq : |(1/4:ℝ)| < 1 := by norm_num
  have he := hmin _ hq
  rw [← Foundation.f1.depthEnergy_eq f a a ha.le ha.le,
    ← Foundation.f1.depthEnergy_eq f _ _ hq.le hq.le] at he
  obtain ⟨k,hk,hc⟩ := hp
  apply he.not_gt
  refine Foundation.f2.energyStrict f c _ _ hf (Foundation.f1.depthValid _ _ ha ha)
    (Foundation.f1.depthValid _ _ hq hq) ?_ ⟨k,hc,quarter_strict ha hh k (by omega)⟩
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [moment]
  · exact (quarter_strict ha hh j hj).le

private lemma reduce_square (E : Estimates) : OneFixedReduction where
  momentCompare := moment_compare E
  minimizer := by
    intro f c X hf hp hmin hm hc
    obtain ⟨a,ha,hall,hstrict⟩ := moment_compare E X hmin.1 hm hc
    have lower (b : ℝ) (hb : |b| < 1) : energy f X ≤ energy f (depthConfig b b) :=
      hmin.2.2 _ (Foundation.f1.depthValid b b hb hb) (pyramid_mirror b)
    have hcon : Congruent X (depthConfig a a) := by
      by_contra hne
      obtain ⟨k,hk,hck⟩ := hp
      exact (lower a ha).not_gt (Foundation.f2.energyStrict f c X _ hf hmin.1
        (Foundation.f1.depthValid a a ha ha) hall ⟨k,hck,hstrict hne k hk⟩)
    have h := Foundation.f2.strictness f c hf hp
    have hbest (b : ℝ) (hb : |b| < 1) : depthEnergy f a a ≤ depthEnergy f b b := by
      rw [← Foundation.f1.depthEnergy_eq f a a ha.le ha.le,
        ← Foundation.f1.depthEnergy_eq f b b hb.le hb.le,← Foundation.f1.congruentEnergy f _ _ hcon]
      exact lower b hb
    have hl := square_pos h.2.2.1 h.2.2.2.1.convexOn ha hbest
    exact ⟨a,hl,E.upper hf hp ha hbest,hcon⟩

/-- Keep the actual four sides, lift by the tangent bound and use secants at both ends. -/
theorem g6 : OneFixedReduction := reduce_square {
  powers := square_tangent
  base := fun hx hy hz hd hs _ => sides hx hy hz hd hs
  upper := fun hf hp => by
    have h := Foundation.f2.strictness _ _ hf hp
    intro a ha hbest
    exact secant_upper h.2.2.1 h.2.2.2.1.convexOn ha hbest
}

/-- First project the same-side pair, use the slack recurrence, and compare to depth 1/4. -/
theorem g6_projected : OneFixedReduction := reduce_square {
  powers := power_recurrence
  base := fun hx hy hz hd _ hp => projected_sides hx hy hz hd hp
  upper := quarter_upper
}

end
end FivePointMonotone.Solutions.Geometry
