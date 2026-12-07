import FivePointMonotone.TaskStatements.Riesz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone.Riesz Real

namespace Certify

/-! Arithmetic of short polynomials on |t| ≤ 1. Coefficients and absolute
errors are integers, in units of 2^(-72). A failed domain test propagates
to the final comparison. No real arithmetic is evaluated by the kernel. -/

def S : ℤ := 4722366482869645213696

def plus : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x+y) :: plus xs ys

def prod : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => plus (ys.map (x * ·)) (0 :: prod xs ys)

def mass : List ℤ → ℤ
  | [] => 0
  | x :: xs => |x| + mass xs

structure J where
  c : List ℤ
  r : ℤ
  ok : Bool := true
  deriving Repr

namespace J

def lit (n : ℤ) : J := ⟨[n*S],0,true⟩
def neg (a : J) : J := ⟨a.c.map (-·),a.r,a.ok⟩
def add (a b : J) : J := ⟨plus a.c b.c,a.r+b.r,a.ok && b.ok⟩

def upper (a : J) := mass a.c+a.r
def lower (a : J) := a.c.headD 0 - (mass a.c.tail+a.r)

def mul (a b : J) : J :=
  let p := prod a.c b.c
  let keep := p.take 8
  let err := mass (p.drop 8) + a.upper*b.r + a.r*mass b.c
  ⟨keep.map (· / S), err / S + keep.length + 1, a.ok && b.ok⟩

instance (n : ℕ) : OfNat J n := ⟨lit n⟩
instance : Neg J := ⟨neg⟩
instance : Add J := ⟨add⟩
instance : Sub J := ⟨fun a b => a + -b⟩
instance : Mul J := ⟨mul⟩

/-- An untrusted reciprocal predictor. Three Newton steps double the
number of matched Taylor coefficients from one to eight. Only the
residual of the final candidate is used in the proof. -/
def predict (a : J) : J :=
  let step := fun z : J => z * (2 - a*z)
  let z : J := ⟨[S*S / a.c.headD 0],0,true⟩
  ⟨(step (step (step z))).c,0,true⟩

def inv (a : J) : J :=
  let z := predict a
  ⟨z.c,(1-a*z).upper*S / a.lower + 1,a.ok && decide (0 < a.lower)⟩

instance : Inv J := ⟨inv⟩
instance : Div J := ⟨fun a b => a*b⁻¹⟩

def grow (a : J) (e : ℤ) (test : Bool) : J := ⟨a.c,a.r+e,a.ok && test⟩

def pos (a : J) : Bool := a.ok && decide (0 < a.lower)

end J

noncomputable section

def value (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | x :: xs => x + t * value t xs

lemma spos : (0:ℝ) < S := by norm_num [S]

lemma roundUp {x y : ℤ} (hy : 0 < y) :
    (x:ℝ) ≤ (↑(x / y) + 1 : ℝ) * y := by
  exact_mod_cast (Int.lt_ediv_add_one_mul_self x hy).le

variable {t : ℝ}

lemma value_bound (ht : |t| ≤ 1) (xs : List ℤ) : |value t xs| ≤ mass xs := by
  induction xs with
  | nil => simp [value,mass]
  | cons a as ih =>
    rw [value,mass,Int.cast_add,Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) ht).trans ih)

lemma val_plus (t : ℝ) (xs ys : List ℤ) :
    value t (plus xs ys) = value t xs + value t ys := by
  induction xs generalizing ys with
  | nil => simp [plus,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,value]
    | cons y ys => rw [plus,value,ih,value,value,Int.cast_add]; ring

lemma val_prod (t : ℝ) (xs ys : List ℤ) :
    value t (prod xs ys) = value t xs * value t ys := by
  have h (x : ℤ) : value t (ys.map (x * ·)) = x * value t ys := by
    induction ys with
    | nil => simp [value]
    | cons y ys ih => rw [List.map_cons,value,ih,value,Int.cast_mul]; ring
  induction xs with
  | nil => simp [prod,value]
  | cons x xs ih => rw [prod,val_plus,h,value,ih,value]; push_cast; ring

lemma truncate (ht : |t| ≤ 1) (xs : List ℤ) (n : ℕ) :
    |value t xs - value t (xs.take n)| ≤ mass (xs.drop n) := by
  induction n generalizing xs with
  | zero => simpa [value] using value_bound ht xs
  | succ n ih =>
    cases xs with
    | nil => simp [value,mass]
    | cons x xs =>
      rw [List.take_succ_cons,List.drop_succ_cons,value,value,add_sub_add_left_eq_sub,
        ← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (ih xs)

lemma rounding (ht : |t| ≤ 1) (xs : List ℤ) :
    |value t xs - S * value t (xs.map (· / S))| ≤ xs.length * (S:ℝ) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have h : |(x:ℝ) - S * ↑(x/S)| ≤ S := by
      have hs : 0 < S := by decide
      have hu := roundUp (x := x) hs
      have hd : (S:ℝ) * ↑(x/S) ≤ x := by exact_mod_cast Int.mul_ediv_self_le (x := x) hs.ne'
      rw [abs_of_nonneg (sub_nonneg.mpr hd)]
      linarith
    rw [List.map_cons,List.length_cons,value,value,show ((x:ℝ) + t*value t xs) -
        S*(↑(x/S) + t*value t (xs.map (· / S))) =
        (x - S*(↑(x/S):ℝ)) + t*(value t xs - S*value t (xs.map (· / S))) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    push_cast
    linarith only [h,(mul_le_of_le_one_left (abs_nonneg _) ht).trans ih]

end

def Encl (t : ℝ) (a : J) (x : ℝ) : Prop :=
  a.ok = true → |S*x - value t a.c| ≤ a.r

namespace Encl

variable {t x y : ℝ} {a b : J}

lemma lit (t : ℝ) (n : ℤ) : Encl t (J.lit n) n := by
  intro _
  simp [J.lit,value,mul_comm]

lemma num (t : ℝ) (n : ℕ) : Encl t (J.lit n) n := by simpa using lit t n

lemma neg (ha : Encl t a x) : Encl t (-a) (-x) := by
  have h (xs : List ℤ) : value t (xs.map (-·)) = -value t xs := by
    induction xs with
    | nil => simp [value]
    | cons z zs ih => rw [List.map_cons,value,ih,value,Int.cast_neg]; ring
  intro ho
  change |S*(-x) - value t (a.c.map (-·))| ≤ a.r
  rw [h,mul_neg,neg_sub_neg,abs_sub_comm]
  exact ha ho

lemma add (ha : Encl t a x) (hb : Encl t b y) : Encl t (a+b) (x+y) := by
  intro ho
  obtain ⟨ha',hb'⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ho)
  change |S*(x+y)-value t (plus a.c b.c)| ≤ (↑(a.r+b.r) : ℝ)
  rw [val_plus,Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (ha ha') (hb hb'))

lemma sub (ha : Encl t a x) (hb : Encl t b y) : Encl t (a-b) (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma abs_le (ha : Encl t a x) (ht : |t| ≤ 1) (ho : a.ok = true) :
    |S*x| ≤ a.upper := by
  unfold J.upper
  rw [Int.cast_add,add_comm]
  have h := (abs_add_le (S*x-value t a.c) (value t a.c)).trans
    (add_le_add (ha ho) (value_bound ht _))
  simpa using h

lemma lower (ha : Encl t a x) (ht : |t| ≤ 1) (ho : a.ok = true) :
    (a.lower : ℝ) ≤ S*x := by
  have hv : value t a.c = (a.c.headD 0 : ℤ) + t*value t a.c.tail := by
    cases a.c <;> simp [value]
  have h := (mul_le_of_le_one_left (abs_nonneg (value t a.c.tail)) ht).trans
    (value_bound ht _)
  rw [← abs_mul] at h
  unfold J.lower
  push_cast
  linarith only [hv,(_root_.abs_le.mp h).1,(_root_.abs_le.mp (ha ho)).1]

lemma positive (ha : Encl t a x) (ht : |t| ≤ 1) (ho : a.pos = true) : 0 < x := by
  obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp ho
  have hl : 0 < (a.lower:ℝ) := by exact_mod_cast of_decide_eq_true h'
  exact pos_of_mul_pos_right (hl.trans_le (ha.lower ht h)) spos.le

end Encl

namespace Encl

variable {t x y : ℝ} {a b : J}

lemma mul (ha : Encl t a x) (hb : Encl t b y) (ht : |t| ≤ 1) :
    Encl t (a*b) (x*y) := by
  intro ho
  obtain ⟨ha',hb'⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ho)
  let p := prod a.c b.c
  let k := p.take 8
  let e := mass (p.drop 8) + a.upper*b.r + a.r*mass b.c
  have hv : value t p = value t a.c * value t b.c := val_prod _ _ _
  have h₁ : |(S*x)*(S*y-value t b.c)| ≤ (a.upper:ℝ)*b.r := by
    rw [abs_mul]
    exact mul_le_mul (ha.abs_le ht ha') (hb hb') (abs_nonneg _) ((abs_nonneg _).trans (ha.abs_le ht ha'))
  have h₂ : |(S*x-value t a.c)*value t b.c| ≤ (a.r:ℝ)*mass b.c := by
    rw [abs_mul]
    exact mul_le_mul (ha ha') (value_bound ht _) (abs_nonneg _) ((abs_nonneg _).trans (ha ha'))
  have h₃ : |value t p - value t k| ≤ (mass (p.drop 8):ℝ) := truncate ht _ _
  have h₄ := rounding ht k
  have h₅ : (e:ℝ) ≤ (↑(e/S) + 1 : ℝ) * S := roundUp (by decide)
  unfold e at h₅
  rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul] at h₅
  change |S*(x*y) - value t (k.map (· / S))| ≤ (↑(e/S + (k.length:ℤ) + 1) : ℝ)
  rw [Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_one]
  apply le_of_mul_le_mul_left _ spos
  rw [show (S:ℝ)*|S*(x*y)-value t (k.map (· / S))| =
    |(S:ℝ)*(S*(x*y)-value t (k.map (· / S)))| by rw [abs_mul,abs_of_pos spos]]
  rw [show (S:ℝ)*(S*(x*y) - value t (k.map (· / S))) =
    ((S*x)*(S*y-value t b.c) + (S*x-value t a.c)*value t b.c) +
      (value t p-value t k) + (value t k-S*value t (k.map (· / S))) by rw [hv]; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans
  dsimp only [e]
  linarith only [h₅]

end Encl

namespace Encl

variable {t x y : ℝ} {a b : J}

lemma inv (ha : Encl t a x) (ht : |t| ≤ 1) : Encl t a⁻¹ x⁻¹ := by
  intro ho
  have hp : a.pos = true := ho
  have hx := ha.positive ht hp
  obtain ⟨ho',hl⟩ := Bool.and_eq_true_iff.mp (show (a.ok && decide (0 < a.lower)) = true from ho)
  have hl' : 0 < a.lower := of_decide_eq_true hl
  have hl₀ : (0:ℝ) < a.lower := by exact_mod_cast hl'
  let z := a.predict
  let u := value t z.c / S
  have hz : Encl t z u := by
    intro _
    change |(S:ℝ) * (value t z.c / S) - value t z.c| ≤ ((0:ℤ):ℝ)
    rw [mul_div_cancel₀ _ spos.ne',sub_self,abs_zero,Int.cast_zero]
  have h₁ : Encl t 1 1 := by change Encl t (J.lit 1) 1; simpa using lit t 1
  have hr := (h₁.sub (ha.mul hz ht)).abs_le ht (by
    change (true && (a.ok && true)) = true
    simp [ho'])
  have he := roundUp (x := (1-a*z).upper*S) hl'
  rw [Int.cast_mul] at he
  change |(S:ℝ)*x⁻¹ - value t z.c| ≤ (↑((1-a*z).upper*S/a.lower+1):ℝ)
  rw [Int.cast_add,Int.cast_one]
  apply le_of_mul_le_mul_right _ hl₀
  apply (mul_le_mul_of_nonneg_left (ha.lower ht ho') (abs_nonneg _)).trans
  rw [show |(S:ℝ)*x⁻¹ - value t z.c| *(S*x) = |S*(1-x*u)| *S by
    rw [← abs_of_pos (mul_pos spos hx),← abs_mul,
      show ((S:ℝ)*x⁻¹-value t z.c)*(S*x) = S*(1-x*u)*S by
        unfold u; have hs := spos; field_simp,abs_mul (S*(1-x*u)),abs_of_pos spos]]
  exact (mul_le_mul_of_nonneg_right hr spos.le).trans he

lemma div (ha : Encl t a x) (hb : Encl t b y) (ht : |t| ≤ 1) :
    Encl t (a/b) (x/y) := by
  rw [div_eq_mul_inv]
  exact ha.mul (hb.inv ht) ht

lemma grow (ha : Encl t a x) {e : ℤ} {test : Bool}
    (h : a.ok = true → test = true → |S*(y-x)| ≤ e) :
    Encl t (a.grow e test) y := by
  intro ho
  obtain ⟨ha',ht⟩ := Bool.and_eq_true_iff.mp (show (a.ok && test) = true from ho)
  change |S*y-value t a.c| ≤ (↑(a.r+e):ℝ)
  rw [Int.cast_add,show (S:ℝ)*y-value t a.c = (S*x-value t a.c) + S*(y-x) by ring]
  exact (abs_add_le _ _).trans (add_le_add (ha ha') (h ha' ht))

end Encl

namespace J

def pow (a : J) : ℕ → J
  | 0 => 1
  | n+1 => pow a n * a

def sum (f : ℕ → J) : ℕ → J
  | 0 => 0
  | n+1 => sum f n + f n

def exponential (a : J) : J :=
  (sum (fun i => a.pow i / lit i.factorial) 18).grow 268435456
    (a.ok && decide (a.upper ≤ S))

def logSeries (z : J) : J :=
  (2 * sum (fun i => z.pow (2*i+1) / lit (2*i+1)) 23).grow 268435456
    (z.ok && decide (2*z.upper ≤ S))

def logarithm (a : J) : J := logSeries ((a-1)/(a+1))

end J

namespace Encl
variable {t x : ℝ} {a : J}

lemma one (t : ℝ) : Encl t 1 1 := by change Encl t (J.lit 1) 1; simpa using lit t 1
lemma zero (t : ℝ) : Encl t 0 0 := by change Encl t (J.lit 0) 0; simpa using lit t 0
lemma two (t : ℝ) : Encl t 2 2 := by change Encl t (J.lit 2) 2; simpa using lit t 2

lemma pow (ha : Encl t a x) (ht : |t| ≤ 1) (n : ℕ) : Encl t (a.pow n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one t
  | succ n ih => rw [pow_succ]; exact ih.mul ha ht

lemma sum {f : ℕ → J} {g : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Encl t (f i) (g i)) :
    Encl t (J.sum f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact zero t
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

lemma exp (ha : Encl t a x) (ht : |t| ≤ 1) : Encl t a.exponential (Real.exp x) := by
  unfold J.exponential
  have h := sum (t := t) (f := fun i => a.pow i / J.lit i.factorial)
    (g := fun i => x^i / i.factorial) 18 fun i _ => (ha.pow ht i).div (num t _) ht
  apply h.grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : (a.upper:ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hx : |x| ≤ 1 := by
    have hv := (ha.abs_le ht ho).trans hb
    rw [abs_mul,abs_of_pos spos] at hv
    exact le_of_mul_le_mul_left (by simpa using hv) spos
  rw [abs_mul,abs_of_pos spos]
  apply (mul_le_mul_of_nonneg_left (Real.exp_bound hx (by decide : 0 < 18)) spos.le).trans
  have hp : |x|^18 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [S,Nat.factorial]
  linarith only [hp]

lemma logSeries (ha : Encl t a x) (ht : |t| ≤ 1) :
    Encl t a.logSeries (Real.log ((1+x)/(1-x))) := by
  unfold J.logSeries
  have h := sum (t := t) (f := fun i => a.pow (2*i+1) / J.lit (2*i+1))
    (g := fun i => x^(2*i+1) / (2*(i:ℝ)+1)) 23 (fun i _ => by
      have hd : Encl t (J.lit (2*i+1)) (2*(i:ℝ)+1) := by
        simpa using (lit t (2*(i:ℤ)+1))
      exact (ha.pow ht _).div hd ht)
  apply ((two t).mul h ht).grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : 2*(a.upper:ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hx : |x| ≤ 1/2 := by
    have hv := ha.abs_le ht ho
    rw [abs_mul,abs_of_pos spos] at hv
    apply le_of_mul_le_mul_left _ spos
    linarith only [hv,hb]
  have hr := Real.sum_range_sub_log_div_le (show |x| < 1 by linarith) 23
  have hp : |x|^(2*23+1 : ℕ) ≤ (1/2:ℝ)^(2*23+1 : ℕ) :=
    pow_le_pow_left₀ (abs_nonneg _) hx _
  have hd : 3/4 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hq := hr.trans (div_le_div₀ (by norm_num) hp (by norm_num) hd)
  rw [abs_mul,abs_of_pos spos]
  have hv := _root_.abs_le.mp hq
  apply le_trans (b := (S:ℝ)*(1/2:ℝ)^45)
  · apply mul_le_mul_of_nonneg_left _ spos.le
    rw [_root_.abs_le]
    constructor <;> linarith only [hv.1,hv.2]
  · norm_num [S]

lemma log (ha : Encl t a x) (ht : |t| ≤ 1) (hx : 0 < x) :
    Encl t a.logarithm (Real.log x) := by
  have h := ((ha.sub (one t)).div (ha.add (one t)) ht).logSeries ht
  have he : (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
    have h₀ : 0 < 1-(x-1)/(x+1) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    field_simp
    ring
  rw [he] at h
  exact h

end Encl

/-! The only auxiliary data are eight integers. Interpolating at the
midpoints of cells 0, 51, 193, 398, 625, 830, 972, 1023
suggests a predictor. Its accuracy is proved from the equation itself. -/

def P : J := ⟨[7*S,S],0,true⟩
def Q : J := ⟨[679156196525126442865,-44210999213303809441,3374074294112955812,
  -242187187421114206,12519833352935620,143015551320958,-164429153071199,
  28107507385726],0,true⟩

def B : J := ((7-P)*(2:J).logarithm).exponential/128
def U : J := ((7-P)*(3/2:J).logarithm).exponential*128/2187

def residual : J :=
  (((P+1)/2*(1-Q).logarithm).exponential).pow 2 - (2+B)*Q

def A : J := Q.grow (residual.upper / 2 + 1) residual.ok
def M : J := (-P*(1-A.pow 2).logarithm).exponential

def C : J := 2*(1+A)*M*(2+B)/(1-A)

lemma param (p : ℝ) : Encl (p-7) P p := by
  intro _
  simp [P,value]
  ring_nf

lemma seven (t : ℝ) : Encl t 7 7 := by
  change Encl t (J.lit 7) 7; simpa using Encl.lit t 7

lemma b_ok {p : ℝ} (ht : |p-7| ≤ 1) : Encl (p-7) B ((2:ℝ)^(-p)) := by
  let t := p-7
  have hn : Encl t 128 128 := by
    change Encl t (J.lit 128) 128; simpa using Encl.lit t 128
  have h := ((((seven t).sub (param p)).mul
    ((Encl.two t).log ht (by norm_num)) ht).exp ht).div hn ht
  have he : Real.exp ((7-p)*Real.log 2) / 128 = (2:ℝ)^(-p) := by
    rw [mul_comm,← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),sub_eq_add_neg,
      Real.rpow_add (by norm_num),Real.rpow_ofNat]
    ring
  rw [he] at h
  exact h

lemma u_ok {p : ℝ} (ht : |p-7| ≤ 1) : Encl (p-7) U ((2/3:ℝ)^p) := by
  let t := p-7
  have hn : Encl t 128 128 := by
    change Encl t (J.lit 128) 128; simpa using Encl.lit t 128
  have hd : Encl t 2187 2187 := by
    change Encl t (J.lit 2187) 2187; simpa using Encl.lit t 2187
  have h₃ : Encl t 3 3 := by change Encl t (J.lit 3) 3; simpa using Encl.lit t 3
  have h := (((((seven t).sub (param p)).mul
    ((h₃.div (Encl.two t) ht).log ht (by norm_num)) ht).exp ht).mul hn ht).div hd ht
  have he : Real.exp ((7-p)*Real.log (3/2))*128/2187 = (2/3:ℝ)^p := by
    rw [mul_comm (7-p),← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3/2),
      sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_ofNat,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2),← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2),
      show (3/2:ℝ)⁻¹ = 2/3 by norm_num]
    ring
  rw [he] at h
  exact h

noncomputable def q (t : ℝ) := value t Q.c / S

lemma predictor (t : ℝ) : Encl t Q (q t) := by
  intro _
  rw [q,mul_div_cancel₀ _ spos.ne',sub_self,abs_zero]
  exact le_rfl

lemma q_range {t : ℝ} (ht : |t| ≤ 1) : 0 < q t ∧ q t < 1/4 := by
  have h := predictor t
  have hu : 4*Q.upper < S := by decide +kernel
  have hb : 4*(Q.upper:ℝ) < S := by exact_mod_cast hu
  refine ⟨h.positive ht (by decide +kernel),?_⟩
  have h' := (le_abs_self _).trans (h.abs_le ht rfl)
  apply lt_of_mul_lt_mul_left _ spos.le
  linarith only [h',hb]

lemma root_error {p a z : ℝ} (hp : 6 ≤ p) (ha : OptimalDepth p a) (hz : z < 1/4) :
    2 * |a-z| ≤ |rootResidual p z| := by
  have h (u v : ℝ) (huv : u ≤ v) (hv : v < 1/4) :
      2*(v-u) ≤ rootResidual p u - rootResidual p v := by
    have h₁ := Real.rpow_le_rpow (by linarith : 0 ≤ 1-v)
      (by linarith : 1-v ≤ 1-u) (by linarith : 0 ≤ p+1)
    have h₂ := mul_nonneg (show 0 ≤ (2:ℝ)^(-p) by positivity) (sub_nonneg.mpr huv)
    unfold rootResidual
    simp only [Real.rpow_eq_pow]
    linarith only [h₁,h₂]
  rcases le_total a z with h'|h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith only [h a z h' hz,ha.2.2,neg_le_abs (rootResidual p z)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith only [h z a h' ha.2.1,ha.2.2,le_abs_self (rootResidual p z)]

lemma residual_ok {p : ℝ} (ht : |p-7| ≤ 1) :
    Encl (p-7) residual (rootResidual p (q (p-7))) := by
  let t := p-7
  have hq := predictor t
  have h₀ : 0 < 1-q t := by linarith [(q_range ht).2]
  have h := ((((param p).add (Encl.one t)).div (Encl.two t) ht).mul
    (((Encl.one t).sub hq).log ht h₀) ht).exp ht
  have he : Real.exp ((p+1)/2 * Real.log (1-q t)) ^ 2 = (1-q t)^(p+1) := by
    rw [sq,← Real.exp_add,Real.rpow_def_of_pos h₀]
    congr 1
    ring
  have hs := (h.pow ht 2).sub (((Encl.two t).add (b_ok ht)).mul hq ht)
  rw [he] at hs
  exact hs

lemma a_ok {p a : ℝ} (ht : |p-7| ≤ 1) (ha : OptimalDepth p a) :
    Encl (p-7) A a := by
  apply (predictor (p-7)).grow
  intro _ ho
  have hp : 6 ≤ p := by linarith [(_root_.abs_le.mp ht).1]
  have hr := (residual_ok ht).abs_le ht ho
  rw [abs_mul,abs_of_pos spos] at hr ⊢
  have h := mul_le_mul_of_nonneg_left (root_error hp ha (q_range ht).2) spos.le
  have he := roundUp (x := residual.upper) (by decide : (0:ℤ) < 2)
  push_cast at he ⊢
  linarith only [h,hr,he]

lemma m_ok {p a : ℝ} (ht : |p-7| ≤ 1) (ha : OptimalDepth p a) :
    Encl (p-7) M ((1-a^2)^(-p)) := by
  have hk : 0 < 1-a^2 := by nlinarith [ha.1,ha.2.1]
  rw [Real.rpow_def_of_pos hk,mul_comm]
  exact ((param p).neg.mul (((Encl.one _).sub ((a_ok ht ha).pow ht 2)).log ht hk) ht).exp ht

lemma c_ok {p a : ℝ} (ht : |p-7| ≤ 1) (ha : OptimalDepth p a) :
    Encl (p-7) C (2*(1+a)^(1-p)/a) := by
  have h₀ := ha.1
  have h₁ : 0 < 1-a := by linarith [ha.2.1]
  have h₂ : 0 < 1+a := by positivity
  have he : (1-a)^(p+1) = (2+(2:ℝ)^(-p))*a := sub_eq_zero.mp ha.2.2
  rw [Real.rpow_add h₁,Real.rpow_one] at he
  have hh := a_ok ht ha
  have hc := ((((Encl.two _).mul ((Encl.one _).add hh) ht).mul (m_ok ht ha) ht).mul
    ((Encl.two _).add (b_ok ht)) ht).div ((Encl.one _).sub hh) ht
  have e : 2*(1+a)*((1-a^2)^(-p))*(2+2^(-p))/(1-a) = 2*(1+a)^(1-p)/a := by
    rw [show 1-a^2 = (1+a)*(1-a) by ring,Real.mul_rpow h₂.le h₁.le,
      sub_eq_add_neg (1:ℝ) p,Real.rpow_add h₂,Real.rpow_one,
      Real.rpow_neg h₁.le,show 2+(2:ℝ)^(-p) = (1-a)^p*(1-a)/a from
        (eq_div_iff h₀.ne').mpr he.symm]
    have hpos := Real.rpow_pos_of_pos h₁ p
    field_simp
  rw [e] at hc
  exact hc

/-! Each scalar denotes a real function on the whole parameter domain
and has a single, closed integer enclosure. The latter can be reduced
by the kernel without choosing any particular exponent or root. -/

structure Domain where
  p : ℝ
  a : ℝ
  ht : |p-7| ≤ 1
  ha : OptimalDepth p a

structure Scalar where
  x : Domain → ℝ
  b : J
  encl : ∀ d : Domain, Encl (d.p-7) b (x d)

noncomputable section
namespace Scalar

def nat (n : ℕ) : Scalar := ⟨fun _ => n,J.lit n,fun _ => Encl.num _ n⟩
instance (n : ℕ) : OfNat Scalar n := ⟨nat n⟩
instance : Neg Scalar := ⟨fun a => ⟨-a.x,-a.b,fun d => (a.encl d).neg⟩⟩
instance : Add Scalar := ⟨fun a b => ⟨a.x+b.x,a.b+b.b,fun d => (a.encl d).add (b.encl d)⟩⟩
instance : Sub Scalar := ⟨fun a b => ⟨a.x-b.x,a.b-b.b,fun d => (a.encl d).sub (b.encl d)⟩⟩
instance : Mul Scalar := ⟨fun a b =>
  ⟨a.x*b.x,a.b*b.b,fun d => (a.encl d).mul (b.encl d) d.ht⟩⟩
instance : Div Scalar := ⟨fun a b =>
  ⟨a.x/b.x,a.b/b.b,fun d => (a.encl d).div (b.encl d) d.ht⟩⟩
instance : Pow Scalar ℕ := ⟨fun a n =>
  ⟨fun d => (a.x d)^n,a.b.pow n,fun d => (a.encl d).pow d.ht n⟩⟩

def sum (n : ℕ) (f : ℕ → Scalar) : Scalar :=
  ⟨fun d => ∑ i ∈ Finset.range n, (f i).x d,J.sum (fun i => (f i).b) n,
    fun d => Encl.sum n (fun i _ => (f i).encl d)⟩

def over (lo hi : ℕ) (f : ℕ → Scalar) : Scalar :=
  ⟨fun d => ∑ i ∈ Finset.Ico lo hi, (f i).x d, (sum (hi-lo) fun i => f (lo+i)).b,by
    intro d
    rw [Finset.sum_Ico_eq_sum_range]
    exact (sum (hi-lo) fun i => f (lo+i)).encl d⟩

def closed (lo hi : ℕ) (f : ℕ → Scalar) : Scalar :=
  ⟨fun d => ∑ i ∈ Finset.Icc lo hi, (f i).x d,(over lo (hi+1) f).b,by
    intro d
    rw [show Finset.Icc lo hi = Finset.Ico lo (hi+1) by ext; simp]
    exact (over lo (hi+1) f).encl d⟩

def atD (xs : List Scalar) (n : ℕ) := xs[n]?.getD 0

end Scalar
end

noncomputable section
open Polynomial
namespace Row
variable (d : Domain)

def poly (d : Domain) : List Scalar → Polynomial ℝ
  | [] => 0
  | a :: as => Polynomial.C (a.x d) + X * poly d as

def add : List Scalar → List Scalar → List Scalar
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a+b) :: add as bs

def mul : List Scalar → List Scalar → List Scalar
  | [], _ => []
  | a :: as, bs => add (bs.map (a*·)) (0 :: mul as bs)

lemma poly_add (as bs : List Scalar) : poly d (add as bs) = poly d as + poly d bs := by
  induction as generalizing bs with
  | nil => simp [add,poly]
  | cons a as ih =>
    cases bs with
    | nil => simp [add,poly]
    | cons b bs =>
      rw [add,poly,ih,poly,poly,show (a+b).x d = a.x d+b.x d by rfl,map_add]
      ring

lemma poly_mul (as bs : List Scalar) : poly d (mul as bs) = poly d as * poly d bs := by
  have h (a : Scalar) : poly d (bs.map (a*·)) = Polynomial.C (a.x d) * poly d bs := by
    induction bs with
    | nil => simp [poly]
    | cons b bs ih =>
      rw [List.map_cons,poly,ih,poly,show (a*b).x d = a.x d*b.x d by rfl,map_mul]
      ring
  induction as with
  | nil => simp [mul,poly]
  | cons a as ih =>
    rw [mul,poly_add,h,poly,ih,poly,show (0 : Scalar).x d = 0 by rfl,map_zero]
    ring

lemma coeff (as : List Scalar) (n : ℕ) :
    (poly d as).coeff n = (Scalar.atD as n).x d := by
  induction as generalizing n with
  | nil =>
    rw [poly,coeff_zero]
    cases n <;> rfl
  | cons a as ih =>
    cases n with
    | zero => rw [poly,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]; rfl
    | succ n => rw [poly,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,ih]; rfl

lemma high (as : List Scalar) (n : ℕ) (hn : as.length ≤ n) :
    (poly d as).coeff n = 0 := by
  rw [coeff,Scalar.atD,List.getElem?_eq_none hn]
  rfl

end Row

/-- Polynomial in the reference coordinate u. Each coefficient has a
separate enclosure as a function of the exponent coordinate t = p - 7. -/
structure Poly where
  x : Domain → Polynomial ℝ
  cs : List Scalar
  eq : ∀ d, Row.poly d cs = x d

namespace Poly

def const (a : Scalar) : Poly :=
  ⟨fun d => Polynomial.C (a.x d),[a],by intro d; simp [Row.poly]⟩

def var : Poly := ⟨fun _ => X,[0,1],by
  intro d
  simp [Row.poly,show (0 : Scalar).x d = 0 by rfl,show (1 : Scalar).x d = 1 by rfl]⟩

def coeff (a : Poly) (n : ℕ) : Scalar :=
  ⟨fun d => (a.x d).coeff n,(Scalar.atD a.cs n).b,by intro d; rw [← a.eq,Row.coeff]; exact (Scalar.atD a.cs n).encl d⟩

instance : Add Poly := ⟨fun a b =>
  ⟨a.x+b.x,Row.add a.cs b.cs,by intro d; rw [Row.poly_add,a.eq,b.eq]; rfl⟩⟩
instance : Mul Poly := ⟨fun a b =>
  ⟨a.x*b.x,Row.mul a.cs b.cs,by intro d; rw [Row.poly_mul,a.eq,b.eq]; rfl⟩⟩
instance : Sub Poly := ⟨fun (a b : Poly) =>
  ⟨a.x-b.x,(a + const (-1) * b).cs,by
    intro d
    refine (Poly.eq (a + const (-1) * b) d).trans ?_
    change a.x d + Polynomial.C (-1) * b.x d = a.x d - b.x d
    simp [sub_eq_add_neg]⟩⟩

def powers (a : Poly) : ℕ → Poly
  | 0 => const 1
  | n+1 => powers a n * a

lemma powers_x (a : Poly) (n : ℕ) (d : Domain) : (powers a n).x d = (a.x d)^n := by
  induction n with
  | zero => change Polynomial.C 1 = _; simp
  | succ n ih => change (powers a n).x d * a.x d = _; rw [ih,pow_succ]

instance : Pow Poly ℕ := ⟨fun a n => ⟨fun d => (a.x d)^n,(powers a n).cs,
  fun d => ((powers a n).eq d).trans (powers_x a n d)⟩⟩

end Poly
end

noncomputable section
open Polynomial
namespace Poly

def accum (f : ℕ → Poly) : ℕ → Poly
  | 0 => ⟨0,[],fun _ => rfl⟩
  | n+1 => accum f n + f n

lemma accum_x (f : ℕ → Poly) (n : ℕ) (d : Domain) :
    (accum f n).x d = ∑ i ∈ Finset.range n, (f i).x d := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih =>
    change (accum f n).x d + (f n).x d = _
    rw [ih,Finset.sum_range_succ]

def sum (n : ℕ) (f : ℕ → Poly) : Poly :=
  ⟨fun d => ∑ i ∈ Finset.range n, (f i).x d,(accum f n).cs,fun d => ((accum f n).eq d).trans (accum_x f n d)⟩

def subst (b : Poly) : List Scalar → Poly
  | [] => ⟨0,[],fun _ => rfl⟩
  | a :: as => const a + b * subst b as

lemma subst_x (b : Poly) (as : List Scalar) (d : Domain) :
    (subst b as).x d = (Row.poly d as).comp (b.x d) := by
  induction as with
  | nil => rw [Row.poly,zero_comp]; rfl
  | cons a as ih =>
    change Polynomial.C (a.x d) + b.x d * (subst b as).x d = _
    rw [Row.poly,add_comp,C_comp,mul_comp,X_comp,ih]

def comp (a b : Poly) : Poly :=
  ⟨fun d => (a.x d).comp (b.x d),(subst b a.cs).cs,by intro d; rw [(subst b a.cs).eq,subst_x,a.eq]⟩

lemma finite_sum (h : Poly) (d : Domain) (f : ℕ → Polynomial ℝ) (hf : ∀ n, (h.x d).coeff n = 0 → f n = 0) :
    ∑ n ∈ Finset.range h.cs.length, f n = ∑ n ∈ Finset.range ((h.x d).natDegree+1), f n := by
  rcases le_total h.cs.length ((h.x d).natDegree+1) with hh | hh
  · apply Finset.sum_subset (Finset.range_mono hh)
    intro i _ hi
    exact hf _ (by rw [← h.eq]; exact Row.high d _ _ (le_of_not_gt (mt Finset.mem_range.mpr hi)))
  · symm
    apply Finset.sum_subset (Finset.range_mono hh)
    intro i _ hi
    exact hf _ (coeff_eq_zero_of_natDegree_lt (le_of_not_gt (mt Finset.mem_range.mpr hi)))

def sym (h z r : Poly) : Poly :=
  let term := fun n => sum (n/2+1) fun j =>
    const (2 * Scalar.nat (n.choose (2*j)) * h.coeff n) * z^(n-2*j) * r^j
  ⟨fun d => symmetricSum (h.x d) (z.x d) (r.x d),(sum h.cs.length term).cs,by
    intro d
    rw [(sum h.cs.length term).eq]
    apply finite_sum h d (fun n => ∑ j ∈ Finset.range (n/2+1),
      Polynomial.C (2 * (n.choose (2*j) : ℝ) * (h.x d).coeff n) * (z.x d)^(n-2*j) * (r.x d)^j)
    intro n hn
    simp [hn]⟩

end Poly
end

noncomputable section
namespace Table
open Scalar

def jets (p : Scalar) (d : List Scalar) (base : Scalar) : List Scalar :=
  (List.range 4).foldl (fun xs i =>
    let n : ℕ := i + 1
    xs ++ [-closed 1 n fun j =>
      (1 + (p - 1) * nat j / nat n) * atD d j / atD d 0 *
        atD xs (n - j)]) [base]

def latitude (p z b₁ b₂ : Scalar) : List Scalar :=
  let j₁ := jets p [(3 - z) / 2, -(1 / 2)] b₁
  let j₂ := jets p [(3 + 2 * z - z ^ 2) / 2, 1 - z, -(1 / 2)] b₂
  (List.range 5).map fun i => 2 * atD j₁ i + atD j₂ i

def interp (nodes : List Scalar) (rows : List (List Scalar)) (order : List ℕ) :
    Poly := Id.run do
  let mut diff := order.map (fun i => atD (rows[i]?.getD []) 0)
  let mut leading := [atD diff 0]
  for k in List.range (order.length - 1) do
    let stage := k + 1
    let col := (List.range (order.length - stage)).map fun i =>
      let l := order[i]?.getD 0
      let r := order[i + stage]?.getD 0
      if l = r then atD (rows[l]?.getD []) stage
      else (atD diff (i + 1) - atD diff i) / (atD nodes r - atD nodes l)
    diff := col
    leading := leading ++ [atD col 0]
  let mut result := Poly.const (atD leading (order.length - 1))
  for i in (List.range (order.length - 1)).reverse do
    result := Poly.const (atD leading i) +
      (Poly.var - Poly.const (atD nodes (order[i]?.getD 0))) * result
  return result

def basis (a : Scalar) : Poly × Poly × Poly :=
  let b := 1 / 4 - a
  let t₂ := b / (a + 1 / 4)
  let t := Poly.const (1 - t₂) * Poly.var + Poly.const t₂ * Poly.var ^ 2
  let m := Poly.const a + Poly.const b * Poly.var
  (t, Poly.const 1 - t, m)

def p : Scalar := ⟨Domain.p,P,fun d => param d.p⟩
def a : Scalar := ⟨Domain.a,A,fun d => a_ok d.ht d.ha⟩
def b : Scalar := ⟨fun d => 2^(-d.p),B,fun d => b_ok d.ht⟩
def u : Scalar := ⟨fun d => (2/3:ℝ)^d.p,U,fun d => u_ok d.ht⟩
def m : Scalar := ⟨fun d => (1-d.a^2)^(-d.p),M,fun d => m_ok d.ht d.ha⟩
def cost : Scalar := ⟨fun d => 2*(1+d.a)^(1-d.p)/d.a,C,fun d => c_ok d.ht d.ha⟩

end Table
end

noncomputable section
namespace Table

def polynomials : Poly × Poly × Poly :=
  let k := a ^ 2
  let nodes := [0, 1 - 2 * a, 1]
  let rows := [latitude p 0 u u,
    latitude p (1 - 2 * a) (m * (2 + b) * a / (1 - a)) (b * m),
    latitude p 1 1 b]
  let gradients := rows.map fun data =>
    (List.range 4).map fun i => (-2) * Scalar.nat (i+1) * Scalar.atD data (i+1) / p
  let HA := interp nodes rows [0,0,0,0,1,1,2,2]
  let HL := interp nodes gradients [0,0,0,0,1,1,2]
  let HU := interp nodes gradients [0,0,0,1,1,2,2]
  let (t, v, z) := basis a
  let center := Poly.const 1 - Poly.const 2 * z
  let radiusSq := Poly.const (1 / 4) * t
  let cross := (interp [0,1] [[4, 4 * p * k], [4 * m, 4 * p * k * m / (1 - k)]]
       [0,0,1,1]).comp v
  let V := Poly.sym HA center radiusSq + cross
  let secant := Poly.const 4 + Poly.const (4 * (m / (1 - k) - 1)) * v
  let err := Poly.const (2 * (p + 1) * (p + 2) * m / (1 - k) *
      (k / (1 - k)) ^ 2) * t * v
  let lower := Poly.sym HL center radiusSq + Poly.const 2 * z * (secant - err)
  let upper := Poly.sym HU center radiusSq + Poly.const 2 * z * secant
  (V, lower, upper)

def bernstein (c : ℕ → Scalar) (i : Fin 5) : Scalar :=
  Scalar.sum (i.val + 1) fun j => c j * Scalar.nat (i.val.choose j) / Scalar.nat (Nat.choose 4 j)

def gamma (i : Fin 5) : Scalar :=
  let (V, Glo, Ghi) := polynomials
  let (_, v, _) := basis a
  let base := 6 + 3*u + b
  let N := V - Poly.const base - Poly.const (cost - base) * v ^ 2
  let t₂ := (1 / 4 - a) / (a + 1 / 4)
  let margin := Poly.const (1 - t₂) + Poly.const t₂ * Poly.var
  let margin := margin * (Poly.const 1 + Poly.const t₂ * Poly.var) ^ 2
  let h := bernstein (fun j =>
    Scalar.over (j+3) 8 (fun k => Scalar.nat (k-j-2) * N.coeff k) / p ^ 2 -
      margin.coeff j / 4000) i
  let normGradient := fun (G : Poly) => bernstein
    (fun j => -(Scalar.over (j+2) 7 fun k => G.coeff k)) i
  h - ((normGradient Glo) ^ 2 + (normGradient Ghi) ^ 2) / (16 * p)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem gamma_x (i : Fin 5) (d : Domain) :
    (gamma i).x d = criticalGamma d.p d.a i := by rfl

end Table
end

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem table : ∀ i : Fin 5, (Table.gamma i - (1/6000+(Table.p-6)^2/20000)).b.pos = true := by
  decide +kernel

/-- A common quadratic lower bound for the five coefficients. -/
theorem lower (p a : ℝ) (hp : p ∈ Set.Icc (6:ℝ) 8) (ha : OptimalDepth p a)
    (i : Fin 5) : 1/6000+(p-6)^2/20000 < criticalGamma p a i := by
  let d : Domain := ⟨p,a,abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩,ha⟩
  have h := ((Table.gamma i - (1/6000+(Table.p-6)^2/20000)).encl d).positive d.ht (table i)
  change 0 < (Table.gamma i).x d - (1/6000+(p-6)^2/20000) at h
  rw [Table.gamma_x] at h
  exact sub_pos.mp h

end Certify

theorem rz6 : CriticalBernsteinPositive := by
  intro p a hp ha i
  exact lt_trans (by positivity : (0:ℝ) < 1/6000+(p-6)^2/20000) (Certify.lower p a hp ha i)

end FivePointMonotone.Solutions.Riesz
