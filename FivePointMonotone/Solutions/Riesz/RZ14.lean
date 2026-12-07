import FivePointMonotone.Solutions.Riesz.RZ3
import FivePointMonotone.Solutions.Riesz.RZ13
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone FivePointMonotone.Riesz Polynomial Set Filter Reference
open scoped ContDiff Topology
noncomputable section

namespace Gradient

/-! Changing the multiplicity of a single endpoint changes the sign
of the seventh-order remainder. Both tables use the same four jets. -/

def slopeZ (p z : ℝ) := (-2/p)*deriv (latitudeInZ p) z

def gradientRows (p a : ℝ) :=
  (criticalLatitudeJets p a).map fun data =>
    (List.range 4).map fun i => (-2:ℝ)*((i+1:ℕ):ℝ)*entry data (i+1)/p

def lowerOrder : List ℕ := [0,0,0,0,1,1,2]
def upperOrder : List ℕ := [0,0,0,1,1,2,2]
def interp (p a : ℝ) (o : List ℕ) :=
  hermite (criticalLatitudeNodes a) (gradientRows p a) o

lemma slope_smooth (p : ℝ) : ContDiffOn ℝ ∞ (slopeZ p) U :=
  contDiffOn_const.mul ((contDiffOn_infty_iff_deriv_of_isOpen openU).mp (latitude_smooth p)).2

lemma slope_derivs (p : ℝ) (n : ℕ) {z : ℝ} (hz : z ∈ U) :
    (deriv^[n] (slopeZ p)) z = (-2/p)*(deriv^[n+1] (latitudeInZ p)) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have he : (deriv^[n] (slopeZ p)) =ᶠ[𝓝 z]
        (fun t => (-2/p)*(deriv^[n+1] (latitudeInZ p)) t) :=
      eventually_of_mem (openU.mem_nhds hz) fun t ht => ih ht
    rw [Function.iterate_succ_apply',he.deriv_eq]
    exact ((next_deriv (latitude_smooth p) hz (n+1)).const_mul (-2/p)).deriv

lemma slope_rows {p a : ℝ} (ha : OptimalDepth p a) {i j : ℕ} (hi : i < 3) (hj : j < 4) :
    ((gradientRows p a)[i]?.getD [])[j]?.getD 0 =
      (deriv^[j] (slopeZ p)) ((criticalLatitudeNodes a)[i]?.getD 0) / (j.factorial:ℝ) := by
  have hn : i < (criticalLatitudeNodes a).length := hi
  have hr : i < (criticalLatitudeJets p a).length := hi
  have hz := nodes_mem ha _ (List.getElem_mem hn)
  have h := latitude_rows ha ⟨i,hi⟩ ⟨j+1,by omega⟩
  dsimp only at h
  rw [List.getElem?_eq_getElem hr,Option.getD_some,List.getElem?_eq_getElem hn,Option.getD_some] at h
  rw [gradientRows,List.getElem?_map,List.getElem?_eq_getElem hr,Option.map_some,Option.getD_some,
    List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,
    List.getElem?_eq_getElem hn,Option.getD_some,slope_derivs p j (includes hz),entry,h]
  have hp : 0 < (j.factorial:ℝ) := by positivity
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

structure Interpolation (p a : ℝ) (o : List ℕ) : Prop where
  degree : (interp p a o).natDegree ≤ 6
  contact : ∀ z ∈ criticalLatitudeNodes a, (interp p a o).eval z = slopeZ p z
  error : ∀ z ∈ Icc (0:ℝ) 1, ∃ c : ℝ, c ≤ 0 ∧ slopeZ p z - (interp p a o).eval z =
    c * (o.map fun i => z - (criticalLatitudeNodes a)[i]?.getD 0).prod

lemma interpolate {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) (o : List ℕ)
    (ho : o = lowerOrder ∨ o = upperOrder) : Interpolation p a o := by
  have hb : ∀ i ∈ o, i < 3 := by
    intro i hi
    rcases ho with rfl | rfl <;> simp [lowerOrder,upperOrder] at hi <;> omega
  have hn : o.length = 7 := by rcases ho with rfl | rfl <;> rfl
  have hsort : o.Pairwise (· ≤ ·) := by rcases ho with rfl | rfl <;> decide
  have hm (i : ℕ) (hi : i < 3) : i ∈ o ∧ o.count i ≤ 4 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases ho with rfl | rfl <;> rcases this with rfl | rfl | rfl <;> decide
  have hmem (i : ℕ) (hi : i ∈ o) : i < (criticalLatitudeNodes a).length ∧
      (criticalLatitudeNodes a)[i]?.getD 0 ∈ Icc (0:ℝ) 1 := by
    have h : i < (criticalLatitudeNodes a).length := hb i hi
    rw [List.getElem?_eq_getElem h,Option.getD_some]
    exact ⟨h,nodes_mem ha _ (List.getElem_mem h)⟩
  obtain ⟨hd,hc,hr⟩ := hermiteWithJets _ _ 0 1 _ (gradientRows p a) o openU includes
    (slope_smooth p) (nodes_sorted ha) hsort (by omega) hmem
    (fun i hi _ hj => slope_rows ha (hb i hi) (hj.trans_le (hm i (hb i hi)).2))
  rw [hn] at hd
  refine ⟨Nat.le_of_lt_succ hd,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    have h := (hm i hi).1
    have he := hc i h 0 (List.count_pos_iff.mpr h)
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at he
    exact he
  · intro z hz
    obtain ⟨ξ,hξ,he⟩ := hr z hz
    rw [hn,slope_derivs p 7 (includes hξ)] at he
    refine ⟨_,?_,he⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
        (latitude_eighth hp hξ).le) (by positivity)

lemma latitude_bounds {p a z : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a)
    (hz : z ∈ Icc (0:ℝ) 1) :
    (interp p a lowerOrder).eval z ≤ slopeZ p z ∧
      slopeZ p z ≤ (interp p a upperOrder).eval z := by
  obtain ⟨c,hc,h⟩ := (interpolate hp ha lowerOrder (Or.inl rfl)).error z hz
  obtain ⟨d,hd,h'⟩ := (interpolate hp ha upperOrder (Or.inr rfl)).error z hz
  constructor
  · apply sub_nonneg.mp
    rw [h]
    apply mul_nonneg_of_nonpos_of_nonpos hc
    simp [lowerOrder,criticalLatitudeNodes]
    linarith only [mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ z^4*(z-(1-2*a))^2 by positivity) (sub_nonpos.mpr hz.2)]
  · apply sub_nonpos.mp
    rw [h']
    apply mul_nonpos_of_nonpos_of_nonneg hd
    simp [upperOrder,criticalLatitudeNodes]
    have := hz.1
    linarith only [show 0 ≤ z^3*(z-(1-2*a))^2*(z-1)^2 by positivity]

/-- The two-node case of the same Hermite theorem gives the signed
secant error. Identifying the affine interpolant uses just its degree. -/
lemma secant_error {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ ξ ∈ Icc (0:ℝ) 1, f s - (f 0+(f 1-f 0)*s) = deriv (deriv f) ξ / 2 * (s*(s-1)) := by
  let H := hermite [0,1] [[f 0],[f 1]] [0,1]
  have hjet : ∀ i ∈ [0,1], ∀ j < ([0,1] : List ℕ).count i,
      (([[f 0],[f 1]] : List (List ℝ))[i]?.getD [])[j]?.getD 0 =
        (deriv^[j] f) (([0,1] : List ℝ)[i]?.getD 0)/(j.factorial:ℝ) := by
    intro i hi j hj
    simp at hi
    rcases hi with rfl | rfl <;> simp at hj <;> subst j <;> simp
  obtain ⟨hd,hc,hr⟩ := hermiteWithJets f U 0 1 [0,1] [[f 0],[f 1]] [0,1]
    openU includes hf (by simp) (by decide) (by decide) (by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl <;> simp) hjet
  have he (x : ℝ) : H.eval x = H.coeff 0 + H.coeff 1*x := by
    rw [eval_eq_sum_range' (show H.natDegree < 2 from hd)]
    simp [Finset.sum_range_succ]
  have h₀ : H.eval 0 = f 0 := hc 0 (by simp) 0 (by decide)
  have h₁ : H.eval 1 = f 1 := hc 1 (by simp) 0 (by decide)
  have hlin : H.eval s = f 0+(f 1-f 0)*s := by
    rw [← h₀,← h₁,he,he,he]
    ring
  obtain ⟨ξ,hξ,h⟩ := hr s hs
  refine ⟨ξ,hξ,?_⟩
  rw [← hlin]
  change f s - H.eval s = (deriv^[2] f) ξ / (2:ℕ).factorial *
    (([0,1] : List ℕ).map fun i => s - ([0,1] : List ℝ)[i]?.getD 0).prod at h
  norm_num [Nat.factorial,Function.iterate_succ_apply'] at h
  exact h

def endWeight (p a : ℝ) := (1-a^2)^(-p)/(1-a^2)
def penalty (p a : ℝ) :=
  2*(p+1)*(p+2)*(1-a^2)^(-p)/(1-a^2)*(a^2/(1-a^2))^2

lemma next_across {a t : ℝ} (ha : 0 < a) (ha' : a < 1/4) (ht : t ∈ U) (p : ℝ) :
    deriv (across p a) t = p*a^2*across (p+1) a t := by
  have h := cross_pos ha ha' t ht
  rw [cross_base] at h
  rw [across_deriv ha ha' ht,across_eq,show -(p+1) = -p-1 by ring,Real.rpow_sub_one h.ne']
  ring

lemma across_end {a : ℝ} (ha : 0 < a) (ha' : a < 1/4) (p : ℝ) :
    across (p+1) a 1 = 4*endWeight p a := by
  have h : 0 < 1-a^2 := by nlinarith
  rw [across_eq,mul_one,show -(p+1) = -p-1 by ring,Real.rpow_sub_one h.ne',endWeight]

lemma second_bound {p a s : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) (hs : s ∈ Icc (0:ℝ) 1) :
    deriv (deriv (across (p+1) a)) s / 2 ∈ Icc (0:ℝ) (penalty p a) := by
  have ha₀ := ha.1
  have ha₁ := ha.2.1
  have hc := cross_pos ha₀ ha₁
  have hu := includes hs
  have h : 0 < 1-a^2 := by nlinarith
  have hi := hc s hu
  rw [cross_base] at hi
  have he : deriv (across (p+1) a) =ᶠ[𝓝 s] fun t => (p+1)*a^2*across (p+2) a t := by
    filter_upwards [openU.mem_nhds hu] with t ht
    rw [next_across ha₀ ha₁ ht,show p+1+1 = p+2 by ring]
  have hd := ((contDiffOn_infty_iff_deriv_of_isOpen openU).mp
    (across_smooth ha₀ ha₁ (p+2))).1.differentiableAt (openU.mem_nhds hu)
  rw [he.deriv_eq,(hd.hasDerivAt.const_mul _).deriv,next_across ha₀ ha₁ hu (p+2),across_eq]
  have hp₀ : 0 < p := by linarith
  constructor
  · positivity
  · have hr : (1-a^2*s)^(-(p+2+1)) ≤ (1-a^2)^(-(p+2+1)) :=
      Real.rpow_le_rpow_of_nonpos h (by nlinarith [mul_le_mul_of_nonneg_left hs.2 (sq_nonneg a)])
        (by linarith)
    have ht := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(p+1)*(p+2)*a^4 by positivity)
    have hk : penalty p a = 2*(p+1)*(p+2)*a^4*(1-a^2)^(-(p+2+1)) := by
      rw [penalty,show -(p+2+1) = -p-1-1-1 by ring,
        Real.rpow_sub_one h.ne',Real.rpow_sub_one h.ne',Real.rpow_sub_one h.ne']
      ring
    rw [hk]
    linarith only [ht]

def secant (p a : ℝ) := C 4 + C (4*(endWeight p a-1))*complement a
def loss (p a : ℝ) := C (penalty p a)*param a*complement a

lemma secant_eval (p a u : ℝ) :
    (secant p a).eval u = 4+4*(endWeight p a-1)*(1-(param a).eval u) := by
  rw [secant,eval_add,eval_C,eval_mul,eval_C,comp_eval]

lemma loss_eval (p a u : ℝ) :
    (loss p a).eval u = penalty p a * (param a).eval u * (1-(param a).eval u) := by
  rw [loss,eval_mul,eval_mul,eval_C,comp_eval]

lemma across_bounds {p a u : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a)
    (hu : u ∈ Icc (0:ℝ) 1) :
    across (p+1) a (1-(param a).eval u) ∈
    Icc ((secant p a).eval u-(loss p a).eval u) ((secant p a).eval u) := by
  obtain ⟨hl,hr⟩ := param_mem ha hu
  have hs : 1-(param a).eval u ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨ξ,hξ,he⟩ := secant_error (across_smooth ha.1 ha.2.1 (p+1)) hs
  obtain ⟨h₀,h₁⟩ := second_bound hp ha hξ
  rw [show across (p+1) a 0 = 4 by simp [across_eq],across_end ha.1 ha.2.1] at he
  rw [secant_eval,loss_eval]
  have hn := mul_nonneg hl (sub_nonneg.mpr hr)
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_right h₁ hn]
  · linarith only [he,mul_nonneg h₀ hn]

lemma affine_line (f : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f (1-2*x)) :
    HasDerivAt (fun t => f (1-2*(x+t))) (-2*deriv f (1-2*x)) 0 := by
  have d := (((hasDerivAt_id' (0:ℝ)).const_add x).const_mul 2).const_sub 1
  have hh := hf.hasDerivAt.scomp_of_eq (0:ℝ) d (show 1-2*x = 1-2*(x+0) by rw [add_zero])
  simpa only [mul_one,smul_eq_mul,Function.comp_def] using hh

lemma latitude_line {p x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt (fun h => latitudeTerm p (x+h))
      (-2*deriv (latitudeInZ p) (1-2*x)) 0 := by
  have hz : 1-2*x ∈ U := includes ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hd := ((contDiffOn_infty_iff_deriv_of_isOpen openU).mp (latitude_smooth p)).1.differentiableAt
    (openU.mem_nhds hz)
  apply (affine_line _ x hd).congr_of_eventuallyEq
  filter_upwards with t
  unfold latitudeInZ
  rw [show (1-(1-2*(x+t)))/2 = x+t by ring]

/-- The expression being enclosed is the ordinary derivative specified
in the task, including at the two endpoint configurations. -/
lemma line_derivative {p x y : ℝ} (hd : DepthDomain x y) :
    HasDerivAt (fun h => planarEnergy p (x+h) (y+h))
      (-2*deriv (latitudeInZ p) (1-2*x) + -2*deriv (latitudeInZ p) (1-2*y) +
        4*(x+y)*p*(1-x*y)^(-(p+1))) 0 := by
  obtain ⟨hx,hxy,hy⟩ := hd
  have hk : 0 < 1-x*y := by nlinarith
  have di := hasDerivAt_id' (0:ℝ)
  have dz := ((di.const_add x).mul (di.const_add y)).const_sub 1
  have dc := (dz.rpow_const (p := -p) (Or.inl (by simpa using hk.ne'))).const_mul 4
  have h := ((latitude_line (p := p) ⟨hx,hxy.trans hy⟩).add
    (latitude_line (p := p) ⟨hx.trans hxy,hy⟩)).add dc
  convert h using 1
  · rfl
  simp only [Pi.mul_apply,add_zero,show -(p+1) = -p-1 by ring]
  ring

def value (p a u : ℝ) := slopeZ p (zPlus a u) + slopeZ p (zMinus a u) +
  2*(mid a).eval u*across (p+1) a (1-(param a).eval u)

lemma value_eq {p a u : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) (hu : u ∈ Icc (0:ℝ) 1) :
    let (x,y) := criticalReferencePoint a u
    value p a u = deriv (fun h => planarEnergy p (x+h) (y+h)) 0 / p := by
  obtain ⟨hd,_,hk⟩ := reference_point ha hu
  obtain ⟨hz,hz'⟩ := z_coords a u
  let x := (mid a).eval u-radius a u
  let y := (mid a).eval u+radius a u
  change DepthDomain x y at hd
  change x*y = a^2*(1-(param a).eval u) at hk
  change zPlus a u = 1-2*x at hz
  change zMinus a u = 1-2*y at hz'
  change value p a u = deriv (fun h => planarEnergy p (x+h) (y+h)) 0 / p
  have he : x+y = 2*(mid a).eval u := by unfold x y; ring
  rw [value,hz,hz',(line_derivative (p := p) hd).deriv,hk,he,across_eq,slopeZ,slopeZ]
  have : 0 < p := by linarith
  field_simp

lemma value_zero {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) : value p a 0 = 0 := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨b,_,_,_,hb⟩ := rz3
  obtain ⟨_,huniq,_,_,hmin,_⟩ := hb p hp₀
  rw [← huniq a ha] at hmin
  have hd : DepthDomain a a := ⟨ha.1.le,le_rfl,by linarith [ha.2.1]⟩
  have hloc : IsLocalMin (fun t => planarEnergy p (a+t) (a+t)) 0 := by
    filter_upwards [Ioo_mem_nhds (by linarith [ha.1] : -a < (0:ℝ))
      (by linarith [ha.2.1] : 0 < 1/2-a)] with t ht
    simpa only [add_zero,squareEnergy] using
      (hmin (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩).1
  have he : criticalReferencePoint a 0 = (a,a) := by
    change ((mid a).eval 0-radius a 0,(mid a).eval 0+radius a 0) = (a,a)
    simp [mid_eval,radius,param_zero]
  have ht := value_eq hp ha (show (0:ℝ) ∈ Icc 0 1 by simp)
  rw [he] at ht
  exact ht.trans (by simp only [hloc.deriv_eq_zero,zero_div])

lemma value_one (p a : ℝ) (hp : 1 ≤ p) : value p a 1 = 0 := by
  obtain ⟨_,_,hx,hy⟩ := endpoints a
  obtain ⟨h₀,h₁⟩ := latitude_end_derivs p
  rw [value,hx,hy,param_one,sub_self,mid_eval,slopeZ,slopeZ,h₀,h₁,across_eq]
  have hp₀ : 0 < p := by linarith
  norm_num
  field_simp
  ring

def envelope (p a : ℝ) (o : List ℕ) (S : ℝ[X]) :=
  symmetricSum (interp p a o) (center a) (radSq a) + C 2*mid a*S

def lower (p a : ℝ) := envelope p a lowerOrder (secant p a-loss p a)
def upper (p a : ℝ) := envelope p a upperOrder (secant p a)

lemma envelope_degree {p a : ℝ} {o : List ℕ} (ho : Interpolation p a o)
    {S : ℝ[X]} (hs : S.natDegree ≤ 4) : (envelope p a o S).natDegree ≤ 6 := by
  apply natDegree_add_le_of_degree_le
  · exact (paired_degree _ _).trans ho.degree
  · exact natDegree_mul_le.trans ((Nat.add_le_add
      ((natDegree_C_mul_le _ _).trans (mid_degree a)) hs).trans (by decide))

lemma envelope_eval (p a u : ℝ) (o : List ℕ) (S : ℝ[X]) (ht : 0 ≤ (param a).eval u) :
    (envelope p a o S).eval u =
    (interp p a o).eval (zPlus a u)+(interp p a o).eval (zMinus a u)+
      2*(mid a).eval u*S.eval u := by
  rw [envelope,eval_add,paired_eval _ ht,eval_mul,eval_mul,eval_C]

lemma sandwich {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a) (u : ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) : (lower p a).eval u ≤ value p a u ∧ value p a u ≤ (upper p a).eval u := by
  obtain ⟨hx,hy⟩ := z_mem ha hu
  obtain ⟨hx₀,hx₁⟩ := latitude_bounds hp ha hx
  obtain ⟨hy₀,hy₁⟩ := latitude_bounds hp ha hy
  obtain ⟨h₀,h₁⟩ := across_bounds hp ha hu
  have hm : 0 ≤ 2*(mid a).eval u := by
    rw [mid_eval]
    exact mul_nonneg (by norm_num) (add_nonneg ha.1.le
      (mul_nonneg (sub_nonneg.mpr ha.2.1.le) hu.1))
  have ht := (param_mem ha hu).1
  rw [lower,upper,envelope_eval _ _ _ _ _ ht,envelope_eval _ _ _ _ _ ht,eval_sub]
  exact ⟨add_le_add (add_le_add hx₀ hy₀) (mul_le_mul_of_nonneg_left h₀ hm),
    add_le_add (add_le_add hx₁ hy₁) (mul_le_mul_of_nonneg_left h₁ hm)⟩

lemma envelope_ends {p a : ℝ} (hp : 1 ≤ p) (ha : OptimalDepth p a)
    {o : List ℕ} (ho : Interpolation p a o) {S : ℝ[X]}
    (hS : S = secant p a-loss p a ∨ S = secant p a) :
    (envelope p a o S).eval 0 = 0 ∧ (envelope p a o S).eval 1 = 0 := by
  have hs₀ : S.eval 0 = across (p+1) a (1-(param a).eval 0) := by
    rcases hS with rfl | rfl <;>
      simp [secant_eval,loss_eval,param_zero,across_end ha.1 ha.2.1] <;> ring
  have hs₁ : S.eval 1 = across (p+1) a (1-(param a).eval 1) := by
    rcases hS with rfl | rfl <;> simp [secant_eval,loss_eval,param_one,across_eq]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := endpoints a
  have hc := ho.contact
  constructor
  · rw [envelope_eval _ _ _ _ _ (by rw [param_zero]),hs₀,
      hc _ (by rw [h₀]; simp [criticalLatitudeNodes]),hc _ (by rw [h₁]; simp [criticalLatitudeNodes])]
    exact value_zero hp ha
  · rw [envelope_eval _ _ _ _ _ (by rw [param_one]; norm_num),hs₁,
      hc _ (by rw [h₂]; simp [criticalLatitudeNodes]),hc _ (by rw [h₃]; simp [criticalLatitudeNodes])]
    exact value_one p a hp

end Gradient
open Gradient

/-- RZ-14. Both degree-six polynomials use the registered gradient rows. -/
theorem rz14 : CriticalReferenceGradient := by
  intro p a hp ha
  have hp' : 1 ≤ p := by linarith [hp.1]
  have hl := interpolate hp' ha lowerOrder (Or.inl rfl)
  have hu := interpolate hp' ha upperOrder (Or.inr rfl)
  have hd : (secant p a).natDegree ≤ 4 := by
    exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans
      ((comp_degree a).trans (by decide)))
  have he : (loss p a).natDegree ≤ 4 := natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (param_degree a)) (comp_degree a))
  obtain ⟨hl₀,hl₁⟩ := envelope_ends hp' ha hl (Or.inl rfl)
  obtain ⟨hu₀,hu₁⟩ := envelope_ends hp' ha hu (Or.inr rfl)
  refine ⟨?_,envelope_degree hl ((natDegree_sub_le _ _).trans (max_le hd he)),
    envelope_degree hu hd,hl₀,hl₁,hu₀,hu₁⟩
  intro u h
  have hs := sandwich hp' ha u h
  rw [value_eq hp' ha h] at hs
  exact hs

end
end FivePointMonotone.Solutions.Riesz
