import FivePointMonotone.Solutions.Riesz.RZ10
import FivePointMonotone.Solutions.Riesz.RZ14
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone FivePointMonotone.Riesz Polynomial Set Filter Reference
open scoped ContDiff Topology
noncomputable section

namespace Comparison

/-! First turn the five tests into a bound on a square. Using a supporting
line of x² lets us apply the same linear Bernstein identity throughout. -/

def quartic (c : ℕ → ℝ) (u : ℝ) := c 0 + c 1*u + c 2*u^2 + c 3*u^3 + c 4*u^4

def blend (u : ℝ) (b : Fin 5 → ℝ) :=
  (1-u)^4*b 0 + 4*u*(1-u)^3*b 1 + 6*u^2*(1-u)^2*b 2 + 4*u^3*(1-u)*b 3 + u^4*b 4

lemma bernstein (c : ℕ → ℝ) (u : ℝ) : blend u (powToBernstein c) = quartic c u := by
  norm_num [blend,quartic,powToBernstein,Finset.sum_range_succ,Nat.choose]
  ring

lemma blend_mono {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {f g : Fin 5 → ℝ}
    (h : ∀ i, f i ≤ g i) : blend u f ≤ blend u g := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  unfold blend
  repeat' first | apply add_le_add | exact mul_le_mul_of_nonneg_left (h _) (by positivity)

lemma blend_sq {p u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {f g : Fin 5 → ℝ}
    (h : ∀ i, (g i)^2 ≤ 16*p*f i) : (blend u g)^2 ≤ 16*p*blend u f := by
  have ht (k : ℝ) : 2*k*blend u g-k^2 ≤ 16*p*blend u f := by
    have hs (i : Fin 5) : 2*k*g i-k^2 ≤ 16*p*f i := by
      linarith only [h i,sq_nonneg (k-g i)]
    have hh := blend_mono hu (f := fun i => 2*k*g i-k^2) (g := fun i => 16*p*f i) hs
    unfold blend at hh ⊢
    linarith only [hh]
  linarith only [ht (blend u g)]

lemma from_five {p u : ℝ} (hp : 0 < p) (hu : u ∈ Icc (0:ℝ) 1)
    {h l r : ℕ → ℝ}
    (test : ∀ i, 0 < powToBernstein h i -
      ((powToBernstein l i)^2+(powToBernstein r i)^2)/(16*p)) :
    (quartic l u)^2 ≤ 16*p*quartic h u ∧ (quartic r u)^2 ≤ 16*p*quartic h u := by
  have ht (i : Fin 5) := (div_lt_iff₀ (by positivity : 0 < 16*p)).mp (sub_pos.mp (test i))
  rw [← bernstein,← bernstein,← bernstein]
  constructor
  · exact blend_sq hu (fun i => by linarith only [ht i,sq_nonneg (powToBernstein r i)])
  · exact blend_sq hu (fun i => by linarith only [ht i,sq_nonneg (powToBernstein l i)])

def energyTail (N : ℝ[X]) (j : ℕ) :=
  ∑ k ∈ Finset.Ico (j+3) 8, ((k-j-2:ℕ):ℝ)*N.coeff k

def gradientTail (G : ℝ[X]) (j : ℕ) := -(∑ k ∈ Finset.Ico (j+2) 7, G.coeff k)

/-- Exact division in coefficient form, including u = 0 and u = 1. -/
lemma gradient_factor (G : ℝ[X]) (hd : G.natDegree ≤ 6)
    (h₀ : G.eval 0 = 0) (h₁ : G.eval 1 = 0) (u : ℝ) :
    G.eval u = u*(1-u)*quartic (gradientTail G) u := by
  have he (x : ℝ) := eval_eq_sum_range' (p := G) (show G.natDegree < 7 by omega) x
  rw [he] at h₀ h₁ ⊢
  norm_num [quartic,gradientTail,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ] at h₀ h₁ ⊢
  linear_combination (1-u)*h₀ + u*h₁

lemma energy_factor (N : ℝ[X]) (hd : N.natDegree ≤ 7)
    (h₀ : N.eval 0 = 0) (h₁ : N.eval 1 = 0) (hd₁ : N.derivative.eval 1 = 0) (u : ℝ) :
    N.eval u = u*(1-u)^2*quartic (energyTail N) u := by
  have he (x : ℝ) := eval_eq_sum_range' (p := N) (show N.natDegree < 8 by omega) x
  have hder : N.derivative.natDegree < 7 := by have := natDegree_derivative_le N; omega
  rw [he] at h₀ h₁ ⊢
  rw [eval_eq_sum_range' hder] at hd₁
  norm_num [Finset.sum_range_succ,coeff_derivative] at h₀ h₁ hd₁
  norm_num [quartic,energyTail,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ]
  linear_combination (1-u)^2*h₀ + (2*u-u^2)*h₁ + u*(u-1)*hd₁

def margin (a : ℝ) : ℝ[X] :=
  (C (1-β a)+C (β a)*X)*(C 1+C (β a)*X)^2

def excess (V : ℝ[X]) (a b c : ℝ) := V-C b-C (c-b)*(complement a)^2

def testRow (p a : ℝ) (N : ℝ[X]) (j : ℕ) :=
  energyTail N j / p^2 - (margin a).coeff j / 4000

lemma margin_factor (a u : ℝ) :
    u*(1-u)^2*(margin a).eval u = (param a).eval u*(1-(param a).eval u)^2 := by
  simp only [margin,eval_mul,eval_pow,eval_add,eval_C,eval_X,param_eval]
  ring

lemma margin_small (a : ℝ) : (margin a).natDegree < 5 := by
  have h (c : ℝ) : (C c+C (β a)*X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  exact lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add (h _) (natDegree_pow_le_of_le 2 (h _)))) (by decide)

lemma testRow_eval (p a u : ℝ) (N : ℝ[X]) :
    quartic (testRow p a N) u = quartic (energyTail N) u / p^2 - (margin a).eval u / 4000 := by
  rw [eval_eq_sum_range' (margin_small a)]
  simp only [quartic,testRow,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  ring

lemma excess_factor {V : ℝ[X]} {b c a : ℝ} (hd : V.natDegree ≤ 7)
    (h₀ : V.eval 0 = c) (h₁ : V.eval 1 = b) (hv : V.derivative.eval 1 = 0) (u : ℝ) :
    (excess V a b c).eval u = u*(1-u)^2 * quartic (energyTail (excess V a b c)) u := by
  apply energy_factor
  · have he : (V-C b).natDegree ≤ 7 := (natDegree_sub_le _ _).trans (max_le hd (by simp))
    exact (natDegree_sub_le _ _).trans (max_le he ((natDegree_C_mul_le _ _).trans
      ((natDegree_pow_le_of_le 2 (comp_degree a)).trans (by decide))))
  · simp [excess,comp_eval,param_zero,h₀]
  · simp [excess,comp_eval,param_one,h₁]
  · simp [excess,derivative_pow,comp_eval,param_one,hv]

def baseline (p b c t : ℝ) := b+(c-b)*(1-t)^2 + p^2/4000*t*(1-t)^2

lemma excess_identity {V : ℝ[X]} {p b c a : ℝ} (hp : 0 < p) (hd : V.natDegree ≤ 7)
    (h₀ : V.eval 0 = c) (h₁ : V.eval 1 = b) (hv : V.derivative.eval 1 = 0) (u : ℝ) :
    V.eval u - baseline p b c ((param a).eval u) =
    p^2*u*(1-u)^2 * quartic (testRow p a (excess V a b c)) u := by
  have he := excess_factor (a := a) hd h₀ h₁ hv u
  simp only [excess,eval_sub,eval_C,eval_mul,eval_pow,comp_eval] at he
  rw [testRow_eval,baseline,excess]
  have hmargin := margin_factor a u
  have hc (x : ℝ) : p^2*u*(1-u)^2*(x/p^2) = u*(1-u)^2*x := by field_simp
  rw [mul_sub,hc]
  have hm := congrArg (fun t : ℝ => p^2*t) hmargin
  linarith only [he,hm]

lemma square_control {p u H L : ℝ} (hp : 0 < p) (hu : u ∈ Icc (0:ℝ) 1)
    (h : L^2 ≤ 16*p*H) :
    p*(u*(1-u)*L)^2/16 ≤ p^2*u*(1-u)^2*H := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ p*u*(1-u)^2 by positivity)
  have hd : 0 ≤ p*u*(1-u)^3*L^2 := by positivity
  linarith only [he,hd]

lemma endpoint_square {p a b c u : ℝ} {V G : ℝ[X]} (hp : 0 < p)
    (hu : u ∈ Icc (0:ℝ) 1) (hd : V.natDegree ≤ 7)
    (h₀ : V.eval 0 = c) (h₁ : V.eval 1 = b) (hv : V.derivative.eval 1 = 0)
    (hg : G.natDegree ≤ 6) (hg₀ : G.eval 0 = 0) (hg₁ : G.eval 1 = 0)
    (h : (quartic (gradientTail G) u)^2 ≤ 16*p*quartic (testRow p a (excess V a b c)) u) :
    p*(G.eval u)^2/16 ≤ V.eval u - baseline p b c ((param a).eval u) := by
  rw [excess_identity hp hd h₀ h₁ hv,gradient_factor G hg hg₀ hg₁]
  exact square_control hp hu h

/-- A double node at the origin gives the quadratic supporting bound.
This is the same remainder theorem used to construct the reference curve. -/
lemma tangent_bound {f : ℝ → ℝ} {U : Set ℝ} {l r p d : ℝ}
    (hU : IsOpen U) (hs : Icc l r ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (h₀ : (0:ℝ) ∈ Icc l r) (hd : d ∈ Icc l r)
    (h₂ : ∀ x ∈ Icc l r, 8*p ≤ deriv (deriv f) x) :
    f 0+deriv f 0*d+4*p*d^2 ≤ f d := by
  let H := hermite [0] [[f 0,deriv f 0]] [0,0]
  have hj : ∀ i ∈ [0,0], ∀ j < ([0,0] : List ℕ).count i,
      (([[f 0,deriv f 0]] : List (List ℝ))[i]?.getD [])[j]?.getD 0 =
        (deriv^[j] f) (([0] : List ℝ)[i]?.getD 0)/(j.factorial:ℝ) := by
    intro i hi j hj
    simp at hi
    subst i
    have hj' : j < 2 := hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
  obtain ⟨hdeg,hc,he⟩ := hermiteWithJets f U l r [0] [[f 0,deriv f 0]] [0,0]
    hU hs hf (by simp) (by decide) (by decide) (by simpa using h₀) hj
  have ha : H.eval 0 = f 0 := hc 0 (by simp) 0 (by decide)
  have hb : H.derivative.eval 0 = deriv f 0 := hc 0 (by simp) 1 (by decide)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hb
  simp only [Nat.cast_zero,zero_add,mul_one] at hb
  have hl : H.eval d = f 0+deriv f 0*d := by
    rw [eval_eq_sum_range' (show H.natDegree < 2 from hdeg)]
    simp [Finset.sum_range_succ,coeff_zero_eq_eval_zero,ha,hb]
  obtain ⟨ξ,hξ,hr⟩ := he d hd
  change f d-H.eval d = (deriv^[2] f) ξ / (2:ℕ).factorial *
    (([0,0] : List ℕ).map fun i => d - ([0] : List ℝ)[i]?.getD 0).prod at hr
  norm_num [Nat.factorial,Function.iterate_succ_apply',hl] at hr
  linarith only [hr,mul_le_mul_of_nonneg_right (h₂ ξ hξ) (sq_nonneg d)]

def line (p x y t : ℝ) := planarEnergy p (x+t) (y+t)

lemma line_second (p x y t : ℝ) :
    deriv (deriv (line p x y)) t = deriv (deriv (line p (x+t) (y+t))) 0 := by
  have he : line p (x+t) (y+t) = fun s => line p x y (t+s) := by
    ext s
    simp only [line,add_assoc]
  have hs : deriv (line p (x+t) (y+t)) = fun s => deriv (line p x y) (t+s) := by
    rw [he]
    funext s
    exact deriv_comp_const_add _ _ _
  rw [hs,deriv_comp_const_add,add_zero]

lemma line_smooth {x y : ℝ} (hxy : x ≤ y) (p : ℝ) :
    ContDiffOn ℝ ∞ (line p x y) (Ioo (-1-x) (1-y)) := by
  intro t ht
  obtain ⟨hl,hu⟩ := ht
  have hx : 0 < 1+(x+t) := by linarith
  have hy : 0 < 1+(y+t) := by linarith
  have hx' : 0 < 2*(1-(x+t)^2) := by
    nlinarith [mul_pos hx (by linarith : 0 < 1-(x+t))]
  have hy' : 0 < 2*(1-(y+t)^2) := by
    nlinarith [mul_pos hy (by linarith : 0 < 1-(y+t))]
  have hk : 0 < 1-(x+t)*(y+t) := by
    nlinarith [mul_pos hx (by linarith : 0 < 1-(y+t)),mul_pos hy (by linarith : 0 < 1-(x+t))]
  apply ContDiffAt.contDiffWithinAt
  unfold line planarEnergy latitudeTerm
  simp only [Real.rpow_eq_pow]
  fun_prop (disch := first | exact hx.ne' | exact hy.ne' | exact hx'.ne' | exact hy'.ne' | exact hk.ne')

lemma line_bound {p x y d : ℝ} (hp : 0 < p) (hxy : DepthDomain x y)
    (hd : DepthDomain (x+d) (y+d)) :
    planarEnergy p x y - p*(deriv (line p x y) 0 / p)^2/16 ≤ planarEnergy p (x+d) (y+d) := by
  obtain ⟨hx,hxy',hy⟩ := hxy
  obtain ⟨hx',_,hy'⟩ := hd
  have hall (t : ℝ) (ht : t ∈ Icc (min 0 d) (max 0 d)) : DepthDomain (x+t) (y+t) := by
    obtain ⟨hl,hr⟩ := ht
    refine ⟨?_,by linarith,?_⟩
    · rcases min_le_iff.mp hl with h | h <;> linarith
    · rcases le_max_iff.mp hr with h | h <;> linarith
  have hs : Icc (min 0 d) (max 0 d) ⊆ Ioo (-1-x) (1-y) := by
    intro t ht
    obtain ⟨ha,_,hb⟩ := hall t ht
    exact ⟨by linarith,by linarith⟩
  have h₂ (t : ℝ) (ht : t ∈ Icc (min 0 d) (max 0 d)) :
      8*p ≤ deriv (deriv (line p x y)) t := by
    rw [line_second]
    exact rz10.2.2 p _ _ hp (hall t ht)
  have he := tangent_bound isOpen_Ioo hs (line_smooth hxy' p)
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ h₂
  rw [show line p x y 0 = planarEnergy p x y by simp [line]] at he
  change _ ≤ line p x y d
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hp.le,sq_nonneg (deriv (line p x y) 0+8*p*d)]

/-- Once the endpoint data have been supplied, this implication is
independent of how the reference polynomials were constructed. -/
lemma control {p a b c u g : ℝ} {V L R : ℝ[X]} (hp : 0 < p) (hu : u ∈ Icc (0:ℝ) 1)
    (hd : V.natDegree ≤ 7) (h₀ : V.eval 0 = c) (h₁ : V.eval 1 = b) (hv : V.derivative.eval 1 = 0)
    (hl : L.natDegree ≤ 6) (hr : R.natDegree ≤ 6)
    (hl₀ : L.eval 0 = 0) (hl₁ : L.eval 1 = 0) (hr₀ : R.eval 0 = 0) (hr₁ : R.eval 1 = 0)
    (hg : L.eval u ≤ g ∧ g ≤ R.eval u)
    (test : ∀ i, 0 < powToBernstein (testRow p a (excess V a b c)) i -
      ((powToBernstein (gradientTail L) i)^2+(powToBernstein (gradientTail R) i)^2)/(16*p)) :
    p*g^2/16 ≤ V.eval u - baseline p b c ((param a).eval u) := by
  obtain ⟨hL,hR⟩ := from_five hp hu test
  rcases le_total 0 g with h | h
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h hg.2 2) hp.le) (by norm_num)).trans
        (endpoint_square hp hu hd h₀ h₁ hv hr hr₀ hr₁ hR)
  · have hsq : g^2 ≤ (L.eval u)^2 := by
      nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hg.1) (add_nonpos (hg.1.trans h) h)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hp.le) (by norm_num)).trans
      (endpoint_square hp hu hd h₀ h₁ hv hl hl₀ hl₁ hL)

lemma square_formula {p a : ℝ} (hp : 0 < p) (ha : OptimalDepth p a) :
    squareEnergy p a = 2*(1+a)^(1-p)/a ∧
      ∀ x ∈ Icc (0:ℝ) (1/2), squareEnergy p a ≤ squareEnergy p x ∧
        (squareEnergy p x = squareEnergy p a ↔ x = a) := by
  obtain ⟨s,_,_,_,hs⟩ := rz3
  obtain ⟨_,huniq,_,he,hm,_⟩ := hs p hp
  rw [huniq a ha]
  exact ⟨he,hm⟩

lemma reference_bound {p a u : ℝ} (hp : p ∈ Icc (6:ℝ) 8) (ha : OptimalDepth p a)
    (htest : ∀ i : Fin 5, 0 < criticalGamma p a i) (hu : u ∈ Icc (0:ℝ) 1) :
    let (x,y) := criticalReferencePoint a u
    baseline p (bipyramidEnergy p) (squareEnergy p a) ((param a).eval u) ≤
      planarEnergy p x y - p*(deriv (line p x y) 0 / p)^2/16 := by
  have hp₀ : 0 < p := by linarith [hp.1]
  obtain ⟨_,_,_,_,_,_,hl,hd,h₀,h₁,hv⟩ := rz13 p a hp ha
  obtain ⟨hg,hL,hR,hL₀,hL₁,hR₀,hR₁⟩ := rz14 p a hp ha
  have hs := (square_formula hp₀ ha).1
  rw [hs] at h₀
  have ht := control (a := a) hp₀ hu hd h₀ h₁ hv hL hR hL₀ hL₁ hR₀ hR₁ (hg u hu) htest
  rw [← hs] at ht
  have he := (hl u hu).2.2.2
  exact le_sub_comm.mp (ht.trans (sub_le_sub_right he _))

lemma global_bound {p a x y : ℝ} (hp : p ∈ Icc (6:ℝ) 8) (ha : OptimalDepth p a)
    (htest : ∀ i : Fin 5, 0 < criticalGamma p a i) (hxy : DepthDomain x y) :
    baseline p (bipyramidEnergy p) (squareEnergy p a) (depthDifference x y) ≤ planarEnergy p x y := by
  obtain ⟨hx,hxy,hy⟩ := hxy
  have ht : depthDifference x y ∈ Icc (0:ℝ) 1 := by
    unfold depthDifference
    exact ⟨by positivity,by nlinarith⟩
  obtain ⟨u,hu,he⟩ := param_onto a _ ht
  have hb := reference_bound hp ha htest hu
  have h := reference_point ha hu
  cases hv : criticalReferencePoint a u with
  | mk r s =>
    rw [hv] at h hb
    obtain ⟨hd,hg,_⟩ := h
    rw [he] at hg hb
    have he' : s-r = y-x := by
      have hrs := hd.2.1
      unfold depthDifference at hg
      nlinarith
    have h₁ : r+(x-r) = x := by ring
    have h₂ : s+(x-r) = y := by linarith
    have hd' : DepthDomain (r+(x-r)) (s+(x-r)) := by rw [h₁,h₂]; exact ⟨hx,hxy,hy⟩
    have ht' := line_bound (by linarith [hp.1] : 0 < p) hd hd'
    rw [h₁,h₂] at ht'
    exact hb.trans ht'

lemma baseline_strict {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (ht' : t < 1) (b c : ℝ) :
    min b c < baseline p b c t := by
  have h₀ := sub_pos.mpr ht'
  have h₁ : 0 ≤ 1-(1-t)^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left b c) h₁
  have h₃ := mul_le_mul_of_nonneg_right (min_le_right b c) (sq_nonneg (1-t))
  have h₄ : 0 < p^2/4000*t*(1-t)^2 := by positivity
  unfold baseline
  linarith only [h₂,h₃,h₄]

lemma bipyramid (p : ℝ) : planarEnergy p 0 (1/2) = bipyramidEnergy p := by
  have he : (3/2:ℝ)^(-p) = (2/3:ℝ)^p := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2),← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num
  simp only [planarEnergy,latitudeTerm,bipyramidEnergy,Real.rpow_eq_pow]
  norm_num
  rw [he]
  ring

end Comparison
open Comparison

/-- RZ-5. The only certificate input is the five fixed strict inequalities. -/
theorem rz5 : CriticalComparison := by
  intro p a hp ha ht x y hxy b c t
  have h := global_bound hp ha ht hxy
  refine ⟨h,?_⟩
  have hp₀ : 0 < p := by linarith [hp.1]
  constructor
  · intro he
    obtain ⟨hx,hxy',hy⟩ := hxy
    rcases hxy'.eq_or_lt with rfl | hlt
    · obtain ⟨h₀,h₁⟩ := (square_formula hp₀ ha).2 x ⟨hx,hy⟩
      change squareEnergy p x = min b c at he
      change c ≤ squareEnergy p x at h₀
      have hx' : squareEnergy p x = c := le_antisymm (he.trans_le (min_le_right _ _)) h₀
      have he' := h₁.mp hx'
      exact Or.inr ⟨he',he',h₀.trans (he.trans_le (min_le_left _ _))⟩
    by_cases h₁ : y-x = 1/2
    · have hx' : x = 0 := by linarith
      have hy' : y = 1/2 := by linarith
      rw [hx',hy',bipyramid] at he
      exact Or.inl ⟨hx',hy',he.trans_le (min_le_right _ _)⟩
    have h₀ : 0 < t := by
      unfold t depthDifference
      have := sub_pos.mpr hlt
      positivity
    have h₂ : t < 1 := by
      unfold t depthDifference
      have hl : y-x < 1/2 := lt_of_le_of_ne (by linarith) h₁
      nlinarith
    exact False.elim ((baseline_strict hp₀ h₀ h₂ b c).not_ge (h.trans_eq he))
  · rintro (⟨hx,hy,hbc⟩ | ⟨hx,hy,hcb⟩)
    · rw [hx,hy,bipyramid,min_eq_left hbc]
    · rw [hx,hy,min_eq_right hcb]
      rfl

end
end FivePointMonotone.Solutions.Riesz
