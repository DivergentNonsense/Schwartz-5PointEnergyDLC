import FivePointMonotone.TaskStatements.Geometry
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace FivePointMonotone.Solutions.Geometry

open FivePointMonotone.Geometry
open scoped BigOperators

private theorem dot_symm (x y : Point) : dot x y = dot y x := by simp only [dot, mul_comm]
private theorem dot_add_left (x y z : Point) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
private theorem dot_scale_left (a : ℝ) (x y : Point) : dot (a • x) y = a * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]
private theorem dot_sq_pair (a b : ℝ) (x y : Point) :
    dot (a • x + b • y) (a • x + b • y) =
    a^2 * dot x x + 2*a*b*dot x y + b^2*dot y y := by
  rw [dot_add_left, dot_scale_left, dot_scale_left, dot_symm x, dot_symm y,
    dot_add_left, dot_add_left, dot_scale_left, dot_scale_left, dot_scale_left,
    dot_scale_left, dot_symm y x]; ring

private theorem unit_dot_lt {x y : Point} (hx : dot x x = 1) (hy : dot y y = 1)
    (hne : x ≠ y) : dot x y < 1 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  have h : 0 < ∑ i, (x i-y i)^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, by simp, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
  simp only [dot, Fin.sum_univ_three] at hx hy h ⊢
  linarith only [hx, hy, h]

/-- Squaring the barycentric closure after isolating one vertex gives its opposite cosine. -/
private theorem cosine_law {u : Triple} {n : Point} {b : Fin 3 → ℝ}
    (hu : UnitPlaneTriple u n) (hb : Barycentric u b) (i : Fin 3) :
    b i ^ 2 = b (i+1)^2 + b (i+2)^2 + 2*b (i+1)*b (i+2)*triangleOpposite u i := by
  have hv : b (i+1) • u (i+1) + b (i+2) • u (i+2) = (-b i) • u i := by
    have hs := hb.2
    rw [Fin.sum_univ_three] at hs
    fin_cases i <;> norm_num [Fin.reduceFinMk, neg_smul] at * <;> abel_nf at * <;> linear_combination hs
  have eq := congrArg (fun x => dot x x) hv

  rw [dot_sq_pair, dot_scale_left, dot_symm (u i), dot_scale_left,
    (hu.2.2 i).1, (hu.2.2 (i+1)).1, (hu.2.2 (i+2)).1] at eq
  unfold triangleOpposite
  linarith only [eq]

private theorem sum_cyclic {b : Fin 3 → ℝ} (hb : ∑ i, b i = 1) (i : Fin 3) :
    b i + b (i+1) + b (i+2) = 1 := by
  rw [Fin.sum_univ_three] at hb
  fin_cases i <;> norm_num <;> linarith

private theorem weight_edge {u : Triple} {n : Point} {b : Fin 3 → ℝ}
    (hu : UnitPlaneTriple u n) (hb : Barycentric u b) (hp : ∀ i, 0 < b i) (i : Fin 3) :
    b i < 1/2 ∧ 2 * baryProduct b * (1-triangleOpposite u i) = b i * (1-2*b i) := by
  have hs := sum_cyclic hb.1 i
  have hc := cosine_law hu hb i
  have prodC : baryProduct b = b i * b (i+1) * b (i+2) := by
    unfold baryProduct
    rw [Fin.prod_univ_three]; fin_cases i <;> norm_num <;> ring
  have h : 2 * b (i+1) * b (i+2) * (1-triangleOpposite u i) = 1-2*b i := by
    linear_combination hc + (b (i+1) + b (i+2) + 1 - b i) * hs
  have ne : i+1 ≠ i+2 := by fin_cases i <;> decide
  have lt := unit_dot_lt (hu.2.2 (i+1)).1 (hu.2.2 (i+2)).1 (hu.2.1.ne ne)
  change triangleOpposite u i < 1 at lt
  constructor
  · have hh : 0 < 2 * b (i+1) * b (i+2) * (1-triangleOpposite u i) := by
      have := hp (i+1); have := hp (i+2); positivity
    linarith
  · rw [prodC]; linear_combination b i * h


private theorem edge_difference {u : Triple} {n : Point} {b : Fin 3 → ℝ}
    (hu : UnitPlaneTriple u n) (hb : Barycentric u b) (hp : ∀ i, 0 < b i)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    2 * baryProduct b * (triangleOpposite u i - triangleOpposite u j) =
      (b i - b j) * (1 - 2*b k) := by
  have hs : b i + b j + b k = 1 := by
    have h := hb.1
    rw [Fin.sum_univ_three] at h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
  linear_combination (weight_edge hu hb hp j).2 - (weight_edge hu hb hp i).2 + 2*(b i-b j)*hs

private theorem length_sq (u : Triple) (n : Point) (hu : UnitPlaneTriple u n) :
    dot (∑ i, u i) (∑ i, u i) = 3 + 2*triangleSigma u := by
  simp only [triangleSigma, Fin.sum_univ_three, dot_add_left]
  simp_rw [dot_symm _ (u 0 + u 1 + u 2)]
  simp only [dot_add_left, (hu.2.2 _).1]
  change _ = 3+2*(dot (u 1) (u 2) + dot (u 2) (u 0) + dot (u 0) (u 1))
  rw [dot_symm (u 0) (u 2), dot_symm (u 1) (u 0), dot_symm (u 2) (u 1)]; ring

/-- Scalar elimination of the three cosines, with the common positive denominator `2abc`. -/
private theorem cubic_scalar (a b c x y z : ℝ) (hs : a+b+c=1)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (ha' : a<1/2) (hb' : b<1/2) (hc' : c<1/2)
    (hx : 2*(a*b*c)*(1-x)=a*(1-2*a)) (hy : 2*(a*b*c)*(1-y)=b*(1-2*b))
    (hz : 2*(a*b*c)*(1-z)=c*(1-2*c)) :
    let s := x+y+z; let v := a*b*c; let p := x*y*z
    s < -1 ∧ a*b+a*c+b*c = 1/4+(3-s)/2*v ∧
    (∀ t, cubicQ ((3-s)/2) v t = (t-a)*(t-b)*(t-c)) ∧
    (∀ t, cubicP s p t = (t-x)*(t-y)*(t-z)) ∧ p = (s-1)^2/4+(1+s)/(8*v) := by
  dsimp only
  have hv : 0 < 2*(a*b*c) := by positivity
  have neg : 2*(a*b*c)*(x+y+z+1) = -(1-2*a)*(1-2*b)*(1-2*c) := by
    linear_combination -hx-hy-hz + (2*a+2*b+2*c-1)*hs
  have hsneg : x+y+z < -1 := by
    have : 0 < (1-2*a)*(1-2*b)*(1-2*c) := by
      apply mul_pos (mul_pos _ _) _ <;> linarith
    by_contra! hbad
    nlinarith only [neg, this, mul_nonneg hv.le (show 0 ≤ x+y+z+1 by linarith)]
  refine ⟨hsneg, ?_⟩
  have cx : x = 1-a*(1-2*a)/(2*(a*b*c)) := by
    have h : 1-x = a*(1-2*a)/(2*(a*b*c)) := (eq_div_iff hv.ne').2 (by linarith only [hx])
    linarith only [h]
  have cy : y = 1-b*(1-2*b)/(2*(a*b*c)) := by
    have h : 1-y = b*(1-2*b)/(2*(a*b*c)) := (eq_div_iff hv.ne').2 (by linarith only [hy])
    linarith only [h]
  have cz : z = 1-c*(1-2*c)/(2*(a*b*c)) := by
    have h : 1-z = c*(1-2*c)/(2*(a*b*c)) := (eq_div_iff hv.ne').2 (by linarith only [hz])
    linarith only [h]
  subst x; subst y; subst z
  have cc : c=1-a-b := by linarith
  have nz : 1-a-b ≠ 0 := cc ▸ hc.ne'
  subst c
  refine ⟨?_, fun t => ?_, fun t => ?_, ?_⟩
  all_goals try dsimp only [cubicP, cubicQ]
  all_goals
    field_simp [ha.ne', hb.ne', nz]; ring




private theorem unique_weights {u : Triple} {n : Point} (hu : UnitPlaneTriple u n)
    {a b : Fin 3 → ℝ} (ha : Barycentric u a) (hb : Barycentric u b) : a = b := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let p := fun i => e (u i)
  have hs : EuclideanGeometry.Cospherical (Set.range p) := by
    refine ⟨0, 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [dist_zero_right]
    have h := EuclideanSpace.real_norm_sq_eq (p i)
    have he : ∑ k, (p i k)^2 = dot (u i) (u i) := by simp only [dot, sq]; rfl
    rw [he, (hu.2.2 i).1] at h
    nlinarith [norm_nonneg (p i)]
  have hi := hs.affineIndependent (p := p) Set.Subset.rfl (e.injective.comp hu.2.1)
  have comb (w : Fin 3 → ℝ) (hw : Barycentric u w) :
      Finset.univ.affineCombination ℝ p w = 0 := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw.1 0,
      Finset.weightedVSubOfPoint_apply]
    simpa [p] using congrArg e hw.2
  exact funext fun i => (hi.affineCombination_eq_iff_eq ha.1 hb.1).mp
    ((comb a ha).trans (comb b hb).symm) i (Finset.mem_univ i)

/-- Reflect the first two coordinate vectors into the plane normal to `n`. -/
private theorem plane_frame (n : Point) (hn : dot n n = 1) :
    ∃ e f : Point, dot e e = 1 ∧ dot f f = 1 ∧ dot e f = 0 ∧ dot n e = 0 ∧ dot n f = 0 := by
  have h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [dot, Fin.sum_univ_three, sq] using hn
  by_cases pole : n 2 = 1
  · have a : n 0 = 0 := by nlinarith [sq_nonneg (n 1)]
    have b : n 1 = 0 := by nlinarith [sq_nonneg (n 0)]
    exact ⟨![1,0,0], ![0,1,0], by simp [dot, Fin.sum_univ_three, a, b]⟩
  · let d := 1 - n 2
    have hd : d ≠ 0 := by dsimp [d]; exact sub_ne_zero.mpr (Ne.symm pole)
    refine ⟨![1-(n 0)^2/d, -(n 0*n 1)/d, n 0],
      ![-(n 0*n 1)/d, 1-(n 1)^2/d, n 1], ?_⟩
    simp [dot, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hd] <;> dsimp [d] <;>
      first | linear_combination (n 0)^2*h | linear_combination (n 1)^2*h
            | linear_combination n 0*n 1*h | linear_combination -(n 0)*h
            | linear_combination -(n 1)*h

private theorem realize (n : Point) (w : Fin 3 → ℝ) (hn : dot n n = 1)
    (hs : ∑ i, w i = 1) (hw : ∀ i, 0 < w i ∧ w i < 1/2) :
    ∃ u, UnitPlaneTriple u n ∧ Barycentric u w := by
  obtain ⟨e,f,he,hf,hef,hne,hnf⟩ := plane_frame n hn
  let a := w 0; let b := w 1; let c := w 2
  have ha : 0<a := (hw 0).1
  have hb : 0<b := (hw 1).1
  have hc : 0<c := (hw 2).1
  have hsum : a+b+c=1 := by simpa [Fin.sum_univ_three, a,b,c] using hs
  have ha' : a<1/2 := (hw 0).2
  have hb' : b<1/2 := (hw 1).2
  have hc' : c<1/2 := (hw 2).2
  let q := (c^2-a^2-b^2)/(2*a*b)
  have hden : 0 < 2*a*b := by positivity
  have hq : 2*a*b*q = c^2-a^2-b^2 := by dsimp [q]; field_simp
  have qlo : -1 < q := by
    apply (lt_div_iff₀ hden).2
    nlinarith only [mul_pos (show 0<c-a+b by linarith) (show 0<c+a-b by linarith)]
  have qhi : q < 1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith only [mul_pos (show 0<a+b-c by linarith) (show 0<a+b+c by linarith)]
  let t := Real.sqrt (1-q^2)
  have hrad : 0 < 1-q^2 := by nlinarith [mul_pos (sub_pos.mpr qhi) (show 0<1+q by linarith)]
  have ht : 0<t := Real.sqrt_pos.2 hrad
  have ht2 : t^2=1-q^2 := Real.sq_sqrt hrad.le
  let plane := fun (x y : ℝ) => x • e + y • f
  have normPlane (x y : ℝ) : dot (plane x y) (plane x y) = x^2+y^2 := by
    rw [dot_sq_pair, he, hf, hef]; ring
  have inPlane (x y : ℝ) : dot n (plane x y) = 0 := by
    rw [dot_symm, dot_add_left, dot_scale_left, dot_scale_left, dot_symm e n, dot_symm f n, hne, hnf]; ring
  have snd (x y : ℝ) : dot (plane x y) f = y := by
    rw [dot_add_left, dot_scale_left, dot_scale_left, hef, hf]; ring
  let u : Triple := ![plane 1 0, plane q t, plane (-(a+b*q)/c) (-(b*t)/c)]
  have lastNeg : -(b*t)/c < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hb ht)) hc
  refine ⟨u, ⟨hn, ?_, ?_⟩, hs, ?_⟩
  · intro i j hij
    have eq := congrArg (fun x => dot x f) hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp [u, snd, hb.ne', ht.ne', hc.ne'] at eq <;> linarith
  · have unit (x y : ℝ) (h : x^2+y^2=1) :
        dot (plane x y) (plane x y) = 1 ∧ dot n (plane x y) = 0 :=
      ⟨(normPlane x y).trans h, inPlane x y⟩
    intro i
    fin_cases i
    · exact unit 1 0 (by norm_num)
    · exact unit q t (by linarith only [ht2])
    · apply unit (-(a+b*q)/c) (-(b*t)/c)
      field_simp [hc.ne']; linear_combination hq + b^2*ht2
  · rw [Fin.sum_univ_three]
    change a • plane 1 0 + b • plane q t + c • plane (-(a+b*q)/c) (-(b*t)/c) = 0
    funext k
    simp [plane, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne']; ring

/-- The four registered claims for a positively centered unit triangle. -/
theorem g3 : CenteredTriangleParameters where
  parameters := by
    rintro u n hu ⟨w,hw,hpos⟩
    exact ⟨w, ⟨hw,hpos⟩, fun _ h => unique_weights hu h.1 hw⟩
  realizesWeights := realize
  cubicIdentities := by
    intro u n b hu hb hp
    let x := triangleOpposite u
    have h := weight_edge hu hb hp
    have scalar := cubic_scalar (b 0) (b 1) (b 2) (x 0) (x 1) (x 2)
      (by simpa [Fin.sum_univ_three] using hb.1) (hp 0) (hp 1) (hp 2)
      (h 0).1 (h 1).1 (h 2).1 (by simpa [baryProduct, Fin.prod_univ_three, x] using (h 0).2)
      (by simpa [baryProduct, Fin.prod_univ_three, x] using (h 1).2)
      (by simpa [baryProduct, Fin.prod_univ_three, x] using (h 2).2)
    obtain ⟨hσ, hpair, hQ, hP, hprod⟩ := scalar
    have hSigma : triangleSigma u < -1 := by simpa [triangleSigma, Fin.sum_univ_three, x] using hσ
    refine ⟨h, hSigma, ?_, ?_⟩
    · rw [triangleLength, length_sq u n hu]
      exact (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by linarith)
    · simpa only [x, triangleSigma, baryProduct, triplePairSum, Fin.sum_univ_three,
        Fin.prod_univ_three] using And.intro hpair (And.intro hQ (And.intro hP hprod))
  oppositeDifference := fun _ _ _ hu hb hp i j k => edge_difference hu hb hp i j k

end FivePointMonotone.Solutions.Geometry
