import FivePointMonotone.Solutions.Geometry.G3
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace FivePointMonotone.Solutions.Geometry
open FivePointMonotone.Geometry Set
open scoped Topology BigOperators
noncomputable section

private abbrev coeff (d : ℝ) := (9-d^2)/4
private abbrev leftEnd (d : ℝ) := (1-d)/(3-d)
private abbrev peak (d : ℝ) := 1/(3+d)
private abbrev trough (d : ℝ) := 1/(3-d)
private abbrev rightEnd (d : ℝ) := (1+d)/(3+d)

private theorem endpoint_order {d : ℝ} (hd : 0<d) (hd' : d<1) :
    leftEnd d < peak d ∧ peak d < trough d ∧ trough d < rightEnd d := by
  have hm : 0<3-d := by linarith
  have hp : 0<3+d := by linarith
  unfold leftEnd peak trough rightEnd
  constructor
  · apply (div_lt_div_iff₀ hm hp).2; nlinarith [sq_nonneg d]
  constructor
  · apply (div_lt_div_iff₀ hp hm).2; linarith
  · apply (div_lt_div_iff₀ hm hp).2; nlinarith [mul_pos hd (sub_pos.mpr hd')]

private theorem end_values {d : ℝ} (hd : 0<d) (hd' : d<1) :
    lowerProduct d = (1-d)/(3-d)^3 ∧ upperProduct d = (1+d)/(3+d)^3 ∧
    phi (coeff d) (leftEnd d) = lowerProduct d ∧
    phi (coeff d) (rightEnd d) = upperProduct d := by
  have hm : 3-d ≠ 0 := by linarith
  have hp : 3+d ≠ 0 := by linarith
  have h1 : d-1 ≠ 0 := by linarith
  have h2 : d+1 ≠ 0 := by linarith
  have h3 : 3-d-(9-d^2)/4 ≠ 0 := by nlinarith [mul_pos (show 0<3-d by linarith) (sub_pos.mpr hd')]
  have h4 : 3+d-(9-d^2)/4 ≠ 0 := by nlinarith [sq_nonneg d]
  have h5 : 3-d-(9-d^2)/4*(1-d) ≠ 0 := by nlinarith [mul_pos (show 0<3-d by linarith) (sq_pos_of_ne_zero h2)]
  have h6 : 3+d-(9-d^2)/4*(1+d) ≠ 0 := by nlinarith [mul_pos (show 0<3+d by linarith) (sq_pos_of_ne_zero h1)]
  -- Clear the two linear denominators before expanding each rational endpoint.
  have eval' (z t r : ℝ) (ht : t ≠ 0) (hden : t-coeff d*z ≠ 0)
      (h : t*z*(2*z-t)^2 = 4*r*(t-coeff d*z)) : phi (coeff d) (z/t) = r/t^3 := by
    have h' : 1-coeff d*(z/t) ≠ 0 := by intro e; apply hden; field_simp [ht] at e; unfold coeff; linarith only [e]
    unfold phi; apply (div_eq_iff h').2; field_simp [ht]; unfold coeff at h; linarith only [h]
  have hl := eval' 1 (3-d) (1-d) hm (by simpa using h3) (by unfold coeff; ring)
  have hu := eval' 1 (3+d) (1+d) hp (by simpa using h4) (by unfold coeff; ring)
  exact ⟨hl, hu, (eval' _ _ _ hm h5 (by unfold coeff; ring)).trans hl.symm,
    (eval' _ _ _ hp h6 (by unfold coeff; ring)).trans hu.symm⟩

private theorem param_lt {d : ℝ} (hd : 0<d) (hd' : d<1) : lowerProduct d < upperProduct d := by
  obtain ⟨hl,hu,-⟩ := end_values hd hd'
  rw [hl,hu]; apply (div_lt_div_iff₀ (pow_pos (by linarith) 3) (pow_pos (by linarith) 3)).2
  nlinarith only [pow_pos hd 3]

/-- The nonnegative discriminant of the three actual weights cuts out the parameter interval. -/
private theorem product_range (u : Triple) (n : Point) (w : Fin 3 → ℝ) (hu : UnitPlaneTriple u n)
    (hw : Barycentric u w) (hp : ∀ i, 0<w i) (hd : 0<triangleLength u) :
    baryProduct w ∈ Icc (lowerProduct (triangleLength u)) (upperProduct (triangleLength u)) := by
  let d := triangleLength u
  let v := baryProduct w
  obtain ⟨_, _, hd', hpair, _⟩ := g3.cubicIdentities u n w hu hw hp
  have dl : d^2 = 3+2*triangleSigma u := by
    have symm (x y : Point) : dot x y = dot y x := by simp only [dot, mul_comm]
    have add (x y z : Point) : dot (x+y) z = dot x z + dot y z := by simp [dot, add_mul, Finset.sum_add_distrib]
    dsimp [d,triangleLength]
    have hnn (x : Point) : 0 ≤ dot x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [Real.sq_sqrt (hnn _)]
    simp only [triangleSigma, Fin.sum_univ_three, add]
    simp_rw [symm _ (u 0 + u 1 + u 2)]
    simp only [add, (hu.2.2 _).1]
    change _ = 3+2*(dot (u 1) (u 2) + dot (u 2) (u 0) + dot (u 0) (u 1))
    rw [symm (u 0) (u 2), symm (u 1) (u 0), symm (u 2) (u 1)]; ring
  have hv : 0<v := Finset.prod_pos fun i _ => hp i
  let S := w 0 + w 1 + w 2
  let B := triplePairSum w
  have hS : S=1 := by simpa [S,Fin.sum_univ_three] using hw.1
  have hB : B = 1/4+coeff d*v := by dsimp [B,v,coeff]; rw [dl,hpair]; ring
  have discr : 0 ≤ S^2*B^2 - 4*B^3 - 4*S^3*v - 27*v^2 + 18*S*B*v := by
    calc 0 ≤ ((w 0-w 1)*(w 1-w 2)*(w 2-w 0))^2 := sq_nonneg _
         _ = _ := by simp only [S,B,v,triplePairSum,baryProduct,Fin.prod_univ_three]; ring
  rw [hS,hB] at discr
  have fact : 0 ≤ v*((3-d)^3*v-(1-d))*((1+d)-(3+d)^3*v) := by
    unfold coeff at discr; linarith only [discr]
  have hm : 0<(3-d)^3 := pow_pos (by dsimp [d]; linarith) _
  have hp' : 0<(3+d)^3 := pow_pos (by dsimp [d]; linarith) _
  have bounds := param_lt hd hd'
  obtain ⟨hl,hh,-⟩ := end_values hd hd'
  change lowerProduct d < upperProduct d at bounds
  change v ∈ Icc (lowerProduct d) (upperProduct d)
  change lowerProduct d = _ at hl; change upperProduct d = _ at hh
  rw [hl,hh] at bounds ⊢
  constructor
  · by_contra! bad
    have h₁ := (lt_div_iff₀ hm).mp bad
    have h₂ := (lt_div_iff₀ hp').mp (bad.trans bounds)
    exact (not_lt_of_ge fact) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv (by linarith)) (by linarith))
  · by_contra! bad
    have h₁ := (div_lt_iff₀ hm).mp (bounds.trans bad)
    have h₂ := (div_lt_iff₀ hp').mp bad
    exact (not_lt_of_ge fact) (mul_neg_of_pos_of_neg (mul_pos hv (by linarith)) (by linarith))

private structure InverseBranch (f : ℝ → ℝ) (a b lo hi : ℝ) where
  root : ℝ → ℝ
  mem : ∀ v ∈ Icc lo hi, root v ∈ Icc a b
  interior_mem : ∀ v ∈ Ioo lo hi, root v ∈ Ioo a b
  rightInv : ∀ v ∈ Icc lo hi, f (root v) = v
  continuous : ContinuousOn root (Icc lo hi)
  differentiable : DifferentiableOn ℝ root (Ioo lo hi)

private theorem inverse_branch {f : ℝ → ℝ} {a b lo hi : ℝ} (hab : a<b)
    (hc : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b))
    (ends : (f a=lo ∧ f b=hi) ∨ (f a=hi ∧ f b=lo))
    (der : ∀ x ∈ Ioo a b, ∃ k ≠ 0, HasDerivAt f k x) : Nonempty (InverseBranch f a b lo hi) := by
  classical
  let F := (Icc a b).domRestrict f
  let : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab.le⟩⟩
  let R := Function.invFun F
  have sur : SurjOn f (Icc a b) (Icc lo hi) := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hc.surjOn_Icc (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    · exact hc.surjOn_Icc (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le)
  have inv (v) (hv : v ∈ Icc lo hi) : F (R v) = v := by
    obtain ⟨x,hx,hfx⟩ := sur hv
    exact Function.invFun_eq ⟨⟨x,hx⟩,hfx⟩
  have emb := (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding (fun x y e => Subtype.ext (hinj x.2 y.2 e))
  have cr : ContinuousOn R (Icc lo hi) := by
    rw [continuousOn_iff_continuous_domRestrict, emb.toIsInducing.continuous_iff]
    exact continuous_subtype_val.congr (fun v => (inv v v.2).symm)
  let r := fun v => (R v : ℝ)
  have cont : ContinuousOn r (Icc lo hi) := continuous_subtype_val.comp_continuousOn cr
  have intv (v) (hv : v ∈ Ioo lo hi) : r v ∈ Ioo a b := by
    have hfr : f (r v) = v := inv v (Ioo_subset_Icc_self hv)
    have he : r v ≠ a ∧ r v ≠ b := by
      rcases ends with he|he <;> constructor <;> intro h <;> rw [h] at hfr <;> rcases hv with ⟨_,_⟩ <;> grind
    exact ⟨lt_of_le_of_ne (R v).2.1 he.1.symm, lt_of_le_of_ne (R v).2.2 he.2⟩
  refine ⟨⟨r, fun v _ => (R v).2, intv, inv, cont, ?_⟩⟩
  intro v hv
  have nh := Icc_mem_nhds hv.1 hv.2
  obtain ⟨k,hk,hder⟩ := der _ (intv v hv)
  exact (HasDerivAt.of_local_left_inverse (cont.continuousAt nh) hder hk (Filter.mem_of_superset nh fun w hw => inv w hw)).differentiableAt.differentiableWithinAt

private abbrev slope (d z : ℝ) := (1-2*z)*(3-d)*(3+d)/(4*(1-coeff d*z)^2)*(z-peak d)*(z-trough d)

private theorem phi_deriv {d z : ℝ} (hd : 0<d) (hd' : d<1) (hz : z ≤ rightEnd d) :
    HasDerivAt (phi (coeff d)) (slope d z) z := by
  have hm : 3-d ≠ 0 := by linarith
  have hp : 0<3+d := by linarith
  have hc : 0 < coeff d := by unfold coeff; nlinarith [mul_pos (show 0<3-d by linarith) hp]
  have hden : 0 < 1-coeff d*z := by
    have hh := (le_div_iff₀ hp).mp hz
    have hbig : coeff d*(1+d)<3+d := by unfold coeff; nlinarith [mul_pos hp (sq_pos_of_ne_zero (show d-1 ≠ 0 by linarith))]
    by_contra! bad
    nlinarith only [mul_le_mul_of_nonneg_left hh hc.le, hbig, mul_nonneg hp.le (show 0 ≤ coeff d*z-1 by linarith)]
  have idd := hasDerivAt_id z
  have h := (idd.mul ((idd.sub_const (1/2 : ℝ)).pow 2)).div ((hasDerivAt_const z (1:ℝ)).sub (idd.const_mul (coeff d))) hden.ne'
  convert h using 1
  · rfl
  dsimp only [id_eq, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  unfold slope peak trough
  field_simp [hm,hp.ne',hden.ne']; congr 1; ring

private theorem phi_sign {d z : ℝ} (hd : 0<d) (hd' : d<1) (hz : z ≤ rightEnd d) :
    0 < (1-2*z)*(3-d)*(3+d)/(4*(1-coeff d*z)^2) := by
  have hp : 0<3+d := by linarith
  have hh := (le_div_iff₀ hp).mp hz
  have hh' : z < 1/2 := hz.trans_lt ((div_lt_iff₀ hp).mpr (by linarith))
  have den : 1-coeff d*z ≠ 0 := by
    intro he
    have hc : 0 < coeff d := by unfold coeff; nlinarith [mul_pos (show 0<3-d by linarith) hp]
    have h := mul_le_mul_of_nonneg_left hh hc.le
    have e : (coeff d*z)*(3+d) = 3+d := by rw [show coeff d*z=1 by linarith]; ring
    unfold coeff at h e
    nlinarith only [h,e,mul_pos hp (sq_pos_of_ne_zero (show d-1 ≠ 0 by linarith))]
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hp) (mul_pos (by norm_num) (sq_pos_of_ne_zero den))

private theorem three_root_factor (C v x y w z : ℝ) (hxy : x<y) (hyw : y<w)
    (hx : cubicQ C v x=0) (hy : cubicQ C v y=0) (hw : cubicQ C v w=0) :
    cubicQ C v z = (z-x)*(z-y)*(z-w) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy.ne)
    (sub_ne_zero.mpr (hxy.trans hyw).ne)) (sub_ne_zero.mpr hyw.ne))
  unfold cubicQ at *
  linear_combination (z-y)*(z-w)*(y-w)*hx - (z-x)*(z-w)*(x-w)*hy + (z-x)*(z-y)*(x-y)*hw

private theorem branches_exist (d : ℝ) (hd : 0<d) (hd' : d<1) : Nonempty (TriangleBranches d) := by
  obtain ⟨hLP,hPT,hTR⟩ := endpoint_order hd hd'
  obtain ⟨_,_,hL,hR⟩ := end_values hd hd'
  have hP : phi (coeff d) (peak d) = upperProduct d := rfl
  have hT : phi (coeff d) (trough d) = lowerProduct d := rfl
  have hLH := param_lt hd hd'
  let f := phi (coeff d)
  have cont {a b : ℝ} (hb : b ≤ rightEnd d) : ContinuousOn f (Icc a b) :=
    fun z hz => (phi_deriv hd hd' (hz.2.trans hb)).continuousAt.continuousWithinAt
  have posL (z) (hz : z ∈ Ioo (leftEnd d) (peak d)) : 0<slope d z :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (phi_sign hd hd' (hz.2.trans (hPT.trans hTR)).le)
      (sub_neg.mpr hz.2)) (sub_neg.mpr (hz.2.trans hPT))
  have negM (z) (hz : z ∈ Ioo (peak d) (trough d)) : slope d z<0 :=
    mul_neg_of_pos_of_neg (mul_pos (phi_sign hd hd' (hz.2.trans hTR).le) (sub_pos.mpr hz.1)) (sub_neg.mpr hz.2)
  have posR (z) (hz : z ∈ Ioo (trough d) (rightEnd d)) : 0<slope d z :=
    mul_pos (mul_pos (phi_sign hd hd' hz.2.le) (sub_pos.mpr (hPT.trans hz.1))) (sub_pos.mpr hz.1)
  have monoL : StrictMonoOn f (Icc (leftEnd d) (peak d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (cont (hPT.trans hTR).le)
    rw [interior_Icc]; intro z hz; exact (phi_deriv hd hd' (hz.2.trans (hPT.trans hTR)).le).deriv.symm ▸ posL z hz
  have antiM : StrictAntiOn f (Icc (peak d) (trough d)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (cont hTR.le)
    rw [interior_Icc]; intro z hz; exact (phi_deriv hd hd' (hz.2.trans hTR).le).deriv.symm ▸ negM z hz
  have monoR : StrictMonoOn f (Icc (trough d) (rightEnd d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (cont le_rfl)
    rw [interior_Icc]; intro z hz; exact (phi_deriv hd hd' hz.2.le).deriv.symm ▸ posR z hz
  obtain ⟨L⟩ := inverse_branch hLP (cont (hPT.trans hTR).le) monoL.injOn (Or.inl ⟨hL,hP⟩)
    (fun z hz => ⟨_, (posL z hz).ne', phi_deriv hd hd' (hz.2.trans (hPT.trans hTR)).le⟩)
  obtain ⟨M⟩ := inverse_branch hPT (cont hTR.le) antiM.injOn (Or.inr ⟨hP,hT⟩)
    (fun z hz => ⟨_, (negM z hz).ne, phi_deriv hd hd' (hz.2.trans hTR).le⟩)
  obtain ⟨R⟩ := inverse_branch hTR (cont le_rfl) monoR.injOn (Or.inl ⟨hT,hR⟩)
    (fun z hz => ⟨_, (posR z hz).ne', phi_deriv hd hd' hz.2.le⟩)
  let root : Fin 3 → ℝ → ℝ := ![L.root, M.root, R.root]
  have pure (v z : ℝ) (hz : z ≤ rightEnd d) (h : f z=v) : cubicQ (coeff d) v z = 0 := by
    have hpos := phi_sign hd hd' hz
    have hne : 1-coeff d*z ≠ 0 := by intro e; rw [e] at hpos; norm_num at hpos
    change z*(z-1/2)^2 / (1-coeff d*z) = v at h
    exact sub_eq_zero.mpr ((div_eq_iff hne).mp h)
  have factor (z) : EqOn (fun v => cubicQ (coeff d) v z)
      (fun v => (z-L.root v)*(z-M.root v)*(z-R.root v)) (Ioo (lowerProduct d) (upperProduct d)) := by
    intro v hv
    have hv' := Ioo_subset_Icc_self hv
    exact three_root_factor _ _ _ _ _ _ ((L.interior_mem v hv).2.trans (M.interior_mem v hv).1)
      ((M.interior_mem v hv).2.trans (R.interior_mem v hv).1)
      (pure _ _ ((L.mem v hv').2.trans (hPT.trans hTR).le) (L.rightInv v hv'))
      (pure _ _ ((M.mem v hv').2.trans hTR.le) (M.rightInv v hv'))
      (pure _ _ (R.mem v hv').2 (R.rightInv v hv'))
  have lEq : leftEnd d = ((1-d)/2)/(1+(1-d)/2) := by
    unfold leftEnd
    apply (div_eq_div_iff (by linarith) (by linarith)).2
    ring
  have rEq : rightEnd d = (1-(1-d)/2)/(2-(1-d)/2) := by unfold rightEnd; apply (div_eq_div_iff (by linarith) (by linarith)).2; ring
  have tEq : trough d = 1/(2*(1+(1-d)/2)) := by unfold trough; congr 1; ring
  have hlo := left_mem_Icc.mpr hLH.le
  refine ⟨{root := root, continuous := ?_, differentiable := ?_, ordered := ?_, rootBounds := ?_, factorization := ?_, lowerValues := ?_}⟩
  · intro i; fin_cases i
    exacts [L.continuous,M.continuous,R.continuous]
  · intro i; fin_cases i
    exacts [L.differentiable,M.differentiable,R.differentiable]
  · intro v hv; apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i
    · exact (L.interior_mem v hv).2.trans (M.interior_mem v hv).1
    · exact (M.interior_mem v hv).2.trans (R.interior_mem v hv).1
  · intro v hv i; dsimp only; rw [← lEq, ← rEq]; fin_cases i
    · exact ⟨(L.mem v hv).1, (L.mem v hv).2.trans (hPT.trans hTR).le⟩
    · exact ⟨hLP.le.trans (M.mem v hv).1, (M.mem v hv).2.trans hTR.le⟩
    · exact ⟨(hLP.trans hPT).le.trans (R.mem v hv).1, (R.mem v hv).2⟩
  · intro v hv z
    have h₁ : ContinuousOn (fun v => cubicQ (coeff d) v z) (Icc (lowerProduct d) (upperProduct d)) := by unfold cubicQ; fun_prop
    have h₂ : ContinuousOn (fun v => (z-L.root v)*(z-M.root v)*(z-R.root v)) _ := ((continuousOn_const.sub L.continuous).mul (continuousOn_const.sub M.continuous)).mul (continuousOn_const.sub R.continuous)
    change cubicQ (coeff d) v z = _
    rw [Fin.prod_univ_three]
    apply (factor z).of_subset_closure h₁ h₂ Ioo_subset_Icc_self _ hv
    rw [closure_Ioo hLH.ne]
  · dsimp only; rw [← lEq, ← tEq]
    exact ⟨monoL.injOn (L.mem _ hlo) (left_mem_Icc.mpr hLP.le) ((L.rightInv _ hlo).trans hL.symm),
      antiM.injOn (M.mem _ hlo) (right_mem_Icc.mpr hPT.le) ((M.rightInv _ hlo).trans hT.symm),
      monoR.injOn (R.mem _ hlo) (left_mem_Icc.mpr hTR.le) ((R.rightInv _ hlo).trans hT.symm)⟩

/-- The discriminant bounds the weight product, and the three inverse branches realize the interval. -/
theorem g15 : CenteredTriangleBranches := ⟨product_range, branches_exist⟩

end
end FivePointMonotone.Solutions.Geometry
