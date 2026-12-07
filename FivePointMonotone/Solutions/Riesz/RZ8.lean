import FivePointMonotone.Solutions.Riesz.RZ2
import FivePointMonotone.Solutions.Riesz.RZ4
import FivePointMonotone.Solutions.Riesz.RZ5
import FivePointMonotone.Solutions.Riesz.RZ6
import FivePointMonotone.Solutions.Riesz.RZ7
import FivePointMonotone.Solutions.Riesz.RZ16
import FivePointMonotone.Solutions.Foundation.F7

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone FivePointMonotone.Riesz Real Set
open scoped Topology
noncomputable section

namespace Transition

/-! Compare logarithmic slopes. Squaring one exponential tangent at six
replaces a second monotonicity argument for the auxiliary power bound. -/

lemma decay {p : ℝ} (hp : 6 ≤ p) :
    (5/4:ℝ)*(2/3:ℝ)^p*p^2 < 4 := by
  have hl : 1/3 ≤ log (3/2) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2/3 by norm_num)
    rw [show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num,Real.log_inv] at h
    norm_num at h
    linarith
  have hx : p/6 ≤ exp (log (3/2)*((p-6)/2)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (p-6)/2 by linarith)]
  have h := pow_le_pow_left₀ (show 0 ≤ p/6 by linarith) hx 2
  rw [sq (exp _),← Real.exp_add,← mul_add,add_halves,
    ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3/2),
    Real.rpow_sub (by norm_num),Real.rpow_ofNat] at h
  rw [show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2)]
  have ht : 0 < (3/2:ℝ)^p := by positivity
  rw [le_div_iff₀ (by norm_num)] at h
  field_simp
  linarith only [h,ht]

lemma entropy_part {p a : ℝ} (hp : 6 ≤ p) (ha : 0 < a) (h : a < 1) (hpa : 9/10 ≤ p*a) :
    3*(2/3:ℝ)^p*log (3/2) <
      6*(((1+a)*log (1+a)+(1-a)*log (1-a))/(1+a)) := by
  have h₀ : 0 < p := by linarith
  have hl := Large.log_upper (by norm_num : (1:ℝ) ≤ 3/2)
  have he := Large.entropy ha h
  have ha' : 4*(1+a) < 6*(p*a)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hp ha.le,hpa,
      mul_le_mul_of_nonneg_right hpa (show 0 ≤ p*a by positivity)]
  have hb : 3*(2/3:ℝ)^p*log (3/2)*p^2 < 4 := by
    apply lt_of_le_of_lt _ (decay hp)
    have hx : 3*log (3/2) ≤ 5/4 := by norm_num at hl; linarith
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ (2/3:ℝ)^p*p^2 by positivity)]
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg p)
  linarith only [mul_lt_mul_of_pos_right hb (show 0 < 1+a by positivity),ha',
    mul_le_mul_of_nonneg_right he (sq_nonneg p)]

lemma pole_part {p a : ℝ} (hp : 6 ≤ p) (ha : OptimalDepth p a) :
    (2:ℝ)^(-p)*log 2 ≤ 6*((1-a)/(1+a)*2^(-p)/(2+2^(-p))*log 2) := by
  have h₁ := ha.1
  have h₂ := ha.2.1
  have h₃ : (2:ℝ)^(-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h : 1 ≤ 6*((1-a)/(1+a))/(2+2^(-p)) := by
    rw [le_div_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right h₃ h₁.le]
  convert mul_le_mul_of_nonneg_right h
    (mul_nonneg (show 0 ≤ (2:ℝ)^(-p) by positivity) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))) using 1 <;> ring

def rate (p a : ℝ) :=
  ((1+a)*log (1+a)+(1-a)*log (1-a))/(1+a) +
  (1-a)/(1+a)*2^(-p)/(2+2^(-p))*log 2

def loss (p : ℝ) := 3*(2/3:ℝ)^p*log (3/2)+2^(-p)*log 2

lemma slope {p a : ℝ} (hp : 6 ≤ p) (ha : OptimalDepth p a) (hpa : 9/10 ≤ p*a) :
    loss p / bipyramidEnergy p < rate p a := by
  have h : loss p < 6*rate p a := by
    unfold loss rate
    rw [mul_add]
    exact add_lt_add_of_lt_of_le (entropy_part hp ha.1 (by linarith [ha.2.1]) hpa) (pole_part hp ha)
  have h₁ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hl : 0 ≤ loss p := by unfold loss; positivity
  have hr : 0 < rate p a := by linarith
  have hb : 6 ≤ bipyramidEnergy p := by
    unfold bipyramidEnergy
    simp only [Real.rpow_eq_pow]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rw [div_lt_iff₀ (by linarith)]
  exact h.trans_le (by rw [mul_comm (rate p a)]; exact mul_le_mul_of_nonneg_right hb hr.le)

lemma tbp_pos (p : ℝ) : 0 < bipyramidEnergy p := by
  unfold bipyramidEnergy
  simp only [Real.rpow_eq_pow]
  positivity

lemma tbp_log (p : ℝ) : HasDerivAt (fun q => log (bipyramidEnergy q))
    (-(loss p) / bipyramidEnergy p) p := by
  have h := (hasDerivAt_id' p).const_rpow (by norm_num : (0:ℝ) < 2/3)
  have g := (hasDerivAt_id' p).neg.const_rpow (by norm_num : (0:ℝ) < 2)
  have he : log (2/3) = -log (3/2) := by rw [← Real.log_inv]; norm_num
  have hd : HasDerivAt bipyramidEnergy (-(loss p)) p := by
    convert ((h.const_mul 3).const_add 6).add g using 1
    · funext x
      simp [bipyramidEnergy,Real.rpow_eq_pow]
    · simp only [loss,Pi.neg_apply,he]
      ring
  exact hd.log (tbp_pos p).ne'

def gap (s : ℝ → ℝ) (p : ℝ) :=
  log (bipyramidEnergy p) - log (squareEnergy p (s p))

def Branch (s : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → OptimalDepth p (s p) ∧ ∀ a, OptimalDepth p a → a = s p

/-- The log energy gap is strictly increasing on the full half-line.
The nonzero derivative in RZ-3 already implies differentiability here. -/
theorem comparison : ∃ s, Branch s ∧ ContinuousOn (gap s) (Ici 6) ∧
    StrictMonoOn (gap s) (Ici 6) := by
  obtain ⟨s,_,_,hm,h⟩ := rz3
  have hder (p : ℝ) (hp : p ∈ Ici (6:ℝ)) : ∃ d, HasDerivAt (gap s) d p ∧ 0 < d := by
    change 6 ≤ p at hp
    have hp₀ : 0 < p := by linarith
    have h₆ := (h 6 (by norm_num)).2.2.1 le_rfl
    have hpa : 9/10 ≤ p*s p := by
      have hm' : 6*s 6 ≤ p*s p := hm.monotoneOn (by norm_num : (6:ℝ) ∈ Ioi 0) hp₀ hp
      linarith
    obtain ⟨ha,_,_,_,_,hd⟩ := h p hp₀
    have hr := slope hp ha hpa
    have hl : 0 ≤ loss p := by
      have h₁ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)
      have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      unfold loss
      positivity
    have hr' := (div_nonneg hl (tbp_pos p).le).trans_lt hr
    let F := fun t => log (squareEnergy t (s t))
    change -deriv F p = rate p (s p) at hd
    have hs := (differentiableAt_of_deriv_ne_zero
      (show deriv F p ≠ 0 by linarith only [hd,hr'])).hasDerivAt
    refine ⟨_,(tbp_log p).sub hs,?_⟩
    rw [neg_div]
    linarith only [hd,hr]
  have hc : ContinuousOn (gap s) (Ici 6) := by
    intro p hp
    obtain ⟨_,hd,_⟩ := hder p hp
    exact hd.continuousAt.continuousWithinAt
  refine ⟨s,fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩,hc,
    strictMonoOn_of_deriv_pos (convex_Ici _) hc ?_⟩
  intro p hp
  obtain ⟨_,hd,hp'⟩ := hder p (interior_subset hp)
  exact hd.deriv.symm ▸ hp'

lemma sq_pos {p a : ℝ} (ha : OptimalDepth p a) : 0 < squareEnergy p a := by
  have h₁ := ha.1
  have h₂ := ha.2.1
  have h₃ : 0 < 1-a^2 := by nlinarith
  have h₄ : 0 < 1-a*a := by nlinarith
  unfold squareEnergy planarEnergy latitudeTerm
  simp only [Real.rpow_eq_pow]
  positivity

def Crossing (s : ℝ → ℝ) (r : ℝ) : Prop :=
  Branch s ∧ r ∈ Ioo (158/21:ℝ) (617/82) ∧ gap s r = 0 ∧ StrictMonoOn (gap s) (Ici 6)

lemma crossing : ∃ s r, Crossing s r := by
  obtain ⟨s,hs,hc,hm⟩ := comparison
  have h₁ := (hs (158/21) (by norm_num)).1
  have h₂ := (hs (617/82) (by norm_num)).1
  have hl : gap s (158/21) < 0 := sub_neg.mpr
    ((Real.log_lt_log_iff (tbp_pos _) (sq_pos h₁)).mpr (by linarith [rz16.1 _ h₁]))
  have hu : 0 < gap s (617/82) := sub_pos.mpr
    ((Real.log_lt_log_iff (sq_pos h₂) (tbp_pos _)).mpr (by linarith [rz16.2 _ h₂]))
  have hi : Icc (158/21:ℝ) (617/82) ⊆ Ici 6 :=
    fun _ h => (show (6:ℝ) ≤ 158/21 by norm_num).trans h.1
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (158/21:ℝ) ≤ 617/82)
    (hc.mono hi) (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  refine ⟨s,r,hs,⟨hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_⟩,he,hm⟩
  · exact fun e => hl.ne (e ▸ he)
  · exact fun e => hu.ne' (e ▸ he)

lemma signs {s : ℝ → ℝ} {r p : ℝ} (h : Crossing s r) (hp : 6 ≤ p) :
    (bipyramidEnergy p ≤ squareEnergy p (s p) ↔ p ≤ r) ∧
    (squareEnergy p (s p) ≤ bipyramidEnergy p ↔ r ≤ p) := by
  obtain ⟨hs,hr,he,hm⟩ := h
  have hr' : r ∈ Ici (6:ℝ) := by exact (show (6:ℝ) ≤ 158/21 by norm_num).trans hr.1.le
  have ha := (hs p (by linarith)).1
  constructor
  · rw [← Real.log_le_log_iff (tbp_pos _) (sq_pos ha),← sub_nonpos]
    exact (show gap s p ≤ 0 ↔ p ≤ r by rw [← he]; exact hm.le_iff_le hp hr')
  · rw [← Real.log_le_log_iff (sq_pos ha) (tbp_pos _),← sub_nonneg]
    exact (show 0 ≤ gap s p ↔ r ≤ p by rw [← he]; exact hm.le_iff_le hr' hp)

lemma at_tbp (p : ℝ) : planarEnergy p 0 (1/2) = bipyramidEnergy p := by
  rw [← Planar.bipyramid, tbp,Planar.open_square _ (by norm_num) (by norm_num)]

lemma depths {p a : ℝ} (ha : OptimalDepth p a) : DepthDomain a a :=
  ⟨ha.1.le,le_rfl,by linarith [ha.2.1]⟩

lemma separate {p a : ℝ} (ha : OptimalDepth p a) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 6) :
    bipyramidEnergy q < squareEnergy q a := by
  obtain ⟨hl,he⟩ := rz4 q a a hq hq' (depths ha)
  exact hl.lt_of_ne fun h => ha.1.ne' (he.mp h.symm).1

/-- The small-exponent energy itself separates the two congruence classes. -/
lemma distinct {p a : ℝ} (ha : OptimalDepth p a) : ¬ Congruent tbp (depthConfig a a) := by
  intro h
  have hn : |a| < 1 := by rw [abs_of_pos ha.1]; linarith [ha.2.1]
  have he := Foundation.f1.congruentEnergy (normalizedPotential 1) _ _ h
  rw [Planar.bipyramid,Planar.open_square _ hn hn] at he
  exact (separate ha (by norm_num : (0:ℝ) < 1) (by norm_num)).ne he

lemma between {B C t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    min B C ≤ B + (C-B)*(1-t)^2 := by
  rcases le_total B C with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  · rw [min_eq_right h]
    have ht : (1-t)^2 ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]

def winners (p r a x y : ℝ) :=
  (x = 0 ∧ y = 1/2 ∧ p ≤ r) ∨ (x = a ∧ y = a ∧ r ≤ p)

def minimum (p a : ℝ) := min (bipyramidEnergy p) (squareEnergy p a)

lemma triangle {s : ℝ → ℝ} {r p x y : ℝ} (h : Crossing s r)
    (hp : 0 < p) (hd : DepthDomain x y) :
    minimum p (s p) ≤ planarEnergy p x y ∧
    (planarEnergy p x y = minimum p (s p) ↔ winners p r (s p) x y) := by
  have ha := (h.1 p hp).1
  have hr := h.2.1
  unfold minimum winners
  rcases le_total p 6 with h₆ | h₆
  · have hpr : p < r := by linarith [hr.1]
    rw [min_eq_left (separate ha hp h₆).le]
    simpa [hpr.le,not_le.mpr hpr] using rz4 p x y hp h₆ hd
  rcases le_total p 8 with h₈ | h₈
  · obtain ⟨hl,he⟩ := rz5 p _ ⟨h₆,h₈⟩ ha (rz6 p _ ⟨h₆,h₈⟩ ha) x y hd
    have ht : 0 ≤ depthDifference x y := by unfold depthDifference; positivity
    have ht' : depthDifference x y ≤ 1 := by
      unfold depthDifference
      nlinarith [hd.1,hd.2.1,hd.2.2]
    refine ⟨(between ht ht').trans ((le_add_of_nonneg_right (by positivity)).trans hl),?_⟩
    rwa [← (signs h h₆).1,← (signs h h₆).2]
  · have hrp : r < p := by linarith [hr.2]
    obtain ⟨hl,_⟩ := rz7 p (s p) 0 (1/2) h₈ ha ⟨le_rfl,by norm_num,le_rfl⟩
    rw [at_tbp] at hl
    rw [min_eq_right hl]
    simpa [hrp.le,not_le.mpr hrp] using rz7 p (s p) x y h₈ ha hd

def classes (p r a : ℝ) (X : Config) : Prop :=
  (Congruent X tbp ∧ p ≤ r) ∨ (Congruent X (depthConfig a a) ∧ r ≤ p)

lemma depth_lt {x y : ℝ} (h : DepthDomain x y) : |x| < 1 ∧ |y| < 1 := by
  obtain ⟨hx,hxy,hy⟩ := h
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

lemma at_min {s : ℝ → ℝ} {r p : ℝ} (h : Crossing s r) (hp : 0 < p)
    {X : Config} (hm : IsMinimizer (normalizedPotential p) X) :
    energy (normalizedPotential p) X = minimum p (s p) ∧ classes p r (s p) X := by
  have ha := (h.1 p hp).1
  obtain ⟨x,y,hd,hg⟩ := rz2.2.2.2.2 p hp X hm
  obtain ⟨hx,hy⟩ := depth_lt hd
  have hn := (depth_lt (depths ha)).1
  have he := Foundation.f1.congruentEnergy (normalizedPotential p) _ _ hg
  rw [Planar.open_square _ hx hy] at he
  have ht := hm.2 tbp Foundation.f1.tbpValid
  have hs := hm.2 _ (Foundation.f1.depthValid (s p) (s p) hn hn)
  rw [Planar.bipyramid] at ht
  rw [Planar.open_square _ hn hn] at hs
  obtain ⟨hl,hiff⟩ := triangle h hp hd
  have heq : energy (normalizedPotential p) X = minimum p (s p) :=
    le_antisymm (le_min ht hs) (hl.trans_eq he.symm)
  refine ⟨heq,?_⟩
  rcases hiff.mp (he.symm.trans heq) with ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩
  · exact Or.inl ⟨hg,hr⟩
  · exact Or.inr ⟨hg,hr⟩

lemma classification {s : ℝ → ℝ} {r p : ℝ} (h : Crossing s r) (hp : 0 < p) (X : Config) :
    IsMinimizer (normalizedPotential p) X ↔ Valid X ∧ classes p r (s p) X := by
  refine ⟨fun hm => ⟨hm.1,(at_min h hp hm).2⟩,?_⟩
  rintro ⟨hX,hc⟩
  have ha := (h.1 p hp).1
  have he : energy (normalizedPotential p) X = minimum p (s p) := by
    rcases hc with ⟨hg,hr⟩ | ⟨hg,hr⟩
    · rw [Foundation.f1.congruentEnergy _ _ _ hg,Planar.bipyramid,← at_tbp]
      exact (triangle h hp (show DepthDomain 0 (1/2) from ⟨le_rfl,by norm_num,le_rfl⟩)).2.mpr
        (Or.inl ⟨rfl,rfl,hr⟩)
    · have hn := (depth_lt (depths ha)).1
      rw [Foundation.f1.congruentEnergy _ _ _ hg,Planar.open_square _ hn hn]
      exact (triangle h hp (depths ha)).2.mpr (Or.inr ⟨rfl,rfl,hr⟩)
  obtain ⟨Y,hY⟩ := rz2.2.2.2.1 p hp
  exact ⟨hX,fun Z hZ => (he.trans (at_min h hp hY).1.symm).trans_le (hY.2 Z hZ)⟩

lemma normalize (s : ℝ) (X : Config) :
    IsMinimizer (positivePotential s) X ↔ IsMinimizer (normalizedPotential (s/2)) X := by
  have he (Y : Config) (hY : Valid Y) :
      energy (positivePotential s) Y = 2^(-(s/2))*energy (normalizedPotential (s/2)) Y := by
    have hh := Planar.normalization (p := s/2) hY
    rw [show 2*(s/2) = s by ring] at hh
    exact hh
  have hc : 0 < (2:ℝ)^(-(s/2)) := by positivity
  constructor
  · intro h
    refine ⟨h.1,fun Y hY => ?_⟩
    exact (mul_le_mul_iff_right₀ hc).mp ((he X h.1).symm.trans_le ((h.2 Y hY).trans_eq (he Y hY)))
  · intro h
    refine ⟨h.1,fun Y hY => ?_⟩
    rw [he X h.1,he Y hY]
    exact mul_le_mul_of_nonneg_left (h.2 Y hY) hc.le

lemma phase {s : ℝ → ℝ} {r : ℝ} (h : Crossing s r) : PositivePhaseAt (2*r) := by
  have hr : 0 < r := by linarith [h.2.1.1]
  refine ⟨?_,?_,?_⟩
  · intro z hz hz' X
    have hzr : z/2 < r := by linarith
    rw [normalize,classification h (by linarith : 0 < z/2)]
    simp [classes,hzr.le,not_le.mpr hzr]
  · have ha := (h.1 r hr).1
    refine ⟨s r,by rwa [show 2*r/2 = r by ring],distinct ha,fun X => ?_⟩
    rw [normalize,show 2*r/2 = r by ring,classification h hr]
    simp [classes]
  · intro z hz
    have hzr : r < z/2 := by linarith
    have hp := hr.trans hzr
    refine ⟨s (z/2),(h.1 _ hp).1,fun X => ?_⟩
    rw [normalize,classification h hp]
    simp [classes,hzr.le,not_le.mpr hzr]

/-- Uniqueness does not need another energy comparison. A later coexistence
point would put the bipyramid in a square-pyramid congruence class. -/
lemma no_later {r z : ℝ} (hr : PositivePhaseAt r) (hz : PositivePhaseAt z) : ¬ r < z := by
  intro h
  obtain ⟨a,ha,hs⟩ := hr.2.2 z h
  obtain ⟨_,_,_,ht⟩ := hz.2.1
  have he : Congruent tbp tbp :=
    (Foundation.f7.congruent_iff _ _).mpr ⟨Equiv.refl _,fun _ _ => rfl⟩
  have hm := (ht tbp).mpr ⟨Foundation.f1.tbpValid,Or.inl he⟩
  exact distinct ha ((hs tbp).mp hm).2

end Transition

/-- The unique positive Riesz phase transition, with both congruence
classes at coexistence and all equality cases on either side. -/
theorem rz8 : PositivePhaseTransition := by
  obtain ⟨s,r,h⟩ := Transition.crossing
  have ht := Transition.phase h
  refine ⟨2*r,⟨⟨by linarith [h.2.1.1],by linarith [h.2.1.2]⟩,ht⟩,?_⟩
  intro z hz
  exact le_antisymm (le_of_not_gt (Transition.no_later ht hz.2))
    (le_of_not_gt (Transition.no_later hz.2 ht))

end
end FivePointMonotone.Solutions.Riesz
