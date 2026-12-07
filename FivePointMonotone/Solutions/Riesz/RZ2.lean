import FivePointMonotone.Solutions.Riesz.RZ1
import FivePointMonotone.Solutions.Geometry.G5
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases

namespace FivePointMonotone.Solutions.Riesz
open FivePointMonotone FivePointMonotone.Riesz FivePointMonotone.Geometry
open FivePointMonotone.Foundation Set Finset Filter
open scoped Matrix Topology
noncomputable section

namespace Planar

lemma normalization {p : ℝ} {X : Config} (hX : Valid X) :
    energy (positivePotential (2*p)) X = 2^(-p)*energy (normalizedPotential p) X := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := Foundation.f1.bounds X hX _ _ (Finset.mem_filter.mp he).2.ne
  simp only [positivePotential,normalizedPotential,Real.rpow_eq_pow,
    show -(2*p)/2 = -p by ring,show 2-2*ip X e.1 e.2 = 2*(1-ip X e.1 e.2) by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr h.2.le)]

lemma open_square (p : ℝ) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    energy (normalizedPotential p) (depthConfig a b) = planarEnergy p a b := by
  rw [Foundation.f1.depthEnergy_eq _ a b ha.le hb.le]
  simp only [depthEnergy,normalizedPotential,planarEnergy,latitudeTerm,sub_neg_eq_add,
    show 1-(2*a^2-1) = 2*(1-a^2) by ring,show 1-(2*b^2-1) = 2*(1-b^2) by ring]
  ring

lemma bipyramid (p : ℝ) : energy (normalizedPotential p) tbp = bipyramidEnergy p := by
  rw [tbp,open_square _ (by norm_num) (by norm_num)]
  have he : (3/2:ℝ)^(-p) = (2/3:ℝ)^p := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2),← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num
  simp only [planarEnergy,latitudeTerm,bipyramidEnergy,Real.rpow_eq_pow]
  norm_num
  rw [he]
  ring

/-- Work with closed inequalities on the ten edges. Positivity of the
cutoff implies injectivity, so there is no collision on this compact set. -/
def separated (δ : ℝ) : Set Config :=
  {X | OnSphere X ∧ ∀ e ∈ pairs, δ ≤ 1-ip X e.1 e.2}

lemma ip_cont (i j : Vertex) : Continuous (fun X : Config => ip X i j) := by
  unfold ip dot
  fun_prop

lemma compact_separated (δ : ℝ) : IsCompact (separated δ) := by
  have hc : IsClosed (separated δ) := by
    simp only [separated,OnSphere,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun e => isClosed_iInter fun _ => ?_)
    · exact isClosed_eq (ip_cont i i) continuous_const
    · exact isClosed_le continuous_const (continuous_const.sub (ip_cont e.1 e.2))
  apply (isCompact_Icc (a := fun (_ : Vertex) (_ : Fin 3) => (-1:ℝ))
    (b := fun _ _ => (1:ℝ))).of_isClosed_subset hc
  intro X hX
  have hb (i : Vertex) (k : Fin 3) : (X i k)^2 ≤ 1 := by
    rw [sq,← hX.1 i]
    exact Finset.single_le_sum (f := fun j => X i j * X i j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
  exact ⟨fun i k => show -1 ≤ X i k by nlinarith [hb i k],
    fun i k => show X i k ≤ 1 by nlinarith [hb i k]⟩

lemma valid_of_separated {δ : ℝ} (hδ : 0 < δ) {X : Config} (hx : X ∈ separated δ) : Valid X := by
  have h (i j : Vertex) (hij : i < j) : X i ≠ X j := by
    intro he
    have hh : δ ≤ 1-ip X i j := hx.2 (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    rw [ip,he,hx.1 j] at hh
    linarith
  refine ⟨hx.1,fun i j he => ?_⟩
  exact le_antisymm (le_of_not_gt fun h' => h j i h' he.symm) (le_of_not_gt fun h' => h i j h' he)

lemma separated_sublevel {p M : ℝ} (hp : 0 < p) (hM : 0 < M)
    {X : Config} (hX : Valid X) (he : energy (normalizedPotential p) X ≤ M) :
    X ∈ separated (M^((-p)⁻¹)) := by
  refine ⟨hX.1,?_⟩
  intro e h
  have gap (i : Fin 5 × Fin 5) (hi : i ∈ pairs) : 0 < 1-ip X i.1 i.2 :=
    sub_pos.mpr (Foundation.f1.bounds X hX _ _ (Finset.mem_filter.mp hi).2.ne).2
  have hs : (1-ip X e.1 e.2)^(-p) ≤ M := by
    have hf (i : Fin 5 × Fin 5) (hi : i ∈ pairs) : 0 ≤ normalizedPotential p (ip X i.1 i.2) :=
      (Real.rpow_pos_of_pos (gap i hi) (-p)).le
    exact (Finset.single_le_sum hf h).trans he
  by_contra! hlt
  have hl := Real.rpow_lt_rpow_of_neg (gap e h) hlt (neg_neg_of_pos hp)
  rw [← Real.rpow_mul hM.le,inv_mul_cancel₀ (neg_ne_zero.mpr hp.ne'),Real.rpow_one] at hl
  exact hs.not_gt hl

lemma exists_min {p : ℝ} (hp : 0 < p) : ∃ X, IsMinimizer (normalizedPotential p) X := by
  let f := normalizedPotential p
  let M := |energy f tbp|+1
  have hm : energy f tbp ≤ M := by unfold M; linarith [le_abs_self (energy f tbp)]
  have hM : 0 < M := by unfold M; positivity
  let δ := M^((-p)⁻¹)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : tbp ∈ separated δ := separated_sublevel hp hM Foundation.f1.tbpValid hm
  have hc : ContinuousOn (energy f) (separated δ) := by
    unfold energy
    apply continuousOn_finsetSum
    intro e he
    refine (rieszRegularity hp).1.1.comp (ip_cont e.1 e.2).continuousOn ?_
    intro X hX
    exact Foundation.f1.bounds X (valid_of_separated hδ hX) _ _ (Finset.mem_filter.mp he).2.ne
  obtain ⟨X,hX,hmin⟩ := (compact_separated δ).exists_isMinOn ⟨tbp,hb⟩ hc
  refine ⟨X,valid_of_separated hδ hX,?_⟩
  intro Y hY
  rcases le_total (energy f Y) M with h | h
  · exact hmin (separated_sublevel hp hM hY h)
  · exact (hmin hb).trans (hm.trans h)

/-- The normal and its scale can be read off from the half-difference.
No choice of coordinates in the fixed plane is needed. -/
lemma normal {a b : Point} (ha : dot a a = 1) (hb : dot b b = 1)
    (hab : a ≠ b) :
    let m := (1/2:ℝ) • (a+b)
    ∃ n : Point, dot n n = 1 ∧ m ∈ mirrorDisk n ∧
      a = m + Real.sqrt (1-dot m m) • n ∧ b = m - Real.sqrt (1-dot m m) • n ∧
      ∀ z : Point, dot a z = dot b z → dot n z = 0 := by
  intro m
  let d := (1/2:ℝ) • (a-b)
  have hd : d ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hab)
  have hp : 0 < d ⬝ᵥ d := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hd))
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have h₁ : d ⬝ᵥ d = 1-dot m m := by
    change d ⬝ᵥ d = 1-m ⬝ᵥ m
    unfold d m
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,sub_dotProduct,dotProduct_sub,
      add_dotProduct,dotProduct_add,ha,hb,dotProduct_comm b a]
    ring
  let r := Real.sqrt (d ⬝ᵥ d)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  let n := r⁻¹ • d
  have he : Real.sqrt (1-dot m m) • n = d := by
    rw [← h₁]
    exact smul_inv_smul₀ hr.ne' d
  refine ⟨n,?_,⟨?_,by linarith⟩,?_,?_,?_⟩
  · change (r⁻¹ • d) ⬝ᵥ (r⁻¹ • d) = 1
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
      show r^2 = d ⬝ᵥ d from Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · change n ⬝ᵥ m = 0
    unfold n d m
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,sub_dotProduct,dotProduct_add,
      ha,hb,dotProduct_comm b a]
    ring
  · rw [he]
    ext i
    simp [m,d]
    ring
  · rw [he]
    ext i
    simp [m,d]
    ring
  · intro z hz
    change a ⬝ᵥ z = b ⬝ᵥ z at hz
    change n ⬝ᵥ z = 0
    unfold n d
    simp [smul_dotProduct,sub_dotProduct,hz]

lemma five {A : Type} [AddCommMonoid A] (σ : Equiv.Perm Vertex) (g : Vertex → A) :
    ∑ i, g i = g (σ 0) + g (σ 1) + ∑ j : Fin 3, g (σ (Fin.natAdd 2 j)) := by
  rw [← Equiv.sum_comp σ g,Fin.sum_univ_add (a := 2) (b := 3),Fin.sum_univ_two]
  rfl

/-- Project the positive equilibrium to the fixed plane. Both exchanged
vertices have the same projection m, so only their total mass enters. -/
lemma centered {u : Triple} {a b n m : Point} {α β : ℝ} {w c : Fin 3 → ℝ}
    (hn : dot n n = 1) (hm : dot n m = 0) (hu : ∀ i, dot n (u i) = 0)
    (ha : a = m + Real.sqrt (1-dot m m) • n) (hb : b = m - Real.sqrt (1-dot m m) • n)
    (hk : α • a + β • b + ∑ i, w i • u i = 0)
    (hw : α+β+∑ i, w i = 1) (hp : 0 < α) (hp' : 0 < β) (hw' : ∀ i, 0 < w i)
    (hc : ∀ i, 0 ≤ c i) (hc' : ∑ i, c i = 1) (he : m = ∑ i, c i • u i) :
    PosCentered u := by
  let d : Point →ₗ[ℝ] ℝ :=
    { toFun := fun z => n ⬝ᵥ z
      map_add' := fun x y => dotProduct_add n x y
      map_smul' := fun r z => dotProduct_smul r n z }
  let P : Point →ₗ[ℝ] Point := LinearMap.id - d.smulRight n
  have hfix (z : Point) (hz : dot n z = 0) : P z = z := by
    change z - dot n z • n = z
    rw [hz,zero_smul,sub_zero]
  have hzero : P n = 0 := by
    change n - dot n n • n = 0
    rw [hn,one_smul,sub_self]
  have h := congrArg P hk
  simp only [map_add,map_smul,map_sum,map_zero,ha,hb,map_sub,hzero,smul_zero,add_zero,sub_zero,
    hfix m hm,fun i => hfix (u i) (hu i)] at h
  refine ⟨fun i => w i + (α+β)*c i,⟨?_,?_⟩,fun i =>
    add_pos_of_pos_of_nonneg (hw' i) (mul_nonneg (add_pos hp hp').le (hc i))⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,hc',mul_one,add_comm]
    exact hw
  · simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
    rw [← he,add_comm]
    simpa only [add_smul] using h

end Planar
open Planar

/-- A positive equilibrium upgrades the mirror midpoint condition to
strict centering of the fixed triangle. This implication uses no potential. -/
theorem centeredRieszMirror {X : Config} (hX : Valid X) (h : HasRieszMirror X)
    {θ : Weights} (hθ : ∀ i, 0 < θ i) (h₁ : ∑ i, θ i = 1) (h₀ : weightedSum X θ = 0) :
    ∃ (u : Triple) (n m : Point), UnitPlaneTriple u n ∧ PosCentered u ∧
      m ∈ mirrorDisk n ∧ Congruent X (mirrorConfig u n m) := by
  obtain ⟨σ,c,hs,hc,hc',he⟩ := h
  let u := fun i : Fin 3 => X (σ (Fin.natAdd 2 i))
  let m := (1/2:ℝ) • (X (σ 0)+X (σ 1))
  have hne : X (σ 0) ≠ X (σ 1) := hX.2.ne (σ.injective.ne (by decide))
  obtain ⟨n,hn,hm,ha,hb,hn'⟩ := normal (hX.1 (σ 0)) (hX.1 (σ 1)) hne
  have hfix (i : Fin 3) : dot n (u i) = 0 := hn' _ (hs i)
  have hi : Function.Injective u := by
    intro i j hij
    have heq : Fin.natAdd 2 i = Fin.natAdd 2 j := σ.injective (hX.2 hij)
    exact Fin.ext (Nat.add_left_cancel (show 2+i.val = 2+j.val from congrArg Fin.val heq))
  have hs₁ := (five σ θ).symm.trans h₁
  have hs₀ := (five σ (fun i => θ i • X i)).symm.trans h₀
  have hme : m = ∑ i, c i • u i := by
    ext k
    rw [Finset.sum_apply]
    simpa [m,u,div_eq_mul_inv,mul_comm,mul_add,add_mul] using he k
  refine ⟨u,n,m,⟨hn,hi,fun i => ⟨hX.1 _,hfix i⟩⟩,?_,hm,?_⟩
  · exact centered hn hm.1 hfix ha hb hs₀ hs₁ (hθ _) (hθ _)
      (fun i => hθ (σ (Fin.natAdd 2 i))) hc hc' hme
  · refine ⟨1,σ.symm.trans (Equiv.addRight 3),by simp,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [Matrix.one_mulVec,Equiv.trans_apply,σ.symm_apply_apply]
    fin_cases j
    · exact ha
    · exact hb
    all_goals rfl

/-- The family reduction needs only strict analyticity, smoothness at
the edges of the minimizer, and the midpoint description of its mirror. -/
theorem familyOfMirror {f : ℝ → ℝ} {X : Config} (hf : StrictAnalytic f)
    (hs : SmoothAtEdges f X) (hX : IsMinimizer f X) (h : HasRieszMirror X) :
    InFamily X := by
  have hl : IsLocalSphereMinimizer f X := ⟨hX.1,Eventually.of_forall hX.2⟩
  have hr := Geometry.g1.rank _ _ hl hs hf
  have hb := Geometry.g13.balance _ _ hl hs
  obtain ⟨D⟩ := Geometry.g2.existsData _ _ hf hX.1 hr hs hb
  obtain ⟨u,n,m,hu,⟨c,hc,hp⟩,hm,he⟩ :=
    centeredRieszMirror hX.1 h D.thetaPos D.thetaSum D.thetaKernel
  have hT : ThreeFixedCenter X := ⟨u,n,m,hu,⟨c,hc,fun i => (hp i).le⟩,hm,he⟩
  obtain ⟨a,b,hd,h₁,h₂⟩ := Geometry.g5.comparison f X hf hX.1 hT
  obtain ⟨ha,hab,hb⟩ := hd
  have hv := Foundation.f1.depthValid a b (abs_lt.mpr ⟨by linarith,by linarith⟩)
    (abs_lt.mpr ⟨by linarith,by linarith⟩)
  exact ⟨a,b,⟨ha,hab,hb⟩,h₂ (le_antisymm h₁ (hX.2 _ hv))⟩

/-- RZ-2. Positive Riesz minimizers exist and lie in the two-depth family. -/
theorem rz2 : PlanarReduction := by
  refine ⟨fun _ _ _ h => normalization h,fun p _ _ _ ha hb => open_square p ha hb,
    fun p _ => bipyramid p,fun _ hp => exists_min hp,?_⟩
  intro p hp X hX
  obtain ⟨hf,hs⟩ := rieszRegularity hp
  exact familyOfMirror hf (hs X hX.1) hX (rz1 p hp X hX)

end
end FivePointMonotone.Solutions.Riesz
