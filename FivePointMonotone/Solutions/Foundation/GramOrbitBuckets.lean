import FivePointMonotone.Solutions.Foundation.GramOrbitCheck
import Lean.ToExpr
import Mathlib.Tactic

/-!
# Bucket checks for Gram orbit averages

This file checks the orbit average of a normalized integer polynomial without
forming the dense four-stage polynomial.  Each source monomial is paired with a
vertex permutation and a representative monomial.  Local chunks verify that the
permutation really sends the source monomial to its representative; coefficients
are then added only inside representative buckets.
-/

namespace FivePointMonotone.Solutions.Foundation
namespace GramOrbitBuckets

open FivePointMonotone.Foundation
open scoped BigOperators

noncomputable section

abbrev Poly := GramOrbitCheck.Poly
abbrev Mon := GramOrbitCheck.Mon

instance : DecidableEq Mon := fun a b =>
  decidable_of_iff (a == b) (by simp)

/-- One monomial term together with a witness permutation to its bucket representative. -/
structure MonomialWitness where
  coeff : Int
  mon : Mon
  perm : Equiv.Perm (Fin 5)
  rep : Mon

/-- Compact form of a monomial witness: the permutation is an index in the
verified `stageChoices` table. -/
structure CompactMonomialWitness where
  coeff : Int
  mon : Mon
  permCode : Fin 120
  rep : Mon

open Lean in
instance : ToExpr CompactMonomialWitness where
  toExpr w := mkApp4 (mkConst ``CompactMonomialWitness.mk)
    (toExpr w.coeff) (toExpr w.mon) (toExpr w.permCode) (toExpr w.rep)
  toTypeExpr := mkConst ``CompactMonomialWitness

theorem stageChoices_length : GramOrbitCheck.stageChoices.length = 120 := by
  decide

/-- Decode one of the 120 concrete vertex permutations. -/
def permutationAt (i : Fin 120) : Equiv.Perm (Fin 5) :=
  GramOrbitCheck.permOfChoice <|
    GramOrbitCheck.stageChoices.get
      ⟨i.val, by rw [stageChoices_length]; exact i.isLt⟩

def CompactMonomialWitness.expand (w : CompactMonomialWitness) : MonomialWitness :=
  { coeff := w.coeff, mon := w.mon, perm := permutationAt w.permCode, rep := w.rep }

/-- The orbit sum of one monomial, before multiplying by its integer coefficient. -/
def monOrbitSum (g : GramEntries) (m : Mon) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 5),
    m.denote (GramOrbitCheck.ctx g (GramOrbitCheck.permuteEdgeVar σ))

/-- Relabeling a monomial does not change its orbit sum. -/
theorem monOrbitSum_moveMon (g : GramEntries) (σ : Equiv.Perm (Fin 5)) (m : Mon) :
    monOrbitSum g (GramOrbitCheck.moveMon (GramOrbitCheck.permuteEdgeVar σ) m) =
      monOrbitSum g m := by
  unfold monOrbitSum
  trans ∑ τ : Equiv.Perm (Fin 5),
      m.denote (GramOrbitCheck.ctx g
        (GramOrbitCheck.permuteEdgeVar (τ * σ)))
  · apply Finset.sum_congr rfl
    intro τ _
    exact GramOrbitCheck.denote_moveMon
      (GramOrbitCheck.ctx g (GramOrbitCheck.permuteEdgeVar τ))
      (GramOrbitCheck.ctx g (GramOrbitCheck.permuteEdgeVar (τ * σ)))
      (GramOrbitCheck.permuteEdgeVar σ)
      (by
        intro x
        by_cases hx : x < 10
        · simp [GramOrbitCheck.ctx_get, GramOrbitCheck.moveIndex, hx,
            GramOrbitCheck.permuteEdgeVar_mul]
        · simp [GramOrbitCheck.ctx_get, GramOrbitCheck.moveIndex, hx])
      m
  · exact GramOrbitCheck.sum_mulRight
      (fun τ => m.denote
        (GramOrbitCheck.ctx g (GramOrbitCheck.permuteEdgeVar τ))) σ

/-- Extract normalized polynomial terms as `(coefficient, monomial)`. -/
def polyTerms : Poly → List (Int × Mon)
  | .num 0 => []
  | .num k => [(k, .unit)]
  | .add k m p => (k, m) :: polyTerms p

/-- A cheap deterministic code used only to choose a canonical orbit representative. -/
def monCode : Mon → Nat
  | .unit => 0
  | .mult p m => p.k * 16 ^ p.x + monCode m

/-- Generate a compact witness for one polynomial term by scanning the 120
concrete vertex permutations and choosing the least encoded relabeling. -/
def canonicalCompactWitness (term : Int × Mon) : CompactMonomialWitness :=
  let candidates : List (Fin 120 × Mon) :=
    (List.finRange 120).map fun i =>
      (i, GramOrbitCheck.moveMon
        (GramOrbitCheck.permuteEdgeVar (permutationAt i)) term.2)
  let best := candidates.foldl
    (fun best candidate => if monCode candidate.2 < monCode best.2 then candidate else best)
    (0, term.2)
  { coeff := term.1, mon := term.2, permCode := best.1, rep := best.2 }

/-- Compile-time usable witness list for a normalized polynomial. -/
def canonicalCompactWitnesses (p : Poly) : List CompactMonomialWitness :=
  (polyTerms p).map canonicalCompactWitness

set_option maxRecDepth 10000 in
/-- The orbit sum of a polynomial is the sum of its monomial orbit sums. -/
theorem orbitSum_eq_polyTerms (g : GramEntries) (p : Poly) :
    GramOrbitCheck.orbitSum g p =
      ((polyTerms p).map fun cm => (cm.1 : ℝ) * monOrbitSum g cm.2).sum := by
  induction p with
  | num k =>
      by_cases hk : k = 0
      · subst k
        simp [GramOrbitCheck.orbitSum, polyTerms,
          Lean.Grind.CommRing.Poly.denote]
      · simp [GramOrbitCheck.orbitSum, monOrbitSum, polyTerms,
          Lean.Grind.CommRing.Poly.denote, Lean.Grind.CommRing.Mon.denote,
          Finset.sum_const, Fintype.card_perm]
        ring
  | add k m p ih =>
      simp only [GramOrbitCheck.orbitSum, monOrbitSum, polyTerms,
        List.map_cons, List.sum_cons, Lean.Grind.CommRing.Poly.denote]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      change (∑ σ,
          k • Lean.Grind.CommRing.Mon.denote
            (GramOrbitCheck.ctx g (GramOrbitCheck.permuteEdgeVar σ)) m) +
          GramOrbitCheck.orbitSum g p =
        (∑ σ,
          (k : ℝ) * Lean.Grind.CommRing.Mon.denote
            (GramOrbitCheck.ctx g (GramOrbitCheck.permuteEdgeVar σ)) m) +
          (List.map
            (fun cm => (cm.1 : ℝ) * monOrbitSum g cm.2)
            (polyTerms p)).sum
      rw [← ih]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      simp [zsmul_eq_mul]

/-- Add an integer coefficient to a representative bucket. -/
def addBucket (rep : Mon) (coeff : Int) : List (Mon × Int) → List (Mon × Int)
  | [] => [(rep, coeff)]
  | (r, c) :: buckets =>
      if r == rep then (r, c + coeff) :: buckets
      else (r, c) :: addBucket rep coeff buckets

/-- Aggregate integer coefficients by representative monomial. -/
def bucketCoeffs : List MonomialWitness → List (Mon × Int)
  | [] => []
  | w :: ws => addBucket w.rep w.coeff (bucketCoeffs ws)

/-- All representative buckets have zero coefficient sum. -/
def bucketsZero (buckets : List (Mon × Int)) : Bool :=
  buckets.all fun bucket => bucket.2 == 0

theorem sum_addBucket (f : Mon → ℝ) (rep : Mon) (coeff : Int)
    (buckets : List (Mon × Int)) :
    ((addBucket rep coeff buckets).map fun bucket =>
      (bucket.2 : ℝ) * f bucket.1).sum =
      (coeff : ℝ) * f rep +
        (buckets.map fun bucket => (bucket.2 : ℝ) * f bucket.1).sum := by
  induction buckets with
  | nil => simp [addBucket]
  | cons bucket buckets ih =>
      rcases bucket with ⟨r, c⟩
      simp only [addBucket]
      split_ifs with h
      · have hr : r = rep := eq_of_beq h
        subst rep
        simp only [List.map_cons, List.sum_cons]
        push_cast
        ring
      · simp only [List.map_cons, List.sum_cons, ih]
        ring

theorem sum_bucketCoeffs (f : Mon → ℝ) (ws : List MonomialWitness) :
    ((ws.map fun w => (w.coeff : ℝ) * f w.rep).sum) =
      ((bucketCoeffs ws).map fun bucket =>
        (bucket.2 : ℝ) * f bucket.1).sum := by
  induction ws with
  | nil => simp [bucketCoeffs]
  | cons w ws ih =>
      simp only [bucketCoeffs, List.map_cons, List.sum_cons]
      rw [sum_addBucket, ih]

theorem monOrbitSum_bucketAggregate (g : GramEntries) (ws : List MonomialWitness)
    (hvalid : ∀ w ∈ ws,
      GramOrbitCheck.moveMon
        (GramOrbitCheck.permuteEdgeVar w.perm) w.mon = w.rep) :
    ((ws.map fun w => (w.coeff : ℝ) * monOrbitSum g w.mon).sum) =
      ((bucketCoeffs ws).map fun bucket =>
        (bucket.2 : ℝ) * monOrbitSum g bucket.1).sum := by
  have hmap : (ws.map fun w => (w.coeff : ℝ) * monOrbitSum g w.mon) =
      (ws.map fun w => (w.coeff : ℝ) * monOrbitSum g w.rep) := by
    apply List.map_congr_left
    intro w hw
    rw [← hvalid w hw, monOrbitSum_moveMon]
  rw [hmap, sum_bucketCoeffs]

theorem bucket_sum_eq_zero_of_all_zero (f : Mon → ℝ)
    (buckets : List (Mon × Int))
    (h : buckets.all (fun bucket => bucket.2 == 0) = true) :
    (buckets.map fun bucket => (bucket.2 : ℝ) * f bucket.1).sum = 0 := by
  induction buckets with
  | nil => simp
  | cons bucket buckets ih =>
      rcases bucket with ⟨r, c⟩
      simp only [List.all_cons, Bool.and_eq_true] at h
      have hc : c = 0 := eq_of_beq h.1
      simp [hc, ih h.2]

/--
Check one local chunk.  `terms` must be the corresponding consecutive slice of
`polyTerms p`; each witness must agree with its coefficient and monomial, and
its representative must be the relabeling of its monomial.
-/
def checkWitnessChunk :
    List (Int × Mon) → List MonomialWitness → Bool
  | [], [] => true
  | (c, m) :: terms, w :: ws =>
      (w.coeff == c) && (w.mon == m) &&
        (GramOrbitCheck.moveMon
          (GramOrbitCheck.permuteEdgeVar w.perm) w.mon == w.rep) &&
        checkWitnessChunk terms ws
  | _, _ => false

theorem checkWitnessChunk_sound {terms : List (Int × Mon)}
    {ws : List MonomialWitness} (h : checkWitnessChunk terms ws = true) :
    (ws.map fun w => (w.coeff, w.mon)) = terms ∧
      ∀ w ∈ ws,
        GramOrbitCheck.moveMon
          (GramOrbitCheck.permuteEdgeVar w.perm) w.mon = w.rep := by
  induction terms generalizing ws with
  | nil =>
      cases ws with
      | nil => simp
      | cons w ws => simp [checkWitnessChunk] at h
  | cons term terms ih =>
      rcases term with ⟨c, m⟩
      cases ws with
      | nil => simp [checkWitnessChunk] at h
      | cons w ws =>
          simp only [checkWitnessChunk, Bool.and_eq_true] at h
          rcases h with ⟨⟨⟨hc, hm⟩, hr⟩, hrest⟩
          have hc' : w.coeff = c := eq_of_beq hc
          have hm' : w.mon = m := eq_of_beq hm
          have hr' : GramOrbitCheck.moveMon
              (GramOrbitCheck.permuteEdgeVar w.perm) w.mon = w.rep :=
            eq_of_beq hr
          rcases ih hrest with ⟨hmap, hvalid⟩
          constructor
          · simp [hc', hm', hmap]
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hr'
            · exact hvalid x hx

abbrev WitnessChunk := List (Int × Mon) × List MonomialWitness

def chunksTerms (chunks : List WitnessChunk) : List (Int × Mon) :=
  chunks.flatMap fun chunk => chunk.1

def chunksWitnesses (chunks : List WitnessChunk) : List MonomialWitness :=
  chunks.flatMap fun chunk => chunk.2

def checkWitnessChunks : List WitnessChunk → Bool
  | [] => true
  | chunk :: chunks =>
      checkWitnessChunk chunk.1 chunk.2 && checkWitnessChunks chunks

theorem checkWitnessChunks_sound {chunks : List WitnessChunk}
    (h : checkWitnessChunks chunks = true) :
    (chunksWitnesses chunks).map (fun w => (w.coeff, w.mon)) = chunksTerms chunks ∧
      ∀ w ∈ chunksWitnesses chunks,
        GramOrbitCheck.moveMon
          (GramOrbitCheck.permuteEdgeVar w.perm) w.mon = w.rep := by
  induction chunks with
  | nil => simp [chunksWitnesses, chunksTerms]
  | cons chunk chunks ih =>
      rcases chunk with ⟨terms, ws⟩
      simp only [checkWitnessChunks, Bool.and_eq_true] at h
      rcases checkWitnessChunk_sound h.1 with ⟨hhead, hvalidHead⟩
      rcases ih h.2 with ⟨htail, hvalidTail⟩
      constructor
      · change List.map (fun w => (w.coeff, w.mon))
            (ws ++ chunksWitnesses chunks) =
          terms ++ chunksTerms chunks
        rw [List.map_append, hhead, htail]
      · intro w hw
        simp only [chunksWitnesses, List.flatMap_cons, List.mem_append] at hw
        rcases hw with hw | hw
        · exact hvalidHead w hw
        · exact hvalidTail w hw

/-- Fast trusted check on a normalized polynomial. -/
def checkPolyOrbitBuckets (p : Poly) (ws : List MonomialWitness) : Bool :=
  checkWitnessChunk (polyTerms p) ws && bucketsZero (bucketCoeffs ws)

/-- Chunked trusted check: local witness checks may be generated independently. -/
def checkPolyOrbitBucketsChunked
    (p : Poly) (chunks : List WitnessChunk) : Bool :=
  (chunksTerms chunks == polyTerms p) &&
    checkWitnessChunks chunks &&
    bucketsZero (bucketCoeffs (chunksWitnesses chunks))

/-- Compact trusted check on a normalized polynomial. -/
def checkPolyOrbitBucketsCompact
    (p : Poly) (ws : List CompactMonomialWitness) : Bool :=
  checkPolyOrbitBuckets p (ws.map CompactMonomialWitness.expand)

theorem orbitSum_eq_zero_of_checkPolyOrbitBuckets
    (p : Poly) (ws : List MonomialWitness)
    (h : checkPolyOrbitBuckets p ws = true) :
    ∀ g : GramEntries, GramOrbitCheck.orbitSum g p = 0 := by
  intro g
  simp only [checkPolyOrbitBuckets, Bool.and_eq_true] at h
  rcases checkWitnessChunk_sound h.1 with ⟨hterms, hvalid⟩
  rw [orbitSum_eq_polyTerms]
  rw [← hterms]
  rw [List.map_map]
  change (ws.map fun w => (w.coeff : ℝ) * monOrbitSum g w.mon).sum = 0
  rw [monOrbitSum_bucketAggregate g ws hvalid]
  exact bucket_sum_eq_zero_of_all_zero (monOrbitSum g) (bucketCoeffs ws) h.2

theorem orbitSum_eq_zero_of_checkPolyOrbitBucketsChunked
    (p : Poly) (chunks : List WitnessChunk)
    (h : checkPolyOrbitBucketsChunked p chunks = true) :
    ∀ g : GramEntries, GramOrbitCheck.orbitSum g p = 0 := by
  intro g
  simp only [checkPolyOrbitBucketsChunked, Bool.and_eq_true] at h
  rcases h with ⟨⟨htermsBool, hchunks⟩, hzero⟩
  have hterms : chunksTerms chunks = polyTerms p := eq_of_beq htermsBool
  rcases checkWitnessChunks_sound hchunks with ⟨hmap, hvalid⟩
  rw [orbitSum_eq_polyTerms, ← hterms, ← hmap, List.map_map]
  change ((chunksWitnesses chunks).map fun w =>
    (w.coeff : ℝ) * monOrbitSum g w.mon).sum = 0
  rw [monOrbitSum_bucketAggregate g (chunksWitnesses chunks) hvalid]
  exact bucket_sum_eq_zero_of_all_zero (monOrbitSum g)
    (bucketCoeffs (chunksWitnesses chunks)) hzero

theorem orbitSum_eq_zero_of_checkPolyOrbitBucketsCompact
    (p : Poly) (ws : List CompactMonomialWitness)
    (h : checkPolyOrbitBucketsCompact p ws = true) :
    ∀ g : GramEntries, GramOrbitCheck.orbitSum g p = 0 :=
  orbitSum_eq_zero_of_checkPolyOrbitBuckets p
    (ws.map CompactMonomialWitness.expand) h

/-- Bucket checker for the reflected expression syntax. -/
def checkOrbitBuckets (p : GramOrbitCheck.Expr) (ws : List MonomialWitness) : Bool :=
  checkPolyOrbitBuckets (GramOrbitCheck.toPoly p) ws

def checkOrbitBucketsCompact
    (p : GramOrbitCheck.Expr) (ws : List CompactMonomialWitness) : Bool :=
  checkPolyOrbitBucketsCompact (GramOrbitCheck.toPoly p) ws

def checkCompactWitnessChunk
    (terms : List (Int × Mon)) (ws : List CompactMonomialWitness) : Bool :=
  checkWitnessChunk terms (ws.map CompactMonomialWitness.expand)

structure CheckedWitnessChunk where
  terms : List (Int × Mon)
  witnesses : List MonomialWitness
  valid : checkWitnessChunk terms witnesses = true

structure CheckedCompactWitnessChunk where
  terms : List (Int × Mon)
  witnesses : List CompactMonomialWitness
  valid : checkCompactWitnessChunk terms witnesses = true

def CheckedCompactWitnessChunk.toChecked (chunk : CheckedCompactWitnessChunk) :
    CheckedWitnessChunk :=
  { terms := chunk.terms
    witnesses := chunk.witnesses.map CompactMonomialWitness.expand
    valid := chunk.valid }

def checkedChunkTerms (chunks : List CheckedWitnessChunk) : List (Int × Mon) :=
  chunks.flatMap fun chunk => chunk.terms

def checkedChunkWitnesses (chunks : List CheckedWitnessChunk) : List MonomialWitness :=
  chunks.flatMap fun chunk => chunk.witnesses

def checkedCompactChunksToChecked (chunks : List CheckedCompactWitnessChunk) :
    List CheckedWitnessChunk :=
  chunks.map CheckedCompactWitnessChunk.toChecked

theorem checkedChunks_sound {chunks : List CheckedWitnessChunk} :
    (checkedChunkWitnesses chunks).map (fun w => (w.coeff, w.mon)) =
        checkedChunkTerms chunks ∧
      ∀ w ∈ checkedChunkWitnesses chunks,
        GramOrbitCheck.moveMon
          (GramOrbitCheck.permuteEdgeVar w.perm) w.mon = w.rep := by
  induction chunks with
  | nil => simp [checkedChunkTerms, checkedChunkWitnesses]
  | cons chunk chunks ih =>
      rcases chunk with ⟨terms, ws, hvalid⟩
      rcases checkWitnessChunk_sound hvalid with ⟨hhead, hvalidHead⟩
      rcases ih with ⟨htail, hvalidTail⟩
      constructor
      · change List.map (fun w => (w.coeff, w.mon))
            (ws ++ checkedChunkWitnesses chunks) =
          terms ++ checkedChunkTerms chunks
        rw [List.map_append, hhead, htail]
      · intro w hw
        simp only [checkedChunkWitnesses, List.flatMap_cons, List.mem_append] at hw
        rcases hw with hw | hw
        · exact hvalidHead w hw
        · exact hvalidTail w hw

theorem orbitSum_eq_zero_of_checkedChunks
    (p : Poly) (chunks : List CheckedWitnessChunk)
    (hterms : checkedChunkTerms chunks = polyTerms p)
    (hzero : bucketsZero (bucketCoeffs (checkedChunkWitnesses chunks)) = true) :
    ∀ g : GramEntries, GramOrbitCheck.orbitSum g p = 0 := by
  intro g
  rcases checkedChunks_sound (chunks := chunks) with ⟨hmap, hvalid⟩
  rw [orbitSum_eq_polyTerms, ← hterms, ← hmap, List.map_map]
  change ((checkedChunkWitnesses chunks).map fun w =>
    (w.coeff : ℝ) * monOrbitSum g w.mon).sum = 0
  rw [monOrbitSum_bucketAggregate g (checkedChunkWitnesses chunks) hvalid]
  exact bucket_sum_eq_zero_of_all_zero (monOrbitSum g)
    (bucketCoeffs (checkedChunkWitnesses chunks)) hzero

theorem orbitSum_eq_zero_of_checkedCompactChunks
    (p : Poly) (chunks : List CheckedCompactWitnessChunk)
    (hterms : checkedChunkTerms (checkedCompactChunksToChecked chunks) = polyTerms p)
    (hzero : bucketsZero
      (bucketCoeffs (checkedChunkWitnesses (checkedCompactChunksToChecked chunks))) = true) :
    ∀ g : GramEntries, GramOrbitCheck.orbitSum g p = 0 :=
  orbitSum_eq_zero_of_checkedChunks p (checkedCompactChunksToChecked chunks) hterms hzero

theorem gramOrbitAverage_eq_zero_of_checkOrbitBuckets
    (p : GramOrbitCheck.Expr) (ws : List MonomialWitness)
    (h : checkOrbitBuckets p ws = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage (fun h => GramOrbitCheck.eval h p) g = 0 := by
  intro g hg
  have hs : ∀ i j, g i j = g j i := hg.2
  have hsum := orbitSum_eq_zero_of_checkPolyOrbitBuckets
    (GramOrbitCheck.toPoly p) ws h g
  rw [GramOrbitCheck.orbitSum_toPoly_eq_eval_sum p g hs] at hsum
  unfold gramOrbitAverage
  rw [hsum]
  norm_num

theorem checkOrbitBuckets_sound
    (p : GramOrbitCheck.Expr) (ws : List MonomialWitness)
    (h : checkOrbitBuckets p ws = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage (fun h => GramOrbitCheck.eval h p) g = 0 :=
  gramOrbitAverage_eq_zero_of_checkOrbitBuckets p ws h

theorem gramOrbitAverage_eq_zero_of_checkOrbitBucketsCompact
    (p : GramOrbitCheck.Expr) (ws : List CompactMonomialWitness)
    (h : checkOrbitBucketsCompact p ws = true) :
    ∀ g : GramEntries, UnitDiagonalSymmetric g →
      gramOrbitAverage (fun h => GramOrbitCheck.eval h p) g = 0 := by
  intro g hg
  have hs : ∀ i j, g i j = g j i := hg.2
  have hsum := orbitSum_eq_zero_of_checkPolyOrbitBucketsCompact
    (GramOrbitCheck.toPoly p) ws h g
  rw [GramOrbitCheck.orbitSum_toPoly_eq_eval_sum p g hs] at hsum
  unfold gramOrbitAverage
  rw [hsum]
  norm_num

/-! ## Tiny trusted-bucket tests -/

private def edgeMonomial (i : Nat) : Mon :=
  Lean.Grind.CommRing.Mon.ofVar i

private def awayFromZero : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 2

private def tinyWitnesses : List MonomialWitness :=
  [{ coeff := 1, mon := edgeMonomial 0, perm := 1,
      rep := edgeMonomial 0 },
    { coeff := -1, mon := edgeMonomial 4, perm := awayFromZero,
      rep := edgeMonomial 0 }]

example : checkOrbitBuckets (.sub (.var 0) (.var 4)) tinyWitnesses = true := by
  decide

example : checkOrbitBuckets (.var 0)
    [{ coeff := 1, mon := edgeMonomial 0, perm := 1,
       rep := edgeMonomial 0 }] = false := by
  decide

end

end GramOrbitBuckets
end FivePointMonotone.Solutions.Foundation
