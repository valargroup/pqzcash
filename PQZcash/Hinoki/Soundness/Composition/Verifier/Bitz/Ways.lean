import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Data
import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Density
import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms

/-!
# The classes of the product tree's challenges

Every challenge of the product tree of the BitZ reduction is sampled in a block behind a proof
of work: the root point, each round, sacrifice challenge and join of a layer as a block of one,
and the last block. This file gives each its class, with the term that
`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean` has for it, and bounds its chance.

* `blockWay sets count n` is the class of the blocks of `count` challenges behind their proof
  of work that have a coordinate in the set that `sets` gives it, for the log before the block
  is touched, the state that the block is sampled from, and the coordinates before. A state in
  the context of the witness binding has no block in the class. With sets of at most `n`
  elements its term is `Term.block count (n * count)`, and `blockWay_le` bounds its chance by
  the number of counted queries times the term (`Counted`: the queries of the binding points
  are not counted). `blockWay_bad` is the tie: a block of a run that was sampled behind its
  proof of work, with a coordinate in its set, makes the log bad, *or* a work in the log was
  asked before its digest, *or* two digests agree in their first 32 bytes.
* `rootTargets`, `roundTargets`, `tauTargets`, `joinTargets` and `batchTargets` are the sets of
  the five kinds of challenge, for a reading of the log and the state. The set of a state is
  written by the data that give the state (`TreeData`), so it is one set.
* `rootWay`, `roundWay`, `tauWay`, `joinWay` and `batchWay` are the classes, `treeWays` lists
  them in the order of the transcript, and `treeWays_le` bounds the chance of each.

Proved: the bounds, for any reading, any computation with a count of its counted queries, and
a grid that key generation takes. Not proved here: that a run of the verifier is bad in a class
when a challenge is in its set, which is in the file of the ties.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz.ProductTree
open scoped ENNReal NNReal NNRat

/-! ## A class of blocks with a coordinate in its set -/

open Classical in
/-- **The class of the blocks of `count` challenges with a coordinate in its set**, behind
their proof of work. `sets before s earlier` is the set of the coordinate after the coordinates
`earlier`, for the log before the block is touched and the state that the block is sampled
from. A state in the context of the witness binding has no block in the class: the challenges
of the class are sampled in another context. With sets of at most `n` elements, the term is
`Term.block count (n * count)`. -/
noncomputable def blockWay (sets : blake3.Log → Transcript → List F128 → Set F128)
    (count n : ℕ) : Way :=
  Way.ofWorkBlocks
    (fun before s block => decide (s.context ≠ .witnessBinding ∧ Hits (sets before s) block))
    (arity (3 * count)) count (n * count)

/-- **The chance of a class of blocks.** With sets of at most `n` elements, a computation with
at most `m` counted queries ends with a block of the class in its set with probability at most
`m` times `Term.block count (n * count)`. A query of a binding point is not counted: it
touches no block that the class has. -/
theorem blockWay_le {α : Type} {sets : blake3.Log → Transcript → List F128 → Set F128}
    {count n : ℕ} (hcount : 3 * count ≤ 2 ^ 64)
    (hsets : ∀ before s earlier, (sets before s earlier).ncard ≤ n) {G : Blake3Comp α}
    {m : ℕ} (hm : G.ChargeBound Counted m) :
    (G.runRandom []).toOuterMeasure {y | (blockWay sets count n).Bad y.2}
      ≤ bound (m * (blockWay sets count n).term.error) := by
  refine Way.ofWorkBlocks_charge_le ?_ (fun before s => ?_)
    (fun before t nonce x htouch hfree block => ?_) hm
  · rw [arity, Nat.size_le]
    omega
  · simp only [decide_eq_true_eq]
    rw [Nat.mul_comm n count]
    exact (Nat.mul_le_mul_right _ (Set.ncard_le_ncard fun p hp => hp.2)).trans
      (ncard_hits_mul_le count (sets before s) (hsets before s))
  · have hcontext : t.context = .witnessBinding := context_of_touchesWork htouch hfree
    rw [decide_eq_false_iff_not]
    exact fun h => h.1 hcontext

open Classical in
/-- **A block of a run with a coordinate in its set makes the log bad.** Suppose that a run
sampled a block behind its proof of work from the valid transcript `t`, which is not one of the
proofs of work nor in the context of the witness binding, and that the block has a coordinate
in its set for the log before any query that touches the block. Then the log is bad in the
class, *or* a work in it was asked before its digest came out, *or* two digests in it agree in
their first 32 bytes. -/
theorem blockWay_bad {α : Type} (G : Blake3Comp α) (O : blake3.Tables)
    {sets : blake3.Log → Transcript → List F128 → Set F128} {count n : ℕ} {t : Transcript}
    {nonce : UInt64} (ht : t.Valid) (hcontext : t.context ≠ .openingWork)
    (hapart : t.context ≠ .witnessBinding) (hcount : 0 < count)
    (hsampled : Sampled O (G.queries O) t nonce count)
    (hhit : ∀ after e before, G.logFrom O [] = after ++ e :: before →
      TouchesWork (arity (3 * count)) count before (t, nonce) e.1 →
      Hits (sets before (afterWork t nonce)) (blockOf O (afterWork t nonce) count)) :
    (blockWay sets count n).Bad (G.logFrom O []) ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  by_cases hcollision : (G.logFrom O []).HasProjCollision .transcript Transcript.half
  · exact Or.inr (Or.inr hcollision)
  rcases workHit_logFrom (accept := fun before s block =>
      decide (s.context ≠ .witnessBinding ∧ Hits (sets before s) block))
    G O ht hcontext hcount hsampled.digest hsampled.work hsampled.passes hsampled.block
    (fun after e before hlog htouch =>
      decide_eq_true ⟨hapart, hhit after e before hlog htouch⟩) with
    hhit | hguess
  · exact Or.inl ⟨hhit, hcollision⟩
  · exact Or.inr (Or.inl hguess)

/-! ## What the data of a state spell -/

/-- The messages before the product tree that the data hold. -/
def TreeData.first (d : TreeData) (compact : Bool) (layout : BitzLayout) : Bitz.Messages :=
  firstOf compact layout d.pre

/-- The root point that the data hold. -/
def TreeData.fields (d : TreeData) : List F128 := d.point.map Bitz.fieldOfBytes

/-- The layers before the challenge that the data hold. -/
def TreeData.done (d : TreeData) : List Bitz.Layer := d.layers.map RawLayer.layer

/-- The state of the layers after the layers that the data hold. -/
def TreeData.state (d : TreeData) (compact : Bool) (layout : BitzLayout) : LayerState :=
  d.done.foldl layerStep (treeStart layout (d.first compact layout) d.fields)

/-- The table of leaves for a reading, with the messages that the data hold. -/
def TreeData.leaves (d : TreeData) (compact : Bool) (layout : BitzLayout) (r : Reading) :
    ℕ → F128 :=
  leavesOf layout (d.first compact layout) r

/-- The field that step `k` after the rounds spells. -/
def TreeData.payload (d : TreeData) (k : ℕ) : F128 :=
  Bitz.fieldOfBytes (d.tail.getD k (.absorbed [])).payload

/-! ## The sets of the five kinds of challenge -/

variable (compact : Bool) (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)

/-- **The set of a coordinate of the root point**, for the log before the block is touched, the
state that the block is sampled from, and the coordinates before. The state ends with the nonce
of the block's proof of work, and what is before it is the history at the start of the product
tree, which holds the folds. -/
def rootTargets (before : blake3.Log) (s : Transcript) (earlier : List F128) : Set F128 :=
  pointBad (rootTable layout (firstOf compact layout s.history.dropLast)
      (leavesOf layout (firstOf compact layout s.history.dropLast) (reading before s)))
    (layout.grid.logColumns + 2) earlier

/-- **The set of the challenge of round `round` of layer `layer`**, for the log before the
challenge is touched and the state that it is sampled from: the set of `roundSetAt`, for the
layers and the rounds before that the state holds and the two masked fields of the round. -/
noncomputable def roundTargets (layer round : ℕ) (before : blake3.Log) (s : Transcript)
    (_ : List F128) : Set F128 :=
  dataSet (fun d => d.Shaped (layout.grid.logColumns + 2)
      ((Bitz.layerRounds layout.grid).take layer) round 2)
    (fun d => roundSetAt (clip (maskWords layout.grid) (reading before s).masks)
      ((d.rounds.map RawRound.round).foldl roundStep
        (roundStart (d.leaves compact layout (reading before s)) (d.state compact layout)
          (layout.grid.logRows - layer)))
      (d.payload 0) (d.payload 1)) s

/-- **The set of the sacrifice challenge of layer `layer`**, for the log before the challenge
is touched and the state that it is sampled from. It takes only the words of the masks. -/
noncomputable def tauTargets (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (_ : List F128) : Set F128 :=
  (RingSwitch.Gates.sacrificeSet (clip (maskWords layout.grid) (reading before s).masks)
    (2 * (Bitz.layerRounds layout.grid).sum + 6 * layer) : Set F128)

/-- **The set of the challenge that joins the children of layer `layer`**, for the log before
the challenge is touched and the state that it is sampled from: the set of `joinSetAt`, for the
layers before and the rounds of the layer that the state holds, and its two masked children. -/
def joinTargets (layer : ℕ) (before : blake3.Log) (s : Transcript) (_ : List F128) :
    Set F128 :=
  dataSet (fun d => d.Shaped (layout.grid.logColumns + 2)
      ((Bitz.layerRounds layout.grid).take layer)
      ((Bitz.layerRounds layout.grid).getD layer 0) 6)
    (fun d => joinSetAt (clip (maskWords layout.grid) (reading before s).masks)
      (d.leaves compact layout (reading before s)) (d.state compact layout)
      (layout.grid.logRows - layer) ((d.rounds.map RawRound.round).map (·.challenge))
      (d.payload 0) (d.payload 1)) s

/-- **The set of a coordinate of the last block**, for the log before the block is touched, the
state that the block is sampled from, and the coordinates before: the set of the batch of the
forms, for the root point and the layers that the state holds. -/
def batchTargets (before : blake3.Log) (s : Transcript) (earlier : List F128) : Set F128 :=
  dataSet (fun d => d.Shaped (layout.grid.logColumns + 2) (Bitz.layerRounds layout.grid) 0 0)
    (fun d => batchBad
      (batchGap layout (d.first compact layout) (reading before s).masks
        (d.leaves compact layout (reading before s)) d.fields d.done)
      (batchValues layout (d.first compact layout) (reading before s).masks d.fields d.done)
      earlier) s

/-- The set of a coordinate of the root point has at most two elements. -/
theorem ncard_rootTargets_le (before : blake3.Log) (s : Transcript) (earlier : List F128) :
    (rootTargets compact layout reading before s earlier).ncard ≤ 2 :=
  (ncard_pointBad_le _ _ _).trans (by norm_num)

/-- The set of the challenge of a round has at most two elements. -/
theorem ncard_roundTargets_le (layer round : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) :
    (roundTargets compact layout reading layer round before s earlier).ncard ≤ 2 :=
  ncard_dataSet_le (fun _ hd => hd) (fun _ => ncard_roundSetAt_le _ _ _ _) s

/-- The set of a sacrifice challenge has at most two elements. -/
theorem ncard_tauTargets_le (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) : (tauTargets layout reading layer before s earlier).ncard ≤ 2 := by
  rw [tauTargets, Set.ncard_coe_finset]
  exact (RingSwitch.Gates.card_sacrificeSet_le _ _).trans (by norm_num)

/-- The set of a join has at most two elements. -/
theorem ncard_joinTargets_le (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) :
    (joinTargets compact layout reading layer before s earlier).ncard ≤ 2 :=
  ncard_dataSet_le (fun _ hd => hd) (fun _ => ncard_joinSetAt_le _ _ _ _ _ _ _) s

/-- The set of a coordinate of the last block has at most two elements. -/
theorem ncard_batchTargets_le (before : blake3.Log) (s : Transcript) (earlier : List F128) :
    (batchTargets compact layout reading before s earlier).ncard ≤ 2 :=
  ncard_dataSet_le (fun _ hd => hd)
    (fun _ => (ncard_batchBad_le _ _ _).trans (by norm_num)) s

/-! ## The classes -/

/-- **The class of the root point**: a block of a coordinate for each bit of a column's index
and two more. -/
noncomputable def rootWay : Way :=
  blockWay (rootTargets compact layout reading) (layout.grid.logColumns + 2) 2

/-- **The class of the challenge of round `round` of layer `layer`**: a block of one. -/
noncomputable def roundWay (layer round : ℕ) : Way :=
  blockWay (roundTargets compact layout reading layer round) 1 2

/-- **The class of the sacrifice challenge of layer `layer`**: a block of one. -/
noncomputable def tauWay (layer : ℕ) : Way := blockWay (tauTargets layout reading layer) 1 2

/-- **The class of the challenge that joins the children of layer `layer`**: a block of one. -/
noncomputable def joinWay (layer : ℕ) : Way :=
  blockWay (joinTargets compact layout reading layer) 1 2

/-- **The class of the last block**: four challenges for each layer. -/
noncomputable def batchWay : Way :=
  blockWay (batchTargets compact layout reading) (4 * (layout.grid.logRows + 1)) 2

/-- **The classes of the product tree's challenges**, in the order of the transcript: the root
point, then for each layer its rounds, its sacrifice challenge and its join, then the last
block. -/
noncomputable def treeWays : List Way :=
  rootWay compact layout reading
    :: ((Bitz.layerRounds layout.grid).zipIdx.flatMap fun (count, layer) =>
        (List.range count).map (roundWay compact layout reading layer)
          ++ [tauWay layout reading layer, joinWay compact layout reading layer])
    ++ [batchWay compact layout reading]

/-- **The chance of each class of the product tree.** For a grid that key generation takes, a
computation with at most `m` counted queries ends with the log bad in a class with probability
at most `m` times the term of the class. -/
theorem treeWays_le {α : Type} (hvalid : layout.grid.valid = true) {G : Blake3Comp α}
    {m : ℕ} (hm : G.ChargeBound Counted m) :
    ∀ w ∈ treeWays compact layout reading,
      (G.runRandom []).toOuterMeasure {y | w.Bad y.2} ≤ bound (m * w.term.error) := by
  have hgrid : 7 ≤ layout.grid.logRows ∧ layout.grid.logRows + layout.grid.logColumns ≤ 25 := by
    unfold Grid.valid at hvalid
    rw [Bool.and_eq_true] at hvalid
    exact ⟨of_decide_eq_true hvalid.1, of_decide_eq_true hvalid.2⟩
  intro w hw
  rw [treeWays, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_singleton] at hw
  rcases hw with (rfl | ⟨⟨count, layer⟩, -, hw⟩) | rfl
  · exact blockWay_le (by omega) (ncard_rootTargets_le compact layout reading) hm
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨round, -, rfl⟩ | rfl | rfl
    · exact blockWay_le (by norm_num) (ncard_roundTargets_le compact layout reading _ _) hm
    · exact blockWay_le (by norm_num) (ncard_tauTargets_le layout reading _) hm
    · exact blockWay_le (by norm_num) (ncard_joinTargets_le compact layout reading _) hm
  · exact blockWay_le (by omega) (ncard_batchTargets_le compact layout reading) hm

end PQZcash.Hinoki.Composition.BitzTie
