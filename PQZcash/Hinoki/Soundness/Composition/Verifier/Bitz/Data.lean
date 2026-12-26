import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Exchange
import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Sets
import PQZcash.Hinoki.Soundness.Composition.Verifier.States

/-!
# What a state of the fifth stage's transcript holds

A challenge of the product tree is sampled from a state of the transcript of the BitZ
reduction, and its set depends on what the transcript took in before. This file says what a
state holds, and that the state fixes it.

* `firstOf compact layout pre` reads the messages before the product tree from the history
  `pre` at the start of the tree: after the header, the absorbed messages spell the folds, the
  quotient of the bridge, the three primes and the five quotients. `firstOf_append` says that
  it reads the messages of an accepted exchange.
* `TreeData` is what gives a state in the product tree: the history before the tree, the root
  point, the layers and the rounds before the challenge as bytes, the steps of the challenge's
  own layer after those rounds, and the nonce of the challenge's proof of work.
  `TreeData.history` is the history of the state.
* `TreeData.eq_of_history`: two data of the same shape with the same history are the same. So
  a state determines what was read and sampled before it, and a set that is written by the
  data is one set for a state (`ncard_dataSet_le`).
* `Reading` is what a set of the stage takes of the committed message and of the stages before
  the fifth: the bits, the words of the masks of the product tree, and the inputs of the
  reduction. `leavesOf` is the table of leaves for a reading.

Proved: the statements above. Not proved here: that a reading of a log gives the committed message.
`bitzReads` proves it for the reading `bitzReading`, or an event of two queries happened
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Reads.lean`).
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Hinoki.Bitz.ProductTree

/-! ## The messages before the product tree -/

/-- The number of messages of the header of the reduction's transcript: the first tag is there
only if the nonces are compact. -/
def headerLength (compact : Bool) : ℕ := if compact then 9 else 8

/-- The header of the reduction's transcript has `headerLength` messages. -/
theorem length_header (context : Vector UInt8 32) (proof : Proof) (grid : Grid)
    (frame : Vector UInt8 6) (compact : Bool) :
    (Bitz.header context proof grid frame compact).length = headerLength compact := by
  cases compact <;> rfl

/-- **The messages before the product tree, read from the history at its start.** After the
header, the absorbed messages are integers, least significant byte first: the folds, the
quotient of the bridge, the three primes and the quotients. The root point, the layers and the
last block are left empty. -/
def firstOf (compact : Bool) (layout : BitzLayout) (pre : List Transcript.Entry) :
    Bitz.Messages :=
  let numbers := (absorbedOf (pre.drop (headerLength compact))).map ofListLE
  { folds := numbers.take layout.folds
    bridgeQuotient := numbers.getD layout.folds 0
    primes := (numbers.drop (layout.folds + 1)).take 3
    quotients := numbers.drop (layout.folds + 4)
    point := []
    layers := []
    batch := [] }

/-- **`firstOf` reads the messages of an exchange**, from a header and steps whose absorbed
messages spell the folds, the quotient of the bridge, the primes and the quotients. -/
theorem firstOf_append {compact : Bool} {layout : BitzLayout}
    {header more : List Transcript.Entry} {m : Bitz.Messages}
    (hheader : header.length = headerLength compact)
    (hmore : (absorbedOf more).map ofListLE
      = m.folds ++ m.bridgeQuotient :: (m.primes ++ m.quotients))
    (hfolds : m.folds.length = layout.folds) (hprimes : m.primes.length = 3) :
    firstOf compact layout (header ++ more)
      = { m with point := [], layers := [], batch := [] } := by
  obtain ⟨folds, bridge, primes, quotients, point, layers, batch⟩ := m
  dsimp only at hmore hfolds hprimes
  unfold firstOf
  rw [← hheader, List.drop_left, hmore, ← hfolds]
  simp only [Bitz.Messages.mk.injEq, and_true]
  refine ⟨List.take_left, ?_, ?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    rfl
  · have hsplit : folds ++ bridge :: (primes ++ quotients)
        = (folds ++ [bridge]) ++ (primes ++ quotients) := by simp
    rw [hsplit, List.drop_left' (by simp), List.take_left' hprimes]
  · have hsplit : folds ++ bridge :: (primes ++ quotients)
        = (folds ++ [bridge] ++ primes) ++ quotients := by simp
    rw [hsplit, List.drop_left' (by simp [hprimes])]

/-! ## What gives a state in the product tree -/

/-- **What gives a state that a challenge of the product tree is sampled from**, after its
proof of work: the history at the start of the tree, the nonce and the samples of the root
point, the layers before the challenge's layer, the rounds of its layer before the challenge,
the steps of its layer after those rounds, and the nonce of the challenge's proof of work, all
as bytes. -/
structure TreeData where
  /-- The history at the start of the product tree. -/
  pre : List Transcript.Entry
  /-- The bytes of the nonce of the root point. -/
  pointNonce : List UInt8
  /-- The bytes of the samples of the root point. -/
  point : List (List UInt8)
  /-- The layers before the layer of the challenge. -/
  layers : List RawLayer
  /-- The rounds of the layer of the challenge that are before it. -/
  rounds : List RawRound
  /-- The steps of the layer of the challenge after those rounds. -/
  tail : List Transcript.Entry
  /-- The bytes of the nonce of the challenge's proof of work. -/
  nonce : List UInt8

/-- The history of the state that the data give. -/
def TreeData.history (d : TreeData) : List Transcript.Entry :=
  d.pre ++ (.absorbed d.pointNonce :: d.point.map .sampled)
    ++ d.layers.flatMap RawLayer.entries ++ d.rounds.flatMap RawRound.entries ++ d.tail
    ++ [.absorbed d.nonce]

/-- The shape of the data of a challenge: the number of coordinates of the root point, the
numbers of rounds of the layers before, the number of rounds before the challenge in its layer,
and the number of steps after them. -/
structure TreeData.Shaped (d : TreeData) (points : ℕ) (counts : List ℕ) (rounds tail : ℕ) :
    Prop where
  /-- The root point has `points` coordinates. -/
  point : d.point.length = points
  /-- The layers before have the numbers of rounds `counts`. -/
  layers : d.layers.map (·.rounds.length) = counts
  /-- There are `rounds` rounds before the challenge in its layer. -/
  rounds : d.rounds.length = rounds
  /-- There are `tail` steps after them. -/
  tail : d.tail.length = tail

/-- **A state fixes what was read and sampled before it.** Two data of the same shape that give
the same history are the same. -/
theorem TreeData.eq_of_history {d d' : TreeData} {points : ℕ} {counts : List ℕ}
    {rounds tail : ℕ} (hd : d.Shaped points counts rounds tail)
    (hd' : d'.Shaped points counts rounds tail) (h : d.history = d'.history) : d = d' := by
  obtain ⟨pre, pointNonce, point, layers, rs, tl, nonce⟩ := d
  obtain ⟨pre', pointNonce', point', layers', rs', tl', nonce'⟩ := d'
  obtain ⟨hpoint, hlayers, hrounds, htail⟩ := hd
  obtain ⟨hpoint', hlayers', hrounds', htail'⟩ := hd'
  dsimp only at hpoint hlayers hrounds htail hpoint' hlayers' hrounds' htail'
  unfold TreeData.history at h
  dsimp only at h
  obtain ⟨h, hnonce⟩ := List.append_inj' h rfl
  obtain ⟨h, htl⟩ := List.append_inj' h (by rw [htail, htail'])
  obtain ⟨h, hrs⟩ := List.append_inj' h
    (by rw [length_flatMap_rounds, length_flatMap_rounds, hrounds, hrounds'])
  obtain ⟨h, hls⟩ := List.append_inj' h (length_flatMap_layers (hlayers.trans hlayers'.symm))
  obtain ⟨hpre, hpt⟩ := List.append_inj' h (by simp [hpoint, hpoint'])
  rw [List.cons.injEq, Transcript.Entry.absorbed.injEq] at hpt
  have hpoints : point = point' :=
    List.map_injective_iff.mpr (fun a b hab => by injection hab) hpt.2
  have hnonces : nonce = nonce' := by simpa using hnonce
  rw [hpre, hpt.1, hpoints, layers_eq_of_entries (hlayers.trans hlayers'.symm) hls,
    rounds_eq_of_entries (hrounds.trans hrounds'.symm) hrs, htl, hnonces]

/-- **The set of a state, by its data**: the elements of the set `S d` of some data `d` with the
property `shape` whose history is the history of the state. -/
def dataSet (shape : TreeData → Prop) (S : TreeData → Set F128) (s : Transcript) : Set F128 :=
  {c | ∃ d : TreeData, (shape d ∧ d.history = s.history) ∧ c ∈ S d}

/-- **The set of a state is one set.** If the property fixes the shape of the data, and each
set has at most `n` elements, the set of a state has at most `n` elements. -/
theorem ncard_dataSet_le {shape : TreeData → Prop} {S : TreeData → Set F128} {points : ℕ}
    {counts : List ℕ} {rounds tail n : ℕ}
    (hshape : ∀ d, shape d → d.Shaped points counts rounds tail)
    (hS : ∀ d, (S d).ncard ≤ n) (s : Transcript) : (dataSet shape S s).ncard ≤ n := by
  refine ncard_setOf_exists_le (P := fun d : TreeData => shape d ∧ d.history = s.history)
    ?_ fun d _ => hS d
  rintro d d' ⟨hd, hhistory⟩ ⟨hd', hhistory'⟩
  rw [TreeData.eq_of_history (hshape d hd) (hshape d' hd') (hhistory.trans hhistory'.symm)]

/-! ## The reading -/

/-- **What a set of the fifth stage takes of the committed message and of the stages before**:
the bits of the message, the words of the masks of the product tree, and the inputs of the
reduction, which are computed from the claims that the two stages before it left. -/
structure Reading where
  /-- The bits of the committed message. -/
  bit : ℕ → Bool
  /-- The words of the masks of the product tree. -/
  masks : ℕ → F128
  /-- The inputs of the reduction (`Bitz.Inputs.of`). -/
  inputs : Bitz.Inputs

/-- **The table of leaves for a reading**, with the messages before the product tree. -/
def leavesOf (layout : BitzLayout) (first : Bitz.Messages) (r : Reading) : ℕ → F128 :=
  leafTable (Bitz.Powers.new (· * ·)) layout r.inputs first r.bit

/-- The table of leaves takes only the messages before the product tree. -/
theorem leavesOf_first (layout : BitzLayout) (m : Bitz.Messages) (r : Reading) :
    leavesOf layout { m with point := [], layers := [], batch := [] } r
      = leavesOf layout m r := rfl

/-- The table of the root point takes only the messages before the product tree. -/
theorem rootTable_first (layout : BitzLayout) (m : Bitz.Messages) (leaves : ℕ → F128) :
    rootTable layout { m with point := [], layers := [], batch := [] } leaves
      = rootTable layout m leaves := rfl

/-- The state before the first layer takes only the messages before the product tree, and the
root point. -/
theorem treeStart_first (layout : BitzLayout) (m : Bitz.Messages) :
    treeStart layout { m with point := [], layers := [], batch := [] } m.point
      = treeStart layout m m.point := by
  unfold treeStart
  rw [root_eq, root_eq]
  rfl

/-- The gap of the last block takes only the messages before the product tree, and the root
point. -/
theorem batchGap_first (layout : BitzLayout) (m : Bitz.Messages) (masks leaves : ℕ → F128) :
    batchGap layout { m with point := [], layers := [], batch := [] } masks leaves m.point
        m.layers
      = batchGap layout m masks leaves m.point m.layers := by
  unfold batchGap
  rw [treeStart_first]

/-- The forms of the last block take only the messages before the product tree, and the root
point. -/
theorem batchValues_first (layout : BitzLayout) (m : Bitz.Messages) (masks : ℕ → F128) :
    batchValues layout { m with point := [], layers := [], batch := [] } masks m.point m.layers
      = batchValues layout m masks m.point m.layers := by
  unfold batchValues
  rw [treeStart_first]

end PQZcash.Hinoki.Composition.BitzTie
