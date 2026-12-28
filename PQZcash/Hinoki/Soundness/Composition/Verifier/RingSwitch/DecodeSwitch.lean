import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Decode
import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Weights

/-!
# The data of the other leads of the sixth stage, read back from the state

The spells that are computed (`Decode.lean`) of the leads that pass through the first part of
the stage, and of the two plain leads:

* behind a proof of work, read from the entries before the nonce: `roundData` (a round of the
  opening's sumcheck), `deltaData` (the 128 weights of the trace packing), `etaData` (its last
  scalar), each with its `…_reach`;
* with no proof of work, read from the last entries of the state: `betaData` (the scalar of the
  batch) and `seedData` (the seed of the weights of the bound bits), each with its `…_lead`.

The weights of the bound bits are answers of the keyed oracle, not entries: the spells skip
their entries (`Spells.bind_adds`), and no lead returns them.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join

variable {κ : Type}

/-! ## The steps -/

/-- `count` values of the trace packing, one entry each. -/
def traceValuesSpell : ℕ → List Transcript.Entry → List F128
  | 0 => fun _ => []
  | count + 1 =>
    Spell.bind 1 fieldSpell fun value => Spell.bind count (traceValuesSpell count)
      fun rest _ => value :: rest

/-- The values of the trace packing are spelled by `traceValuesSpell`. -/
theorem spells_traceValues (count : ℕ) :
    Spells count (traceValuesSpell count) fun _ : κ => traceValues count := by
  induction count with
  | zero => exact Spells.pure _
  | succ count ih =>
    exact (Spells.bind spells_field fun value =>
      Spells.or_refuse (traceZero value = true)
        (Spells.bind ih fun _ => Spells.pure _)).of_eq (by omega)

/-- The first part of the stage: for a circuit, the messages of the sumcheck over the products,
the entries of the weights of the bound bits skipped, and the scalar of the batch after the two
targets. -/
def firstSpell (setup : Setup) : List Transcript.Entry → Option (BinaryMessages × F128) :=
  match setup.circuit with
  | none => fun _ => none
  | some c =>
    Spell.bind (binaryEntries c.gates c.products) (binarySpell c.gates c.products) fun m =>
      Spell.skip (bindingEntries c)
        (Spell.bind (1 + (1 + (1 + 0)))
          (Spell.bind 1 (fun _ => ()) fun _ => Spell.bind 1 (fun _ => ()) fun _ =>
            Spell.bind 1 fieldsSpell fun sampled _ => sampled.headD 0)
          fun beta _ => some (m, beta))

/-- What leads to the end of the first part is spelled by `firstSpell`. -/
theorem spells_firstLead (setup : Setup) :
    Spells (firstEntries setup) (firstSpell setup) (firstLead setup) := by
  unfold firstLead firstEntries firstSpell
  cases setup.circuit with
  | none => exact Spells.pure none
  | some c =>
    exact Spells.bind (spells_binaryExchange _ _) fun m =>
      Spells.bind_adds (fun _ => adds_bindingStep c)
        (Spells.bind
          (Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_absorb _) fun _ =>
            Spells.bind (spells_fields 1) fun _ => Spells.pure _)
          fun _ => Spells.pure _)

/-! ## The leads through the first part -/

/-- The number of entries of what leads to a round of the opening's sumcheck. -/
def roundEntries (setup : Setup) (j : ℕ) : ℕ := firstEntries setup + (4 * j + 2 + 0)

/-- The number of entries of what leads to the block of 128 weights. -/
def deltaEntries (setup : Setup) : ℕ := firstEntries setup + (4 * setup.grid.logBits + (128 + 0))

/-- The number of entries of what leads to the last scalar. -/
def etaEntries (setup : Setup) : ℕ :=
  firstEntries setup + (4 * setup.grid.logBits + (128 + (challengeEntries 128 + (1 + 0))))

/-- What leads to a round of the opening's sumcheck: the first part, and what leads to the
challenge of the round. -/
def openingRoundSpell (setup : Setup) (j : ℕ) :
    List Transcript.Entry → Option (BinaryMessages × F128) × List Bitz.Round × F128 × F128 :=
  Spell.bind (firstEntries setup) (firstSpell setup) fun binary =>
    Spell.bind (4 * j + 2) (roundLeadSpell j) fun d _ => (binary, d)

/-- What leads to the block of 128 weights: the first part, the rounds and the values. -/
def deltaSpell (setup : Setup) :
    List Transcript.Entry → Option (BinaryMessages × F128) × List Bitz.Round × List F128 :=
  Spell.bind (firstEntries setup) (firstSpell setup) fun binary =>
    Spell.bind (4 * setup.grid.logBits) (roundsSpell setup.grid.logBits) fun rounds =>
      Spell.bind 128 (traceValuesSpell 128) fun values _ => (binary, rounds, values)

/-- What leads to the last scalar: what leads to the block of 128 weights, the block, and the
blinded combination. -/
def etaSpell (setup : Setup) : List Transcript.Entry →
    Option (BinaryMessages × F128) × List Bitz.Round × List F128 × List F128 × F128 :=
  Spell.bind (firstEntries setup) (firstSpell setup) fun binary =>
    Spell.bind (4 * setup.grid.logBits) (roundsSpell setup.grid.logBits) fun rounds =>
      Spell.bind 128 (traceValuesSpell 128) fun values =>
        Spell.bind (challengeEntries 128) challengeSpell fun delta =>
          Spell.bind 1 fieldSpell fun blinded _ => (binary, rounds, values, delta, blinded)

/-- What leads to a round of the opening's sumcheck is spelled by `openingRoundSpell`. -/
theorem spells_openingRoundLead (setup : Setup) (j : ℕ) :
    Spells (roundEntries setup j) (openingRoundSpell setup j) (openingRoundLead setup j) :=
  Spells.bind (spells_firstLead setup) fun _ =>
    Spells.bind (spells_roundLead j) fun _ => Spells.pure _

/-- What leads to the block of 128 weights is spelled by `deltaSpell`. -/
theorem spells_deltaLead (setup : Setup) :
    Spells (deltaEntries setup) (deltaSpell setup) (deltaLead setup) :=
  Spells.bind (spells_firstLead setup) fun _ => Spells.bind (spells_rounds _) fun _ =>
    Spells.bind (spells_traceValues 128) fun _ => Spells.pure _

/-- What leads to the last scalar is spelled by `etaSpell`. -/
theorem spells_etaLead (setup : Setup) :
    Spells (etaEntries setup) (etaSpell setup) (etaLead setup) :=
  Spells.bind (spells_firstLead setup) fun _ => Spells.bind (spells_rounds _) fun _ =>
    Spells.bind (spells_traceValues 128) fun _ => Spells.bind (spells_challenge 128) fun _ =>
      Spells.bind spells_field fun _ => Spells.pure _

/-- The data of the lead of a round of the opening's sumcheck at a state, read from the entries
before the nonce. -/
def roundData (setup : Setup) (j : ℕ) (s : Transcript) :
    Option (BinaryMessages × F128) × List Bitz.Round × F128 × F128 :=
  openingRoundSpell setup j (lastEntries (roundEntries setup j) (beforeWork s))

/-- The data of the lead of the block of 128 weights at a state, read from the entries before
the nonce. -/
def deltaData (setup : Setup) (s : Transcript) :
    Option (BinaryMessages × F128) × List Bitz.Round × List F128 :=
  deltaSpell setup (lastEntries (deltaEntries setup) (beforeWork s))

/-- The data of the lead of the last scalar at a state, read from the entries before the
nonce. -/
def etaData (setup : Setup) (s : Transcript) :
    Option (BinaryMessages × F128) × List Bitz.Round × List F128 × List F128 × F128 :=
  etaSpell setup (lastEntries (etaEntries setup) (beforeWork s))

/-- **A reach of a round of the opening's sumcheck has the data that `roundData` reads from
its state.** -/
theorem roundData_reach {count : ℕ} (setup : Setup) (j : ℕ)
    (i : Reach count (openingRoundLead setup j)) :
    roundData setup j (afterWork i.exchange.transcript i.nonce) = i.data :=
  (spells_openingRoundLead setup j).decode_reach i

/-- **A reach of the block of 128 weights has the data that `deltaData` reads from its
state.** -/
theorem deltaData_reach {count : ℕ} (setup : Setup) (i : Reach count (deltaLead setup)) :
    deltaData setup (afterWork i.exchange.transcript i.nonce) = i.data :=
  (spells_deltaLead setup).decode_reach i

/-- **A reach of the last scalar has the data that `etaData` reads from its state.** -/
theorem etaData_reach {count : ℕ} (setup : Setup) (i : Reach count (etaLead setup)) :
    etaData setup (afterWork i.exchange.transcript i.nonce) = i.data :=
  (spells_etaLead setup).decode_reach i

/-! ## The plain leads -/

/-- The number of entries of what leads to the scalar of the batch. -/
def betaEntries (c : Circuit) : ℕ :=
  binaryEntries c.gates c.products + (bindingEntries c + (1 + (1 + 0)))

/-- The number of entries of what leads to the seed of the weights. -/
def seedEntries (c : Circuit) : ℕ := binaryEntries c.gates c.products + (1 + 0)

/-- What leads to the scalar of the batch: the messages of the sumcheck over the products, the
entries of the weights skipped, and the two targets. -/
def betaSpell (c : Circuit) : List Transcript.Entry → BinaryMessages :=
  Spell.bind (binaryEntries c.gates c.products) (binarySpell c.gates c.products) fun m =>
    Spell.skip (bindingEntries c)
      (Spell.bind 1 (fun _ => ()) fun _ => Spell.bind 1 (fun _ => ()) fun _ _ => m)

/-- What leads to the seed of the weights: the messages of the sumcheck over the products, and
the tag. -/
def seedSpell (c : Circuit) : List Transcript.Entry → BinaryMessages :=
  Spell.bind (binaryEntries c.gates c.products) (binarySpell c.gates c.products) fun m =>
    Spell.bind 1 (fun _ => ()) fun _ _ => m

/-- What leads to the scalar of the batch is spelled by `betaSpell`. -/
theorem spells_betaLead (setup : Setup) (c : Circuit) :
    Spells (betaEntries c) (betaSpell c) (betaLead setup c) :=
  Spells.bind (spells_binaryExchange _ _) fun m =>
    Spells.bind_adds (fun _ => adds_bindingStep c)
      (Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_absorb _) fun _ =>
        Spells.pure m)

/-- What leads to the seed of the weights is spelled by `seedSpell`. -/
theorem spells_seedLead (c : Circuit) : Spells (seedEntries c) (seedSpell c) (seedLead c) :=
  Spells.bind (spells_binaryExchange _ _) fun m =>
    Spells.bind (spells_absorb fun _ => bindingTag) fun _ => Spells.pure m

/-- The data of the lead of the scalar of the batch at a state, read from its last entries. -/
def betaData (c : Circuit) (s : Transcript) : BinaryMessages :=
  betaSpell c (lastEntries (betaEntries c) s)

/-- The data of the lead of the seed of the weights at a state, read from its last entries. -/
def seedData (c : Circuit) (s : Transcript) : BinaryMessages :=
  seedSpell c (lastEntries (seedEntries c) s)

/-- **A run of the lead of the scalar of the batch has the data that `betaData` reads from the
state it leaves.** -/
theorem betaData_lead (setup : Setup) (c : Circuit) (i : Lead (betaLead setup c)) :
    betaData c i.exchange.transcript = i.data :=
  (spells_betaLead setup c).decode_lead i

/-- **A run of the lead of the seed has the data that `seedData` reads from the state it
leaves.** -/
theorem seedData_lead (c : Circuit) (i : Lead (seedLead c)) :
    seedData c i.exchange.transcript = i.data :=
  (spells_seedLead c).decode_lead i

end PQZcash.Hinoki.Composition.RingSwitchTie
