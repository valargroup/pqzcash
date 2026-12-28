import PQZcash.Hinoki.Relation.Bytes

/-!
# Reading back what `Relation.encode` writes

`Relation.parse` reads a compiled circuit, checks what it read, and writes it again
(`PQZcash/Hinoki/Relation/Bytes.lean`). This file splits its round trip on the bytes that
`Relation.encode` writes in two: what the checks ask of the circuit (`Relation.Compiled`),
which halo2's compiler guarantees, and that the reader reads the circuit from its bytes, to
the last byte. `Relation.parse_encode` says that the two give the round trip.

## What is proved, and what is not

Proved: `Relation.parse_encode`, and that each clause of `Relation.Compiled` is what one check
of `Relation.parse` asks.

Not proved: that `Relation.Reader.relation` reads a compiled circuit from the bytes that
`Relation.encode` writes of it. `Relation.parse_encode` takes it as the hypothesis `hread`.
-/

namespace PQZcash.Hinoki

/-- What `Relation.parse` checks of a compiled circuit that it has read, beside the bytes: the
shapes that no compiled circuit of halo2 has, and the counts of the binary circuit. The paths
are under `halo2_proofs/src/plonk/hinoki/`. -/
structure Relation.Compiled (r : Relation) : Prop where
  /-- Every index of the Pallas side names something that the circuit has. halo2's compiler
  makes every index from a slot, an equation or a cell that it has made, and its verifier
  indexes without asking (`Relation.inRange`); no one line of the Rust says it. -/
  inRange : r.inRange = true
  /-- Every product has two forms at least: halo2's product is a left form, a right form and
  a list of more (`FactoredProduct`, `circuit/relation/mod.rs:127-133`). -/
  productsHaveTwoForms : r.productsHaveTwoForms = true
  /-- The first equation of each query of a point selection is even (`split_lookup`,
  `circuit/relation/split_lookup.rs:147-157`). -/
  evenEquations : r.evenEquations = true
  /-- The binary section's counts are those that its own bytes give. This is how the Lean
  holds a binary circuit, and no type of the Rust: `Relation.encode` writes the bytes and not
  the counts. -/
  binaryCounted : r.binaryCounted = true
  /-- Every slot is at most 255 bits wide (`Compiler::view`, `circuit/relation/mod.rs:895-899`,
  and its callers, which `Relation.slotsWithinField` lists). -/
  slotsWithinField : r.slotsWithinField = true
  /-- Every derived wire of the binary circuit names only derived wires before it
  (`BinaryCircuitBuilder::derive`, `circuit/binary_circuit/mod.rs:635-647`). -/
  derivedInOrder : (r.binary.all (·.derivedInOrder)) = true

/-- **A compiled circuit reads back from its bytes**, if the reader reads it from the bytes
that `Relation.encode` writes, to the last byte (`hread`, which is not proved), and it has
what `Relation.parse` checks (`Relation.Compiled`). -/
theorem Relation.parse_encode {r : Relation} (hr : r.Compiled)
    (hread : (Relation.Reader.relation.run r.encode).run 0 = .ok (r, r.encode.size)) :
    Relation.parse r.encode = .ok r := by
  have hreadOk : Relation.read r.encode = .ok r := by
    simp [Relation.read, hread, bind, Except.bind, hr.productsHaveTwoForms, hr.evenEquations,
      hr.binaryCounted, hr.slotsWithinField, hr.derivedInOrder, pure, Except.pure]
  simp [Relation.parse, hreadOk, bind, Except.bind, hr.inRange, pure, Except.pure]

end PQZcash.Hinoki
