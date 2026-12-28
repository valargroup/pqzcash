import PQZcash.Hinoki.Capture.WriteKey
import PQZcash.Hinoki.Soundness.Composition.Verifier.Witness

/-!
# A key that the round trip of a key file is about

`Capture.key_of_exportKey` (`PQZcash/Hinoki/Capture/WriteKey.lean`) and `Relation.parse_encode`
(`PQZcash/Hinoki/Relation/WriteBytes.lean`) take conditions on a key: that halo2 can export it
(`Capture.Exportable`), that its compiled circuit has what `Relation.parse` checks
(`Relation.Compiled`), and that its numbers fit in their bytes (`Relation.Fits`). This file
shows that a key has all three, so the two theorems are not about no key.

The key is `Composition.Witness.smallKey`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Witness.lean`). Its compiled circuit has factored
gates, two slots, two equations, a product of three forms, a public cell, a declared shape of the
public inputs, a binary circuit of five gates and two derived wires, a bit product, and a point
selection of one query. It has no row limit, and its binary circuit has no word addition, no
binding and no placement.

## What is proved, and what is not

Proved: the three conditions of the small key (`smallKey_exportable`, `smallKey_compiled`,
`smallKey_fits`), and the two theorems at it (`smallKey_parse_encode`, `smallKey_exportKey`).
Most clauses are computed by the kernel. The size of the bytes of the compiled circuit is not:
the point selection's 2048 coefficients are 64 KiB of bytes, and the kernel does not finish
building them, so their size is counted by hand (`size_selectionsBytes_lt`). Nothing is said of
the Recovery key.
-/

namespace PQZcash.Hinoki.Composition.Witness

open PQZcash.Hinoki.Relation

/-- The bytes of the values of a list, one after another, are as many as the bytes of each,
added. -/
theorem size_catMap {α : Type} (enc : α → ByteArray) (values : List α) :
    (catMap enc values).size = (values.map fun value => (enc value).size).sum := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    rw [catMap_cons, ByteArray.size_append, ih, List.map_cons, List.sum_cons]

/-- The coefficients of a point selection are 32 bytes each. -/
theorem size_coefficients (coefficients : List CompElliptic.Fields.Pasta.PallasBaseField) :
    (catMap (fun x => leBytes 32 x.val) coefficients).size = 32 * coefficients.length := by
  rw [size_catMap]
  simp only [size_leBytes, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- The point selection of the small key. -/
def smallSelection : Selection :=
  ⟨List.replicate 2048 4, [⟨0, List.replicate 8 none, some 1 :: List.replicate 7 none,
    List.replicate 16 (some 0)⟩]⟩

/-- The small key has that one point selection. -/
theorem smallKey_selections : smallKey.relation.selections = #[smallSelection] := rfl

/-- The bytes of the small key's point selection are fewer than `2 ^ 20`: 8 for the number of
its queries, 32 for each of its 2048 coefficients, and the bytes of its one query. -/
theorem size_smallSelection_lt : (selectionBytes smallSelection).size < 2 ^ 20 := by
  rw [selectionBytes, ByteArray.size_append, ByteArray.size_append, size_coefficients]
  have hrows : (catMap selectionRowBytes smallSelection.rows).size < 1000 := by decide +kernel
  have hcount : (leBytes 8 smallSelection.rows.length).size = 8 := size_leBytes _ _
  have hlength : smallSelection.coefficients.length = 2048 := List.length_replicate
  omega

/-- The bytes of the small key's point selections, with their tag and number, are fewer than
`2 ^ 21`. -/
theorem size_selectionsBytes_lt : (selectionsBytes smallKey.relation).size < 2 ^ 21 := by
  have hne : (#[smallSelection] : Array Selection).isEmpty = false := rfl
  have hselection := size_smallSelection_lt
  rw [selectionsBytes, smallKey_selections, hne]
  simp only [Bool.false_eq_true, ite_false, ByteArray.size_append, List.size_toArray,
    size_leBytes, catMap_cons, catMap_nil, ByteArray.append_empty]
  have htag : "shared Pallas point selection v2".toUTF8.size = 32 := by decide
  omega

/-- The bytes of the small key's compiled circuit are fewer than `2 ^ 63`. -/
theorem size_encode_smallKey_lt : smallKey.relation.encode.size < 2 ^ 63 := by
  have hselections := size_selectionsBytes_lt
  rw [encode_eq]
  have hrest : (headerBytes smallKey.relation ++ catMap slotBytes smallKey.relation.slots.toList
      ++ catMap equationBytes smallKey.relation.equations.toList
      ++ factoredBytes smallKey.relation
      ++ catMap (productBytes smallKey.relation.factored) smallKey.relation.products.toList
      ++ catMap publicCellBytes smallKey.relation.publicCells.toList
      ++ instanceRuleBytes smallKey.relation.instanceRule ++ binaryBytes smallKey.relation.binary
      ++ bitProductsBytes smallKey.relation).size < 2 ^ 20 := by decide +kernel
  rw [ByteArray.size_append]
  omega

/-- **The small key can be exported**: its domain is short, its two logarithms are small, and
its compiled circuit has fewer than `2 ^ 63` bytes. -/
theorem smallKey_exportable : Capture.Exportable smallKey where
  domain_lt := by decide +kernel
  logRows_lt := by decide +kernel
  logBits_lt := by decide +kernel
  circuit_lt := size_encode_smallKey_lt

/-- Every product of the small key's compiled circuit has two forms at least. -/
theorem smallKey_productsHaveTwoForms : smallKey.relation.productsHaveTwoForms = true := by
  decide +kernel

/-- The query of the small key's point selection has an even first equation. -/
theorem smallKey_evenEquations : smallKey.relation.evenEquations = true := by decide +kernel

/-- The small key's binary section is what its bytes give alone. -/
theorem smallKey_binaryCounted : smallKey.relation.binaryCounted = true := by decide +kernel

/-- Every slot of the small key's compiled circuit is at most 255 bits wide. -/
theorem smallKey_slotsWithinField : smallKey.relation.slotsWithinField = true := by
  decide +kernel

/-- Every derived wire of the small key's binary circuit names only those before it. -/
theorem smallKey_derivedInOrder : smallKey.relation.binary.all (·.derivedInOrder) = true := by
  decide +kernel

/-- **The small key's compiled circuit has what `Relation.parse` checks**, each by evaluation in
the kernel. -/
theorem smallKey_compiled : smallKey.relation.Compiled :=
  ⟨smallKey_inRange, smallKey_productsHaveTwoForms, smallKey_evenEquations,
    smallKey_binaryCounted, smallKey_slotsWithinField, smallKey_derivedInOrder⟩

/-- **The numbers of the small key's compiled circuit fit in their bytes.** -/
theorem smallKey_fits : smallKey.relation.Fits where
  front := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  products := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  instanceRule := {
    shape := by
      intro columns h
      cases h
      refine ⟨by decide, fun column hcolumn => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcolumn
      rcases hcolumn with rfl | rfl <;> refine ⟨by decide, fun bits hbits => ?_⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          InstanceValue.unsigned.injEq, InstanceValue.signed.injEq, false_or] at hbits <;> omega
    rowLimit := fun _ h => by cases h
    none := fun h => by cases h }
  tail := {
    binaryStart := by
      intro binary h
      cases h
      decide +kernel
    bitProductsSize := by decide +kernel
    bitProducts := by decide +kernel
    selectionsSize := by decide +kernel
    selections := by
      rw [smallKey_selections]
      intro selection hselection
      simp only [List.mem_singleton] at hselection
      subst hselection
      exact ⟨List.length_replicate, by decide +kernel, by decide +kernel⟩ }

/-- **The small key's compiled circuit reads back from its bytes.** -/
theorem smallKey_parse_encode :
    Relation.parse smallKey.relation.encode = .ok smallKey.relation :=
  Relation.parse_encode smallKey_compiled smallKey_fits

/-- **The small key's file reads back to the small key.** -/
theorem smallKey_exportKey :
    ∃ file, Capture.KeyFile.parse (Capture.exportKey smallKey) = some file
      ∧ file.key = .ok smallKey :=
  Capture.key_of_exportKey smallKey_exportable smallKey_compiled smallKey_fits

end PQZcash.Hinoki.Composition.Witness
