import PQZcash.Hinoki.Soundness.Join.RingSwitch
import PQZcash.Hinoki.Soundness.RingSwitch.Dual.Elimination

/-!
# The verifier's dual basis is dual

The trace packing of Hinoki's verifier reads a bit of a committed word as a trace: the trace of
the word times an element of the dual basis (`dualBasis` in
`PQZcash/Hinoki/RingSwitch/Trace.lean`). The lemmas of the ring switch are proved for a basis
that is dual to `1, X, …, X ^ 127` under the trace (`Packing.IsDual`), and take that of the
verifier's basis as a hypothesis. This file proves it (`isDual_dualBasis`).

## The proof

The verifier computes the basis by Gauss–Jordan elimination on the matrix of the traces of the
products `X ^ i * X ^ j`, beside the identity.

1. **The matrix** (`PQZcash/Hinoki/Soundness/RingSwitch/Dual/Powers.lean`, `Rows.lean`). A
   product `X ^ i * X ^ j` is `X ^ (i + j)`, so the matrix is fixed by the traces of 255 powers
   of `X`. Those below 128 are the traces of the basis. Those from 128 on follow from the
   reduction of `X ^ 128`, since the trace is additive.
2. **What the elimination keeps** (`Dual/Elimination.lean`, `Combines`). At every step, a row of
   what was the matrix is the sum of the rows of the matrix that the same row of what was the
   identity chooses.
3. **Where the matrix ends** (`matrix_end`). What was the matrix ends as the identity. The
   kernel computes that, on a list of rows.
4. **The basis is dual.** So row `j` of what was the identity chooses rows of the matrix whose
   sum has the bit `j` alone. Bit `i` of that sum is the trace of `X ^ i` times the element of
   that row (`trace_basis_mul_element`), which is element `j` of the basis.

## What the kernel checks

Four computations, none by compiled code: 127 products by `X` and the one that reduces
`X ^ 128` (`shift_spec`, `reduce_spec`), the bits of the traces of the powers from 128 on
(`tracePowers_spec`), and the 128 steps of the elimination on the matrix (`matrix_spec`). The
traces of the basis are checked where they are defined (`trace_basis`).

## What is proved

`isDual_dualBasis`, with no hypothesis. So the lemmas of the sixth stage that take
`Packing.IsDual` of the verifier's basis hold of it: `Packing.claim_of_packed` in
`PQZcash/Hinoki/Soundness/RingSwitch.lean` and `Join.bitz_of_packed` in
`PQZcash/Hinoki/Soundness/Join/RingSwitch.lean`. No chance is bounded here.
-/

namespace PQZcash.Hinoki.RingSwitch.Dual

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch.Packing

/-- An entry of the elements of an array of integers is the element of the entry. -/
theorem getD_map_element (xs : Array ℕ) (j : ℕ) :
    (xs.map element).getD j 0 = element (xs.getD j 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases xs[j]? <;> simp [element_zero]

/-- **The verifier's dual basis is dual.** The basis that the verifier computes has 128
elements, and the trace of `X ^ i` times its element `j` is 1 if `i = j` and 0 if not.

The elimination keeps each row of what was the matrix of the traces equal to the sum of the rows
that the same row of the other half chooses, and it makes the identity of the matrix. So row `j`
of the other half chooses rows whose sum has the bit `j` alone, and the bits of that sum are the
traces of the products with the element of that row. -/
theorem isDual_dualBasis : IsDual (dualBasis (· * ·)) := by
  have hkeeps := combines_start.foldl (List.range 128)
  have hmatrix := matrix_end ((Array.range 128).map (2 ^ ·))
  refine ⟨?_, fun i hi j hj => ?_⟩
  · show (Array.map element _).size = 128
    rw [Array.size_map, hkeeps.size, hmatrix]
    simp [unitRows]
  · show trace (element (2 ^ i) * (Array.map element _).getD j 0) = _
    rw [getD_map_element, trace_basis_mul_element hi, hkeeps.row j, hmatrix, unitRows,
      getD_map_range, ite_eq_left hj, Nat.testBit_two_pow]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]

end PQZcash.Hinoki.RingSwitch.Dual
