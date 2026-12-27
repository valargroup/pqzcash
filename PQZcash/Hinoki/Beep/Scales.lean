import PQZcash.Hinoki.Beep.Mask

/-!
# The BEEP opening: the bound on the reads of a scale

A scale of the compact mask is 16 bytes of the mixer's stream that are not all zero. The Rust
reads on until it has them (`compact_mask.rs`). The model reads `attempts` times at most, and
the weights of a claim do not extend if a scale meets that bound (`Mask.Failure.bound`).

`Mask.extend_mono` says that a larger bound changes no weights that extended. This file has the
rest: a larger bound changes nothing at all, unless the smaller one was met
(`Mask.extend_eq_of_visit_ne_bound`). So a verifier with a larger bound, or with none, differs
from the model only on a seed whose stream has a scale that the model does not find.

## The hypothesis

`FindsScales layout attempts` names that there is no such seed: the stream of the verifier's
mixer (`blake3Mixer`) gives every scale of the layout within `attempts` reads, for every seed.
It is an assumption about BLAKE3, and it is not proved. The mixer's stream is not one of the
oracles of `PQZcash/Hinoki/Blake3.lean`, so no chance is stated for it here. A scale meets the
bound of 4 reads only if 64 bytes in a row of the stream are zero. A model of the stream as a
random oracle would give that the chance `2 ^ -512` for each scale, and a bound on the chance of
a seed with such a scale in the game. With the hypothesis, the weights extend alike within any
larger bound (`extend_blake3Mixer_eq`).
-/

namespace PQZcash.Hinoki.Beep

open PQZcash.Fields BF128Ghash

namespace Mask

/-- A scale that is found within fewer attempts is the scale within more. -/
theorem scale_eq_of_ne_none {blocks : ℕ → Block} {few many : ℕ} (h : few ≤ many)
    {cursor : Cursor} (hfew : scale blocks few cursor ≠ none) :
    scale blocks many cursor = scale blocks few cursor := by
  cases hscale : scale blocks few cursor with
  | none => exact absurd hscale hfew
  | some scaled => exact scale_mono h hscale

/-- The mixes of a lane are the same within more attempts for a scale, unless the bound was met
within fewer. -/
theorem laneMixes_eq_of_ne_bound {blocks : ℕ → Block} {few many : ℕ} (h : few ≤ many)
    {positions : List ℕ} {taken : ℕ} {available : Array ℕ} {cursor : Cursor}
    (hfew : laneMixes blocks few positions taken available cursor ≠ .error .bound) :
    laneMixes blocks many positions taken available cursor
      = laneMixes blocks few positions taken available cursor := by
  induction positions generalizing taken available cursor with
  | nil => rfl
  | cons position positions ih =>
    rw [laneMixes] at hfew
    rw [laneMixes, laneMixes]
    split
    · rfl
    · rename_i hsome
      rw [ite_eq_right hsome] at hfew
      dsimp only at hfew ⊢
      cases hscale : scale blocks few (cursor.read blocks 8).cursor with
      | none =>
        rw [hscale] at hfew
        exact absurd rfl hfew
      | some scaled =>
        rw [hscale] at hfew
        rw [scale_mono h hscale]
        dsimp only at hfew ⊢
        rw [ih fun hbound => hfew (by rw [hbound])]

/-- The mixes of several lanes are the same within more attempts for a scale, unless the bound
was met within fewer. -/
theorem lanesMixes_eq_of_ne_bound {layout : Layout} {blocks : ℕ → Block} {few many : ℕ}
    (h : few ≤ many) {firstBlock : ℕ} {lanes : List ℕ} {cursor : Cursor}
    (hfew : lanesMixes layout blocks few firstBlock lanes cursor ≠ .error .bound) :
    lanesMixes layout blocks many firstBlock lanes cursor
      = lanesMixes layout blocks few firstBlock lanes cursor := by
  induction lanes generalizing cursor with
  | nil => rfl
  | cons lane lanes ih =>
    rw [lanesMixes] at hfew
    rw [lanesMixes, lanesMixes]
    rw [laneMixes_eq_of_ne_bound h fun hbound => hfew (by rw [hbound])]
    cases hlane : laneMixes blocks few
        (List.range' (firstBlock + lane)
          (divCeil (layout.words - (firstBlock + lane)) layout.finalLanes) layout.finalLanes)
        0 ((List.range layout.pads).filter (· % layout.finalLanes != lane)).toArray cursor with
    | error failure => rfl
    | ok mixed =>
      rw [hlane] at hfew
      dsimp only at hfew ⊢
      rw [ih fun hbound => hfew (by rw [hbound])]

/-- The mixes of a layout are the same within more attempts for a scale, unless the bound was
met within fewer. -/
theorem visit_eq_of_ne_bound {layout : Layout} {blocks : ℕ → Block} {few many : ℕ}
    (h : few ≤ many) (hfew : visit layout blocks few ≠ .error .bound) :
    visit layout blocks many = visit layout blocks few := by
  unfold visit at hfew ⊢
  split
  · rfl
  · rename_i hwords
    rw [ite_eq_right hwords] at hfew
    dsimp only at hfew ⊢
    split
    · rfl
    · rename_i hpads
      rw [ite_eq_right hpads] at hfew
      exact lanesMixes_eq_of_ne_bound h hfew

/-- **A larger bound on the reads of a scale changes nothing, unless the smaller one was
met.** If the mixes of the layout do not meet the bound within fewer attempts, the weights
extend alike within more: to the same weights, or they are refused alike. -/
theorem extend_eq_of_visit_ne_bound (mul : F128 → F128 → F128) {layout : Layout}
    {blocks : ℕ → Block} {few many : ℕ} (h : few ≤ many)
    (hfew : visit layout blocks few ≠ .error .bound) (weights : Array F128) :
    extend mul layout blocks many weights = extend mul layout blocks few weights := by
  unfold extend
  rw [visit_eq_of_ne_bound h hfew]

end Mask

/-- **That the verifier's mixer finds every scale of a layout**, within `attempts` reads of 16
bytes and for every seed: the mixes of the layout never meet the bound on the reads of a scale.
It is an assumption about BLAKE3, whose key derivation gives the mixer its stream, and it is
not proved here: the stream is not one of the oracles, so nothing here bounds the chance of a
seed that breaks it. What rests on it takes it as a hypothesis. -/
def FindsScales (layout : Mask.Layout) (attempts : ℕ) : Prop :=
  ∀ seed : Digest, Mask.visit layout (blake3Mixer seed) attempts ≠ .error .bound

/-- **With the hypothesis, a larger bound on the reads of a scale changes nothing.** If the
verifier's mixer finds every scale of the layout within fewer attempts, the weights of a claim
extend alike within more, for every seed. -/
theorem extend_blake3Mixer_eq (mul : F128 → F128 → F128) {layout : Mask.Layout} {few many : ℕ}
    (hfinds : FindsScales layout few) (h : few ≤ many) (seed : Digest) (weights : Array F128) :
    Mask.extend mul layout (blake3Mixer seed) many weights
      = Mask.extend mul layout (blake3Mixer seed) few weights :=
  Mask.extend_eq_of_visit_ne_bound mul h (hfinds seed) weights

end PQZcash.Hinoki.Beep
