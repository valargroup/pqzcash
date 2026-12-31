# The fixed pad placement at 3,072 pads

Design note. It states the one placement that the per-key Lean statements use at the four Recovery
keys and the key switch authorization (`KeyOpening.lean`), and the numbers of each key. It replaces
the region rule of [`s-3072.md`](s-3072.md) §4 and the frame-bit proposals of
[`s-trailing-zero.md`](s-trailing-zero.md) §3. Lean paths are relative to `PQZcash/Hinoki/ZK/`.

Marks:

* **[read]**: read in the source at the cited commit or pull request.
* **[computed]**: computed with the integer transcription of `Policy::security`, `view_count` and the
  layout conditions used for [`s-trailing-zero.md`](s-trailing-zero.md) and
  [`s-3072.md`](s-3072.md); every number marked so that the Lean states is also proved there, by
  `decide` or `norm_num`, and the file is named.
* **[inferred]**: an argument, not a computation and not a theorem.

## 1. The rule [read]

The [fixed layout in common #1431](https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/fixed_mask.rs)
uses the key’s final fold to determine the block width. Each of the five Lean profiles here
uses 128 words per block. The model adds a floor for key switch authorization.
The [measured instance](../../TraceRefinement/Internal/Measured.lean) has no such floor.

Constants: `PAD_WORDS = 3072`, `RESERVED = 1280`, groups of 16 words, `FIRST_BLOCK_PAD = 88`, block
`B = 128`. For a key with `a` data words the occupied prefix is
`E = max(3072 + B ⌈a / B⌉, B · floor)` words, and `lane_end = min(E, 88 B)`.

| Words | Hold |
| --- | --- |
| `[0, 1280)` | fresh pads (the cube) |
| `[1280, 3072)` | 112 groups of 16 words: slot 15 a fresh pad; slot `j < 15` of group `g` the copied pad `15 g + j` if it exists, else 0 (the home blocks, 1,680 slots) |
| `[3072, lane_end)` | group `i` of 16 words (from 3072) gets copied pad `i` added (the lane-pad blocks) |
| `[lane_end, E)` | block `b` (from `lane_end`) gets copied pad `(lane_end − 3072) / 16 + b` added (the block-pad blocks) |
| `[E − a, E)` | the data, under the pads above; `[3072, E − a)` are fillers |
| `[E, 2^n)` | zero, not sent (the zero suffix) |

There is no masking seed, no region rule and no per-key layout flag. The region is 3,072 words at
every key; N=5 is not a special case.

## 2. As a member of the family [computed]

In `LayoutSFamily.lean` this is the member `(C, H, m₁) = (10, 14, min(F′, 88))` on a geometry whose
`finalWords` `F′` is `E / 128`: the cube is the 10 blocks of `RESERVED`, the 14 blocks after it are
home blocks, and the lane-pad blocks run up to block `m₁`. The data are `Family.data (E − a)`, with
region `128 · 24 = 3072 ≤ E − a`.

* `card PadIdx = 15 · 8 · C + 7 m₁ + F′ = 1200 + 7 m₁ + F′` (`Family.card_padIdx_eq`).
* The copied pads are `8 (m₁ − 24) + (F′ − m₁)`, at most the 1,680 home slots for every `F′ ≤ 1256`,
  so for every key of `2 ^ 17` words.
* Each level-0 lane has `8 C = 80` cube coefficients, and `RoomL` and `queries_low` read `m₁ = 88`.

## 3. The keys [computed]

The data words are those of the key probe (`notes/key-profiles-tz.md` at `9e958c4c`,
`notes/key-profiles-3072.md` at `9193b6fe`; SaplingRecovery's 51,932 is from `18b3a519`) [read].
The [capture ledger](../../TraceRefinement/STATUS.md#identities-and-geometry) gives the
separate measurements for JS2 and key switch authorization at the recorder pin. The
“later disclosures” column below excludes the two initial pins included in that ledger.

| Key | `a` | `E` | `F′` | `(C, H, m₁)` | queries | DEEP L0 / L1 | pads | later disclosures | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| IronwoodJoinSplit, N=2 | 30,916 | 34,048 | 266 | 10, 14, 88 | 32 / 25 | 6,6,6,5 / 5,5,5 | 2,082 | 1,045 | `KeyOpening.joinSplit2` |
| OrchardRecovery | 34,525 | 37,632 | 294 | 10, 14, 88 | 33 / 26 | 6,6,6,5 / 5,5,5 | 2,110 | 1,096 | `KeyOpening.orchardRecovery` |
| SaplingRecovery | 51,932 | 55,040 | 430 | 10, 14, 88 | 36 / 28 | 6,6,6,5 / 5,5,5 | 2,246 | 1,294 | `KeyOpening.saplingRecovery` |
| IronwoodJoinSplit, N=5 | 69,332 | 72,448 | 566 | 10, 14, 88 | 33 / 26 | 6,6,6,6 / 6,5,5 | 2,382 | 1,372 | `KeyOpening.joinSplit5` |
| key switch authorization | 3,692 | 7,552 | 59 | 10, 14, 59 | 56 / 33 | 5,5,5,5 / 5,5,5 | 1,672 | 1,272 | `KeyOpening.keySwitch` |

* At the four Recovery keys `E` is upstream's `message_end` with 3,072 pads, and the final words,
  queries, DEEP counts and disclosed values (`2 +` later disclosures) are the seeded key's at
  `9193b6fe` [read: measured by the probe of `notes/key-profiles-3072.md`]. The fixed placement
  moves the pads, not these numbers. The final words 266 and 566 are those of the key table of
  "How Hinoki Works" for the signed Recovery 2×2 and 5×5 keys [read].
* The grinding bits are the policy formulas at the occupied words (`RecoveryPolicyBits.lean`); the
  lists are the ones measured at 2,048 pads.
* The occupancy theorems (`joinSplit2_occupied` and its siblings) give the data lengths each opening
  serves: 30,849–30,976, 34,433–34,560, 51,841–51,968, 69,249–69,376, and at the key switch every
  `a ≤ 4,480` (`keySwitch_occupied`).

### 3.1 Layout conditions and available capacity

| Key | R0, last round | `RoomL`, last round | `q₀ + q₁ ≤ m₁` | Lean |
| --- | --- | --- | --- | --- |
| N=2 | 57 / 80 | 69 / 88 | 57 / 88 | `joinSplit2_checkRoom` |
| Orchard | 58 / 80 | 71 / 88 | 59 / 88 | `orchardRecovery_checkRoom` |
| Sapling | 61 / 80 | 76 / 88 | 64 / 88 | `saplingRecovery_checkRoom` |
| N=5 | 59 / 80 | 71 / 88 | 59 / 88 | `joinSplit5_checkRoom` |
| key switch | 78 / 80 | 134 > 118 (fails) | 89 > 59 (fails) | `keySwitch_roomH`: 202 / 236, 106 / 118, 59 / 59 |

### 3.2 Completeness per attempt, as the Lean proves it

| Key | positions | per attempt | `c` for `2 ^ -128` | Lean |
| --- | --- | --- | --- | --- |
| N=2 | `100 / 10^6` | `101 / 10^6` | 10 [computed] | `Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le` |
| Orchard | `114 / 10^6` | `115 / 10^6` | 10 [computed] | `Prune.orchardRecovery_…` |
| Sapling | `159 / 10^6` | `160 / 10^6` | 11 [computed] | `Prune.saplingRecovery_…` |
| N=5 | `29 / 10^6` | `30 / 10^6` | 9 [computed] | `Prune.joinSplit5_…` |
| key switch | `13 / 50` (degree count, `d = 14`) | `2601 / 10^4` | 66 | `keySwitch_rom_exhaustion_degree_cap_prob_le` |

SaplingRecovery's bound moves with its level-1 query (27 at 2,048 pads, 28 here); the other three
depend only on the queries and the tree sizes, which are unchanged.

## 4. The key switch: a floor of 59 blocks [computed]

The key’s 3,692 data words occupy 29 blocks. Including the 24 pad blocks gives 53 occupied blocks. At 53 blocks the grouped-positions
margin of level 1 (R1c) fails at the last round, 57 > 53, so `CheckRoomHalf` does not hold and no
Lean bound on the check's failure applies. The least prefix at which it holds is 59 blocks, 7,552
words: R1c is then 59 ≤ 59. The member is `(10, 14, 59)`, with no block-pad blocks, 280 copied
pads and 1,672 pads. Against 53 blocks it costs 6 blocks, queries 56 / 33 against 54 / 32 and
1,274 disclosed values against 1,229.

* R0 is tight: the floor uses 78 of the 80 cube coefficients; a floor of 63 or more uses all 80.
* The degree count holds for `d` from 14 to 26 (`2 q₀ ≤ 8 d`, `d + 33 ≤ 59`); `d = 14` gives
  `13 / 50` (`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`).
* Hiding given the check needs no floor [inferred]; only the completeness bound does. The queries at 59 blocks are computed, not
  measured, and the pinned Rust policy has no floor. The rejection rate measured at the full-message geometry
  of 64 final words (`keyswitch-completeness.md`) was not measured at 59 blocks.
