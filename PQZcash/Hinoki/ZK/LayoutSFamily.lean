module

public import PQZcash.Hinoki.ZK.LayoutS

@[expose] public section

/-!
# The structured pad placement by block count

This family builds the structured placement at either second fold width supported by Common.
The first fold stage has 16 lanes and the second has 8 or 16 lanes. A block holds one word for
each pair of lanes, ordered by first-stage lane, second-stage lane, then block.

The cube and home blocks precede the data. Cube blocks contain independent pads. In home blocks
the last first-stage lane holds independent pads, and other words hold the original values of
copied pads. Each group of 16 words in a lane-pad block shares a pad. Each block-pad block
shares a single pad. The layout covers the occupied prefix, followed by the full message's
zero suffix.

The Recovery profiles use the default second fold of eight lanes. Their pad counts
and cutoff are described in notes/fixed-placement.md.
-/

namespace PQZcash.Hinoki.ZK.LayoutS

open Module Disclosures

/-- The supported widths of the second fold stage. -/
inductive SecondFold where
  | eight
  | sixteen

/-- The logarithm of the number of lanes in the second stage. -/
def SecondFold.log : SecondFold → ℕ
  | .eight => 3
  | .sixteen => 4

/-- The number of lanes in the second stage. -/
abbrev SecondFold.lanes (fold : SecondFold) : ℕ := 2 ^ fold.log

/-- The number of words in a block after both fold stages. -/
abbrev SecondFold.blockWords (fold : SecondFold) : ℕ := 16 * fold.lanes

/-- The number of copied-pad homes in one home block. -/
abbrev SecondFold.homeSlots (fold : SecondFold) : ℕ := 15 * fold.lanes

-- Both fold widths reduce the index bounds to linear arithmetic.
local macro "fold_omega " fold:ident : tactic =>
  `(tactic| (cases ($fold) <;>
    simp only [SecondFold.homeSlots, SecondFold.blockWords, SecondFold.lanes, SecondFold.log,
      Nat.reducePow, Nat.reduceMul] at * <;> omega))

/-- The block counts and capacity of a structured pad placement. Each lane-pad block takes one
home per second-stage lane. -/
structure Family (G : Geometry) (fold : SecondFold := .eight) where
  lanes₀ : G.lanes₀ = 4
  lanes₁ : G.lanes₁ = fold.log
  /-- The number of cube blocks, the note's `C`. -/
  cube : ℕ
  /-- The number of home blocks, the note's `H`. -/
  home : ℕ
  /-- The first block-pad block, the note's `m₁`. -/
  laneEnd : ℕ
  cube_home_le : cube + home ≤ laneEnd
  laneEnd_le : laneEnd ≤ G.finalWords
  slots : fold.lanes * (laneEnd - (cube + home)) + (G.finalWords - laneEnd) ≤
    fold.homeSlots * home

namespace Family

variable {G : Geometry} {fold : SecondFold} (A : Family G fold)

/-- The lanes of level 0, numbered by their bits, lowest first. -/
def lane₀ : Lane₀ G ≃ Fin 16 :=
  ((finCongr A.lanes₀).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

/-- The lanes of level 1, numbered by their bits, lowest first. -/
def lane₁ : Lane₁ G ≃ Fin fold.lanes :=
  ((finCongr A.lanes₁).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

/-- The top lane of level 0, all bits set, is lane `15`. `homeSlot_ne` uses it: a home slot sits at
lane `σ mod 15 < 15`, never at the top lane, which holds fresh pads. -/
theorem lane₀_top : A.lane₀ (top G) = 15 := by
  have h : ((finCongr A.lanes₀).arrowCongr (Equiv.refl (Fin 2))) (top G) = fun _ => 1 := rfl
  change finFunctionFinEquiv (((finCongr A.lanes₀).arrowCongr (Equiv.refl (Fin 2))) (top G)) = 15
  rw [h]
  decide

/-- The blocks of the placement: `C` cube blocks, then `H` home blocks, then the lane-pad
blocks up to `m₁`, then the block-pad blocks. -/
def blk : Fin A.cube ⊕ Fin A.home ⊕ Fin (A.laneEnd - (A.cube + A.home)) ⊕
    Fin (G.finalWords - A.laneEnd) ≃ Fin G.finalWords :=
  ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv).trans
    (finCongr (by have := A.cube_home_le; have := A.laneEnd_le; omega))

/-- Cube block `i` is block `i` of the final index. Stated with `blk_home`, `blk_lane` and
`blk_block` to give the block numbers of the table in the module docstring; no proof in this file
needs it. -/
theorem blk_cube (i : Fin A.cube) : (A.blk (.inl i) : ℕ) = i := rfl

/-- Home block `i` is block `C + i`. Used by `cube_first`. -/
theorem blk_home (i : Fin A.home) : (A.blk (.inr (.inl i)) : ℕ) = A.cube + i := rfl

/-- Lane-pad block `i` is block `C + H + i`. Used by `cube_first` and `pad_lane`. -/
theorem blk_lane (i : Fin (A.laneEnd - (A.cube + A.home))) :
    (A.blk (.inr (.inr (.inl i))) : ℕ) = A.cube + A.home + i := by
  change A.cube + (A.home + (i : ℕ)) = A.cube + A.home + i
  omega

/-- Block-pad block `i` is block `m₁ + i`. Used by `cube_first`, `lowFinal_of_low` and
`pad_block`. -/
theorem blk_block (i : Fin (G.finalWords - A.laneEnd)) :
    (A.blk (.inr (.inr (.inr i))) : ℕ) = A.laneEnd + i := by
  have := A.cube_home_le
  change A.cube + (A.home + (A.laneEnd - (A.cube + A.home) + (i : ℕ))) = A.laneEnd + i
  omega

/-- Copied pads are numbered by block and then by second-stage lane within each lane-pad block.
The block-pad indices follow the lane-pad indices. -/
def padNum : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd) → ℕ
  | .inl n => A.lane₁ n.1 + fold.lanes * n.2
  | .inr i => fold.lanes * (A.laneEnd - (A.cube + A.home)) + i

/-- Every copied pad number fits in the home region. -/
theorem padNum_lt
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    A.padNum σ < fold.homeSlots * A.home := by
  have hs := A.slots
  rcases σ with ⟨j', i⟩ | i
  · have h1 := (A.lane₁ j').isLt
    have h2 := i.isLt
    simp only [padNum]
    fold_omega fold
  · have h2 := i.isLt
    simp only [padNum]
    omega

/-- Copied-pad indices are unique. -/
theorem padNum_injective : Function.Injective A.padNum := by
  rintro (⟨j', i⟩ | i) (⟨k', l⟩ | l) h <;> simp only [padNum] at h
  · have h1 := (A.lane₁ j').isLt
    have h2 := (A.lane₁ k').isLt
    have e1 : A.lane₁ j' = A.lane₁ k' := Fin.ext (by fold_omega fold)
    have e2 : i = l := Fin.ext (by fold_omega fold)
    rw [A.lane₁.injective e1, e2]
  · have h1 := (A.lane₁ j').isLt
    have h2 := i.isLt
    fold_omega fold
  · have h1 := (A.lane₁ k').isLt
    have h2 := l.isLt
    fold_omega fold
  · have e : i = l := Fin.ext (by omega)
    rw [e]

/-- The home of a copied pad, numbered in groups of fifteen within each home block. -/
def homeSlot
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    Lane₀ G × Lane₁ G × Fin A.home :=
  (A.lane₀.symm ⟨A.padNum σ % 15, by omega⟩,
    A.lane₁.symm ⟨A.padNum σ / 15 % fold.lanes, by fold_omega fold⟩,
    ⟨A.padNum σ / fold.homeSlots, by have := A.padNum_lt σ; fold_omega fold⟩)

/-- The lane and block coordinates recover the copied-pad number. -/
theorem homeSlot_injective : Function.Injective A.homeSlot := by
  intro σ τ h
  simp only [homeSlot, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact A.padNum_injective (by fold_omega fold)

/-- No home slot is at the top lane of level 0, which holds the fresh pads `r` of the home blocks.
This is the field `home_ne` of `placement`. -/
theorem homeSlot_ne
    (σ : (Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd)) :
    (A.homeSlot σ).1 ≠ top G := by
  intro h
  have h1 := congrArg A.lane₀ h
  rw [A.lane₀_top] at h1
  simp only [homeSlot, Equiv.apply_symm_apply, Fin.ext_iff] at h1
  change A.padNum σ % 15 = 15 at h1
  omega

/-- The placement S with `C` cube blocks, `H` home blocks and block-pad blocks from `m₁` on. -/
def placement : Placement G where
  cubeBlocks := A.cube
  homeBlocks := A.home
  laneBlocks := A.laneEnd - (A.cube + A.home)
  blockBlocks := G.finalWords - A.laneEnd
  blk := A.blk
  home := A.homeSlot
  home_injective := A.homeSlot_injective
  home_ne := A.homeSlot_ne

/-- In a placement of the family the cube blocks are the first blocks of the final index. -/
theorem cube_first
    (s : Fin A.home ⊕ Fin (A.laneEnd - (A.cube + A.home)) ⊕ Fin (G.finalWords - A.laneEnd)) :
    A.placement.cubeBlocks ≤ (A.placement.blk (.inr s) : ℕ) := by
  have hle := A.cube_home_le
  rcases s with i | i | i
  · exact (Nat.le_add_right _ _).trans_eq (A.blk_home i).symm
  · have h := A.blk_lane i
    change A.cube ≤ (A.blk (.inr (.inr (.inl i))) : ℕ)
    omega
  · have h := A.blk_block i
    change A.cube ≤ (A.blk (.inr (.inr (.inr i))) : ℕ)
    omega

/-- A final vector supported on the first `m₁` coordinates vanishes on the block-pad blocks:
these are the coordinates from `m₁` on. -/
theorem lowFinal_of_low {B : Type*} [Field B] (u : Final B G)
    (hu : ∀ i : Fin G.finalWords, A.laneEnd ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal A.placement := fun i =>
  hu _ (by
    have h := A.blk_block i
    change A.laneEnd ≤ ((A.blk (.inr (.inr (.inr i))) : Fin G.finalWords) : ℕ)
    omega)

/-- Every word of the lane-pad block `C + H + i` at lane `j'` of level 1 carries the copied pad
`(j', i)`. Used by `data` to give the pad of each data word. -/
theorem pad_lane (j : Lane₀ G) (j' : Lane₁ G) (b : Fin G.finalWords)
    (i : Fin (A.laneEnd - (A.cube + A.home))) (hb : (b : ℕ) = A.cube + A.home + i) :
    A.placement.pad (j, j', b) = some (.inl (j', i)) := by
  have h : b = A.placement.blk (.inr (.inr (.inl i))) := Fin.ext (hb.trans (A.blk_lane i).symm)
  rw [h, Placement.pad_blk]
  rfl

/-- Every word of the block-pad block `m₁ + i` carries the copied pad `i` of its block. Used by
`data` with `pad_lane`. -/
theorem pad_block (j : Lane₀ G) (j' : Lane₁ G) (b : Fin G.finalWords)
    (i : Fin (G.finalWords - A.laneEnd)) (hb : (b : ℕ) = A.laneEnd + i) :
    A.placement.pad (j, j', b) = some (.inr i) := by
  have h : b = A.placement.blk (.inr (.inr (.inr i))) := Fin.ext (hb.trans (A.blk_block i).symm)
  rw [h, Placement.pad_blk]
  rfl

/-! ## The data -/

/-- The number of words in the occupied prefix. -/
def words (_ : Family G fold) : ℕ := fold.blockWords * G.finalWords

/-- The words in the cube and home blocks before the data. -/
def region : ℕ := fold.blockWords * (A.cube + A.home)

/-- The position of a word in flat index order. -/
def pos (n : ℕ) (hn : n < A.words) : Pos G :=
  (A.lane₀.symm ⟨n % 16, by omega⟩,
    A.lane₁.symm ⟨n / 16 % fold.lanes, by fold_omega fold⟩,
    ⟨n / fold.blockWords, by unfold words at hn; fold_omega fold⟩)

/-- The copied pad at a word at or after the region. -/
def copy (n : ℕ) (hn : n < A.words) (h : A.region ≤ n) : A.placement.HPad :=
  if hm : n / fold.blockWords < A.laneEnd then
    .inl (A.lane₁.symm ⟨n / 16 % fold.lanes, by fold_omega fold⟩,
      ⟨n / fold.blockWords - (A.cube + A.home), by
        change n / fold.blockWords - (A.cube + A.home) < A.laneEnd - (A.cube + A.home)
        unfold region at h
        fold_omega fold⟩)
  else .inr ⟨n / fold.blockWords - A.laneEnd, by
    change n / fold.blockWords - A.laneEnd < G.finalWords - A.laneEnd
    unfold words at hn
    fold_omega fold⟩

/-- The physical index, with the first-stage lane varying fastest. -/
def flat (p : Pos G) : ℕ :=
  A.lane₀ p.1 + 16 * A.lane₁ p.2.1 + fold.blockWords * p.2.2

/-- Decoding a physical word index and flattening its position recovers that index. -/
theorem flat_pos (n : ℕ) (hn : n < A.words) : A.flat (A.pos n hn) = n := by
  simp only [flat, pos, Equiv.apply_symm_apply]
  fold_omega fold

/-- The home slot uses the same closed form as the flat layout. -/
theorem flat_homePos (p : A.placement.HPad) :
    A.flat (A.placement.homePos p) =
      fold.blockWords * A.cube + 16 * (A.padNum p / 15) + A.padNum p % 15 := by
  change (A.lane₀ (A.homeSlot p).1 : ℕ) + 16 * A.lane₁ (A.homeSlot p).2.1 +
    fold.blockWords * (A.blk (.inr (.inl (A.homeSlot p).2.2)) : ℕ) = _
  rw [A.blk_home]
  simp only [homeSlot, Equiv.apply_symm_apply]
  fold_omega fold

/-- In flat order each 16-word group takes a pad up to the lane-pad boundary, then each whole
block takes a pad. The numbering includes the mask-only words before the first data word. -/
theorem padNum_copy (n : ℕ) (hn : n < A.words) (h : A.region ≤ n) :
    A.padNum (A.copy n hn h) =
      if n / fold.blockWords < A.laneEnd then (n - A.region) / 16
      else (fold.blockWords * A.laneEnd - A.region) / 16 +
        (n - fold.blockWords * A.laneEnd) / fold.blockWords := by
  have hblocks := A.cube_home_le
  have hregion : fold.blockWords * (A.cube + A.home) ≤ n := h
  unfold copy
  split_ifs <;>
    simp only [padNum, Equiv.apply_symm_apply, region, SecondFold.blockWords] <;> fold_omega fold

/-- The data of a placement of the family: the words with flat index `start` and above, for
`start` at or after the region. Each sits in a lane-pad or a block-pad block. -/
def data (start : ℕ) (hs : A.region ≤ start) (hs' : start ≤ A.words) :
    DataLayout A.placement (Fin (A.words - start)) where
  pos d := A.pos (start + d) (by have := d.isLt; omega)
  pos_injective := by
    intro d e h
    have h1 := congrArg (fun n : Pos G => (A.lane₀ n.1 : ℕ)) h
    have h2 := congrArg (fun n : Pos G => (A.lane₁ n.2.1 : ℕ)) h
    have h3 := congrArg (fun n : Pos G => (n.2.2 : ℕ)) h
    simp only [pos, Equiv.apply_symm_apply] at h1 h2 h3
    exact Fin.ext (by fold_omega fold)
  copy d := A.copy (start + d) (by have := d.isLt; omega) (by omega)
  pad_pos d := by
    unfold copy pos
    have hd := d.isLt
    unfold words at hs' hd
    unfold region at hs
    split_ifs with hm
    · refine A.pad_lane _ _ _ _ ?_
      change (start + d) / fold.blockWords =
        A.cube + A.home + ((start + d) / fold.blockWords - (A.cube + A.home))
      fold_omega fold
    · refine A.pad_block _ _ _ _ ?_
      change (start + d) / fold.blockWords = A.laneEnd + ((start + d) / fold.blockWords - A.laneEnd)
      omega

/-! ## The number of pads -/

/-- The total counts the independent pads in the cube and home blocks and the copied pads. -/
theorem card_padIdx :
    Fintype.card A.placement.PadIdx =
      fold.blockWords * A.cube + (fold.lanes * A.home +
        (fold.lanes * (A.laneEnd - (A.cube + A.home)) + (G.finalWords - A.laneEnd))) := by
  have h₀ : Fintype.card (Lane₀ G) = 16 := by
    rw [Fintype.card_congr A.lane₀, Fintype.card_fin]
  have h₁ : Fintype.card (Lane₁ G) = fold.lanes := by
    rw [Fintype.card_congr A.lane₁, Fintype.card_fin]
  change Fintype.card ((Lane₀ G × Lane₁ G × Fin A.cube) ⊕ (Lane₁ G × Fin A.home) ⊕
    ((Lane₁ G × Fin (A.laneEnd - (A.cube + A.home))) ⊕ Fin (G.finalWords - A.laneEnd))) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h₀, h₁, SecondFold.blockWords,
    Nat.mul_assoc]

/-- The number of pads in the note's form: `15 m₀ + 7 m₁ + finalWords` with `m₀ = 8 C`. The
number of home blocks cancels. -/
theorem card_padIdx_eq (A : Family G) :
    Fintype.card A.placement.PadIdx = 15 * (8 * A.cube) + 7 * A.laneEnd + G.finalWords := by
  have := A.cube_home_le
  have := A.laneEnd_le
  rw [A.card_padIdx]
  simp only [SecondFold.blockWords, SecondFold.lanes, SecondFold.log, Nat.reducePow, Nat.reduceMul]
  omega

/-- The pads fit in the region before the data. -/
theorem card_padIdx_le_region : Fintype.card A.placement.PadIdx ≤ A.region := by
  have := A.slots
  rw [A.card_padIdx, region]
  fold_omega fold

end Family

end PQZcash.Hinoki.ZK.LayoutS
