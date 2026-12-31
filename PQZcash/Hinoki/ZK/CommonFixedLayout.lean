module

public import PQZcash.Hinoki.Spec.Keygen.FixedMask
public import PQZcash.Hinoki.ZK.KeyOpening

@[expose] public section

/-!
# The fixed BEEP pad layout in Common PR #1431

This connects the executable fixed-mask specification to the placement model for both widths
of the second fold stage. The specification follows Common at 71df4e4 in
crates/hinoki/src/pcs/beep/fixed_mask.rs. The weighted opening identity is over a field of
characteristic two and holds for every choice of pad values and opening weights.
-/

namespace PQZcash.Hinoki.ZK.LayoutS.CommonFixedLayout

open Disclosures Module

/-- The size of the pad region. -/
def padWords : ℕ := 3072

/-- The initial independent pads, which are never copied. -/
def reservedPadWords : ℕ := 1280

/-- The first block whose words all share one pad, if that block is occupied. -/
def firstBlockPad : ℕ := 88

/-- The number of complete pad-region blocks. -/
def padBlocks (fold : SecondFold) : ℕ := padWords / fold.blockWords

/-- The number of blocks occupied by pads that are never copied. -/
def cubeBlocks (fold : SecondFold) : ℕ := reservedPadWords / fold.blockWords

/-- The number of blocks reserved for copied-pad homes. -/
def homeBlocks (fold : SecondFold) : ℕ := (padWords - reservedPadWords) / fold.blockWords

private theorem cube_home (fold : SecondFold) :
    cubeBlocks fold + homeBlocks fold = padBlocks fold := by cases fold <;> rfl

private theorem home_capacity (fold : SecondFold) : fold.homeSlots * homeBlocks fold = 1680 := by
  cases fold <;> rfl

/-- The pad region followed by the data rounded up to complete blocks. -/
def occupiedBlocks (fold : SecondFold) (active : ℕ) : ℕ :=
  padBlocks fold + (active + fold.blockWords - 1) / fold.blockWords

/-- The number of shared pads in the occupied prefix. Each requires one home. -/
def copiedPads (fold : SecondFold) (occupied : ℕ) : ℕ :=
  let laneEnd := min occupied firstBlockPad
  fold.lanes * (laneEnd - padBlocks fold) + (occupied - laneEnd)

/-- The occupied prefix has the word length computed by the Rust's message_end. -/
theorem occupied_words (fold : SecondFold) (active : ℕ) :
    fold.blockWords * occupiedBlocks fold active =
      Spec.messageEnd active fold.blockWords := by
  rw [occupiedBlocks, Nat.mul_add, Spec.messageEnd]
  have h : fold.blockWords * padBlocks fold = padWords := by cases fold <;> rfl
  rw [h, Nat.mul_comm fold.blockWords]
  rfl

/-- There are enough words after the pad region to right-align the data in the prefix. -/
theorem occupied_fit (fold : SecondFold) (active : ℕ) :
    active + padWords ≤ fold.blockWords * occupiedBlocks fold active := by
  rw [occupied_words, Spec.messageEnd]
  cases fold <;>
    simp only [SecondFold.blockWords, SecondFold.lanes, SecondFold.log, Nat.reducePow,
      Nat.reduceMul, padWords] <;> omega

/-- Clipping the lane-pad range to the occupied prefix agrees with the executable specification. -/
theorem occupied_lane_end (fold : SecondFold) (active : ℕ) :
    Spec.laneEnd active fold.blockWords =
      fold.blockWords * min (occupiedBlocks fold active) firstBlockPad := by
  have hpad : padBlocks fold ≤ occupiedBlocks fold active := Nat.le_add_right _ _
  rw [Spec.laneEnd, ← occupied_words]
  cases fold <;>
    simp only [SecondFold.blockWords, SecondFold.lanes, SecondFold.log, firstBlockPad,
      padBlocks, padWords, Nat.reducePow, Nat.reduceMul, Nat.reduceDiv] at * <;> omega

/-- The model counts exactly the copied pads of the executable specification. -/
theorem spec_copied_pads (fold : SecondFold) (active : ℕ) :
    Spec.copiedPads active fold.blockWords = copiedPads fold (occupiedBlocks fold active) := by
  have hpad : padBlocks fold ≤ occupiedBlocks fold active := Nat.le_add_right _ _
  rw [Spec.copiedPads, Spec.lanePads, ← occupied_words, occupied_lane_end]
  unfold copiedPads
  cases fold <;>
    simp only [SecondFold.blockWords, SecondFold.lanes, SecondFold.log, firstBlockPad,
      padBlocks, padWords, Nat.reducePow, Nat.reduceMul, Nat.reduceDiv] at * <;> omega

/-- The executable guard provides the model's region and home-capacity premises. -/
theorem capacity_of_fits (fold : SecondFold) (active words : ℕ)
    (hfit : Spec.fits active fold.blockWords words = true) :
    padBlocks fold ≤ occupiedBlocks fold active ∧
      copiedPads fold (occupiedBlocks fold active) ≤ 1680 := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [← spec_copied_pads]
  simp only [Spec.fits, Bool.and_eq_true, decide_eq_true_eq] at hfit
  exact hfit.2

/-- The shared layout, for a geometry with its occupied block count and enough copied-pad homes. -/
def family (fold : SecondFold) (G : Geometry) (h₀ : G.lanes₀ = 4) (h₁ : G.lanes₁ = fold.log)
    (hregion : padBlocks fold ≤ G.finalWords)
    (hcapacity : copiedPads fold G.finalWords ≤ 1680) : Family G fold where
  lanes₀ := h₀
  lanes₁ := h₁
  cube := cubeBlocks fold
  home := homeBlocks fold
  laneEnd := min G.finalWords firstBlockPad
  cube_home_le := by
    rw [cube_home]
    exact le_min hregion (by cases fold <;> decide)
  laneEnd_le := min_le_left ..
  slots := by simpa only [cube_home, home_capacity, copiedPads] using hcapacity

variable {fold : SecondFold} {G : Geometry} {h₀ : G.lanes₀ = 4} {h₁ : G.lanes₁ = fold.log}
  {hregion : padBlocks fold ≤ G.finalWords} {hcapacity : copiedPads fold G.finalWords ≤ 1680}

/-- The family puts the data after the same pad region as the Rust. -/
theorem family_region : (family fold G h₀ h₁ hregion hcapacity).region = padWords := by
  cases fold <;> rfl

/-- Each copied pad has the home word of the executable layout. -/
theorem family_home_index (p : (family fold G h₀ h₁ hregion hcapacity).placement.HPad) :
    let A := family fold G h₀ h₁ hregion hcapacity
    A.flat (A.placement.homePos p) = Spec.home (A.padNum p) := by
  dsimp only
  rw [Family.flat_homePos, Spec.home, Nat.mul_comm 16]
  cases fold <;> rfl

/-- The executable inverse lookup and the placement model give the same pad number throughout
the rounded payload. This includes the mask-only words before the data. -/
theorem family_copy_index (active : ℕ) (hoccupied : G.finalWords = occupiedBlocks fold active)
    (n : ℕ) (hn : n < (family fold G h₀ h₁ hregion hcapacity).words) (h : padWords ≤ n) :
    let A := family fold G h₀ h₁ hregion hcapacity
    Spec.copyIndex active fold.blockWords n =
      some (A.padNum (A.copy n hn (family_region.symm ▸ h))) := by
  have hmsg : Spec.messageEnd active fold.blockWords = fold.blockWords * G.finalWords := by
    rw [hoccupied, occupied_words]
  have hlane : Spec.laneEnd active fold.blockWords =
      fold.blockWords * min G.finalWords firstBlockPad := by rw [hoccupied, occupied_lane_end]
  have hbranch :
      n < fold.blockWords * min G.finalWords firstBlockPad ↔
        n / fold.blockWords < min G.finalWords firstBlockPad := by
    rw [Nat.mul_comm fold.blockWords]
    exact (Nat.div_lt_iff_lt_mul (by cases fold <;> decide)).symm
  dsimp only
  rw [Spec.copyIndex, ite_eq_left ⟨h, hmsg.symm ▸ hn⟩, Spec.lanePads, hlane,
    Family.padNum_copy, family_region]
  simp only [hbranch]
  change (if n / fold.blockWords < min G.finalWords firstBlockPad then _ else _) =
    some (if n / fold.blockWords < min G.finalWords firstBlockPad then _ else _)
  split_ifs <;> rfl

/-- The placement model counts the live random words of the executable layout. -/
theorem family_pad_count (active : ℕ) (hoccupied : G.finalWords = occupiedBlocks fold active) :
    Fintype.card (family fold G h₀ h₁ hregion hcapacity).placement.PadIdx =
      Spec.pads active fold.blockWords := by
  rw [Family.card_padIdx]
  change fold.blockWords * cubeBlocks fold + (fold.lanes * homeBlocks fold +
    (fold.lanes * (min G.finalWords firstBlockPad - (cubeBlocks fold + homeBlocks fold)) +
      (G.finalWords - min G.finalWords firstBlockPad))) = _
  rw [cube_home]
  have hcube : fold.blockWords * cubeBlocks fold = reservedPadWords := by cases fold <;> rfl
  have hhome : fold.lanes * homeBlocks fold = 112 := by cases fold <;> rfl
  rw [hcube, hhome, Spec.pads, spec_copied_pads, ← hoccupied]
  exact (Nat.add_assoc _ _ _).symm

/-- The committed data are right-aligned in the occupied prefix. The initial gap after the pad
region contains pads alone. -/
def dataLayout (active : ℕ) (hoccupied : G.finalWords = occupiedBlocks fold active) :
    DataLayout (family fold G h₀ h₁ hregion hcapacity).placement (Fin active) :=
  (family fold G h₀ h₁ hregion hcapacity).opening.dataOf (Equiv.refl _) (by
    change active + (family fold G h₀ h₁ hregion hcapacity).region ≤ fold.blockWords * G.finalWords
    rw [family_region, hoccupied]
    exact occupied_fit fold active)

/-- The first committed data word starts at the end of the prefix minus the data length. -/
theorem data_index (active : ℕ) (hoccupied : G.finalWords = occupiedBlocks fold active)
    (i : Fin active) :
    let A := family fold G h₀ h₁ hregion hcapacity
    let D := dataLayout (h₀ := h₀) (h₁ := h₁) (hregion := hregion) (hcapacity := hcapacity)
      active hoccupied
    A.flat (D.pos i) = Spec.messageEnd active fold.blockWords - active + i := by
  let A := family fold G h₀ h₁ hregion hcapacity
  have hfit : active ≤ A.words := by
    change active ≤ fold.blockWords * G.finalWords
    rw [hoccupied]
    exact (Nat.le_add_right _ _).trans (occupied_fit fold active)
  have hwords : A.words = Spec.messageEnd active fold.blockWords := by
    change fold.blockWords * G.finalWords = _
    rw [hoccupied, occupied_words]
  have hi : A.words - active + i < A.words := by have := i.isLt; omega
  change A.flat (A.pos (A.words - active + i) hi) = _
  rw [A.flat_pos, hwords]

/-- At a logical data position the executable mask adds the draw at the home of the model's
copied pad. -/
theorem masked_data_word {B : Type} [Add B] [Zero B]
    (active : ℕ) (hoccupied : G.finalWords = occupiedBlocks fold active)
    (raw logical : ℕ → B) (i : Fin active) :
    let A := family fold G h₀ h₁ hregion hcapacity
    let D := dataLayout (h₀ := h₀) (h₁ := h₁) (hregion := hregion) (hcapacity := hcapacity)
      active hoccupied
    Spec.maskedWord (0 : B) (· + ·) raw logical active fold.blockWords
        (Spec.messageEnd active fold.blockWords - active + i) =
      logical i + raw (A.flat (A.placement.homePos (D.copy i))) := by
  let A := family fold G h₀ h₁ hregion hcapacity
  let D := dataLayout (h₀ := h₀) (h₁ := h₁) (hregion := hregion) (hcapacity := hcapacity)
    active hoccupied
  let n := A.words - active + i
  have hwords : A.words = Spec.messageEnd active fold.blockWords := by
    change fold.blockWords * G.finalWords = _
    rw [hoccupied, occupied_words]
  have hfit : active + padWords ≤ A.words := by
    rw [hwords, ← occupied_words]
    exact occupied_fit fold active
  have hlo : A.words - active ≤ n := Nat.le_add_right _ _
  have hn : n < A.words := by have := i.isLt; dsimp only [n]; omega
  have hpad : 3072 ≤ n := by unfold padWords at hfit; omega
  have hcopy : Spec.copyIndex active fold.blockWords n = some (A.padNum (D.copy i)) :=
    family_copy_index active hoccupied n hn hpad
  change Spec.maskedWord (0 : B) (· + ·) raw logical active fold.blockWords
      (Spec.messageEnd active fold.blockWords - active + i) = _
  rw [← hwords]
  change Spec.maskedWord (0 : B) (· + ·) raw logical active fold.blockWords n = _
  rw [Spec.maskedWord, ite_eq_right (Nat.not_lt.mpr hpad), hcopy, Spec.payloadWord, ← hwords]
  rw [ite_eq_left ⟨hlo, hn⟩, family_home_index]
  simp [n, A, D]

/-- Each datum contributes its opening weight at its physical word and again at its pad's home.
Those terms cancel the pad and preserve the data's weighted opening. -/
theorem weighted_opening {B : Type*} [Field B] [CharP B 2]
    (active : ℕ) (hoccupied : G.finalWords = occupiedBlocks fold active)
    (data : Fin active → B) (pads : (family fold G h₀ h₁ hregion hcapacity).placement.PadIdx → B)
    (weights : Dual B (Fin active → B)) :
    let A := family fold G h₀ h₁ hregion hcapacity
    let D := dataLayout (h₀ := h₀) (h₁ := h₁) (hregion := hregion) (hcapacity := hcapacity)
      active hoccupied
    D.extend weights (D.E data + P A.placement pads) = weights data := by
  let A := family fold G h₀ h₁ hregion hcapacity
  let D := dataLayout (h₀ := h₀) (h₁ := h₁) (hregion := hregion) (hcapacity := hcapacity)
    active hoccupied
  change D.extend weights (D.E data + P A.placement pads) = weights data
  have hdata : D.extend weights (D.E data) = weights data :=
    LinearMap.congr_fun (D.extend_comp_E weights) data
  have hpads : D.extend weights (P A.placement pads) = 0 :=
    LinearMap.congr_fun (D.extend_comp_P weights) pads
  rw [map_add, hdata, hpads, add_zero]

/-- The two Payment layouts pinned in the Rust tests fit in 1680 homes. -/
theorem payment_layout_counts :
    occupiedBlocks .sixteen 61776 = 254 ∧ Spec.copiedPads 61776 256 = 1382 ∧
    Spec.fits 61776 256 65536 = true ∧ occupiedBlocks .sixteen 100352 = 404 ∧
    Spec.copiedPads 100352 256 = 1532 ∧ Spec.fits 100352 256 131072 = true := by decide

/-- The key-switch and large Recovery layouts pinned in the Rust tests also fit. -/
theorem recovery_layout_counts :
    occupiedBlocks .eight 3700 = 53 ∧ Spec.copiedPads 3700 128 = 232 ∧
    Spec.fits 3700 128 8192 = true ∧ occupiedBlocks .eight 125201 = 1003 ∧
    Spec.copiedPads 125201 128 = 1427 ∧ Spec.fits 125201 128 131072 = true := by decide

end PQZcash.Hinoki.ZK.LayoutS.CommonFixedLayout
