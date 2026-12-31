module

public import PQZcash.Hinoki.TraceRefinement.Internal.Policy
public import PQZcash.Hinoki.ZK.KeyProfiles
public import PQZcash.Hinoki.ZK.KeyOpening
public import PQZcash.Hinoki.ZK.RecoveryPolicyBits

@[expose] public section

/-!
# Trace policy and placement in the ZK key model

The projections below read the 23-field Rust trace record and compare it with the
occupied-prefix geometry used by `KeyOpening`. The key-switch model imposes a floor
of 59 blocks. The measured key has 53 blocks.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal

open PQZcash.Hinoki.Spec
open PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Disclosures
open PQZcash.Hinoki.ZK.LayoutS

/-- Occupied words, final words, per-level queries, binding samples, all disclosed values,
and successive fold sample counts in the trace. -/
def traceGeometry (p : List Nat) : List Nat :=
  [p.getD 3 0, p.getD 3 0 / p.getD 2 0, p.getD 7 0, p.getD 16 0, p.getD 10 0, p.getD 19 0,
    p.getD 5 0] ++ (p.drop 11).take 4 ++ (p.drop 20).take 3

def openingGeometry (O : KeyOpening) : List Nat :=
  [O.words, O.G.finalWords, O.G.queries₀, O.G.queries₁, O.G.pins, O.G.switchPins,
    O.G.laterCount + O.G.pins] ++ List.ofFn O.G.deep₀ ++ List.ofFn O.G.deep₁

/-- The 18 grind widths in opening order, reconstructed from the per-level record. -/
def traceWorkWidths (p : List Nat) (queryWork : Nat) : List Nat :=
  [p.getD 9 0] ++ (List.replicate 4 [p.getD 8 0, p.getD 9 0]).flatten ++
    [queryWork, p.getD 18 0] ++ (List.replicate 3 [p.getD 17 0, p.getD 18 0]).flatten ++ [queryWork]

theorem js2_geometry :
    traceGeometry (policy 30916 16 6 8 14 10 18) = openingGeometry KeyOpening.joinSplit2 := by
  rw [policy_js2]
  decide +kernel

theorem js2_pad_count : pads 30916 128 = Fintype.card joinSplit2S.PadIdx := by
  rw [KeyOpening.joinSplit2_card_padIdx]
  decide +kernel

theorem js2_work_widths :
    traceWorkWidths (policy 30916 16 6 8 14 10 18) 18 = Recovery.recovery16BitsList := by
  rw [policy_js2]
  decide +kernel

theorem ks_geometry :
    traceGeometry (policy 3692 13 4 7 12 10 13) =
      [6784, 53, 54, 32, 2, 2, 1229, 5, 5, 5, 5, 5, 5, 5] ∧
    openingGeometry KeyOpening.keySwitch = [7552, 59, 56, 33, 2, 2, 1274, 5, 5, 5, 5, 5, 5, 5] := by
  rw [policy_ks_auth]
  decide +kernel

theorem ks_geometry_ne :
    traceGeometry (policy 3692 13 4 7 12 10 13) ≠ openingGeometry KeyOpening.keySwitch := by
  rw [ks_geometry.1, ks_geometry.2]
  decide

theorem ks_pad_counts : pads 3692 128 = 1624 ∧ Fintype.card keySwitchS.PadIdx = 1672 :=
  ⟨by decide +kernel, KeyOpening.keySwitch_card_padIdx⟩

theorem ks_payload_starts : messageEnd 3692 128 - 3692 = 3092 ∧
    KeyOpening.keySwitch.words - 3692 = 3860 := by decide +kernel

theorem ks_work_widths :
    traceWorkWidths (policy 3692 13 4 7 12 10 13) 13 = Recovery.keySwitchBitsList := by
  rw [policy_ks_auth]
  decide +kernel

/-- Flatten the two model lanes and block into the Rust word number. -/
def flatWord {G : Geometry} (A : Family G) (pos : Pos G) : Nat := A.flat pos

theorem flatWord_pos {G : Geometry} (A : Family G) (w : Nat) (hw : w < 128 * G.finalWords) :
    flatWord A (A.pos w hw) = w :=
  A.flat_pos w hw

/-- Every copied pad of a model family with the 1,280-word reserve has the same physical
home as the fixed-mask implementation at its model pad number. -/
theorem model_home {G : Geometry} (A : Family G) (hc : A.cube = 10) (σ : A.placement.HPad) :
    flatWord A (A.placement.homePos σ) = home (A.padNum σ) := by
  rw [flatWord, Family.flat_homePos, hc, home]
  change 1280 + 16 * (A.padNum σ / 15) + A.padNum σ % 15 = _
  rw [Nat.mul_comm 16]

/-- The model and the fixed mask identify the same copy at every occupied payload position
when the two cutoffs and the 3,072-word pad region agree. -/
theorem model_copy {G : Geometry} (A : Family G) (active w : Nat)
    (hr : A.cube + A.home = 24)
    (hs : messageEnd active 128 = 128 * G.finalWords) (hl : laneEnd active 128 = 128 * A.laneEnd)
    (hw : w < 128 * G.finalWords) (hlo : 128 * (A.cube + A.home) ≤ w) :
    copyIndex active 128 w = some (A.padNum (A.copy w hw hlo)) := by
  have hw' : 3072 ≤ w ∧ w < messageEnd active 128 := by omega
  have hregion : A.region = 3072 := by
    change 128 * (A.cube + A.home) = 3072
    rw [hr]
  have hbranch : w < 128 * A.laneEnd ↔ w / 128 < A.laneEnd := by omega
  have hwA : w < A.words := hw
  have hloA : A.region ≤ w := hlo
  change copyIndex active 128 w = some (A.padNum (A.copy w hwA hloA))
  rw [copyIndex, ite_eq_left hw', lanePads, hl, Family.padNum_copy, hregion]
  change (if w < 128 * A.laneEnd then _ else _) =
    some (if w / 128 < A.laneEnd then _ else _)
  simp only [hbranch]
  split_ifs <;> rfl

theorem js2_copy (w : Nat) (hw : w < 128 * Geometry.joinSplit2.finalWords)
    (hlo : 128 * (Family.joinSplit2.cube + Family.joinSplit2.home) ≤ w) :
    copyIndex 30916 128 w = some (Family.joinSplit2.padNum (Family.joinSplit2.copy w hw hlo)) :=
  model_copy Family.joinSplit2 30916 w rfl (by decide +kernel) (by decide +kernel) hw hlo

/-- Which of the implementation's 3,072 independent draws supplies each model pad. -/
def modelDrawIndex {G : Geometry} (A : Family G) : A.placement.PadIdx → Nat
  | .inl (j, j', b) => flatWord A (j, j', A.blk (.inl b))
  | .inr (.inl (j', b)) => flatWord A (LayoutS.top G, j', A.blk (.inr (.inl b)))
  | .inr (.inr σ) => flatWord A (A.placement.homePos σ)

/-- The right-aligned 30,916 logical payload words of the JS2 model. -/
def js2Payload : DataLayout joinSplit2S (Fin 30916) :=
  Family.joinSplit2.data 3132 (by decide +kernel) (by decide +kernel)

/-- At each logical data position the executable Rust-style mask reads the same word as
the model's sum of the embedded data and the pad matrix, for arbitrary data and raw draws. -/
theorem js2_masked_payload {B : Type} [Field B] (raw logical : Nat → B) (d : Fin 30916) :
    maskedWord 0 (· + ·) raw logical 30916 128 (3132 + d) =
      (wordAt (js2Payload.pos d))
        (js2Payload.E (fun k => logical k.val) +
          LayoutS.P joinSplit2S (fun pad => raw (modelDrawIndex Family.joinSplit2 pad))) := by
  let w : Nat := 3132 + d
  have hd := d.isLt
  have hlo : 128 * (Family.joinSplit2.cube + Family.joinSplit2.home) ≤ w := by
    change 3072 ≤ 3132 + d.val
    omega
  have hw : w < 128 * Geometry.joinSplit2.finalWords := by
    change 3132 + d.val < 34048
    omega
  have hge : ¬w < 3072 := Nat.not_lt.mpr hlo
  rw [map_add, js2Payload.wordAt_E_pos, wordAt_P_of_pad _ (js2Payload.pad_pos d)]
  change maskedWord 0 (· + ·) raw logical 30916 128 w =
    logical d.val + raw (flatWord Family.joinSplit2
      (Family.joinSplit2.placement.homePos (Family.joinSplit2.copy w hw hlo)))
  rw [model_home _ rfl, maskedWord, ite_eq_right hge, js2_copy w hw hlo]
  dsimp only
  congr 1
  change (if 3132 ≤ 3132 + d.val ∧ 3132 + d.val < 34048 then
    logical (3132 + d.val - 3132) else 0) = logical d.val
  simp [show 3132 + d.val < 34048 by omega]

private theorem js2_padNum_lt (σ : Family.joinSplit2.placement.HPad) :
    Family.joinSplit2.padNum σ < copiedPads 30916 128 := by
  rcases σ with ⟨j, i⟩ | i
  · have hj : (Family.joinSplit2.lane₁ j).val < 8 := (Family.joinSplit2.lane₁ j).isLt
    have hi : i.val < 64 := i.isLt
    change (Family.joinSplit2.lane₁ j).val + 8 * i.val < 690
    omega
  · have hi : i.val < 178 := i.isLt
    change 512 + i.val < 690
    omega

/-- The physical home word in the executable mask and in the model carries exactly the
same raw draw, for each of the 690 copied JS2 pads. -/
theorem js2_masked_home {B : Type} [Field B] (raw logical : Nat → B) (σ : joinSplit2S.HPad) :
    maskedWord 0 (· + ·) raw logical 30916 128 (home (Family.joinSplit2.padNum σ)) =
      (wordAt (joinSplit2S.homePos σ))
        (js2Payload.E (fun k => logical k.val) +
          LayoutS.P joinSplit2S (fun pad => raw (modelDrawIndex Family.joinSplit2 pad))) := by
  have hcap : copiedPads 30916 128 ≤ 1680 := by decide +kernel
  have hi := js2_padNum_lt σ
  have hw := (home_bounds (Nat.lt_of_lt_of_le hi hcap)).2.1
  rw [map_add, js2Payload.wordAt_E_homePos, wordAt_P_homePos, zero_add]
  change maskedWord 0 (· + ·) raw logical 30916 128 (home (Family.joinSplit2.padNum σ)) =
    raw (flatWord Family.joinSplit2 (Family.joinSplit2.placement.homePos σ))
  rw [model_home Family.joinSplit2 rfl σ]
  simp [maskedWord, hw, entropyIndex_home hcap hi]

/-- In the 53 occupied Rust blocks the two KS layouts use the same copy numbers. The
additional six model blocks still change the offset of the right-aligned logical data. -/
theorem ks_common_copy (w : Nat) (hw : w < messageEnd 3692 128) (hlo : 3072 ≤ w) :
    copyIndex 3692 128 w = some (Family.keySwitch.padNum (Family.keySwitch.copy w
      (by change w < 7552; change w < 6784 at hw; omega) hlo)) := by
  have hwA : w < Family.keySwitch.words := by change w < 7552; change w < 6784 at hw; omega
  have hloA : Family.keySwitch.region ≤ w := hlo
  change copyIndex 3692 128 w = some (Family.keySwitch.padNum (Family.keySwitch.copy w hwA hloA))
  rw [copyIndex, ite_eq_left ⟨hlo, hw⟩, ite_eq_left (show w < laneEnd 3692 128 from hw)]
  have h : w / SecondFold.eight.blockWords < Family.keySwitch.laneEnd := by
    change w / 128 < 59
    change w < 6784 at hw
    omega
  rw [Family.padNum_copy, ite_eq_left h]
  rfl

/-- The schedule projection is parametric in the slack bits. Neither the
recorder nor the checker infers an entropy law from a concrete tape. -/
def scheduleOf (p : Spec.Profile) (d : Dimensions) (l : Layout) (slack : Nat) :
    Recovery.Profile where
  eqLog := d.eqLog
  degree := d.degree
  gateRounds := d.rounds
  groups := d.groups
  batchRounds := if p.products < 4 then 0 else ceilLg p.products
  columns := 25
  columnBits := d.columnBits
  logBits := l.logBits
  folds := 2*p.columns
  foldBits := 64+p.rowLog
  quotientBits := 24
  columnsLog := l.logBits-p.rowLog
  rowsLog := p.rowLog
  gateLog := d.gateLog
  productLog := d.productLog
  lanes := 128
  slackBits := slack

def keyProfile (c : Circuit) :=
  match c with
  | .js2 => Recovery.Profile.joinSplit2
  | .ks => Recovery.Profile.keySwitchKey

def padAddresses (c : Circuit) :=
  match c with
  | .js2 => Recovery.joinSplit2Addresses
  | .ks => Recovery.keySwitchKeyAddresses

/-- All pre-opening schedule fields, six physical offsets and the logical
data size, for any key passing the separate preprocessing command. -/
theorem accepted_profile (t : KeyTrace) (h : checkKey t = .ok ()) (slack : Nat) :
    let l := layoutFor t.circuit t.sections
    let p := profile t.circuit
    let a := padAddresses t.circuit
    ∃ d, Spec.measure t.circuit t.sections t.expansion = .ok d ∧
      scheduleOf p d l slack = keyProfile t.circuit slack ∧
      [128*l.first, 128*(l.first+2*p.columns), 128*(l.pallasStart-2*l.logBits),
       128*l.pallasStart, 128*(l.pallasStart+2*p.arith), 128*l.witness] =
      [a.firstBit,a.columnStart,a.roundStart,a.pallasStart,a.quotientStart,a.endBit] ∧
      Recovery.dataWords (keyProfile t.circuit slack) l.witness = l.active := by
  have hp := key_trace_refines t h
  refine ⟨_, hp.2, ?_⟩
  simp only [layoutFor, hp.1.1.2.1]
  cases t.circuit
  · exact ⟨rfl, by decide +kernel, Recovery.joinSplit2_dataWords slack⟩
  · exact ⟨rfl, by decide +kernel, Recovery.keySwitchKey_dataWords slack⟩

def OpeningComparison (c : Circuit) (v : List Nat) : Prop :=
  match c with
  | .js2 => traceGeometry v = openingGeometry KeyOpening.joinSplit2 ∧
      traceWorkWidths v 18 = Recovery.recovery16BitsList
  | .ks => traceGeometry v ≠ openingGeometry KeyOpening.keySwitch ∧
      traceWorkWidths v 13 = Recovery.keySwitchBitsList

private theorem derived_policy (c : Circuit) (s : Sections) :
    (derive (profile c) s).policy = numbers (keyPolicy c s) := by
  simp only [derive, keyPolicy, layoutFor]

private theorem compare_fixed (c : Circuit) : OpeningComparison c (fixedPolicy c) := by
  cases c <;> simp only [OpeningComparison, fixedPolicy]
  · exact ⟨js2_geometry, js2_work_widths⟩
  · exact ⟨ks_geometry_ne, ks_work_widths⟩

theorem accepted_policy (t : KeyTrace) (h : checkKey t = .ok ()) :
    t.key.policy = numbers (fixedPolicy t.circuit) ∧
    OpeningComparison t.circuit (fixedPolicy t.circuit) := by
  have hp := key_trace_refines t h
  refine ⟨?_, compare_fixed t.circuit⟩
  rw [hp.1.2.1, derived_policy, fixed_policy t.circuit t.sections hp.1.1.2.1]

end PQZcash.Hinoki.TraceRefinement.Internal
