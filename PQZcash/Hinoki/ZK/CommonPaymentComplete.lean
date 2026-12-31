module

public import PQZcash.Hinoki.Spec.Keygen.BeepPolicy
public import PQZcash.Hinoki.ZK.CommonFixedLayout
public import PQZcash.Hinoki.ZK.GoodProbRom
public import PQZcash.Hinoki.ZK.KeyOpeningComplete

@[expose] public section

/-!
# Completeness of the public rank check for Common's wide-fold payments

The profiles use the fixed mask and the BEEP query policy at Common 42f71c3c. The law samples
uniform binding points, uniform field coins and independent uniform sets of distinct queries.
The bound includes the zero-coin rule of the designed checked prover.
-/

namespace PQZcash.Hinoki.ZK.LayoutS.CommonFixedLayout

open PQZcash.Fields PQZcash.Oracle Disclosures GoodCheck GoodProb Novel NovelCoins Prune Module CoinFreeBound
open scoped ENNReal

attribute [local instance] zmodModule128

/-- The basis and its four-fold twist have distinct second normalizers. -/
theorem coincide_ne_four_folds :
    sVal beta128 5 (beta128 5) ≠
      beta128 1 * (beta128 1 + 1) *
        (sVal beta128 4 (beta128 4) * sVal beta128 4 (beta128 4)) := by
  decide +kernel

/-- The two Bonsai payment profiles built by Common's Orchard key generator. -/
inductive PaymentSize where
  | twoByTwo
  | fiveByFive

namespace PaymentSize

/-- Active payload words measured when building both pinned Payment keys. -/
def active : PaymentSize → ℕ
  | .twoByTwo => 60579
  | .fiveByFive => 97561

/-- First-level increase in the agreement threshold per fold. -/
def foldRaise : PaymentSize → ℕ
  | .twoByTwo => 0
  | .fiveByFive => 64

/-- Fold work at the first and second levels. -/
def foldWork : PaymentSize → ℕ × ℕ
  | .twoByTwo => (18, 16)
  | .fiveByFive => (15, 17)

/-- Logarithm of the full message length. -/
def packedLog : PaymentSize → ℕ
  | .twoByTwo => 16
  | .fiveByFive => 17

/-- Number of leaf positions of the first tree. -/
def positions₀ (p : PaymentSize) : ℕ := 2 ^ (p.packedLog + 2)

/-- Number of leaf positions of the second tree. -/
def positions₁ (p : PaymentSize) : ℕ := 2 ^ p.packedLog

/-- Disclosure geometry of the two Payment profiles, each with four folds per stage. -/
def geometry (p : PaymentSize) : Geometry where
  lanes₀ := 4
  lanes₁ := 4
  finalWords := occupiedBlocks .sixteen p.active
  deep₀ := match p with
    | .twoByTwo => ![6, 6, 6, 5]
    | .fiveByFive => ![6, 6, 6, 6]
  deep₁ := ![5, 5, 5, 5]
  queries₀ := match p with
    | .twoByTwo => 37
    | .fiveByFive => 35
  queries₁ := match p with
    | .twoByTwo => 28
    | .fiveByFive => 27
  pins := 2
  switchPins := 2

/-- The geometry agrees with the executable integer policy for the two pinned sizes. -/
theorem policy_matches (p : PaymentSize) :
    let words := Spec.messageEnd p.active 256
    let l₀ := Spec.KeyPolicy.level p.packedLog 4 6 14 (words / 16) 18 p.foldRaise
    let l₁ := Spec.KeyPolicy.level (p.packedLog - 4) 4 8 10 (words / 256) 18
    l₀.positions = p.positions₀ ∧ l₁.positions = p.positions₁ ∧
      l₀.queries = p.geometry.queries₀ ∧ l₁.queries = p.geometry.queries₁ ∧
      l₀.foldSamples = List.ofFn p.geometry.deep₀ ∧ l₁.foldSamples = List.ofFn p.geometry.deep₁ ∧
      l₀.bindingSamples = p.geometry.pins ∧ l₁.bindingSamples = p.geometry.switchPins ∧
      (l₀.foldWork, l₁.foldWork) = p.foldWork := by
  cases p <;> decide +kernel

/-- The executable fixed layout fits the packed domain for this Payment. -/
theorem fits (p : PaymentSize) : Spec.fits p.active 256 (2 ^ p.packedLog) = true := by
  cases p <;> decide +kernel

/-- Fixed placement at a Payment profile. -/
def padFamily (p : PaymentSize) : Family p.geometry .sixteen :=
  let h := capacity_of_fits .sixteen p.active (2 ^ p.packedLog) p.fits
  family .sixteen p.geometry rfl rfl h.1 h.2

/-- There is room for the independent pad directions used by the completeness proof. -/
theorem checkRoom (p : PaymentSize) :
    CheckRoom p.geometry p.padFamily.placement p.positions₀ p.positions₁ 88 .sixteen where
  lanes₀ := by change 3 ≤ 4; decide
  lanes₁ := rfl
  words := by cases p <;> decide
  cube_first := p.padFamily.cube_first
  room₀ := by cases p <;> exact ⟨by decide, by decide, by decide, by decide, trivial⟩
  queries_pins := by cases p <;> decide
  deep_first := by cases p <;> decide
  deep_fold := by cases p <;> decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by change 3 < 4; decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    cases p <;> exact ⟨by decide, by decide, by decide, by decide, trivial⟩
  low u hu := by
    have h : p.padFamily.laneEnd = 88 := by cases p <;> decide
    exact p.padFamily.lowFinal_of_low u (by simpa only [h] using hu)
  low_le := by cases p <;> decide
  queries_low := by cases p <;> decide
  queries₀ := by cases p <;> decide
  queries₁ := by cases p <;> decide
  queries₀_le := by cases p <;> decide
  queries₁_le := by cases p <;> decide
  size₀ := by cases p <;> decide
  size₁ := by cases p <;> decide

variable (p : PaymentSize)

/-- The contribution of the random field coins to the per-header rank-check failure bound. -/
noncomputable def coinBound : ℝ≥0∞ :=
  let G := p.geometry
  (scalarCount G : ℝ≥0∞) / 2 ^ 128 +
    (((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) / 2 ^ 128 +
      ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀ G.deep₁
        (G.switchPins + G.deep₀ ⟨3, by change 3 < 4; decide⟩) : ℕ) : ℝ≥0∞) / 2 ^ 128)

/-- The query-position contribution, using groups of sixteen in the first tree. -/
noncomputable def positionBound : ℝ≥0∞ :=
  let q₀ := p.geometry.queries₀
  let q₁ := p.geometry.queries₁
  let d₀ := p.positions₀ + 1 - q₀
  let d₁ := p.positions₁ + 1 - q₁
  (((q₀.choose 2 * (q₁ * (q₁ - 1)) : ℕ) : ℝ≥0∞) /
        ((d₁ * (p.positions₁ + 2 - q₁) : ℕ) : ℝ≥0∞) +
      (q₀ : ℝ≥0∞) * (((1 * (q₁ * (q₁ - 1)) : ℕ) : ℝ≥0∞) /
        ((d₁ * (p.positions₁ + 2 - q₁) : ℕ) : ℝ≥0∞))) +
    (((p.positions₀ / 16 * 120 * (q₀ * (q₀ - 1)) : ℕ) : ℝ≥0∞) /
        ((d₀ * (p.positions₀ + 2 - q₀) : ℕ) : ℝ≥0∞)) *
      (((q₀ * q₁ : ℕ) : ℝ≥0∞) / (d₁ : ℝ≥0∞))

/-- For independently sampled uniform query sets the position contribution is at most
the pair and grouped-query estimate for the four-fold twist. -/
theorem position_failure_prob_le :
    (patternLaw p.positions₀ p.positions₁ p.checkRoom.queries₀_le
      p.checkRoom.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 p.padFamily.placement p.positions₀ p.positions₁) ≤
      p.positionBound := by
  let R := p.checkRoom
  refine coinFreeBadPruned_tier2_prob_le beta128 p.padFamily.placement linearIndependent_beta128
    (d := 88) (by change 2 ≤ 4; decide) R.lanes₁_lt R.low_le_pow R.low_le
    (lt_of_lt_of_le (by decide : 1 < 4) R.finalWords_pos) R.low _ _
    R.queries₀_le R.queries₁_le R.size₀ R.size₁ R.queries₀ R.queries₁ R.queries_low
    (nb := p.positions₀ / 16) (w := 120) (by cases p <;> decide)
    (by cases p <;> decide +kernel) ?_
  intro x y h
  exact (beta128_row_eq_value_of_normalizer p.padFamily.placement (k := 4) (by decide)
    coincide_ne_four_folds (by decide : 3 ≤ 88) R.low_le R.low h.symm).2

/-- For a fixed header outside the exceptional binding-point event, the probability that the
public rank check rejects is bounded by the position term and the field-coin term. -/
theorem rank_check_pins_failure_prob_le
    (weights : Dual F128 (Words F128 p.geometry)) (z : Fin p.geometry.pins → F128)
    (hz : ¬ HeaderBad beta128 p.positions₀ p.geometry.lanes₀
      ⟨0, by change 0 < 2; decide⟩ ⟨1, by change 1 < 2; decide⟩ z) :
    (coinLawPins beta128 p.positions₀ p.positions₁ p.checkRoom.queries₀_le
      p.checkRoom.queries₁_le z).toOuterMeasure
        {raw | goodCheckPruned p.padFamily.placement (novelCoins beta128 raw) weights = false} ≤
      p.positionBound + p.coinBound :=
  (checkRoom_goodCheckPruned_fail_pins_struct_prob_le p.checkRoom ⟨3, by change 3 < 4; decide⟩ rfl
    ⟨0, by change 0 < 2; decide⟩ ⟨1, by change 1 < 2; decide⟩
    (by change (0 : Fin 2) ≠ 1; decide) weights z hz _ subset_rfl).trans
    (add_le_add_left p.position_failure_prob_le _)

/-- The two query sets and the field coins drawn after the binding points are fixed. -/
abbrev OpeningSamples :=
  (PosSet p.positions₀ p.geometry.queries₀ × PosSet p.positions₁ p.geometry.queries₁) ×
    (FieldIdx p.geometry → F128)

/-- The model of one attempt draws its binding points independently of the other samples. -/
noncomputable def attemptSamples : PMF ((Fin p.geometry.pins → F128) × p.OpeningSamples) :=
  prodLaw (uniform _) (prodLaw
    (patternLaw p.positions₀ p.positions₁ p.checkRoom.queries₀_le p.checkRoom.queries₁_le)
    (uniform _))

/-- Read the model's opening coins from the binding points and remaining samples. -/
noncomputable def attemptRaw (z : Fin p.geometry.pins → F128) (s : p.OpeningSamples) :
    Raw F128 p.geometry :=
  rawOf (withPins z s.2) (posOf beta128 s.1.1) (posOf beta128 s.1.2)

/-- The contribution of the exceptional binding-point event. -/
noncomputable def headerBound : ℝ≥0∞ :=
  ((p.geometry.pins * p.geometry.pins + 1 + p.geometry.pins * p.positions₀ : ℕ) :
    ℝ≥0∞) / 2 ^ 128

/-- The additional zero-coin rejection contribution of the checked prover. -/
noncomputable def zeroBound : ℝ≥0∞ := (h0ExtraCount p.geometry : ℝ≥0∞) / 2 ^ 128

/-- A bound for one honest attempt under the independent sample law. -/
noncomputable def attemptBound : ℝ≥0∞ :=
  p.headerBound + ((p.positionBound + p.coinBound) + p.zeroBound)

/-- The attempt rejects when either the public pruned rank check or the zero-coin guard rejects. -/
def rejects (weights : (Fin p.geometry.pins → F128) → Dual F128 (Words F128 p.geometry))
    (s : (Fin p.geometry.pins → F128) × p.OpeningSamples) : Prop :=
  let coins := novelCoins beta128 (p.attemptRaw s.1 s.2)
  goodCheckPruned p.padFamily.placement coins (weights s.1) = false ∨ ¬ H0 coins

/-- The public rank check with zero-coin rejection fails with at most this probability in the
independent sample model. The opening weights may depend on the binding points. -/
theorem attempt_rejection_prob_le
    (weights : (Fin p.geometry.pins → F128) → Dual F128 (Words F128 p.geometry)) :
    p.attemptSamples.toOuterMeasure {s | p.rejects weights s} ≤ p.attemptBound := by
  let i₀ : Fin p.geometry.pins := ⟨0, by change 0 < 2; decide⟩
  let i₁ : Fin p.geometry.pins := ⟨1, by change 1 < 2; decide⟩
  let bad : Set (Fin p.geometry.pins → F128) :=
    {z | HeaderBad beta128 p.positions₀ p.geometry.lanes₀ i₀ i₁ z}
  have hheader : (uniform _).toOuterMeasure bad ≤ p.headerBound := by
    have h := headerBad_prob_le beta128 p.positions₀ p.geometry.lanes₀ i₀ i₁
      (by change (0 : Fin 2) ≠ 1; decide)
    rwa [mul_inv_card_F128] at h
  refine (prodLaw_prob_le _ _ _ bad (ε := (p.positionBound + p.coinBound) + p.zeroBound) ?_).trans
    (add_le_add_left hheader _)
  intro z hz
  have hz' : ¬ HeaderBad beta128 p.positions₀ p.geometry.lanes₀ i₀ i₁ z := hz
  have h := goodCheckPruned_h0_fail_pins_prob_le beta128 p.positions₀ p.positions₁
    p.checkRoom.queries₀_le p.checkRoom.queries₁_le p.padFamily.placement (weights z) z
  rw [mul_inv_card_F128] at h
  have hc := h.trans (add_le_add_left (p.rank_check_pins_failure_prob_le (weights z) z hz') _)
  rw [coinLawPins, PMF.toOuterMeasure_map_apply] at hc
  exact hc

/-- The rounded upper bounds in parts per million for the two Payment profiles. -/
def failureBoundPpm : PaymentSize → ℕ
  | .twoByTwo => 727
  | .fiveByFive => 149

set_option exponentiation.threshold 512 in
/-- The exact grouped-query, header and field-coin terms fit the rounded upper bounds. -/
theorem attemptBound_le : p.attemptBound ≤ (p.failureBoundPpm : ℝ≥0∞) / 10 ^ 6 := by
  cases p
  case' twoByTwo =>
    change (524293 : ℝ≥0∞) / 2 ^ 128 +
      ((((503496 / 4291494590 + 37 * (756 / 4291494590)) +
          (2618818560 / 68700865772) * (1036 / 65509)) +
        (75 / 2 ^ 128 + (3760896 / 2 ^ 128 + 398662 / 2 ^ 128))) +
        93 / 2 ^ 128) ≤ 727 / 10 ^ 6
  case' fiveByFive =>
    change (1048581 : ℝ≥0∞) / 2 ^ 128 +
      ((((417690 / 17173185162 + 35 * (702 / 17173185162)) +
          (4679270400 / 274842780770) * (945 / 131046)) +
        (75 / 2 ^ 128 + (6051840 / 2 ^ 128 + 643263 / 2 ^ 128))) +
        92 / 2 ^ 128) ≤ 149 / 10 ^ 6
  all_goals
    refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp ?_
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    norm_num

/-- An honest sampled attempt with the wide Payment geometry fails the checked prover's public
test with probability at most 727 per million for 2×2 and 149 per million for 5×5. -/
theorem rank_check_failure_prob_le
    (weights : (Fin p.geometry.pins → F128) → Dual F128 (Words F128 p.geometry)) :
    p.attemptSamples.toOuterMeasure {s | p.rejects weights s} ≤
      (p.failureBoundPpm : ℝ≥0∞) / 10 ^ 6 :=
  (p.attempt_rejection_prob_le weights).trans p.attemptBound_le

end PaymentSize
end PQZcash.Hinoki.ZK.LayoutS.CommonFixedLayout
