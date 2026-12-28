import PQZcash.Hinoki.Soundness.Composition.Find.JoinList
import PQZcash.Hinoki.Soundness.Composition.Find.StageData
import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasAtReplay
import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasSacrificeTest
import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasTies

/-!
# The finders of the third stage's classes

The ties of the third stage (`pallasStageTies`) have eight kinds of classes and no event of their
own: the coordinates of the point that batches the equations, the rounds of the gate sumcheck,
the products' own sacrifices, the challenge of the projection, the coordinates of the mix and the
rounds of the check of the products in one batch, the sacrifice of its last product, and the
challenge of the batch of the forms. This file gives each class a finder that is computed, and
joins them into the stage's two.

* A class whose set is read from the datum of a state (`gateWay`, `projectionWay`, `formsWay`,
  `batchMixWay`, `batchRoundWay`) has the finder of `Find/StageData.lean` with the datum found by
  the replay of the stage from the state's history (`pallasAt?`): `gateWayFinder`,
  `projectionWayFinder`, `formsWayFinder`, `batchMixWayFinder`, `batchRoundWayFinder`. The replay
  decides the datum of every state (`pallasAt?_eq_some_iff`), so nothing about the state is
  asked.
* A class whose set needs no datum (`pointWay`, `ownWay`, `batchSacrificeWay`) has the finder of
  the test of its sets: `pointWayFinder`, `ownWayFinder`, `batchSacrificeWayFinder`.
* `PallasClass` names the classes of the stage by data, and `pallasClasses key P` lists the names
  in the order of the stage's ties, with lengths that the key gives. `map_way_pallasClasses` says
  that their classes are the stage's, in order, and `PallasClass.finder` is the finder of each.
* The stage's two finders: `pallasStageWaysFinder`, of its classes, joined in that order with the
  place of a witness at its class (`Placed.ofNames`), and `pallasStageExtraFinder`, of its events,
  of which there are none (`pallasStageTies_extra`).

The classes, the sets and the ties are specifications and are not computed: they stand only in
the properties that the finders are for.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## The finder of each class -/

/-- **The finder of the class of a coordinate of the point that batches the equations**
(`pointWay`), for a reading of the equations' values: the entry of the log whose answer passes
`pointSetsTest` at the state that its query samples from. -/
def pointWayFinder (key : Key) (table : blake3.Log → Transcript → List (List Fp) → ℕ → Fp)
    (i : ℕ) : Finder (pointWay key table i).Bad :=
  Finder.ofPallasStates (pointSets key table i) 1 (pointSetsTest key table i)
    fun log s c _ => pointSetsTest_iff key table i log s c

/-- **The finder of the class of a round of the gate sumcheck** (`gateWay`): `gateFinder` with
the datum of a state found by the replay of the exchange before the round's challenge. -/
def gateWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ) :
    Finder (gateWay scales key P i).Bad :=
  gateFinder scales key P i (pallasAt? key (gatePrefix key.relation i) 2) fun _ _ _ =>
    pallasAt?_eq_some_iff (fun batch => pallasReplays_gatePrefix key.relation i batch)
      fun batch => readsAbsorbed_gatePrefix key.relation i batch

/-- **The finder of the class of a product's own sacrifice** (`ownWay`): the entry of the log
whose answer passes `ownSetsTest` at the state that its query samples from. -/
def ownWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (j : ℕ) :
    Finder (ownWay scales key P j).Bad :=
  Finder.ofPallasStates (fun log s => ownSets key P.layout j (bitsAt scales key P log s)) 1
    (ownSetsTest scales key P j) fun log s c _ => ownSetsTest_iff scales key P j log s c

/-- **The finder of the class of the challenge of the projection** (`projectionWay`):
`projectionFinder` with the datum of a state found by the replay of the exchange before the
challenge. -/
def projectionWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) :
    Finder (projectionWay scales key P).Bad :=
  projectionFinder scales key P (pallasAt? key (projectionPrefix key.relation) 2) fun _ _ _ =>
    pallasAt?_eq_some_iff (fun batch => pallasReplays_projectionPrefix key.relation batch)
      fun batch => readsAbsorbed_projectionPrefix key.relation batch

/-- **The finder of the class of a coordinate of the mix of the batch of the products**
(`batchMixWay`): `batchMixFinder` with the datum of a state found by the replay of the exchange
before the coordinate. -/
def batchMixWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ) :
    Finder (batchMixWay scales key P i).Bad :=
  batchMixFinder scales key P i (pallasAt? key (batchPrefix key.relation (batchMix i)) 0)
    fun _ _ _ => pallasAt?_eq_some_iff
      (fun batch => pallasReplays_batchPrefix key.relation (pallasReplays_batchMix i) batch)
      fun batch => readsAbsorbed_batchPrefix key.relation (readsAbsorbed_batchMix i) batch

/-- **The finder of the class of a round of the sumcheck of the batch of the products**
(`batchRoundWay`): `batchRoundFinder` with the datum of a state found by the replay of the
exchange before the round's challenge. -/
def batchRoundWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) (i : ℕ) :
    Finder (batchRoundWay scales key P i).Bad :=
  batchRoundFinder scales key P i
    (pallasAt? key (batchPrefix key.relation (batchRoundPart key.relation.pallasLayout i)) 0)
    fun _ _ _ => pallasAt?_eq_some_iff
      (fun batch => pallasReplays_batchPrefix key.relation
        (pallasReplays_batchRoundPart key.relation.pallasLayout i) batch)
      fun batch => readsAbsorbed_batchPrefix key.relation
        (readsAbsorbed_batchRoundPart key.relation.pallasLayout i) batch

/-- **The finder of the class of the sacrifice of the batch's last product**
(`batchSacrificeWay`): the entry of the log whose answer passes `batchSacrificeSetsTest` at the
state that its query samples from. -/
def batchSacrificeWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) :
    Finder (batchSacrificeWay scales key P).Bad :=
  Finder.ofPallasStates
    (fun log s => batchSacrificeSets key P.layout (bitsAt scales key P log s)) 1
    (batchSacrificeSetsTest scales key P)
    fun log s c _ => batchSacrificeSetsTest_iff scales key P log s c

/-- **The finder of the class of the challenge of the batch of the forms** (`formsWay`):
`formsFinder` with the datum of a state found by the replay of the exchange before the
challenge. -/
def formsWayFinder (scales : ℕ) (key : Key) (P : KeyParts key) :
    Finder (formsWay scales key P).Bad :=
  formsFinder scales key P (pallasAt? key (formsPrefix key.relation) 2) fun _ _ _ =>
    pallasAt?_eq_some_iff (fun batch => pallasReplays_formsPrefix key.relation batch)
      fun batch => readsAbsorbed_formsPrefix key.relation batch

/-! ## The classes of the stage, by name -/

/-- **A class of the third stage, by name**: a coordinate of the point that batches the
equations, a round of the gate sumcheck, a product's own sacrifice, the projection, a coordinate
of the mix or a round of the check of the products in one batch, the sacrifice of its last
product, and the batch of the forms. -/
inductive PallasClass
  /-- A coordinate of the point that batches the equations. -/
  | point (i : ℕ)
  /-- The challenge of a round of the gate sumcheck. -/
  | gate (i : ℕ)
  /-- The challenge of the sacrifice of a product that has one of its own. -/
  | own (j : ℕ)
  /-- The challenge of the projection. -/
  | projection
  /-- A coordinate of the mix of the batch of the products. -/
  | batchMix (i : ℕ)
  /-- The challenge of a round of the sumcheck of the batch of the products. -/
  | batchRound (i : ℕ)
  /-- The challenge of the sacrifice of the batch's last product. -/
  | batchSacrifice
  /-- The challenge of the batch of the forms. -/
  | forms

/-- The class that a name stands for. -/
noncomputable def PallasClass.way (scales : ℕ) (key : Key) (P : KeyParts key) :
    PallasClass → Way
  | .point i => pointWay key (equationsAt scales key P) i
  | .gate i => gateWay scales key P i
  | .own j => ownWay scales key P j
  | .projection => projectionWay scales key P
  | .batchMix i => batchMixWay scales key P i
  | .batchRound i => batchRoundWay scales key P i
  | .batchSacrifice => batchSacrificeWay scales key P
  | .forms => formsWay scales key P

/-- **The names of the classes of the third stage**, in the order of the stage's ties: the
coordinates of the point, the rounds of the gate sumcheck, the products' own sacrifices, the
projection, the coordinates of the mix and the rounds of the batch of the products, the
sacrifice of its last product if there is a batch, and the batch of the forms. -/
def pallasClasses (key : Key) (P : KeyParts key) : List PallasClass :=
  (List.range (arity key.relation.equations.size)).map .point
    ++ ((List.range key.relation.gateRounds).map .gate
      ++ ((List.range P.counts.ownSacrifices).map .own
        ++ ([.projection]
          ++ (((List.range P.counts.batchRounds).map .batchMix
              ++ ((List.range P.counts.batchRounds).map .batchRound
                ++ (List.range (if P.counts.batched then 1 else 0)).map fun _ => .batchSacrifice))
            ++ [.forms]))))

variable {scales : ℕ} {key : Key} {A : Adversary}

/-- **The named classes are the classes of the stage's ties, in order.** -/
theorem map_way_pallasClasses (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasClasses key P).map (PallasClass.way scales key P)
      = (pallasStageTies (scales := scales) (A := A) P hdomain).ways := by
  simp only [pallasClasses, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, PallasClass.way]
  rfl

/-- **The classes of the stage's ties are the named classes**, in order. -/
theorem pallasStageTies_ways (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasStageTies (scales := scales) (A := A) P hdomain).ways
      = (pallasClasses key P).map (PallasClass.way scales key P) :=
  (map_way_pallasClasses P hdomain).symm

/-- **The stage's ties add no event**: its classes are charged the eight events of `pairEvents`
alone. -/
theorem pallasStageTies_extra (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasStageTies (scales := scales) (A := A) P hdomain).extra = [] :=
  rfl

/-- **The finder of each class of the third stage.** -/
def PallasClass.finder (scales : ℕ) (key : Key) (P : KeyParts key) :
    (c : PallasClass) → Finder (c.way scales key P).Bad
  | .point i => pointWayFinder key (equationsAt scales key P) i
  | .gate i => gateWayFinder scales key P i
  | .own j => ownWayFinder scales key P j
  | .projection => projectionWayFinder scales key P
  | .batchMix i => batchMixWayFinder scales key P i
  | .batchRound i => batchRoundWayFinder scales key P i
  | .batchSacrifice => batchSacrificeWayFinder scales key P
  | .forms => formsWayFinder scales key P

/-! ## The stage's two finders -/

/-- **The finder of the classes of the third stage's ties**: the finders of the named classes,
joined in the order of `pallasClasses`, with the place of a witness at its class. -/
def pallasStageWaysFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ w ∈ (pallasStageTies (scales := scales) (A := A) P hdomain).ways,
      w.Bad log :=
  (Placed.ofNames (PallasClass.finder scales key P) (pallasClasses key P)).ofIff fun log => by
    rw [pallasStageTies_ways, exists_mem_map_bad]

/-- **The parts of the finder of the stage's classes are the stage's classes**: as many as the
names of `pallasClasses`. -/
theorem parts_pallasStageWaysFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    (pallasStageWaysFinder scales A P hdomain).parts = (pallasClasses key P).length :=
  Placed.parts_ofNames (PallasClass.finder scales key P) (pallasClasses key P)

/-- **The place of a witness of the stage's finder is the place of a class that the log is bad
in**: the name at that place in `pallasClasses` stands for a class whose event the log has. -/
theorem place_pallasStageWaysFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) {log : blake3.Log}
    (w : (pallasStageWaysFinder scales A P hdomain).finder.Witness log) :
    ∃ c, (pallasClasses key P)[(pallasStageWaysFinder scales A P hdomain).place w]? = some c
      ∧ (c.way scales key P).Bad log :=
  Placed.place_ofNames (PallasClass.finder scales key P) (pallasClasses key P) w

/-- **The finder of the events of the third stage's ties**: there are none, so it finds nothing
and has no part. -/
def pallasStageExtraFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ B ∈ (pallasStageTies (scales := scales) (A := A) P hdomain).extra,
      B log :=
  Placed.empty fun log => by
    rw [pallasStageTies_extra]
    exact not_exists_mem_nil_event log

end PQZcash.Hinoki.Composition
