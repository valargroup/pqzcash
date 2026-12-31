module
public import PQZcash.Hinoki.Spec.Keygen.Measure
public import PQZcash.Hinoki.Spec.Keygen.Compile
public import PQZcash.Hinoki.Spec.Prover.Wire

@[expose] public section
namespace PQZcash.Hinoki.Spec

/-- Satisfaction, with auxiliary slot values and a gate expansion supplied as certificates.
This starts at the packed grid. It does not assert synthesis from private advice. -/
def Satisfies (c : Circuit) (s : Sections) (e : Expansion)
    (x inputs grid values : ByteArray) : Prop :=
  checkField s.fields s.optional (profile c).shapeBytes x grid values = .ok () ∧
  ∃ offset, expansionOffset c s e = .ok offset ∧
    Binary.evaluate (profile c) s e grid inputs offset = .ok ()

/-- A concrete stock masking execution including fp64 redraws. -/
def Packs (c : Circuit) (s : Sections) (grid tape seeds reads data message : ByteArray) : Prop :=
  let l := layoutFor c s
  seeds = seedTape tape (redraws seeds) ∧ reads = readCounts (profile c) l (redraws seeds) ∧
  dataWords (profile c) l grid tape (redraws seeds) = some data ∧ masked l data tape (redraws seeds) = message

def Extends (l : Layout) (weights physical : ByteArray) : Prop :=
  ∃ logical : ByteArray, logical.size = 16*l.active ∧ weights = logical ++ logical ∧
    physical = extended l logical ++ extended l logical

end PQZcash.Hinoki.Spec
