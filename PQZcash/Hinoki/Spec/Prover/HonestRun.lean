module
public import PQZcash.Hinoki.Spec.Prover.Execution
public import PQZcash.Hinoki.Spec.Prover.BinarySum
public import PQZcash.Hinoki.Spec.Prover.Batch
public import PQZcash.Hinoki.Spec.Prover.Akita
public import PQZcash.Hinoki.Spec.Prover.Pallas
public import PQZcash.Hinoki.Spec.Prover.Commit
public import PQZcash.Hinoki.Spec.Prover.Ring
public import PQZcash.Hinoki.Spec.Prover.Program
public import PQZcash.Hinoki.Spec.Prover.Fp64
public import PQZcash.Hinoki.Spec.Prover.Work
public import PQZcash.Hinoki.Spec.Prover.Rows
public import PQZcash.Hinoki.Spec.Prover.Weights

@[expose] public section
namespace PQZcash.Hinoki.Spec

/-- Concrete auxiliary values for the success branch. No Rust trace format is needed. -/
structure Evidence where
  pallasWeights : ByteArray
  bridge : ByteArray
  forest : ByteArray
  ringTerminal : ByteArray
  ringMasks : ByteArray
  ringWeights : ByteArray
  tape : ByteArray
  seeds : ByteArray
  reads : ByteArray
  data : ByteArray
  message : ByteArray
  weights : ByteArray
  physical : ByteArray
  events : ByteArray

/-- Assignment starts at selected advice, the supplied slot program and binary input. -/
def EncodesWitness (s : Sections) (e : Expansion) (k : KeyImage)
    (x inputs program advice grid values : ByteArray) : Prop :=
  checkProgramFromInputs s e k.shape x inputs program advice grid values = .ok ()

/-- The concrete success relation for the two stock layouts. The supplied
intermediates are certificates. Every stage uses the same grid, event stream
and commitment. Publication is stated separately so the wire decoder stays
outside this specification. No claim about failed attempts or distributions. -/
def HonestSuccess (c : Circuit) (s : Sections) (e : Expansion) (k : KeyImage)
    (x grid values : ByteArray) (r : Evidence) : Prop :=
  let p := profile c
  let l := layoutFor c s
  Packs c s grid r.tape r.seeds r.reads r.data r.message ∧
  Extends l r.weights r.physical ∧
  checkWork r.events = .ok () ∧
  pallasProjection s.fields s.optional k.shape x grid values r.data r.events =
    .ok (r.pallasWeights,r.bridge) ∧
  openingBatch p l s e grid r.data r.pallasWeights r.events r.bridge r.forest
    r.ringMasks r.ringWeights = .ok () ∧
  checkBinarySum p l s e grid r.data r.events = .ok () ∧
  checkRingWeights l r.events r.data r.ringTerminal r.ringWeights = .ok () ∧
  checkRing l r.events r.data r.ringTerminal r.ringMasks = .ok () ∧
  checkCommitments r.events r.message (seedAt r.tape (4+redraws r.seeds)) = .ok () ∧
  checkWeights r.events r.weights r.data = .ok () ∧
  checkFoldsFromWeights r.events r.message r.physical = .ok () ∧
  checkSalts r.events (seedAt r.tape (4+redraws r.seeds)) = .ok ()

end PQZcash.Hinoki.Spec
