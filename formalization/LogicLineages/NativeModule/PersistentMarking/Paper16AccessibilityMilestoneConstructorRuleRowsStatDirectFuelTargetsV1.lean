module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticDirectCode

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptance (constantZero)
open List.Vector
open NumberedWindowArithmeticDirectCode (encodeDirectWitness)
open NumberedWindowArithmeticDirectMultisetBits (DirectMultisetWitness)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
  (statPathFuel markPathBound markHopBound)

def addressCap (cap ctx ty : Nat) : Nat := packNode 3 [ctx,ty,cap]

def insertionCap (cap ctx ty : Nat) : Nat :=
  let address := addressCap cap ctx ty
  let path := markPathBound (markHopBound cap) (cap+1)+1
  packNode 4 [address,address,path]

def statWitnessCap (cap ctx ty : Nat) : Nat :=
  let keys := markPathBound (addressCap cap ctx ty) cap
  let rows := markPathBound (insertionCap cap ctx ty) cap
  packNode 5 [keys,keys,rows]

/-- Original direct-certificate scan bound on the tape [raw and count
cap, literal lexical context, maximum declared type code]. -/
def statDirectFuel : Program 3 :=
  let cap : Program 3 := .projection 0
  let ctx : Program 3 := .projection 1
  let ty : Program 3 := .projection 2
  let z := constantZero 3
  let address := consOf (literal 3 3) (consOf ctx (consOf ty (consOf cap z)))
  let path := Program.composition statPathFuel (fun _ => cap)
  let row := consOf (literal 3 4) (consOf address (consOf address (consOf path z)))
  let list := Program.recursion (constantZero 1) (consOf (.projection 2) (.projection 1))
  let programs := Program.composition list ![cap,address]
  let rows := Program.composition list ![cap,row]
  let encoded := consOf (literal 3 5) (consOf programs (consOf programs (consOf rows z)))
  .composition .succ (fun _ => encoded)

def StatDirectFuelEvaluation : Prop :=
  ∀ cap ctx ty, evaluate statDirectFuel (cap ::ᵥ ctx ::ᵥ ty ::ᵥ nil) = statWitnessCap cap ctx ty + 1

def StatDirectWithinFuel : Prop :=
  ∀ cap ctx ty (w : DirectMultisetWitness),
    w.kept.length ≤ cap → w.removed.length ≤ cap → w.inserted.length ≤ cap →
    (∀ a ∈ w.kept, a ≤ addressCap cap ctx ty) →
    (∀ a ∈ w.removed, a ≤ addressCap cap ctx ty) →
    (∀ e ∈ w.inserted, e.target ≤ addressCap cap ctx ty ∧ e.dominator ≤ addressCap cap ctx ty ∧
      e.certificate < evaluate statPathFuel (cap ::ᵥ nil)) →
    encodeDirectWitness w < evaluate statDirectFuel (cap ::ᵥ ctx ::ᵥ ty ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1
