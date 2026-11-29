module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowShiftAlgorithm

/-! The explicit simultaneous raw substitution computation. A code
beneath a binder uses the offset in the same table; source argument
lists use the second component of that table. The result of this
computation is the raw seed before the window's least selection. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowFieldAlgorithm (unpack unpackNode packNode)
open NumberedWindowPairAlgorithm (decode)
open NumberedWindowShiftAlgorithm (Table Row argsNext)

/-- The second projection of an original sparse cons entry. -/
def entryAddress (entry : Nat) : Nat :=
  ((decode entry.pred).map Prod.snd).getD 0

def addressRaw (q : Nat) : Nat :=
  (((unpackNode q).map Prod.snd).getD []).getD 2 0

def rawValues (stack : Nat) : List Nat :=
  ((unpack stack).getD []).map (fun x => addressRaw (entryAddress x))

def boundRaw (values : List Nat) (offset ty index : Nat) : Nat :=
  if index < offset then packNode 1 [ty,index]
  else
    let i := index - offset
    if i < values.length then
      ((NumberedWindowShiftAlgorithm.output offset 0 (values.getD i 0)).1).getD 0
    else packNode 1 [ty,index - values.length]

def stackParts (table : Table) (values : List Nat) (offset tag : Nat) (fields : List Nat) : Nat :=
  if tag = 1 then boundRaw values offset (fields.getD 0 0) (fields.getD 1 0)
  else NumberedWindowShiftAlgorithm.termParts table 0 0 offset tag fields

def stackStep (values : List Nat) (offset raw : Nat) (table : Table) : Row :=
  (((unpackNode raw).map (fun p => stackParts table values offset p.1 p.2)).getD 0,
    argsNext offset raw table)

def stackTable (values : List Nat) (bound : Nat) : Nat → Table
  | 0 => []
  | n+1 =>
    let table := stackTable values bound n
    table ++ [(List.range (bound+1)).map (fun offset => stackStep values offset n table)]

def rawInstance (values : List Nat) (raw : Nat) : Nat :=
  (stackStep values 0 raw (stackTable values raw raw)).1

def stackRawSeed (stack raw : Nat) : Nat := rawInstance (rawValues stack) raw

def ConcreteRawStackProgram : Prop :=
  ∃ p : Program 2, ∀ e q : Nat, evaluate p (e ::ᵥ q ::ᵥ nil) = stackRawSeed e q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawTargetsV1
