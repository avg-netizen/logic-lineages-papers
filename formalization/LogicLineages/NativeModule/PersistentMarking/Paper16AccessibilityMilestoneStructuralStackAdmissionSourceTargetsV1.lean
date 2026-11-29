module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV1

/-! The source syntax and finite admission recurrences share a raw shape. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionSourceTargetsV1

open NumberedWindowAdmissionAlgorithm (Window rawBits bits)
open NumberedWindowSyntaxAlgorithm (syntaxBits headBit)
open NumberedWindowAddressAlgorithm (typeBit)
open NumberedWindowAnnotationAlgorithm (annotations arrow)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowPairAlgorithm (decode)

def guardColumns (window : Option Window) (raw : Nat) : Bool × Bool :=
  match window with
  | none => syntaxBits raw
  | some w => bits w raw

def guardStoredType (window : Option Window) (ty : Nat) : Bool :=
  typeBit ty && window.all (fun w => w.1.contains ty)

def guardStoredHead (window : Option Window) (head : Nat) : Bool :=
  headBit head && window.all (fun w => w.2.contains head)

def guardArrow (window : Option Window) (ty : Nat) : Bool :=
  window.all (fun w => w.1.contains ty)

def expectedGuardTerm (window : Option Window) (raw : Nat) : Bool :=
  let term (q : Nat) := (guardColumns window q).1
  let args (q : Nat) := (guardColumns window q).2
  let ty (q : Nat) := guardStoredType window q
  let hd (q : Nat) := guardStoredHead window q
  match unpackNode raw with
  | some (0,[t,_]) | some (1,[t,_]) | some (3,[t]) => ty t
  | some (2,[d,q]) => ty d && (guardArrow window (arrow d (annotations q).1) && term q)
  | some (4,[f,bs]) => hd f && args bs
  | some (5,[f,t,_,bs,es]) => hd f && (ty t && (args bs && args es))
  | some (6,[d,c,f,a]) => ty d && (ty c && (term f && term a))
  | _ => false

def expectedGuardArgs (window : Option Window) (raw : Nat) : Bool :=
  match raw with
  | 0 => true
  | n+1 => (decode n).any (fun p => (guardColumns window p.1).1 && (guardColumns window p.2).2)

def GuardSourceRecurrence : Prop :=
  ∀ (window : Option Window) (raw : Nat),
    guardColumns window raw = (expectedGuardTerm window raw,expectedGuardArgs window raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionSourceTargetsV1
