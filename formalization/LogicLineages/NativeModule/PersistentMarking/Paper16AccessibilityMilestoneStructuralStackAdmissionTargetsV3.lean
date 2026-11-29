module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowScalarAlgorithm
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveCalibrationTargets

/-! The original context-independent syntax and grammar checks use one
inspectable pair of term and argument-list recursion columns. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch conjunction constantZero)
open InternalLessThan (constantOne)
open InternalEqualityTest (equalityTest)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
  (rawConstructorRows typeAtChild listAtChild AnnotationTypeFit)

def literalMember (codes : List Nat) : Program 1 :=
  .composition scratchMember ![literal 1 (Encodable.encode codes),.projection 0]

def termGuardStage (Ann Ty Head Arrow : Program 1) : Program 4 :=
  let get (i : Nat) := unaryAfter (field i) currentKey
  let stored (i : Nat) := unaryAfter Ty (get i)
  let head := unaryAfter Head (get 0)
  let term (i : Nat) := typeAtChild (get i)
  let args (i : Nat) := listAtChild (get i)
  let arrow := binaryAfter fieldCons (get 0) (unaryAfter Ann (get 1))
  rawConstructorRows (constantZero 4) ![stored 0,stored 0,
    conjunction (stored 0) (conjunction (unaryAfter Arrow arrow) (term 1)),
    stored 0, conjunction head (args 1),
    conjunction head (conjunction (stored 1) (conjunction (args 3) (args 4))),
    conjunction (stored 0) (conjunction (stored 1) (conjunction (term 2) (term 3)))]

def argsGuardStage : Program 4 :=
  branch (unaryAfter cellGood currentKey) (constantZero 4)
    (conjunction (typeAtChild (unaryAfter cellHead currentKey))
      (listAtChild (unaryAfter cellTail currentKey)))

def guardStage (Ann Ty Head Arrow : Program 1) : Program 4 :=
  binaryAfter fieldCons (termGuardStage Ann Ty Head Arrow) argsGuardStage

def guardBase : Program 2 := .composition fieldCons ![constantZero 2,constantOne 2]

def guardRow (Ann Ty Head Arrow : Program 1) : Program 1 :=
  .composition (scratchRow guardBase (guardStage Ann Ty Head Arrow))
    ![.projection 0,constantZero 1,constantZero 1]

def termGuard (Ann Ty Head Arrow : Program 1) : Program 1 :=
  applyUnary cellHead (guardRow Ann Ty Head Arrow)

def argsGuard (Ann Ty Head Arrow : Program 1) : Program 1 :=
  applyUnary cellTail (guardRow Ann Ty Head Arrow)

def HeadSyntaxFit (p : Program 1) : Prop :=
  ∀ f, evaluate p (f ::ᵥ nil) = (NumberedWindowSyntaxAlgorithm.headBit f).toNat

def structuralSyntax (Ann TV HV : Program 1) : Program 1 :=
  termGuard Ann TV HV (constantOne 1)

def structuralArgsSyntax (Ann TV HV : Program 1) : Program 1 :=
  argsGuard Ann TV HV (constantOne 1)

def structuralAdmission (s : Settings) (Ann TV HV : Program 1) : Program 1 :=
  termGuard Ann (conjunction TV (literalMember s.window.1))
    (conjunction HV (literalMember s.window.2)) (literalMember s.window.1)

def structuralArgsAdmission (s : Settings) (Ann TV HV : Program 1) : Program 1 :=
  argsGuard Ann (conjunction TV (literalMember s.window.1))
    (conjunction HV (literalMember s.window.2)) (literalMember s.window.1)

def StructuralSyntaxFit : Prop :=
  ∀ Ann TV HV : Program 1, AnnotationTypeFit Ann → ActualTypeGuard TV → HeadSyntaxFit HV →
    (∀ raw, evaluate (structuralSyntax Ann TV HV) (raw ::ᵥ nil) =
      (NumberedWindowSyntaxAlgorithm.syntaxBits raw).1.toNat) ∧
    (∀ raw, evaluate (structuralArgsSyntax Ann TV HV) (raw ::ᵥ nil) =
      (NumberedWindowSyntaxAlgorithm.syntaxBits raw).2.toNat)

def StructuralAdmissionFit : Prop :=
  ∀ (s : Settings) (Ann TV HV : Program 1), AnnotationTypeFit Ann → ActualTypeGuard TV →
    HeadSyntaxFit HV →
    (∀ raw, evaluate (structuralAdmission s Ann TV HV) (raw ::ᵥ nil) =
      (NumberedWindowAdmissionAlgorithm.bits s.window raw).1.toNat) ∧
    (∀ raw, evaluate (structuralArgsAdmission s Ann TV HV) (raw ::ᵥ nil) =
      (NumberedWindowAdmissionAlgorithm.bits s.window raw).2.toNat)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
