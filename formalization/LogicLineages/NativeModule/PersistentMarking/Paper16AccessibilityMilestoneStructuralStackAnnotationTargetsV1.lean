module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxMeasureStepTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParser
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePair
public import LogicLineages.PersistentMarking.NumberedWindowAnnotationAlgorithm

/-! A single original raw-rank memo for intrinsic type annotations and lists. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalEqualityTest (subtract)
open InternalRawListRecursion (lookup)
open NumberedWindowAnnotationAlgorithm (annotations declaration)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)

def priorRawRow (child : Program 4) : Program 4 :=
  .composition lookup ![binaryAfter subtract child (.projection 0),.projection 1]

def typeAtChild (child : Program 4) : Program 4 := unaryAfter cellHead (priorRawRow child)
def listAtChild (child : Program 4) : Program 4 := unaryAfter cellTail (priorRawRow child)

def rawConstructorRows (fallback : Program 4) (f : Fin 7 → Program 4) : Program 4 :=
  branch (unaryAfter (header 0 2) currentKey)
    (branch (unaryAfter (header 1 2) currentKey)
      (branch (unaryAfter (header 2 2) currentKey)
        (branch (unaryAfter (header 3 1) currentKey)
          (branch (unaryAfter (header 4 2) currentKey)
            (branch (unaryAfter (header 5 5) currentKey)
              (branch (unaryAfter (header 6 4) currentKey) fallback (f 6))
              (f 5))
            (f 4))
          (f 3))
        (f 2))
      (f 1))
    (f 0)

def annotationStageType (fallback declareResult : Program 1) : Program 4 :=
  let field0 := unaryAfter (field 0) currentKey
  let field1 := unaryAfter (field 1) currentKey
  rawConstructorRows (unaryAfter fallback currentKey)
    ![field0,field0,binaryAfter fieldCons field0 (typeAtChild field1),field0,
      unaryAfter declareResult field0,field1,field1]

def annotationStageArgs : Program 4 :=
  branch (unaryAfter cellGood currentKey) (constantZero 4)
    (binaryAfter fieldCons (typeAtChild (unaryAfter cellHead currentKey))
      (listAtChild (unaryAfter cellTail currentKey)))

def annotationStage (fallback declareResult : Program 1) : Program 4 :=
  binaryAfter fieldCons (annotationStageType fallback declareResult) annotationStageArgs

def annotationBase : Program 2 := .composition fieldCons ![constantZero 2,constantZero 2]

def annotationRow (fallback declareResult : Program 1) : Program 1 :=
  .composition (scratchRow annotationBase (annotationStage fallback declareResult))
    ![.projection 0,constantZero 1,constantZero 1]

def annType (fallback declareResult : Program 1) : Program 1 :=
  applyUnary cellHead (annotationRow fallback declareResult)

def annArgs (fallback declareResult : Program 1) : Program 1 :=
  applyUnary cellTail (annotationRow fallback declareResult)

def AnnotationTypeFit (p : Program 1) : Prop :=
  ∀ raw, evaluate p (raw ::ᵥ nil) = (annotations raw).1

def AnnotationArgsFit (p : Program 1) : Prop :=
  ∀ raw, evaluate p (raw ::ᵥ nil) = pack (annotations raw).2

def DeclarationTypeFit (p : Program 1) : Prop :=
  ∀ f, evaluate p (f ::ᵥ nil) = (declaration f).1

def DeclarationArgsFit (p : Program 1) : Prop :=
  ∀ f, evaluate p (f ::ᵥ nil) = pack (declaration f).2

def OriginalAnnotationCallbacks : Prop :=
  ∃ F D DA : Program 1, AnnotationTypeFit F ∧ DeclarationTypeFit D ∧ DeclarationArgsFit DA

def OriginalAnnotationMemo : Prop :=
  ∀ F D : Program 1, AnnotationTypeFit F → DeclarationTypeFit D →
    AnnotationTypeFit (annType F D) ∧ AnnotationArgsFit (annArgs F D)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
